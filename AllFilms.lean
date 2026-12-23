/-! # The MCU plot engine

Every plot fact is an observation: this thing had this value at this point in the story.
One law connects them: **a thing changes only when a film shows it changing.**
Two observations clash when they disagree and no film shows a change between them.

`consistent_iff` proves that this is the right test: no clashes means a full story exists that fits every fact,
and any clash means none does. The law is our premise. Films do not promise to obey it. -/

structure Obs where
  /-- index in the ledger -/
  id : Nat
  /-- story position -/
  pos : Int
  /-- does the film show the value becoming this here? -/
  sets : Bool
  val : Nat
  deriving DecidableEq, Repr

/-- Everything the films say about one thing, such as "where Mjolnir is". -/
abbrev History := List Obs

/-- How many changes have been shown by time `t`. -/
def chapter (h : History) (t : Int) : Nat := (h.filter fun o => o.sets && decide (o.pos ≤ t)).length

/-- They disagree, and no change is shown between them. -/
def Clash (h : History) (a b : Obs) : Prop := chapter h a.pos = chapter h b.pos ∧ a.val ≠ b.val
instance (h a b) : Decidable (Clash h a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- A story for one thing: its value at every moment. `kept` are the facts we insist on. -/
structure Fits (h kept : History) (value : Int → Nat) : Prop where
  facts : ∀ o, o ∈ kept → value o.pos = o.val
  law : ∀ s t, s ≤ t → value s ≠ value t → ∃ o, o ∈ h ∧ o.sets = true ∧ s < o.pos ∧ o.pos ≤ t

theorem chapter_eq {h : History} {s t : Int} (hst : s ≤ t)
    (none : ∀ o, o ∈ h → o.sets = true → ¬ (s < o.pos ∧ o.pos ≤ t)) : chapter h s = chapter h t := by
  unfold chapter
  congr 1
  refine List.filter_congr fun o ho => ?_
  cases hs : o.sets with
  | false => rfl
  | true =>
    have := none o ho hs
    simp only [Bool.true_and, decide_eq_decide]; omega

theorem changed_between {h : History} {s t : Int}
    {o : Obs} (ho : o ∈ h) (hs : o.sets = true) (h1 : s < o.pos) (h2 : o.pos ≤ t) :
    chapter h s ≠ chapter h t := by
  unfold chapter
  induction h with
  | nil => cases ho
  | cons x r ih =>
    have mono : ∀ l : History, (l.filter fun o => o.sets && decide (o.pos ≤ s)).length ≤
        (l.filter fun o => o.sets && decide (o.pos ≤ t)).length := by
      intro l
      induction l with
      | nil => exact Nat.le_refl _
      | cons y l il =>
        simp only [List.filter_cons]
        cases y.sets <;> by_cases a : y.pos ≤ s <;> by_cases b : y.pos ≤ t <;>
          simp [a, b] <;> first | omega | exact il
    have m := mono r
    cases ho with
    | head =>
      have a : ¬ o.pos ≤ s := by omega
      simp [hs, a, h2]; omega
    | tail _ hr =>
      have := ih hr
      simp only [List.filter_cons]
      cases x.sets <;> by_cases a : x.pos ≤ s <;> by_cases b : x.pos ≤ t <;> simp [a, b] <;> omega

/-- COMPLETE: the kept facts fit some story exactly when no two of them clash. -/
theorem consistent_iff (h kept : History) :
    (∃ value, Fits h kept value) ↔ ∀ a, a ∈ kept → ∀ b, b ∈ kept → ¬ Clash h a b := by
  constructor
  · rintro ⟨v, f⟩ a ha b hb ⟨hc, hv⟩
    rw [← f.facts a ha, ← f.facts b hb] at hv
    rcases Int.le_total a.pos b.pos with hab | hab
    · obtain ⟨o, ho, hs, h1, h2⟩ := f.law _ _ hab hv
      exact changed_between ho hs h1 h2 hc
    · obtain ⟨o, ho, hs, h1, h2⟩ := f.law _ _ hab (Ne.symm hv)
      exact changed_between ho hs h1 h2 hc.symm
  · intro hn
    refine ⟨fun t => ((kept.find? fun o => chapter h o.pos == chapter h t).map (·.val)).getD 0, ?_, ?_⟩
    · intro o ho
      cases hf : kept.find? fun x => chapter h x.pos == chapter h o.pos with
      | none => exact absurd (List.find?_eq_none.1 hf o ho) (by simp)
      | some x =>
        have hx := List.find?_some hf
        have hm := List.mem_of_find?_eq_some hf
        simp only [beq_iff_eq] at hx
        simp only [Option.map_some, Option.getD_some]
        exact Classical.byContradiction fun hv => hn x hm o ho ⟨hx, hv⟩
    · intro s t hst hv
      refine Classical.byContradiction fun hne => hv ?_
      have e : chapter h s = chapter h t := chapter_eq hst fun o ho hs hp =>
        hne ⟨o, ho, hs, hp.1, hp.2⟩
      simp only [e]

/-- Every clashing pair in a history, once each, as long as every fact has its own id. -/
def clashPairs (h : History) : List (Nat × Nat) :=
  h.flatMap fun a => (h.filter fun b => decide (a.id < b.id) && decide (Clash h a b)).map fun b => (a.id, b.id)

/-- Tests: alive, killed, seen alive again; and the same with a return shown. -/
def ghost : History := [⟨0, 10, false, 1⟩, ⟨1, 20, true, 0⟩, ⟨2, 30, false, 1⟩]
def returned : History := [⟨0, 10, false, 1⟩, ⟨1, 20, true, 0⟩, ⟨3, 25, true, 1⟩, ⟨2, 30, false, 1⟩]
example : clashPairs ghost = [(1, 2)] := by decide
example : clashPairs returned = [] := by decide

/-! ## The fewest facts that must be wrong -/

/-- What is left of a history after throwing out the facts numbered in `wrong`. -/
def keep (wrong : List Nat) (h : History) : History := h.filter fun o => decide (o.id ∉ wrong)

/-- Throwing out `wrong` leaves a story that fits everything else. -/
def Repairs (ledger : List History) (wrong : List Nat) : Prop :=
  ∀ h, h ∈ ledger → ∃ value, Fits h (keep wrong h) value

/-- Facts from one history that all contradict each other. At most one can be true. -/
def Rivals (ledger : List History) (g : List Obs) : Prop :=
  ∃ h, h ∈ ledger ∧ (∀ o, o ∈ g → o ∈ h) ∧ g.Pairwise (Clash h)

theorem nodup_length_le : ∀ (a b : List Nat), a.Nodup → (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: a, b, hn, hs => by
    have hx : x ∈ b := hs x (List.mem_cons_self ..)
    rw [List.nodup_cons] at hn
    have := nodup_length_le a (b.erase x) hn.2 fun y hy =>
      (List.mem_erase_of_ne (fun e => hn.1 (by rw [← e]; exact hy))).2 (hs y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem one_survivor {ledger : List History} {wrong : List Nat} (r : Repairs ledger wrong)
    {g : List Obs} (hg : Rivals ledger g) : (keep wrong g).length ≤ 1 := by
  obtain ⟨h, hh, sub, pw⟩ := hg
  have no := (consistent_iff h (keep wrong h)).1 (r h hh)
  have pk : (keep wrong g).Pairwise (Clash h) := pw.filter _
  have up : ∀ o, o ∈ keep wrong g → o ∈ keep wrong h := fun o ho => by
    unfold keep at ho ⊢
    rw [List.mem_filter] at ho ⊢
    exact ⟨sub o ho.1, ho.2⟩
  match e : keep wrong g with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_refl _
  | a :: b :: r' =>
    rw [e] at pk up
    exact absurd ((List.pairwise_cons.1 pk).1 b (List.mem_cons_self ..))
      (no a (up a (List.mem_cons_self ..)) b (up b (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-- Separate groups of rivals each cost all but one of their facts. -/
def cost (gs : List (List Obs)) : Nat := (gs.map fun g => g.length - 1).sum

theorem cost_le {ledger : List History} {wrong : List Nat} (r : Repairs ledger wrong) :
    ∀ gs : List (List Obs), (∀ g, g ∈ gs → Rivals ledger g) →
      cost gs ≤ ((gs.flatMap (·.map (·.id))).filter fun i => decide (i ∈ wrong)).length
  | [], _ => Nat.zero_le _
  | g :: gs, hg => by
    have ih := cost_le r gs fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have one := one_survivor r (hg g (List.mem_cons_self ..))
    have split : ∀ l : List Obs,
        l.length = (keep wrong l).length + ((l.map (·.id)).filter fun i => decide (i ∈ wrong)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons o l il =>
        unfold keep at il ⊢
        by_cases hw : o.id ∈ wrong <;> simp [hw] <;> simp at il <;> omega
    have := split g
    simp only [cost, List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
      List.length_append] at ih ⊢
    omega

/-- FEWEST: however you explain it, at least `cost gs` facts must be thrown out. -/
theorem fewest {ledger : List History} {wrong : List Nat} (r : Repairs ledger wrong)
    (gs : List (List Obs)) (hg : ∀ g, g ∈ gs → Rivals ledger g)
    (hd : (gs.flatMap (·.map (·.id))).Nodup) : cost gs ≤ wrong.length :=
  Nat.le_trans (cost_le r gs hg) (nodup_length_le _ _ (hd.filter _) fun x hx => by
    simpa using (List.mem_filter.1 hx).2)

#print axioms consistent_iff
#print axioms fewest

/-! # Every logged plot fact: films 1 to 39 and the series Loki

Written by build.py from facts/*.jsonl, after the merges listed there. 1644 facts about 1298 things.
A "thing" is one question about one subject, such as where the Tesseract is. Each entry is
⟨fact number, story position, is a change shown here, value⟩. -/

set_option maxRecDepth 100000

def ledger : List History := [
  -- 0 ability aether:destructible: 0 no
  [⟨0, 6094, false, 0⟩],
  -- 1 ability alexei_shostakov:super_soldier: 0 yes
  [⟨1, 16314, false, 0⟩],
  -- 2 ability america_chavez:multiverse_travel: 0 yes
  [⟨2, 14015, false, 0⟩],
  -- 3 ability arnim_zola:mind_in_databanks: 0 yes
  [⟨3, -36000, false, 0⟩],
  -- 4 ability asgardian_children:power_of_thor: 0 yes
  [⟨4, 14785, true, 0⟩],
  -- 5 ability ava_starr:body_stable_without_suit: 0 no
  [⟨5, 16341, false, 0⟩],
  -- 6 ability ava_starr:phasing: 0 yes
  [⟨6, 10550, false, 0⟩],
  -- 7 ability ava_starr:phasing_over_a_minute: 0 no
  [⟨7, 16340, false, 0⟩],
  -- 8 ability avengers:available_to_help: 0 no
  [⟨8, 16310, false, 0⟩],
  -- 9 ability blipped_people_age_five_years: 0 no
  [⟨9, 12803, false, 0⟩],
  -- 10 ability bob_reynolds:flight: 0 yes
  [⟨10, 16350, true, 0⟩],
  -- 11 ability bob_reynolds:sentry_without_void: 0 no
  [⟨11, 16398, false, 0⟩],
  -- 12 ability bob_reynolds:stronger_than_all_avengers: 0 yes
  [⟨12, 16366, false, 0⟩],
  -- 13 ability bruce_banner:can_be_killed_by_gunshot: 0 no
  [⟨13, 5045, false, 0⟩],
  -- 14 ability bruce_banner:controls_hulk: 0 no
  [⟨14, 3001, false, 0⟩],
  -- 15 ability bruce_banner:hulk_transformation: 0 yes, 1 no
  [⟨15, -3000, true, 0⟩, ⟨16, 5078, false, 0⟩, ⟨17, 11013, true, 1⟩, ⟨18, 17066, false, 0⟩],
  -- 16 ability bruce_banner:merged_with_hulk: 0 yes
  [⟨19, 12222, false, 0⟩],
  -- 17 ability cap_shield:withstands_mjolnir: 0 yes
  [⟨20, 5030, false, 0⟩],
  -- 18 ability clint_barton:access_to_iridium: 0 yes
  [⟨21, 5025, true, 0⟩],
  -- 19 ability cosmo:telekinesis: 0 yes
  [⟨22, 15201, false, 0⟩],
  -- 20 ability drax:star_children_language: 0 yes
  [⟨23, 15275, false, 0⟩],
  -- 21 ability emil_blonsky:abomination: 0 yes
  [⟨24, 3074, true, 0⟩],
  -- 22 ability emil_blonsky:super_soldier_serum: 0 yes
  [⟨25, 3025, true, 0⟩],
  -- 23 ability emil_blonsky:walking: 0 yes
  [⟨26, 3058, true, 0⟩],
  -- 24 ability franklin_richards@828:power_cosmic: 0 yes, 1 no
  [⟨27, 16540, false, 0⟩, ⟨28, 16540, false, 1⟩],
  -- 25 ability franklin_richards@828:resurrection: 0 yes
  [⟨29, 16595, true, 0⟩],
  -- 26 ability galactus@828:return_without_ship: 0 no
  [⟨30, 16578, false, 0⟩],
  -- 27 ability guardians_held_power_stone: 0 yes
  [⟨31, 7589, false, 0⟩],
  -- 28 ability hank_pym:wear_ant_man_suit: 0 no
  [⟨32, 8548, false, 0⟩],
  -- 29 ability hela:hold_mjolnir: 0 yes
  [⟨33, 10016, false, 0⟩],
  -- 30 ability james_rhodes:walking: 0 no
  [⟨34, 9076, true, 0⟩],
  -- 31 ability janet_van_dyne:quantum_energy_healing: 0 yes
  [⟨35, 10590, false, 0⟩],
  -- 32 ability jean_grey:peter_parker_mind: 0 no
  [⟨36, 17012, false, 0⟩],
  -- 33 ability johann_schmidt:super_soldier_serum: 0 yes
  [⟨37, -67000, false, 0⟩],
  -- 34 ability jonathan_pangborn:walking: 0 no
  [⟨38, 9699, true, 0⟩],
  -- 35 ability loki@tva:time_slip_control: 0 yes
  [⟨39, 14840, false, 0⟩],
  -- 36 ability loki_scepter:close_tesseract_portal: 0 yes
  [⟨40, 5080, false, 0⟩],
  -- 37 ability loki_scepter:control_stark_through_arc_reactor: 0 no
  [⟨41, 5070, false, 0⟩],
  -- 38 ability magic_in_tva: 0 no, 1 yes
  [⟨42, 14822, false, 0⟩, ⟨43, 14826, true, 1⟩],
  -- 39 ability mantis:empathy: 0 yes
  [⟨44, 7626, false, 0⟩],
  -- 40 ability mantis:sleep_induction: 0 yes
  [⟨45, 7626, false, 0⟩],
  -- 41 ability monica_rambeau:flight: 0 yes
  [⟨46, 15524, true, 0⟩],
  -- 42 ability monica_rambeau:light_powers: 0 yes
  [⟨47, 15520, false, 0⟩],
  -- 43 ability namor:flight: 0 yes
  [⟨48, -437000, false, 0⟩],
  -- 44 ability natasha_romanoff:bear_children: 0 no
  [⟨49, 8053, false, 0⟩],
  -- 45 ability ned_leeds:portal_magic: 0 yes
  [⟨50, 13862, true, 0⟩],
  -- 46 ability nick_fury:vision_in_one_eye: 0 no
  [⟨51, 7009, false, 0⟩],
  -- 47 ability pepper_potts:extremis: 0 yes, 1 no
  [⟨52, 5565, true, 0⟩, ⟨53, 5597, true, 1⟩],
  -- 48 ability peter_parker:organic_webs: 0 yes
  [⟨54, 17033, true, 0⟩],
  -- 49 ability peter_parker:spider_powers: 0 yes
  [⟨55, 8500, false, 0⟩],
  -- 50 ability peter_parker:spider_sense: 0 yes
  [⟨56, 12805, false, 0⟩],
  -- 51 ability peter_quill:celestial_power: 0 no
  [⟨57, 7693, false, 0⟩],
  -- 52 ability peter_quill:hold_infinity_stone: 0 yes
  [⟨58, 7590, false, 0⟩],
  -- 53 ability peter_quill:immortality: 0 yes
  [⟨59, 7665, false, 0⟩],
  -- 54 ability reed_richards@828:teleport_matter: 0 yes
  [⟨60, 16512, true, 0⟩],
  -- 55 ability rocket:pilot: 0 yes
  [⟨61, -1000, false, 0⟩],
  -- 56 ability sam_wilson:flight_with_exo_7: 0 no
  [⟨62, 7084, true, 0⟩],
  -- 57 ability sam_wilson:super_soldier_serum: 0 no
  [⟨63, 16076, false, 0⟩],
  -- 58 ability samuel_sterns:gamma_exposure: 0 yes
  [⟨64, 3072, true, 0⟩],
  -- 59 ability scott_lang:giant_growth: 0 yes
  [⟨65, 9071, false, 0⟩],
  -- 60 ability scott_lang:return_from_quantum_realm: 0 yes
  [⟨66, 8592, false, 0⟩],
  -- 61 ability shalla_bal@828:escape_neutron_star: 0 yes
  [⟨67, 16545, false, 0⟩],
  -- 62 ability shield:can_tap_tesseract: 0 no
  [⟨68, 4099, false, 0⟩, ⟨69, 5003, false, 0⟩],
  -- 63 ability soul_stone_sacrifice_reversible: 0 no
  [⟨70, 12267, false, 0⟩],
  -- 64 ability stephen_strange:dreamwalking: 0 yes
  [⟨71, 14080, true, 0⟩],
  -- 65 ability stephen_strange:steady_hands: 0 no
  [⟨72, 9612, true, 0⟩, ⟨73, 9650, false, 0⟩],
  -- 66 ability stephen_strange:time_stone: 0 yes
  [⟨74, 9648, true, 0⟩],
  -- 67 ability steve_rogers:get_drunk: 0 no
  [⟨75, -62880, false, 0⟩],
  -- 68 ability steve_rogers:lift_mjolnir: 0 no, 1 yes
  [⟨76, 8025, false, 0⟩, ⟨77, 12279, true, 1⟩],
  -- 69 ability steve_rogers:super_soldier_serum: 0 yes
  [⟨78, -64550, true, 0⟩],
  -- 70 ability thaddeus_ross:red_hulk: 0 yes
  [⟨79, 16098, false, 0⟩],
  -- 71 ability thor:flight_with_mjolnir: 0 yes
  [⟨80, 10037, false, 0⟩],
  -- 72 ability thor:king_of_asgard: 0 no
  [⟨81, 6096, false, 0⟩],
  -- 73 ability thor:lift_mjolnir: 0 no
  [⟨82, 4000, false, 0⟩],
  -- 74 ability thor:lightning_without_mjolnir: 0 yes
  [⟨83, 10091, false, 0⟩],
  -- 75 ability thor:power: 0 no, 1 yes
  [⟨84, 4020, true, 0⟩, ⟨85, 4075, true, 1⟩],
  -- 76 ability thor:summon_lightning_on_earth: 0 yes
  [⟨86, 4002, false, 0⟩],
  -- 77 ability thor:visit_jane_via_bifrost: 0 no
  [⟨87, 4095, false, 0⟩],
  -- 78 ability thor:worthy: 0 no, 1 yes
  [⟨88, 4045, false, 0⟩, ⟨89, 4075, true, 1⟩],
  -- 79 ability vision:lift_mjolnir: 0 yes
  [⟨90, 8097, false, 0⟩],
  -- 80 ability wanda_maximoff:powers: 0 yes
  [⟨91, 7099, false, 0⟩],
  -- 81 ability wasp_prototype_suit:janet_wore_it: 0 no
  [⟨92, 8599, false, 0⟩],
  -- 82 ability xu_wenwu:immortality: 0 yes
  [⟨93, -1000000, false, 0⟩],
  -- 83 ability yelena_belova:bear_children: 0 no
  [⟨94, 9245, false, 0⟩],
  -- 84 ability ying_li:dragon_powers: 0 no
  [⟨95, -1500, false, 0⟩],
  -- 85 alive abraham_erskine: 0 no
  [⟨96, -64549, true, 0⟩],
  -- 86 alive ajak: 0 no
  [⟨97, 13490, true, 0⟩],
  -- 87 alive aldrich_killian: 0 no
  [⟨98, 5595, true, 0⟩, ⟨99, 5599, true, 0⟩],
  -- 88 alive alexander_pierce: 0 no
  [⟨100, 7090, true, 0⟩],
  -- 89 alive algrim_kurse: 0 no
  [⟨101, 6071, true, 0⟩],
  -- 90 alive ancient_one: 0 no
  [⟨102, 9678, true, 0⟩],
  -- 91 alive ant_man@void: 0 no
  [⟨103, 15743, false, 0⟩],
  -- 92 alive anton_vanko: 0 no
  [⟨104, 1098, true, 0⟩],
  -- 93 alive antonia_dreykov: 0 no, 1 yes
  [⟨105, 2, false, 0⟩, ⟨106, 9236, false, 1⟩, ⟨107, 16322, true, 0⟩],
  -- 94 alive arnim_zola: 0 no
  [⟨108, 7050, true, 0⟩],
  -- 95 alive arnim_zola@1970: 0 yes
  [⟨109, -38000, false, 0⟩],
  -- 96 alive ayesha: 0 no
  [⟨110, 15260, true, 0⟩],
  -- 97 alive ben_parker@raimi: 0 no
  [⟨111, -6000, false, 0⟩],
  -- 98 alive bob_reynolds: 0 yes, 1 no
  [⟨112, 16330, false, 0⟩, ⟨113, 16376, true, 1⟩, ⟨114, 16378, true, 0⟩],
  -- 99 alive branched_timelines: 0 yes
  [⟨115, 14884, true, 0⟩],
  -- 100 alive brock_rumlow: 0 no
  [⟨116, 9010, true, 0⟩],
  -- 101 alive bucky_barnes: 0 no, 1 yes
  [⟨117, -62900, false, 0⟩, ⟨118, 11092, true, 0⟩, ⟨119, 12292, true, 1⟩],
  -- 102 alive carina: 0 no
  [⟨120, 7559, true, 0⟩],
  -- 103 alive cassandra_nova@void: 0 no
  [⟨121, 15795, true, 0⟩],
  -- 104 alive cassie_lang: 0 yes
  [⟨122, 12100, false, 0⟩],
  -- 105 alive charles@binary_universe: 0 yes
  [⟨123, 15596, false, 0⟩],
  -- 106 alive charles_xavier@10005: 0 no
  [⟨124, 18084, false, 0⟩],
  -- 107 alive charles_xavier@838: 0 no
  [⟨125, 14060, true, 0⟩],
  -- 108 alive dar_benn: 0 no
  [⟨126, 15585, true, 0⟩],
  -- 109 alive daredevil@void: 0 no
  [⟨127, 15760, false, 0⟩],
  -- 110 alive darren_cross: 0 yes, 1 no
  [⟨128, 15045, false, 0⟩, ⟨129, 15088, true, 1⟩],
  -- 111 alive death_dealer: 0 no
  [⟨130, 13070, true, 0⟩],
  -- 112 alive donna_strange: 0 no
  [⟨131, 14074, false, 0⟩],
  -- 113 alive dox@tva: 0 no
  [⟨132, 14820, true, 0⟩],
  -- 114 alive drax: 0 no, 1 yes
  [⟨133, 11093, true, 0⟩, ⟨134, 12270, true, 1⟩],
  -- 115 alive dreykov: 0 yes, 1 no
  [⟨135, 9235, false, 0⟩, ⟨136, 9288, true, 1⟩],
  -- 116 alive dweller_in_darkness: 0 no
  [⟨137, 13080, true, 0⟩],
  -- 117 alive ego: 0 no
  [⟨138, 7692, true, 0⟩],
  -- 118 alive ego_other_children: 0 no
  [⟨139, 7672, false, 0⟩],
  -- 119 alive ellen_brandt: 0 no
  [⟨140, 5549, true, 0⟩],
  -- 120 alive emil_blonsky: 0 yes
  [⟨141, 3090, false, 0⟩],
  -- 121 alive eric_savin: 0 no
  [⟨142, 5574, true, 0⟩],
  -- 122 alive erik_killmonger: 0 no
  [⟨143, 9490, true, 0⟩],
  -- 123 alive erik_lehnsherr@10005: 0 yes
  [⟨144, 18050, false, 0⟩],
  -- 124 alive fandral: 0 no
  [⟨145, 10017, true, 0⟩],
  -- 125 alive floor_batch_89: 0 no
  [⟨146, 15255, false, 0⟩],
  -- 126 alive franklin_richards@828: 0 yes
  [⟨147, 16547, true, 0⟩],
  -- 127 alive frigga: 0 no
  [⟨148, 6047, true, 0⟩],
  -- 128 alive gamma_test_subjects: 0 no
  [⟨149, 3069, false, 0⟩],
  -- 129 alive gamora: 0 no, 1 yes
  [⟨150, 11061, true, 0⟩, ⟨151, 11061, false, 0⟩, ⟨152, 15202, false, 0⟩, ⟨153, 15203, false, 1⟩],
  -- 130 alive gamora@2014: 0 yes
  [⟨154, 15218, false, 0⟩],
  -- 131 alive gamora_parents: 0 no
  [⟨155, -12000, false, 0⟩],
  -- 132 alive gilgamesh: 0 no
  [⟨156, 13562, true, 0⟩],
  -- 133 alive gorr: 0 no
  [⟨157, 14792, true, 0⟩],
  -- 134 alive gorr_daughter: 0 yes
  [⟨158, 14792, true, 0⟩],
  -- 135 alive groot: 0 no, 1 yes
  [⟨159, 7587, true, 0⟩, ⟨160, 7598, true, 1⟩, ⟨161, 11092, true, 0⟩, ⟨162, 12270, true, 1⟩],
  -- 136 alive gwen_stacy@tasm: 0 no
  [⟨163, 13798, false, 0⟩],
  -- 137 alive hank_mccoy@10005: 0 no
  [⟨164, 18052, true, 0⟩],
  -- 138 alive hank_pym: 0 no, 1 yes
  [⟨165, 11093, true, 0⟩, ⟨166, 12292, true, 1⟩],
  -- 139 alive he_who_remains@tva: 0 no
  [⟨167, 14846, false, 0⟩],
  -- 140 alive heimdall: 0 no
  [⟨168, 11004, true, 0⟩, ⟨169, 11005, false, 0⟩],
  -- 141 alive hela: 0 no
  [⟨170, 10050, false, 0⟩, ⟨171, 10097, true, 0⟩],
  -- 142 alive helmut_zemo: 0 yes
  [⟨172, 9090, false, 0⟩],
  -- 143 alive high_evolutionary: 0 yes
  [⟨173, 15285, false, 0⟩],
  -- 144 alive ho_yinsen: 0 no
  [⟨174, 1024, true, 0⟩],
  -- 145 alive hogun: 0 no
  [⟨175, 10024, true, 0⟩],
  -- 146 alive hope_van_dyne: 0 no, 1 yes
  [⟨176, 11093, true, 0⟩, ⟨177, 12284, true, 1⟩],
  -- 147 alive howard_stark: 0 yes, 1 no
  [⟨178, -19000, false, 0⟩, ⟨179, -17000, true, 1⟩, ⟨180, 1005, false, 1⟩],
  -- 148 alive jackson_brice: 0 no
  [⟨181, 9535, true, 0⟩],
  -- 149 alive james_rogers@828: 0 no
  [⟨182, 18094, true, 0⟩],
  -- 150 alive jane_foster: 0 no
  [⟨183, 14792, true, 0⟩],
  -- 151 alive janet_van_dyne: 0 no, 1 yes
  [⟨184, 8560, false, 0⟩, ⟨185, 10514, false, 1⟩, ⟨186, 11093, true, 0⟩, ⟨187, 12270, true, 1⟩],
  -- 152 alive jason_quill: 0 yes
  [⟨188, 15298, false, 0⟩],
  -- 153 alive joaquin_torres: 0 yes
  [⟨189, 16074, false, 0⟩],
  -- 154 alive johann_schmidt: 0 no
  [⟨190, -62855, false, 0⟩],
  -- 155 alive johnny_storm@void: 0 yes, 1 no
  [⟨191, 15738, false, 0⟩, ⟨192, 15746, true, 1⟩],
  -- 156 alive kang_the_conqueror@exiled: 0 no
  [⟨193, 15098, false, 0⟩],
  -- 157 alive korath: 0 no
  [⟨194, 7580, true, 0⟩],
  -- 158 alive korg: 0 yes
  [⟨195, 14757, false, 0⟩],
  -- 159 alive kro: 0 no
  [⟨196, 13585, true, 0⟩],
  -- 160 alive kurt_wagner@10005: 0 no
  [⟨197, 18057, true, 0⟩],
  -- 161 alive laufey: 0 no
  [⟨198, 4085, true, 0⟩],
  -- 162 alive laura_barton: 0 no, 1 yes
  [⟨199, 11093, true, 0⟩, ⟨200, 12270, true, 1⟩],
  -- 163 alive logan@10005: 0 no
  [⟨201, 15702, false, 0⟩],
  -- 164 alive logan@worst: 0 yes
  [⟨202, 18075, false, 0⟩],
  -- 165 alive loki: 0 no, 1 yes
  [⟨203, 4094, false, 0⟩, ⟨204, 4099, false, 1⟩, ⟨205, 6083, false, 0⟩, ⟨206, 6090, false, 1⟩, ⟨207, 6097, false, 1⟩, ⟨208, 11005, true, 0⟩, ⟨209, 11005, false, 0⟩],
  -- 166 alive loki@tva: 0 no
  [⟨210, 17000, true, 0⟩, ⟨211, 18030, false, 0⟩],
  -- 167 alive love: 0 yes
  [⟨212, 18016, false, 0⟩],
  -- 168 alive lylla: 0 no
  [⟨213, -1000, false, 0⟩],
  -- 169 alive magneto@void: 0 no
  [⟨214, 15760, false, 0⟩],
  -- 170 alive malachi_von_doom@828: 0 no
  [⟨215, 16400, true, 0⟩],
  -- 171 alive malekith: 0 no
  [⟨216, 6091, true, 0⟩],
  -- 172 alive mantis: 0 no, 1 yes
  [⟨217, 11093, true, 0⟩, ⟨218, 12270, true, 1⟩],
  -- 173 alive mar_vell: 0 no
  [⟨219, -19000, true, 0⟩],
  -- 174 alive maria_hill: 0 no, 1 yes
  [⟨220, 11095, true, 0⟩, ⟨221, 12270, true, 1⟩],
  -- 175 alive maria_rambeau: 0 no
  [⟨222, 12100, false, 0⟩],
  -- 176 alive maria_rambeau@binary_universe: 0 yes
  [⟨223, 15596, false, 0⟩],
  -- 177 alive maria_stark: 0 no
  [⟨224, -17000, true, 0⟩],
  -- 178 alive may_parker: 0 no
  [⟨225, 13857, true, 0⟩, ⟨226, 17074, false, 0⟩],
  -- 179 alive maya_hansen: 0 no
  [⟨227, 5566, true, 0⟩],
  -- 180 alive meredith_quill: 0 no
  [⟨228, -20000, true, 0⟩, ⟨229, -20000, false, 0⟩, ⟨230, -20000, false, 0⟩],
  -- 181 alive miek: 0 yes
  [⟨231, 10099, false, 0⟩],
  -- 182 alive monica_rambeau: 0 no, 1 yes
  [⟨232, 11095, true, 0⟩, ⟨233, 12270, true, 1⟩],
  -- 183 alive namor: 0 yes
  [⟨234, 14592, false, 0⟩],
  -- 184 alive natasha_birth_mother: 0 no
  [⟨235, -14000, false, 0⟩],
  -- 185 alive natasha_romanoff: 0 no
  [⟨236, 12264, true, 0⟩, ⟨237, 12905, false, 0⟩, ⟨238, 16300, false, 0⟩, ⟨239, 16358, false, 0⟩],
  -- 186 alive nebula@2014: 0 no
  [⟨240, 12276, true, 0⟩],
  -- 187 alive nicepool@void: 0 no
  [⟨241, 15785, true, 0⟩],
  -- 188 alive nick_fury: 0 no, 1 yes
  [⟨242, 7032, false, 0⟩, ⟨243, 7063, false, 1⟩, ⟨244, 8056, false, 1⟩, ⟨245, 11096, true, 0⟩, ⟨246, 11098, false, 0⟩, ⟨247, 12270, true, 1⟩],
  -- 189 alive njobu: 0 no
  [⟨248, -16000, true, 0⟩, ⟨249, -16000, false, 0⟩],
  -- 190 alive norman_osborn@raimi: 0 no
  [⟨250, 13798, false, 0⟩],
  -- 191 alive obadiah_stane: 0 no
  [⟨251, 1090, true, 0⟩],
  -- 192 alive odin: 0 no, 1 yes
  [⟨252, 4050, false, 0⟩, ⟨253, 4066, false, 1⟩, ⟨254, 10014, true, 0⟩, ⟨255, 14750, false, 0⟩],
  -- 193 alive other_winter_soldiers: 0 no
  [⟨256, 9087, true, 0⟩],
  -- 194 alive otto_octavius@raimi: 0 no
  [⟨257, 13798, false, 0⟩],
  -- 195 alive peggy_carter: 0 yes, 1 no
  [⟨258, 7020, false, 0⟩, ⟨259, 9024, true, 1⟩],
  -- 196 alive peggy_carter@838: 0 no
  [⟨260, 14058, true, 0⟩],
  -- 197 alive peter_parker: 0 no, 1 yes
  [⟨261, 11094, true, 0⟩, ⟨262, 12282, true, 1⟩],
  -- 198 alive peter_quill: 0 no, 1 yes
  [⟨263, 11093, true, 0⟩, ⟨264, 12284, true, 1⟩, ⟨265, 15288, false, 1⟩],
  -- 199 alive phil_coulson: 0 no
  [⟨266, 5060, true, 0⟩],
  -- 200 alive pietro_maximoff: 0 no
  [⟨267, 8086, true, 0⟩],
  -- 201 alive pyro@void: 0 no
  [⟨268, 15772, true, 0⟩],
  -- 202 alive quentin_beck: 0 no
  [⟨269, 12890, false, 0⟩, ⟨270, 12892, true, 0⟩],
  -- 203 alive ramonda: 0 no
  [⟨271, 14568, true, 0⟩],
  -- 204 alive rapu: 0 no
  [⟨272, 14701, true, 0⟩],
  -- 205 alive raven_darkholme@10005: 0 no
  [⟨273, 18055, true, 0⟩],
  -- 206 alive raza_al_wazar: 0 no
  [⟨274, 1070, true, 0⟩],
  -- 207 alive reed_richards@838: 0 no
  [⟨275, 14058, true, 0⟩],
  -- 208 alive ronan: 0 yes, 1 no
  [⟨276, -12915, false, 0⟩, ⟨277, 7590, true, 1⟩],
  -- 209 alive sabretooth@void: 0 no
  [⟨278, 15738, true, 0⟩],
  -- 210 alive sam_wilson: 0 no, 1 yes
  [⟨279, 11092, true, 0⟩, ⟨280, 12281, true, 1⟩],
  -- 211 alive samuel_sterns: 0 yes
  [⟨281, 3072, false, 0⟩],
  -- 212 alive sara: 0 no
  [⟨282, 14045, true, 0⟩],
  -- 213 alive sara_grey: 0 no
  [⟨283, 17082, false, 0⟩],
  -- 214 alive scott_lang: 0 yes, 1 no
  [⟨284, 11093, false, 0⟩, ⟨285, 18046, true, 1⟩],
  -- 215 alive scott_summers@10005: 0 no
  [⟨286, 18055, true, 0⟩],
  -- 216 alive senator_stern: 0 yes
  [⟨287, 2097, false, 0⟩],
  -- 217 alive sentry_test_subjects: 0 no
  [⟨288, 16344, false, 0⟩],
  -- 218 alive sif: 0 yes
  [⟨289, 14728, false, 0⟩],
  -- 219 alive skurge: 0 no
  [⟨290, 10093, true, 0⟩],
  -- 220 alive spider_man@1127: 0 no
  [⟨291, 18004, false, 0⟩],
  -- 221 alive spider_that_bit_peter_parker: 0 no
  [⟨292, 8501, false, 0⟩],
  -- 222 alive stephen_strange: 0 no, 1 yes
  [⟨293, 11093, true, 0⟩, ⟨294, 11093, false, 0⟩, ⟨295, 11093, false, 0⟩, ⟨296, 12282, true, 1⟩, ⟨297, 13820, false, 1⟩],
  -- 223 alive stephen_strange@838: 0 no
  [⟨298, 14038, false, 0⟩],
  -- 224 alive stephen_strange@defender: 0 no
  [⟨299, 14002, true, 0⟩],
  -- 225 alive stephen_strange@sinister: 0 no
  [⟨300, 14078, true, 0⟩],
  -- 226 alive steve_rogers_parents: 0 no
  [⟨301, -64570, false, 0⟩],
  -- 227 alive sue_storm@828: 0 no, 1 yes
  [⟨302, 16594, true, 0⟩, ⟨303, 16595, true, 1⟩],
  -- 228 alive sue_storm@828:mother: 0 no
  [⟨304, 16556, false, 0⟩],
  -- 229 alive surtur: 0 yes, 1 no
  [⟨305, -500000000, false, 0⟩, ⟨306, 10095, true, 0⟩, ⟨307, 10097, true, 1⟩],
  -- 230 alive taneleer_tivan: 0 yes
  [⟨308, 7599, false, 0⟩],
  -- 231 alive taserface: 0 no
  [⟨309, 7655, true, 0⟩],
  -- 232 alive tchaka: 0 no
  [⟨310, 9030, true, 0⟩, ⟨311, 9402, false, 0⟩, ⟨312, 14545, false, 0⟩],
  -- 233 alive tchalla: 0 no, 1 yes
  [⟨313, 9467, false, 0⟩, ⟨314, 9478, false, 1⟩, ⟨315, 11092, true, 0⟩, ⟨316, 12282, true, 1⟩, ⟨317, 14501, true, 0⟩],
  -- 234 alive thanos: 0 no
  [⟨318, 12010, true, 0⟩],
  -- 235 alive thanos@2014: 0 no
  [⟨319, 12290, true, 0⟩],
  -- 236 alive the_other: 0 no
  [⟨320, 7529, true, 0⟩],
  -- 237 alive thor: 0 no
  [⟨321, 18084, true, 0⟩],
  -- 238 alive tiamut: 0 no
  [⟨322, 13586, true, 0⟩],
  -- 239 alive tony_stark: 0 no
  [⟨323, 12290, false, 0⟩, ⟨324, 12291, true, 0⟩, ⟨325, 12800, false, 0⟩],
  -- 240 alive tony_stark@1438: 0 yes
  [⟨326, 18099, false, 0⟩],
  -- 241 alive ulysses_klaue: 0 no
  [⟨327, 9458, true, 0⟩],
  -- 242 alive unnamed_magician@void: 0 no
  [⟨328, 15775, false, 0⟩],
  -- 243 alive valeria_von_doom@828: 0 no
  [⟨329, 16400, true, 0⟩],
  -- 244 alive victor_timely@tva: 0 no
  [⟨330, 14830, true, 0⟩],
  -- 245 alive vision: 0 no
  [⟨331, 11085, false, 0⟩, ⟨332, 11089, true, 0⟩],
  -- 246 alive void_victims: 0 yes
  [⟨333, 16380, false, 0⟩],
  -- 247 alive volstagg: 0 no
  [⟨334, 10017, true, 0⟩],
  -- 248 alive wade_wilson@10005: 0 yes
  [⟨335, 18075, false, 0⟩],
  -- 249 alive wanda_maximoff: 0 no, 1 yes
  [⟨336, 11092, true, 0⟩, ⟨337, 12282, true, 1⟩, ⟨338, 14088, true, 0⟩, ⟨339, 18075, false, 1⟩],
  -- 250 alive wkabi: 0 yes
  [⟨340, 14545, false, 0⟩],
  -- 251 alive wolfgang_von_strucker: 0 no
  [⟨341, 8037, true, 0⟩],
  -- 252 alive wong: 0 no, 1 yes
  [⟨342, 9682, true, 0⟩, ⟨343, 9685, true, 1⟩],
  -- 253 alive x_men@worst_logan: 0 no
  [⟨344, 15763, false, 0⟩],
  -- 254 alive xu_wenwu: 0 no
  [⟨345, 13076, true, 0⟩],
  -- 255 alive ying_li: 0 no
  [⟨346, -1000, true, 0⟩],
  -- 256 alive yinsen_family: 0 no
  [⟨347, 1024, false, 0⟩],
  -- 257 alive yondu_udonta: 0 no
  [⟨348, 7693, true, 0⟩],
  -- 258 alive zeus: 0 yes
  [⟨349, 14758, false, 0⟩],
  -- 259 alive zuri: 0 no
  [⟨350, 9466, true, 0⟩],
  -- 260 birth_year cassie_lang: 0 2008_or_2009
  [⟨351, 15008, false, 0⟩],
  -- 261 birth_year james_rogers@828: 0 1958
  [⟨352, 18014, false, 0⟩],
  -- 262 birth_year natasha_romanoff: 0 1984
  [⟨353, 7054, false, 0⟩],
  -- 263 birth_year riri_williams: 0 2005_or_2006
  [⟨354, 14530, false, 0⟩],
  -- 264 birth_year steve_rogers: 0 1918
  [⟨355, 7054, false, 0⟩],
  -- 265 birth_year tony_stark: 0 1970_or_later, 1 1968_or_1969
  [⟨356, -38000, false, 0⟩, ⟨357, 5599, false, 1⟩],
  -- 266 body bucky_barnes:left_arm: 0 prosthetic, 1 missing
  [⟨358, -63000, true, 0⟩, ⟨359, 9091, true, 1⟩, ⟨360, 11040, true, 0⟩],
  -- 267 body cap_shield:disc: 0 damaged
  [⟨361, 12280, true, 0⟩],
  -- 268 body cap_shield_walker: 0 bent
  [⟨362, 16370, false, 0⟩],
  -- 269 body emil_blonsky:bones: 0 broken
  [⟨363, 3055, true, 0⟩],
  -- 270 body jane_foster:health: 0 cancer_stage_four
  [⟨364, 14712, false, 0⟩],
  -- 271 body nebula:arm: 0 prosthetic
  [⟨365, 15250, false, 0⟩],
  -- 272 body nebula:eye: 0 prosthetic
  [⟨366, 7660, false, 0⟩],
  -- 273 body nebula:eyes: 0 prosthetic
  [⟨367, 15226, false, 0⟩],
  -- 274 body nick_fury:damaged_eye_retina: 0 intact
  [⟨368, 7082, false, 0⟩],
  -- 275 body nick_fury:eye_unspecified: 0 intact
  [⟨369, -12978, false, 0⟩],
  -- 276 body nick_fury:left_eye: 0 blind
  [⟨370, -12909, true, 0⟩],
  -- 277 body samuel_sterns:gamma_brain: 0 altered
  [⟨371, 3085, false, 0⟩],
  -- 278 body sif:arm: 0 missing
  [⟨372, 14728, false, 0⟩],
  -- 279 body stephen_strange:third_eye: 0 intact
  [⟨373, 14096, true, 0⟩],
  -- 280 body thaddeus_ross:heart: 0 failing
  [⟨374, 16066, false, 0⟩],
  -- 281 body thor:right_eye: 0 missing, 1 replacement
  [⟨375, 10010, false, 0⟩, ⟨376, 10089, true, 0⟩, ⟨377, 11051, true, 1⟩],
  -- 282 body tony_stark:blood: 0 palladium_poisoned, 1 intact
  [⟨378, 2010, false, 0⟩, ⟨379, 2066, true, 1⟩],
  -- 283 body tony_stark:chest: 0 arc_reactor
  [⟨380, 1018, true, 0⟩],
  -- 284 body tony_stark:chest_arc_reactor: 0 missing
  [⟨381, 5598, true, 0⟩],
  -- 285 body tony_stark:chest_electromagnet: 0 intact
  [⟨382, 5540, false, 0⟩],
  -- 286 body tony_stark:chest_shrapnel: 0 missing
  [⟨383, 5500, false, 0⟩],
  -- 287 body tony_stark:heart: 0 threatened_by_shrapnel
  [⟨384, 1008, true, 0⟩],
  -- 288 body tony_stark:shrapnel: 0 present, 1 missing
  [⟨385, 5037, false, 0⟩, ⟨386, 5597, true, 1⟩],
  -- 289 cause adam_warlock_immaturity: 0 removed_from_cocoon_early
  [⟨387, 15212, false, 0⟩],
  -- 290 cause air_force_colonel_spine_injury: 0 experimental_armor
  [⟨388, 9610, false, 0⟩],
  -- 291 cause ajak_death: 0 ikaris
  [⟨389, 13490, false, 0⟩],
  -- 292 cause aldrich_killian_appropriates_ten_rings: 0 need_for_a_boogeyman
  [⟨390, 5600, false, 0⟩],
  -- 293 cause aldrich_killian_armor_explosion: 0 tony_stark
  [⟨391, 5599, false, 0⟩],
  -- 294 cause ancient_one_longevity: 0 dark_dimension
  [⟨392, 9668, false, 0⟩],
  -- 295 cause atomic_bomb: 0 phastos_technology
  [⟨393, -63000, false, 0⟩],
  -- 296 cause ava_starr_condition: 0 elihas_starr_quantum_accident
  [⟨394, 10550, false, 0⟩],
  -- 297 cause avengers_breakup: 0 sokovia_accords
  [⟨395, 9090, false, 0⟩],
  -- 298 cause battle_of_new_york: 0 thanos
  [⟨396, 5000, false, 0⟩],
  -- 299 cause beck_death: 0 drone_misfire, 1 spider_man
  [⟨397, 12892, false, 0⟩, ⟨398, 12898, false, 1⟩],
  -- 300 cause bucky_survived_train_fall: 0 zola_experiments_1943
  [⟨399, 7070, false, 0⟩],
  -- 301 cause budapest_building_explosion: 0 natasha_and_clint_tried_to_kill_dreykov
  [⟨400, 2, false, 0⟩],
  -- 302 cause carol_danvers_powers: 0 tesseract_engine_explosion
  [⟨401, -19000, false, 0⟩, ⟨402, -12920, false, 0⟩],
  -- 303 cause chitauri_invasion: 0 loki
  [⟨403, 5075, false, 0⟩],
  -- 304 cause clint_barton_mind_control_break: 0 blow_to_head
  [⟨404, 5055, false, 0⟩],
  -- 305 cause collapse_of_multiverse: 0 theft_of_world_heart
  [⟨405, 17000, false, 0⟩],
  -- 306 cause destroyer_armor_prototype_development: 0 destroyer_attack
  [⟨406, 4099, false, 0⟩],
  -- 307 cause doom_family_deaths: 0 steve_rogers_arrival_in_828
  [⟨407, 16400, false, 0⟩],
  -- 308 cause doom_ritual_ingredients: 0 world_heart_and_soul_and_final_incursion
  [⟨408, 18090, false, 0⟩],
  -- 309 cause drax_family_killer: 0 ronan
  [⟨409, 7524, false, 0⟩],
  -- 310 cause earth_10005_decay: 0 logan_10005_death
  [⟨410, 15720, false, 0⟩],
  -- 311 cause earth_learns_not_alone: 0 destroyer_attack_in_new_mexico
  [⟨411, 4099, false, 0⟩],
  -- 312 cause emergence_acceleration_after_snap: 0 blip_reversal
  [⟨412, 12290, false, 0⟩],
  -- 313 cause emergence_delay: 0 thanos_snap
  [⟨413, 11095, false, 0⟩],
  -- 314 cause eternals_absent_thanos_war: 0 arishem_order
  [⟨414, 11000, false, 0⟩],
  -- 315 cause fantastic_four@828:powers: 0 cosmic_radiation
  [⟨415, 16502, false, 0⟩],
  -- 316 cause frost_giants_tonsberg_defeat: 0 odin_and_eternals
  [⟨416, -1043000, false, 0⟩],
  -- 317 cause fury_eye_loss: 0 goose, 1 kree_torture
  [⟨417, -12909, false, 0⟩, ⟨418, -12905, false, 1⟩],
  -- 318 cause fury_eye_loss:circumstance: 0 he_trusted_someone
  [⟨419, 7009, false, 0⟩],
  -- 319 cause harlem_battle: 0 emil_blonsky
  [⟨420, 3085, false, 0⟩],
  -- 320 cause harlem_collateral_damage: 0 bruce_banner
  [⟨421, 3060, false, 0⟩],
  -- 321 cause hela_imprisonment: 0 odin
  [⟨422, 10013, false, 0⟩],
  -- 322 cause howard_and_maria_stark_deaths: 0 bucky_barnes
  [⟨423, -17000, false, 0⟩],
  -- 323 cause hulk_creation: 0 super_soldier_experiment
  [⟨424, -3000, false, 0⟩, ⟨425, -3000, false, 0⟩],
  -- 324 cause incursion_838: 0 stephen_strange@838
  [⟨426, 14037, false, 0⟩],
  -- 325 cause janet_van_dyne_loss: 0 soviet_missile_1987
  [⟨427, 8559, false, 0⟩],
  -- 326 cause jonathan_pangborn_recovery: 0 dimensional_energy
  [⟨428, 9678, false, 0⟩],
  -- 327 cause jotun_break_in: 0 loki
  [⟨429, 4005, false, 0⟩],
  -- 328 cause jotun_defeat_965: 0 asgardian_army
  [⟨430, -1043000, false, 0⟩],
  -- 329 cause kang_exile: 0 council_of_kangs
  [⟨431, 15047, false, 0⟩],
  -- 330 cause kree_civil_war: 0 carol_danvers
  [⟨432, -12500, false, 0⟩],
  -- 331 cause loki_fall_from_bifrost: 0 thor
  [⟨433, 4093, false, 0⟩],
  -- 332 cause loki_scepter_power: 0 tesseract
  [⟨434, 5040, false, 0⟩],
  -- 333 cause loom_overload: 0 infinite_timeline_branching
  [⟨435, 14845, false, 0⟩],
  -- 334 cause maximoff_parents_death: 0 stark_industries_shell
  [⟨436, 8035, false, 0⟩],
  -- 335 cause may_parker_death: 0 green_goblin
  [⟨437, 13857, false, 0⟩],
  -- 336 cause meredith_quill_death: 0 ego
  [⟨438, -20000, false, 0⟩],
  -- 337 cause mjolnir_protects_jane: 0 thor_promise
  [⟨439, 7500, false, 0⟩],
  -- 338 cause mjolnir_return: 0 thor_enchantment
  [⟨440, 14717, false, 0⟩],
  -- 339 cause multiverse_dying: 0 kang_variants
  [⟨441, 15068, false, 0⟩],
  -- 340 cause natasha_death: 0 clint_barton
  [⟨442, 12905, false, 0⟩],
  -- 341 cause natasha_debt_to_clint_barton: 0 clint_barton_spared_her
  [⟨443, 5048, false, 0⟩],
  -- 342 cause natasha_joining_shield: 0 kill_dreykov_mission
  [⟨444, 2, false, 0⟩, ⟨445, 9235, false, 0⟩],
  -- 343 cause natasha_romanoff_leaving_birth_family: 0 abandoned_by_mother, 1 selected_by_red_room
  [⟨446, -24000, false, 0⟩, ⟨447, -24000, false, 1⟩],
  -- 344 cause nebula:thanos_replaced_body_parts: 0 losing_to_gamora
  [⟨448, 7644, false, 0⟩],
  -- 345 cause new_incursion: 0 stephen_strange
  [⟨449, 14098, false, 0⟩],
  -- 346 cause njobu_death: 0 tchaka
  [⟨450, -16000, false, 0⟩],
  -- 347 cause norman_osborn_death@raimi: 0 own_glider
  [⟨451, 13798, false, 0⟩],
  -- 348 cause peggy_carter_husband_origin: 0 rescued_by_steve_from_hydra_blockade
  [⟨452, 7017, false, 0⟩],
  -- 349 cause phase_2_weapons: 0 destroyer_attack_in_new_mexico
  [⟨453, 5045, false, 0⟩],
  -- 350 cause predicted_multiversal_war: 0 breaking_the_loom
  [⟨454, 14860, false, 0⟩],
  -- 351 cause rocket_purpose: 0 failed_batch_never_for_new_world
  [⟨455, -1000, false, 0⟩],
  -- 352 cause space_time_tear: 0 dar_benn_quantum_bands
  [⟨456, 15586, false, 0⟩],
  -- 353 cause stane_death_cover_story: 0 small_aircraft
  [⟨457, 1093, false, 0⟩],
  -- 354 cause stark_tower_wormhole_nuke: 0 tony_stark_carried_nuke
  [⟨458, 8031, false, 0⟩],
  -- 355 cause stephen_strange_death@838: 0 illuminati_execution
  [⟨459, 14038, false, 0⟩],
  -- 356 cause taskmaster_creation: 0 natasha_bomb
  [⟨460, 9268, false, 0⟩],
  -- 357 cause thanos_beheading: 0 stormbreaker
  [⟨461, 12010, false, 0⟩],
  -- 358 cause thanos_defeat@838: 0 book_of_vishanti
  [⟨462, 14037, false, 0⟩],
  -- 359 cause the_return: 0 bruce_banner_snap
  [⟨463, 12270, false, 0⟩],
  -- 360 cause thor_character_change: 0 banishment_to_earth
  [⟨464, 4090, false, 0⟩],
  -- 361 cause thor_jane_breakup: 0 jane_foster_note
  [⟨465, 14735, false, 0⟩],
  -- 362 cause titan_plan_failure: 0 peter_quill
  [⟨466, 11090, false, 0⟩],
  -- 363 cause tony_kidnapping: 0 obadiah_stane
  [⟨467, 1072, false, 0⟩],
  -- 364 cause vibranium_public_knowledge: 0 tchalla_un_reveal
  [⟨468, 9499, false, 0⟩],
  -- 365 cause vienna_un_bombing: 0 helmut_zemo
  [⟨469, 9030, false, 0⟩],
  -- 366 cause villains_arrival: 0 peter_altering_stranges_spell
  [⟨470, 13825, false, 0⟩],
  -- 367 cause wanda_maximoff_powers: 0 mind_stone
  [⟨471, 8076, false, 0⟩, ⟨472, 9045, false, 0⟩],
  -- 368 cause world_forgets_peter_parker: 0 to_stop_something_bad
  [⟨473, 13895, false, 0⟩],
  -- 369 cause xandar_decimation: 0 thanos
  [⟨474, 11000, false, 0⟩],
  -- 370 cause ying_li_death: 0 iron_gang
  [⟨475, -1000, false, 0⟩],
  -- 371 cause yondu_hired_to_deliver_quill: 0 quills_father_hired_ravagers
  [⟨476, -20000, false, 0⟩],
  -- 372 content adam_warlock:intended_role: 0 warlock_apogee_of_the_sovereign
  [⟨477, 15212, false, 0⟩],
  -- 373 content adamantium:more_indestructible_than: 0 vibranium
  [⟨478, 16025, false, 0⟩],
  -- 374 content avengers:how_happy_describes_them: 0 a_very_unique_group
  [⟨479, 10950, false, 0⟩],
  -- 375 content avengers:needed: 0 yes
  [⟨480, 16097, false, 0⟩],
  -- 376 content blade@void:claims_to_be_only_blade: 0 yes
  [⟨481, 15762, false, 0⟩],
  -- 377 content bucky_barnes:age: 0 110
  [⟨482, 16076, false, 0⟩],
  -- 378 content bucky_barnes:how_old_he_jokes_he_was_in_2012: 0 about_90
  [⟨483, 16335, false, 0⟩],
  -- 379 content bucky_barnes:nickname_in_wakanda: 0 white_wolf
  [⟨484, 9498, false, 0⟩],
  -- 380 content carol_danvers:kree_stolen_memories_memory_recovery_ongoing: 0 yes
  [⟨485, 15543, false, 0⟩],
  -- 381 content carol_danvers:maria_rambeau_raced_to_hangar: 0 yes
  [⟨486, -13000, false, 0⟩],
  -- 382 content carol_danvers:monica_rambeau_powers_asks_when_acquired: 0 yes
  [⟨487, 15508, false, 0⟩],
  -- 383 content cindy:assumed_thanos_motive_assumption: 0 over_population
  [⟨488, 17039, false, 0⟩],
  -- 384 content dennis_dunphy:prevented_from_warning_wilson: 0 yes
  [⟨489, 16080, false, 0⟩],
  -- 385 content earth_828:participating_countries_disarmament_commitment: 0 yes
  [⟨490, 16504, false, 0⟩],
  -- 386 content edith:associated_with: 0 tony_stark
  [⟨491, 12840, false, 0⟩],
  -- 387 content elihas_starr:former_team: 0 shield
  [⟨492, 10555, false, 0⟩],
  -- 388 content fury_pager:modified_by: 0 carol_danvers
  [⟨493, -12907, false, 0⟩],
  -- 389 content galactus@828:older_than_our_universe: 0 yes
  [⟨494, 16552, false, 0⟩],
  -- 390 content galactus@828:who_he_was: 0 a_man_from_another_world
  [⟨495, 16538, false, 0⟩],
  -- 391 content hala_sun:rejuvenated: 0 yes
  [⟨496, 15591, false, 0⟩],
  -- 392 content harlem_rampage:alleged_cause: 0 ross_pursuit_of_banner
  [⟨497, 3090, false, 0⟩],
  -- 393 content has_this_steve_given_sam_the_shield: 0 not_yet
  [⟨498, 18018, false, 0⟩],
  -- 394 content how_much_wakandan_vibranium_howard_got: 0 the_last_of_it
  [⟨499, 8038, false, 0⟩],
  -- 395 content hulk:spider_man_first_name_hears: 0 yes
  [⟨500, 17068, false, 0⟩],
  -- 396 content jean_grey:spider_man_rescues_mentions: 0 yes
  [⟨501, 17050, false, 0⟩],
  -- 397 content kate_bishop:age: 0 23
  [⟨502, 15593, false, 0⟩],
  -- 398 content logan@worst:age_years: 0 over_200
  [⟨503, 15763, false, 0⟩],
  -- 399 content loki:says_he_is_asgardian: 0 no
  [⟨504, 11003, false, 0⟩],
  -- 400 content mel_gold:education_at_battle_of_new_york_status: 0 high_school_student
  [⟨505, 16335, false, 0⟩],
  -- 401 content mind_stone:where_thor_says_it_is: 0 earth
  [⟨506, 11017, false, 0⟩],
  -- 402 content mobiuss_own_timeline:loki_is_there: 0 no
  [⟨507, 14894, false, 0⟩],
  -- 403 content mutants:existence_hinted: 0 yes
  [⟨508, 17062, false, 0⟩],
  -- 404 content natasha_and_yelena_family: 0 not_a_real_family
  [⟨509, -13000, false, 0⟩],
  -- 405 content natasha_last_call_to_hulk: 0 we_did_it_the_job_is_finished, 1 we_do_not_know_where_ultron_is_headed
  [⟨510, 8095, false, 0⟩, ⟨511, 8099, false, 1⟩],
  -- 406 content natasha_romanoff:raft_breakout_plans: 0 yes
  [⟨512, 9297, false, 0⟩],
  -- 407 content nick_fury:what_people_call_him: 0 fury
  [⟨513, -12968, false, 0⟩],
  -- 408 content odin:alive_half_a_million_years_ago: 0 yes
  [⟨514, -500000000, false, 0⟩],
  -- 409 content other_super_soldiers_like_bucky: 0 five
  [⟨515, 9070, false, 0⟩],
  -- 410 content peter_parker:organic_webs_possible_contributors: 0 prolonged_isolation_or_emotional_trauma
  [⟨516, 17033, false, 0⟩],
  -- 411 content peter_quill:father_description: 0 angel_composed_of_pure_light
  [⟨517, -20000, false, 0⟩],
  -- 412 content sam_wilson_gear:gift_from: 0 wakanda
  [⟨518, 16005, false, 0⟩],
  -- 413 content samuel_sterns:other_worlds_threat_predicts: 0 yes
  [⟨519, 16099, false, 0⟩],
  -- 414 content soviet_super_soldiers: 0 only_alexei
  [⟨520, 9250, false, 0⟩],
  -- 415 content spidey_tracker:peter_parker_reported_location: 0 outer_space
  [⟨521, 17099, false, 0⟩],
  -- 416 content stephen_strange:has_the_time_stone: 0 no
  [⟨522, 13821, false, 0⟩],
  -- 417 content stephen_strange:is_sorcerer_supreme: 0 no
  [⟨523, 14013, false, 0⟩],
  -- 418 content steve_rogers:how_the_eternals_talk_about_him: 0 gone
  [⟨524, 13549, false, 0⟩],
  -- 419 content steve_rogers@2012:told_that_bucky_is_alive: 0 yes
  [⟨525, 5092, false, 0⟩],
  -- 420 content talos:claims_fury_was_at_the_funeral: 0 yes
  [⟨526, 12295, false, 0⟩],
  -- 421 content tarnax_colony:evacuated: 0 yes
  [⟨527, 15528, false, 0⟩],
  -- 422 content tesseract:studied_by: 0 shield
  [⟨528, 5001, false, 0⟩],
  -- 423 content thaddeus_ross:what_natasha_jokes_about: 0 a_second_triple_bypass
  [⟨529, 9202, false, 0⟩],
  -- 424 content thor:how_kingo_describes_him: 0 a_famous_avenger
  [⟨530, 13547, false, 0⟩],
  -- 425 content thor_is_on_earth_in_2024: 0 no
  [⟨531, 12835, false, 0⟩],
  -- 426 content wade_katanas@tva:material: 0 adamantium
  [⟨532, 15723, false, 0⟩],
  -- 427 content wade_wilson@10005:avengers_application: 0 rejected
  [⟨533, 10950, false, 0⟩],
  -- 428 content wade_wilson@10005:what_he_calls_avengers_tower: 0 stark_tower
  [⟨534, 10950, false, 0⟩],
  -- 429 content what_banner_fears_about_changing_again: 0 banner_may_never_come_back
  [⟨535, 10067, false, 0⟩],
  -- 430 content what_powers_lokis_scepter: 0 the_tesseract, 1 the_mind_stone
  [⟨536, 5040, false, 0⟩, ⟨537, 8065, false, 1⟩],
  -- 431 content what_taskmaster_did_to_budapest: 0 destroyed_half_of_it
  [⟨538, 9200, false, 0⟩],
  -- 432 content what_the_detonation_seems_to_do_to_wade_wilson: 0 kill_him
  [⟨539, 18004, false, 0⟩],
  -- 433 content when_shield_got_the_tesseract: 0 1945_or_later, 1 1942_or_earlier
  [⟨540, -62800, false, 0⟩, ⟨541, 5090, false, 1⟩],
  -- 434 content when_shield_learned_we_are_not_alone: 0 2011
  [⟨542, 4000, false, 0⟩],
  -- 435 content who_won_when_gamora_and_nebula_fought: 0 gamora_kept_winning
  [⟨543, 7644, false, 0⟩],
  -- 436 content year_fury_first_meets_aliens: 0 1995
  [⟨544, -12969, false, 0⟩],
  -- 437 content year_steve_went_in_the_ice: 0 1945, 1 1940
  [⟨545, -62850, false, 0⟩, ⟨546, 8099, false, 1⟩],
  -- 438 content yelena_belova:childhood_soccer_team: 0 west_chesapeake_valley_thunderbolts
  [⟨547, -14000, false, 0⟩],
  -- 439 count arc_reactor:years_since_breakthrough: 0 30
  [⟨548, 1035, false, 0⟩],
  -- 440 count asgardian_human_lifespan_difference_approx_years: 0 5000
  [⟨549, 6004, false, 0⟩],
  -- 441 count bill_foster:giant_height_feet: 0 21
  [⟨550, 10535, false, 0⟩],
  -- 442 count bruce_banner:months_without_incident: 0 5
  [⟨551, 3001, false, 0⟩],
  -- 443 count bruce_banner:years_on_run: 0 5
  [⟨552, 3001, false, 0⟩],
  -- 444 count budapest_days_in_hiding: 0 10
  [⟨553, 2, false, 0⟩],
  -- 445 count celestial_birth_requirement_period_years: 0 1000000000
  [⟨554, 13550, false, 0⟩],
  -- 446 count convergence_interval_years: 0 5000
  [⟨555, 6043, false, 0⟩],
  -- 447 count ego:returns_to_earth_to_see_meredith: 0 3
  [⟨556, 7640, false, 0⟩],
  -- 448 count ego_children_with_celestial_power: 0 1
  [⟨557, 7672, false, 0⟩],
  -- 449 count falcon_exo_7_wings: 0 1
  [⟨558, 7063, false, 0⟩],
  -- 450 count galactus_destroyed_planets@828: 0 at_least_5
  [⟨559, 16526, false, 0⟩],
  -- 451 count hope_van_dyne_age_at_mothers_disappearance: 0 7
  [⟨560, 8557, false, 0⟩],
  -- 452 count howard_stark:years_dead_in_iron_man_2: 0 almost_20
  [⟨561, 2065, false, 0⟩],
  -- 453 count howling_commandos_killed: 0 1
  [⟨562, 7016, false, 0⟩],
  -- 454 count hydra_bases_remaining: 0 1
  [⟨563, -62870, false, 0⟩],
  -- 455 count infinity_stones: 0 6
  [⟨564, 6099, false, 0⟩, ⟨565, 7558, false, 0⟩],
  -- 456 count infinity_stones_seen_by_2015: 0 4
  [⟨566, 8097, false, 0⟩],
  -- 457 count janet_quantum_realm_years: 0 30
  [⟨567, 10562, false, 0⟩],
  -- 458 count jean_grey:jump_radius_feet: 0 33
  [⟨568, 17048, false, 0⟩],
  -- 459 count lawson_crash_year: 0 1989
  [⟨569, -19000, false, 0⟩],
  -- 460 count maximoff_twins_age_when_orphaned: 0 10
  [⟨570, 8009, false, 0⟩],
  -- 461 count minimum_prior_white_male_patients_implied_by_shuri: 0 1
  [⟨571, 9456, false, 0⟩],
  -- 462 count natasha_age_first_in_red_room: 0 under_six
  [⟨572, -13001, false, 0⟩],
  -- 463 count natasha_romanoff_families: 0 2
  [⟨573, 9297, false, 0⟩],
  -- 464 count nine_realms: 0 9
  [⟨574, 4055, false, 0⟩],
  -- 465 count ohio_mission_years: 0 over_3
  [⟨575, -13000, false, 0⟩],
  -- 466 count other_people_peter_says_know_his_identity_besides_ned: 0 1
  [⟨576, 9518, false, 0⟩],
  -- 467 count outsiders_who_saw_the_vibranium_mound_and_lived: 0 1
  [⟨577, 9449, false, 0⟩],
  -- 468 count peter_parker:age: 0 16
  [⟨578, 12850, false, 0⟩],
  -- 469 count peter_parker:erased_years: 0 4
  [⟨579, 17045, false, 0⟩],
  -- 470 count peter_parker_age_in_homecoming: 0 15
  [⟨580, 9573, false, 0⟩],
  -- 471 count peter_parker_flights: 0 0
  [⟨581, 9058, false, 0⟩],
  -- 472 count peter_quill_age_leaving_earth: 0 8
  [⟨582, -20000, false, 0⟩],
  -- 473 count planets_banner_had_visited_before_sakaar: 0 1
  [⟨583, 10067, false, 0⟩],
  -- 474 count quantum_bands: 0 2
  [⟨584, 15541, false, 0⟩],
  -- 475 count raft_detainees_named_by_ross: 0 3
  [⟨585, 9202, false, 0⟩],
  -- 476 count refined_adamantium_sample: 0 1
  [⟨586, 16025, false, 0⟩],
  -- 477 count rocket_and_groot_shared_friends_before_guardians: 0 0
  [⟨587, 7568, false, 0⟩],
  -- 478 count rocket_friends_before_guardians: 0 3
  [⟨588, -1000, false, 0⟩],
  -- 479 count rocket_prison_escapes: 0 22
  [⟨589, 7518, false, 0⟩],
  -- 480 count sanctums: 0 3
  [⟨590, 9650, false, 0⟩],
  -- 481 count scott_lang:giant_height_feet_germany: 0 65
  [⟨591, 10535, false, 0⟩],
  -- 482 count scott_quantum_hours: 0 5
  [⟨592, 12216, false, 0⟩],
  -- 483 count soviet_super_soldiers: 0 1
  [⟨593, 9245, false, 0⟩],
  -- 484 count stark_team_vibranium_supply_in_shield_equivalents: 0 1
  [⟨594, -64000, false, 0⟩],
  -- 485 count steel_pins_in_strange_hands: 0 11
  [⟨595, 9612, false, 0⟩],
  -- 486 count steve_alien_invasions_stopped: 0 2
  [⟨596, 16076, false, 0⟩],
  -- 487 count steve_years_frozen: 0 about_70, 1 65
  [⟨597, 4500, false, 0⟩, ⟨598, 4560, false, 0⟩, ⟨599, 9545, false, 1⟩],
  -- 488 count strucker_experiment_survivors: 0 2
  [⟨600, 8035, false, 0⟩],
  -- 489 count surviving_universes: 0 3
  [⟨601, 18030, false, 0⟩],
  -- 490 count teleport_bridge@828:estimated_open_seconds: 0 37
  [⟨602, 16578, false, 0⟩],
  -- 491 count teleport_bridges@828: 0 1
  [⟨603, 16570, false, 0⟩],
  -- 492 count thor:age_in_infinity_war: 0 about_1500
  [⟨604, 11050, false, 0⟩],
  -- 493 count thor:infinity_stones_found_on_quest: 0 0
  [⟨605, 10001, false, 0⟩],
  -- 494 count thor_jane_breakup_days_ago: 0 about_3142
  [⟨606, 14735, false, 0⟩],
  -- 495 count times_scott_lang_grew_giant_before_leipzig: 0 1
  [⟨607, 9071, false, 0⟩],
  -- 496 count tony_stark:age_at_mit_graduation: 0 17
  [⟨608, -20000, false, 0⟩],
  -- 497 count tony_stark:age_when_ceo: 0 21
  [⟨609, -16000, false, 0⟩],
  -- 498 count tony_stark:months_captive: 0 3
  [⟨610, 1028, false, 0⟩],
  -- 499 count ulysses_klaue_time_at_large: 0 almost_30
  [⟨611, 9420, false, 0⟩],
  -- 500 count valkyries_surviving: 0 1
  [⟨612, 10064, false, 0⟩],
  -- 501 count vibranium_detector: 0 1
  [⟨613, 14505, false, 0⟩],
  -- 502 count wakanda:tribes: 0 5
  [⟨614, 9400, false, 0⟩],
  -- 503 count winning_futures: 0 1
  [⟨615, 11058, false, 0⟩],
  -- 504 count winter_soldier_assassinations: 0 over_24
  [⟨616, 7043, false, 0⟩],
  -- 505 count winter_soldiers: 0 6
  [⟨617, 9056, false, 0⟩],
  -- 506 count xu_shang_chi_age_at_assassin_training: 0 7
  [⟨618, -1000, false, 0⟩],
  -- 507 count year_of_far_from_home: 0 2024
  [⟨619, 12800, false, 0⟩],
  -- 508 count years_avengers_operated_by_civil_war: 0 4
  [⟨620, 9018, false, 0⟩],
  -- 509 count years_banner_stuck_as_hulk: 0 2
  [⟨621, 10062, false, 0⟩],
  -- 510 count years_from_iron_man_reveal_to_civil_war: 0 8
  [⟨622, 9022, false, 0⟩],
  -- 511 count years_from_sokovia_to_ragnarok: 0 2
  [⟨623, 10062, false, 0⟩],
  -- 512 count years_new_mexico_before_avengers: 0 1
  [⟨624, 4050, false, 0⟩],
  -- 513 count years_snapped: 0 5
  [⟨625, 11092, false, 0⟩],
  -- 514 count years_steve_slept: 0 70
  [⟨626, 5015, false, 0⟩],
  -- 515 count years_toomes_operated_without_federal_interference: 0 8
  [⟨627, 9540, false, 0⟩],
  -- 516 count yelena_age_in_1995: 0 6
  [⟨628, -13000, false, 0⟩],
  -- 517 count yelena_belova:peewee_wins: 0 0
  [⟨629, 16345, false, 0⟩],
  -- 518 exists aether: 0 yes
  [⟨630, -4990000, false, 0⟩],
  -- 519 exists ajak_past_emergences: 0 yes
  [⟨631, 13550, false, 0⟩],
  -- 520 exists america_chavez_variants: 0 no
  [⟨632, 14035, false, 0⟩],
  -- 521 exists ancestral_plane: 0 yes
  [⟨633, 14581, false, 0⟩],
  -- 522 exists anchor_being_replaceable: 0 no
  [⟨634, 15720, false, 0⟩],
  -- 523 exists ant_man_suit: 0 no, 1 yes
  [⟨635, 9095, false, 0⟩, ⟨636, 10540, false, 1⟩],
  -- 524 exists asgard: 0 no
  [⟨637, 10097, true, 0⟩, ⟨638, 14706, false, 0⟩],
  -- 525 exists avengers: 0 yes, 1 no
  [⟨639, 5095, false, 0⟩, ⟨640, 9099, true, 1⟩, ⟨641, 11008, false, 1⟩, ⟨642, 12281, true, 0⟩, ⟨643, 16022, false, 1⟩, ⟨644, 16335, false, 1⟩],
  -- 526 exists avengers_compound: 0 no
  [⟨645, 12271, true, 0⟩],
  -- 527 exists avengers_initiative: 0 yes, 1 no
  [⟨646, 1099, false, 0⟩, ⟨647, 5001, false, 1⟩, ⟨648, 5008, true, 0⟩],
  -- 528 exists battleworld: 0 yes
  [⟨649, 18097, true, 0⟩],
  -- 529 exists bifrost: 0 no, 1 yes
  [⟨650, 4099, false, 0⟩, ⟨651, 5028, false, 0⟩, ⟨652, 5950, true, 1⟩],
  -- 530 exists book_of_vishanti: 0 yes, 1 no
  [⟨653, 14016, false, 0⟩, ⟨654, 14070, true, 1⟩],
  -- 531 exists bruce_banner:hulk_inhibitor: 0 no
  [⟨655, 17066, true, 0⟩],
  -- 532 exists cap_shield_prototype: 0 yes
  [⟨656, 9586, false, 0⟩],
  -- 533 exists celestial_island: 0 yes
  [⟨657, 13550, false, 0⟩],
  -- 534 exists chitauri_command_center: 0 no
  [⟨658, 5089, true, 0⟩],
  -- 535 exists council_of_kangs: 0 yes
  [⟨659, 15098, false, 0⟩],
  -- 536 exists counter_earth: 0 no
  [⟨660, 15260, true, 0⟩],
  -- 537 exists damage_control: 0 yes
  [⟨661, 5099, false, 0⟩],
  -- 538 exists dark_elves: 0 no
  [⟨662, 6038, false, 0⟩],
  -- 539 exists darkhold: 0 no
  [⟨663, 14045, true, 0⟩, ⟨664, 14088, true, 0⟩],
  -- 540 exists destroyer: 0 no
  [⟨665, 4077, true, 0⟩],
  -- 541 exists deviants: 0 no
  [⟨666, -487000, false, 0⟩],
  -- 542 exists earth_10005: 0 yes, 1 no
  [⟨667, 15720, false, 0⟩, ⟨668, 15796, true, 0⟩, ⟨669, 18058, true, 1⟩],
  -- 543 exists earth_1127: 0 no
  [⟨670, 18004, true, 0⟩],
  -- 544 exists earth_1438: 0 no
  [⟨671, 18001, true, 0⟩],
  -- 545 exists earth_616: 0 no
  [⟨672, 18096, true, 0⟩],
  -- 546 exists earth_828: 0 no
  [⟨673, 18096, true, 0⟩],
  -- 547 exists earth_828:native_steve_or_peggy: 0 no
  [⟨674, 12299, false, 0⟩],
  -- 548 exists earth_judgment: 0 yes
  [⟨675, 13595, false, 0⟩],
  -- 549 exists egos_planet: 0 no
  [⟨676, 7692, true, 0⟩],
  -- 550 exists elementals: 0 no
  [⟨677, 12860, false, 0⟩],
  -- 551 exists excalibur: 0 yes
  [⟨678, 13570, false, 0⟩],
  -- 552 exists extremis: 0 yes
  [⟨679, -9000, false, 0⟩],
  -- 553 exists fantastic_four@828: 0 yes
  [⟨680, 16502, false, 0⟩],
  -- 554 exists future_foundation@828: 0 yes
  [⟨681, 16504, true, 0⟩],
  -- 555 exists heart_shaped_herb: 0 no, 1 yes
  [⟨682, 9479, true, 0⟩, ⟨683, 9480, false, 0⟩, ⟨684, 14580, true, 1⟩],
  -- 556 exists hong_kong_sanctum: 0 no
  [⟨685, 9682, true, 0⟩],
  -- 557 exists hydra: 0 no, 1 yes
  [⟨686, -63000, false, 0⟩, ⟨687, -60000, false, 1⟩, ⟨688, -13000, false, 1⟩, ⟨689, 8569, false, 1⟩],
  -- 558 exists iron_legion_2012_suits: 0 yes, 1 no
  [⟨690, 5583, false, 0⟩, ⟨691, 5596, true, 1⟩],
  -- 559 exists iron_man_suits: 0 no
  [⟨692, 5590, false, 0⟩],
  -- 560 exists jarvis: 0 yes, 1 no
  [⟨693, 5590, false, 0⟩, ⟨694, 8028, false, 1⟩, ⟨695, 8061, false, 0⟩],
  -- 561 exists kang_time_ship_core: 0 yes
  [⟨696, -9000, false, 0⟩],
  -- 562 exists karen: 0 yes
  [⟨697, 9547, false, 0⟩],
  -- 563 exists kevin_bacon_kidnapping_report: 0 yes
  [⟨698, 15298, false, 0⟩],
  -- 564 exists khan_house: 0 no
  [⟨699, 15515, true, 0⟩],
  -- 565 exists knowhere: 0 yes
  [⟨700, 15202, false, 0⟩],
  -- 566 exists kof_kol_spell_used_before: 0 yes
  [⟨701, 13823, false, 0⟩],
  -- 567 exists kree_sleeper_cells: 0 yes
  [⟨702, 12884, false, 0⟩],
  -- 568 exists london_sanctum: 0 no
  [⟨703, 9651, true, 0⟩],
  -- 569 exists macchina_di_kadavus: 0 no
  [⟨704, 13888, true, 0⟩],
  -- 570 exists mark_1: 0 no
  [⟨705, 1026, true, 0⟩],
  -- 571 exists mark_42: 0 yes, 1 no
  [⟨706, 5507, false, 0⟩, ⟨707, 5594, true, 1⟩],
  -- 572 exists milano: 0 yes
  [⟨708, 7596, true, 0⟩],
  -- 573 exists mind_stone: 0 no
  [⟨709, 12008, true, 0⟩],
  -- 574 exists mjolnir: 0 no, 1 yes
  [⟨710, 10016, true, 0⟩, ⟨711, 14717, true, 1⟩],
  -- 575 exists natasha_romanoff:raft_rescue_plan: 0 yes
  [⟨712, 9297, false, 0⟩],
  -- 576 exists necrosword: 0 no
  [⟨713, 14790, true, 0⟩],
  -- 577 exists new_york_portal: 0 no
  [⟨714, 5090, true, 0⟩],
  -- 578 exists north_institute: 0 no
  [⟨715, -13000, false, 0⟩],
  -- 579 exists novi_grad_sokovia: 0 no
  [⟨716, 8090, true, 0⟩],
  -- 580 exists olympia: 0 no
  [⟨717, -7008000, false, 0⟩],
  -- 581 exists oscorp: 0 no
  [⟨718, 13798, false, 0⟩],
  -- 582 exists peter_quill_walkman: 0 no
  [⟨719, 7690, false, 0⟩],
  -- 583 exists power_stone: 0 no
  [⟨720, 12008, true, 0⟩],
  -- 584 exists project_pegasus: 0 yes
  [⟨721, -12964, false, 0⟩],
  -- 585 exists pym_tech_building: 0 no
  [⟨722, 8575, true, 0⟩],
  -- 586 exists quantum_realm:inhabited: 0 yes
  [⟨723, 15020, false, 0⟩],
  -- 587 exists quantum_tunnel: 0 yes
  [⟨724, 10512, false, 0⟩],
  -- 588 exists rainbow_bridge: 0 no
  [⟨725, 4092, true, 0⟩],
  -- 589 exists reality_stone: 0 no
  [⟨726, 12008, true, 0⟩],
  -- 590 exists red_room: 0 yes, 1 no
  [⟨727, 9235, false, 0⟩, ⟨728, 9285, true, 1⟩],
  -- 591 exists saber_station: 0 yes
  [⟨729, 15502, false, 0⟩],
  -- 592 exists shang_chi_first_ring_use_felt_at_kamar_taj: 0 yes
  [⟨730, 13095, false, 0⟩],
  -- 593 exists shield: 0 yes, 1 no
  [⟨731, 1096, false, 0⟩, ⟨732, 7088, true, 1⟩, ⟨733, 7090, false, 1⟩, ⟨734, 8080, false, 0⟩],
  -- 594 exists shield_files_public: 0 yes
  [⟨735, 7089, true, 0⟩],
  -- 595 exists shield_operations_database:mr_green_and_mr_blue_entries: 0 yes
  [⟨736, 3052, false, 0⟩],
  -- 596 exists sorcerer_supreme: 0 no
  [⟨737, 9695, false, 0⟩],
  -- 597 exists soul_stone: 0 no
  [⟨738, 12008, true, 0⟩],
  -- 598 exists space_time_tear: 0 no
  [⟨739, 15588, true, 0⟩],
  -- 599 exists stark_industries:weapons_manufacturing: 0 no
  [⟨740, 1032, true, 0⟩],
  -- 600 exists stark_industries_large_arc_reactor: 0 no
  [⟨741, 1090, true, 0⟩],
  -- 601 exists stark_malibu_mansion: 0 no
  [⟨742, 5535, true, 0⟩],
  -- 602 exists steve_rogers_married_life_universe: 0 no
  [⟨743, 12299, true, 0⟩],
  -- 603 exists stormbreaker: 0 yes
  [⟨744, 11068, true, 0⟩],
  -- 604 exists super_soldier_formula: 0 no
  [⟨745, -64548, true, 0⟩],
  -- 605 exists super_soldier_program:prior_suspension: 0 yes
  [⟨746, 3098, false, 0⟩],
  -- 606 exists supreme_intelligence: 0 no
  [⟨747, -12500, false, 0⟩],
  -- 607 exists talokan: 0 yes
  [⟨748, -437000, false, 0⟩],
  -- 608 exists temporal_loom@tva: 0 no
  [⟨749, 14832, true, 0⟩, ⟨750, 14880, true, 0⟩],
  -- 609 exists ten_rings: 0 yes
  [⟨751, 1015, false, 0⟩, ⟨752, 8570, false, 0⟩],
  -- 610 exists ten_rings_beacon: 0 yes
  [⟨753, 13095, false, 0⟩],
  -- 611 exists ten_rings_match_alien_tech_seen_by_speaker: 0 no
  [⟨754, 13095, false, 0⟩],
  -- 612 exists ten_rings_over_thousand_years_old: 0 yes
  [⟨755, 13095, false, 0⟩],
  -- 613 exists ten_rings_vibranium: 0 no
  [⟨756, 13095, false, 0⟩],
  -- 614 exists tesseract: 0 no
  [⟨757, 11002, false, 0⟩, ⟨758, 11004, true, 0⟩, ⟨759, 12008, true, 0⟩],
  -- 615 exists thors_magic_belt: 0 yes
  [⟨760, 9586, false, 0⟩],
  -- 616 exists tiamut_statue: 0 yes
  [⟨761, 13586, false, 0⟩],
  -- 617 exists time_ripper: 0 no
  [⟨762, 15794, true, 0⟩],
  -- 618 exists time_stone: 0 no
  [⟨763, 12008, true, 0⟩],
  -- 619 exists tva: 0 no
  [⟨764, 18032, false, 0⟩],
  -- 620 exists tva_pruning_policy: 0 no
  [⟨765, 15721, false, 0⟩],
  -- 621 exists ultron: 0 no
  [⟨766, 8094, true, 0⟩],
  -- 622 exists us_army_super_soldier_program: 0 yes
  [⟨767, -65000, false, 0⟩],
  -- 623 exists vibranium_left_in_wakanda_after_klaue_theft: 0 no, 1 yes
  [⟨768, -15999, false, 0⟩, ⟨769, -15999, false, 1⟩],
  -- 624 exists vibranium_outside_wakanda: 0 no, 1 yes
  [⟨770, 14516, false, 0⟩, ⟨771, 14522, false, 1⟩],
  -- 625 exists wakanda_current_black_panther: 0 no
  [⟨772, 14502, false, 0⟩],
  -- 626 exists wakanda_public_commitment_to_share_knowledge_and_resources: 0 yes
  [⟨773, 9496, true, 0⟩],
  -- 627 exists wakanda_talokan_peace: 0 yes
  [⟨774, 18022, false, 0⟩],
  -- 628 exists wall_crawling_hero_active: 0 yes
  [⟨775, 8598, false, 0⟩],
  -- 629 exists wanda_children_main_universe: 0 no
  [⟨776, 14020, false, 0⟩],
  -- 630 exists washington_monument: 0 yes
  [⟨777, 9558, false, 0⟩],
  -- 631 exists white_house: 0 no
  [⟨778, 16088, true, 0⟩],
  -- 632 exists xu_wenwu_wearing_rings: 0 no
  [⟨779, -1100, false, 0⟩],
  -- 633 exists yellowjacket_suit: 0 no
  [⟨780, 8590, true, 0⟩],
  -- 634 exists zen_whoberi: 0 yes
  [⟨781, 11047, false, 0⟩],
  -- 635 exists zenn_la@828: 0 yes
  [⟨782, 16571, false, 0⟩],
  -- 636 first black_panther: 0 bashenga
  [⟨783, -1000000, false, 0⟩],
  -- 637 first earth_eternals_death_in_current_7000_year_mission: 0 ajak
  [⟨784, 13520, false, 0⟩],
  -- 638 first first_escape_from_cassandra: 0 deadpool_and_wolverine
  [⟨785, 15760, false, 0⟩],
  -- 639 first first_in_ssr_super_soldier_program: 0 whoever_is_chosen
  [⟨786, -64560, false, 0⟩],
  -- 640 first first_soviet_super_soldier: 0 alexei_shostakov
  [⟨787, 9245, false, 0⟩],
  -- 641 first first_super_soldier: 0 johann_schmidt, 1 steve_rogers
  [⟨788, -64200, false, 0⟩, ⟨789, 7015, false, 1⟩],
  -- 642 first first_superhero: 0 steve_rogers
  [⟨790, -64550, false, 0⟩],
  -- 643 first first_surface_person_in_talokan: 0 shuri
  [⟨791, 14555, false, 0⟩],
  -- 644 first kings_to_visit_jabari_in_centuries: 0 tchalla
  [⟨792, 9478, false, 0⟩],
  -- 645 first odin:firstborn: 0 thor, 1 hela
  [⟨793, 4003, false, 0⟩, ⟨794, 10013, false, 1⟩],
  -- 646 first rarest_metal_on_earth: 0 vibranium
  [⟨795, -64000, false, 0⟩],
  -- 647 first shield_acronym_in_use: 0 1995_or_earlier
  [⟨796, -12985, false, 0⟩],
  -- 648 first sorcerer_supreme: 0 agamotto
  [⟨797, 9650, false, 0⟩],
  -- 649 first thor_first_visit_to_earth: 0 new_mexico_2011
  [⟨798, 4030, false, 0⟩],
  -- 650 first wakanda_shares_with_outside_world: 0 tchalla
  [⟨799, 9496, false, 0⟩],
  -- 651 first world_saw_real_hulk_as_banner_describes_him: 0 johannesburg_2015
  [⟨800, 8052, false, 0⟩],
  -- 652 free adrian_toomes: 0 no
  [⟨801, 9592, true, 0⟩],
  -- 653 free alexei_shostakov: 0 yes
  [⟨802, 9245, true, 0⟩],
  -- 654 free antonia_dreykov: 0 yes
  [⟨803, 9292, true, 0⟩],
  -- 655 free arnim_zola: 0 no
  [⟨804, -62900, true, 0⟩],
  -- 656 free bill_metzger: 0 yes
  [⟨805, 17095, false, 0⟩],
  -- 657 free bruce_banner: 0 yes, 1 no
  [⟨806, 3092, false, 0⟩, ⟨807, 17072, true, 1⟩, ⟨808, 17099, false, 1⟩, ⟨809, 17900, true, 1⟩],
  -- 658 free bucky_barnes: 0 yes
  [⟨810, -64150, true, 0⟩, ⟨811, 7093, true, 0⟩],
  -- 659 free carol_danvers: 0 no
  [⟨812, 17099, false, 0⟩],
  -- 660 free clint_barton: 0 no, 1 yes
  [⟨813, 9080, true, 0⟩, ⟨814, 9098, false, 0⟩, ⟨815, 9099, true, 1⟩, ⟨816, 11037, false, 0⟩, ⟨817, 12000, false, 0⟩],
  -- 661 free clint_barton:own_mind: 0 no, 1 yes
  [⟨818, 5005, true, 0⟩, ⟨819, 5055, true, 1⟩],
  -- 662 free dweller_in_darkness: 0 yes
  [⟨820, 13072, true, 0⟩],
  -- 663 free erik_selvig:own_mind: 0 no, 1 yes
  [⟨821, 5005, true, 0⟩, ⟨822, 5080, true, 1⟩],
  -- 664 free everett_ross: 0 no, 1 yes
  [⟨823, 14575, true, 0⟩, ⟨824, 14597, true, 1⟩],
  -- 665 free franklin_richards@828: 0 no
  [⟨825, 18075, false, 0⟩],
  -- 666 free gamora: 0 yes
  [⟨826, 7540, true, 0⟩],
  -- 667 free hank_pym: 0 no
  [⟨827, 10500, false, 0⟩],
  -- 668 free hela: 0 yes
  [⟨828, 10015, true, 0⟩],
  -- 669 free helen_cho:loki_scepter_control: 0 no
  [⟨829, 8050, true, 0⟩],
  -- 670 free helmut_zemo: 0 no
  [⟨830, 9096, true, 0⟩],
  -- 671 free high_evolutionary: 0 no
  [⟨831, 15285, true, 0⟩],
  -- 672 free isaiah_bradley: 0 no, 1 yes
  [⟨832, 16030, true, 0⟩, ⟨833, 16093, true, 1⟩],
  -- 673 free ivan_vanko: 0 no, 1 yes
  [⟨834, 2035, true, 0⟩, ⟨835, 2040, true, 1⟩],
  -- 674 free justin_hammer: 0 no
  [⟨836, 2085, true, 0⟩],
  -- 675 free loki: 0 yes, 1 no
  [⟨837, 5061, true, 0⟩, ⟨838, 5097, true, 1⟩, ⟨839, 5099, true, 1⟩],
  -- 676 free monica_rambeau: 0 no
  [⟨840, 17000, false, 0⟩],
  -- 677 free mr_paradox@tva: 0 no
  [⟨841, 15797, true, 0⟩],
  -- 678 free natasha_romanoff: 0 yes
  [⟨842, 9078, false, 0⟩],
  -- 679 free natasha_romanoff:dreykov_pheromone_lock: 0 yes
  [⟨843, 9285, true, 0⟩],
  -- 680 free nebula: 0 no
  [⟨844, 7606, true, 0⟩],
  -- 681 free peter_parker: 0 no
  [⟨845, 18075, false, 0⟩],
  -- 682 free raft_detained_avengers: 0 no
  [⟨846, 9297, false, 0⟩],
  -- 683 free samuel_sterns: 0 no
  [⟨847, 3099, false, 0⟩],
  -- 684 free scott_lang: 0 yes, 1 no
  [⟨848, 8505, true, 0⟩, ⟨849, 10500, false, 1⟩, ⟨850, 10594, false, 1⟩, ⟨851, 10595, true, 0⟩],
  -- 685 free sersi: 0 no
  [⟨852, 13595, true, 0⟩],
  -- 686 free steve_rogers: 0 yes
  [⟨853, 9202, false, 0⟩, ⟨854, 10900, false, 0⟩],
  -- 687 free trevor_slattery: 0 no
  [⟨855, 5597, true, 0⟩, ⟨856, 6500, false, 0⟩],
  -- 688 free vienna_bombing_suspect: 0 no
  [⟨857, 9402, false, 0⟩],
  -- 689 free wanda_maximoff: 0 no
  [⟨858, 14099, true, 0⟩],
  -- 690 free yelena_belova: 0 yes
  [⟨859, 9208, true, 0⟩],
  -- 691 holder aether: 0 jane_foster, 1 malekith, 2 taneleer_tivan
  [⟨860, 6018, true, 0⟩, ⟨861, 6068, true, 1⟩, ⟨862, 6098, true, 2⟩],
  -- 692 holder anulax_batteries: 0 rocket
  [⟨863, 7606, true, 0⟩],
  -- 693 holder avengers_tower: 0 unknown_buyer
  [⟨864, 9517, false, 0⟩],
  -- 694 holder bruce_banner:hulk_inhibitor: 0 bruce_banner
  [⟨865, 17039, false, 0⟩],
  -- 695 holder cagliostro_ritual_pages: 0 kaecilius
  [⟨866, 9601, true, 0⟩],
  -- 696 holder cap_shield: 0 steve_rogers, 1 peter_parker, 2 nobody, 3 sam_wilson
  [⟨867, -64000, true, 0⟩, ⟨868, 9069, true, 1⟩, ⟨869, 9070, true, 0⟩, ⟨870, 9095, true, 2⟩, ⟨871, 12228, true, 0⟩, ⟨872, 12299, true, 3⟩, ⟨873, 12299, false, 3⟩, ⟨874, 16397, false, 3⟩, ⟨875, 18018, false, 3⟩],
  -- 697 holder casket_of_ancient_winters: 0 odin
  [⟨876, -1043000, true, 0⟩],
  -- 698 holder cloak_of_levitation: 0 stephen_strange
  [⟨877, 9660, true, 0⟩],
  -- 699 holder cross_pym_particle: 0 mitchell_carson
  [⟨878, 8574, true, 0⟩],
  -- 700 holder darkhold: 0 wanda_maximoff
  [⟨879, 14020, false, 0⟩],
  -- 701 holder edith: 0 peter_parker, 1 quentin_beck
  [⟨880, 12840, true, 0⟩, ⟨881, 12855, true, 1⟩, ⟨882, 12890, true, 0⟩],
  -- 702 holder engagement_ring_for_pepper: 0 happy_hogan
  [⟨883, 1099, false, 0⟩],
  -- 703 holder golden_daggers_club: 0 xu_xialing
  [⟨884, 13035, false, 0⟩],
  -- 704 holder heart_shaped_herb: 0 nakia
  [⟨885, 9475, true, 0⟩],
  -- 705 holder hulk_blood_samples: 0 samuel_sterns
  [⟨886, 3068, false, 0⟩],
  -- 706 holder hulkbuster_armor: 0 tony_stark
  [⟨887, 9586, false, 0⟩],
  -- 707 holder infinity_gauntlet: 0 thanos
  [⟨888, 8099, true, 0⟩],
  -- 708 holder loki_scepter: 0 loki, 1 wolfgang_von_strucker, 2 avengers
  [⟨889, 5002, true, 0⟩, ⟨890, 7099, false, 1⟩, ⟨891, 8001, false, 1⟩, ⟨892, 8006, true, 2⟩],
  -- 709 holder mark_1: 0 obadiah_stane
  [⟨893, 1070, true, 0⟩],
  -- 710 holder mark_1_arc_reactor: 0 pepper_potts, 1 tony_stark
  [⟨894, 1040, false, 0⟩, ⟨895, 1080, true, 1⟩],
  -- 711 holder mark_2: 0 james_rhodes
  [⟨896, 2050, true, 0⟩, ⟨897, 2075, false, 0⟩],
  -- 712 holder mind_stone: 0 vision, 1 thanos
  [⟨898, 8063, true, 0⟩, ⟨899, 11089, true, 1⟩],
  -- 713 holder mind_stone@2012: 0 steve_rogers
  [⟨900, 12253, true, 0⟩],
  -- 714 holder mjolnir: 0 thor, 1 hela, 2 jane_foster, 3 steve_rogers
  [⟨901, 4003, false, 0⟩, ⟨902, 4075, true, 0⟩, ⟨903, 10020, false, 1⟩, ⟨904, 14717, true, 2⟩, ⟨905, 14796, true, 0⟩, ⟨906, 18018, true, 3⟩],
  -- 715 holder mjolnir@2013: 0 thor, 1 steve_rogers
  [⟨907, 12258, true, 0⟩, ⟨908, 12279, true, 1⟩, ⟨909, 12296, false, 1⟩],
  -- 716 holder natasha_romanoff_vest: 0 natasha_romanoff
  [⟨910, 9294, true, 0⟩],
  -- 717 holder necrosword: 0 gorr
  [⟨911, 14701, true, 0⟩],
  -- 718 holder power_stone: 0 peter_quill, 1 ronan, 2 xandar, 3 thanos
  [⟨912, 7510, true, 0⟩, ⟨913, 7560, true, 1⟩, ⟨914, 7593, true, 2⟩, ⟨915, 11001, false, 3⟩],
  -- 719 holder power_stone@2014: 0 james_rhodes
  [⟨916, 12262, true, 0⟩],
  -- 720 holder pym_particle_formula_shared: 0 hank_pym
  [⟨917, -19000, false, 0⟩],
  -- 721 holder pym_van_dyne_company: 0 hope_van_dyne
  [⟨918, 15005, false, 0⟩],
  -- 722 holder quantum_band_2: 0 kamala_khan
  [⟨919, 15540, false, 0⟩],
  -- 723 holder reality_stone: 0 taneleer_tivan, 1 thanos
  [⟨920, 11017, false, 0⟩, ⟨921, 11032, false, 1⟩],
  -- 724 holder reality_stone@2013: 0 rocket
  [⟨922, 12258, true, 0⟩],
  -- 725 holder red_dust: 0 yelena_belova
  [⟨923, 9294, true, 0⟩],
  -- 726 holder shocker_gauntlet: 0 herman_schultz
  [⟨924, 9535, true, 0⟩],
  -- 727 holder sling_ring@void: 0 cassandra_nova@void
  [⟨925, 15775, false, 0⟩],
  -- 728 holder soul_stone: 0 thanos
  [⟨926, 11061, true, 0⟩],
  -- 729 holder soul_stone@2014: 0 clint_barton
  [⟨927, 12264, true, 0⟩],
  -- 730 holder spider_man_suit: 0 tony_stark, 1 peter_parker
  [⟨928, 9574, true, 0⟩, ⟨929, 9597, true, 1⟩],
  -- 731 holder steve_rogers:captain_america_uniform_1940s: 0 steve_rogers
  [⟨930, 7068, true, 0⟩],
  -- 732 holder stolen_wakandan_vibranium: 0 ulysses_klaue
  [⟨931, -16000, false, 0⟩],
  -- 733 holder stormbreaker: 0 thor, 1 gorr, 2 gorr_daughter
  [⟨932, 14708, false, 0⟩, ⟨933, 14775, true, 1⟩, ⟨934, 14796, true, 2⟩],
  -- 734 holder ten_rings: 0 xu_wenwu, 1 xu_shang_chi
  [⟨935, -1000000, true, 0⟩, ⟨936, 13076, true, 1⟩],
  -- 735 holder tesseract: 0 johann_schmidt, 1 howard_stark, 2 mar_vell, 3 goose, 4 nick_fury, 5 loki, 6 thor, 7 thanos
  [⟨937, -65790, true, 0⟩, ⟨938, -62800, true, 1⟩, ⟨939, -62500, false, 1⟩, ⟨940, -19000, false, 2⟩, ⟨941, -12918, true, 3⟩, ⟨942, -12902, true, 4⟩, ⟨943, 4099, false, 4⟩, ⟨944, 5005, true, 5⟩, ⟨945, 5097, true, 6⟩, ⟨946, 11003, false, 5⟩, ⟨947, 11004, true, 7⟩],
  -- 736 holder tesseract@1970: 0 tony_stark
  [⟨948, 12260, true, 0⟩],
  -- 737 holder tesseract@2012: 0 loki@2012
  [⟨949, 5095, true, 0⟩],
  -- 738 holder thunderbolt: 0 valkyrie
  [⟨950, 14758, true, 0⟩],
  -- 739 holder time_stone: 0 stephen_strange, 1 thanos
  [⟨951, 9648, true, 0⟩, ⟨952, 11009, false, 0⟩, ⟨953, 11080, true, 1⟩, ⟨954, 11080, false, 1⟩],
  -- 740 holder time_stone@2012: 0 ancient_one, 1 bruce_banner
  [⟨955, 5080, false, 0⟩, ⟨956, 12250, true, 1⟩],
  -- 741 holder tony_stark:iron_man_armor: 0 tony_stark
  [⟨957, 8038, false, 0⟩],
  -- 742 holder wakanda_vibranium_artifact: 0 ulysses_klaue_and_erik_killmonger
  [⟨958, 9424, true, 0⟩],
  -- 743 holder winter_soldier_trigger_book: 0 helmut_zemo
  [⟨959, 9021, true, 0⟩],
  -- 744 holder world_heart: 0 victor_von_doom@828
  [⟨960, 18001, false, 0⟩],
  -- 745 holder yaka_arrow: 0 kraglin
  [⟨961, 7697, true, 0⟩],
  -- 746 holder zune: 0 peter_quill, 1 rocket
  [⟨962, 7696, true, 0⟩, ⟨963, 15292, true, 1⟩],
  -- 747 knows adrian_toomes:peter_parker_is_spider_man: 0 yes
  [⟨964, 9580, true, 0⟩, ⟨965, 9599, false, 0⟩],
  -- 748 knows ancient_one:events_after_her_death: 0 no
  [⟨966, 9678, false, 0⟩],
  -- 749 knows ancient_one:strange_future: 0 no
  [⟨967, 9678, false, 0⟩],
  -- 750 knows asgard:chitauri_exist: 0 no
  [⟨968, 5033, false, 0⟩],
  -- 751 knows avengers:barton_family: 0 yes
  [⟨969, 8048, true, 0⟩],
  -- 752 knows avengers:shield_phase_2: 0 yes
  [⟨970, 5045, true, 0⟩],
  -- 753 knows avengers@2012:strike_agents_are_hydra: 0 no
  [⟨971, 5092, false, 0⟩],
  -- 754 knows ayesha:89p13_exists: 0 yes
  [⟨972, 7600, false, 0⟩],
  -- 755 knows betty_ross:thaddeus_ross_reconciled: 0 no, 1 yes
  [⟨973, 16001, false, 0⟩, ⟨974, 16094, true, 1⟩],
  -- 756 knows bruce_banner:experiment_was_super_soldier_program: 0 no, 1 yes
  [⟨975, -3000, false, 0⟩, ⟨976, -3000, false, 1⟩],
  -- 757 knows bruce_banner:scott_lang_identity: 0 no
  [⟨977, 11037, false, 0⟩],
  -- 758 knows bruce_banner:tony_stark_killian_story: 0 no
  [⟨978, 5599, false, 0⟩],
  -- 759 knows bucky_barnes:sam_wilson_dispute: 0 yes
  [⟨979, 16397, false, 0⟩],
  -- 760 knows carol_danvers:lawson_is_mar_vell: 0 yes
  [⟨980, -12972, false, 0⟩],
  -- 761 knows carol_danvers:monica_rambeau_promise: 0 yes
  [⟨981, -12990, false, 0⟩],
  -- 762 knows cassie_lang:father_is_ant_man: 0 yes
  [⟨982, 8589, true, 0⟩, ⟨983, 10570, false, 0⟩],
  -- 763 knows clint_barton:budapest_bombing: 0 yes
  [⟨984, 2, false, 0⟩],
  -- 764 knows council_of_kangs:avengers_touching_multiverse: 0 yes
  [⟨985, 15098, false, 0⟩],
  -- 765 knows dane_whitman:doctor_strange: 0 yes
  [⟨986, 13515, false, 0⟩],
  -- 766 knows dane_whitman:snap_reversed: 0 yes
  [⟨987, 13502, false, 0⟩],
  -- 767 knows drax:metaphors: 0 yes
  [⟨988, 15240, false, 0⟩],
  -- 768 knows drax:thanos_behind_family_deaths: 0 yes
  [⟨989, 7596, false, 0⟩],
  -- 769 knows ego:own_origin: 0 no
  [⟨990, 7635, false, 0⟩],
  -- 770 knows everett_ross:healed_by_shuri: 0 yes
  [⟨991, 9450, false, 0⟩],
  -- 771 knows everett_ross:tchalla_is_black_panther: 0 yes
  [⟨992, 9012, false, 0⟩],
  -- 772 knows everett_ross:wakanda_has_vibranium: 0 yes
  [⟨993, 9458, true, 0⟩],
  -- 773 knows every_world:avengers_exist: 0 yes
  [⟨994, 5097, false, 0⟩],
  -- 774 knows frank_castle:peter_parker_face: 0 yes
  [⟨995, 17093, true, 0⟩],
  -- 775 knows franklin_richards@828:powers_known: 0 yes
  [⟨996, 16596, false, 0⟩],
  -- 776 knows gamora:infinity_stone_in_orb: 0 no
  [⟨997, 7543, false, 0⟩],
  -- 777 knows gamora:soul_stone_map: 0 yes
  [⟨998, 11048, false, 0⟩],
  -- 778 knows guardians:full_details_of_rocket_experiments: 0 no
  [⟨999, 15235, false, 0⟩],
  -- 779 knows hank_pym:ants_lived_thousands_of_years: 0 yes
  [⟨1000, 15070, false, 0⟩],
  -- 780 knows hank_pym:hope_cast_deciding_vote_to_remove_him: 0 yes
  [⟨1001, 8542, false, 0⟩],
  -- 781 knows hank_pym:janet_alive: 0 no
  [⟨1002, -21000, false, 0⟩, ⟨1003, 8594, false, 0⟩],
  -- 782 knows hank_pym:quantum_realm: 0 no
  [⟨1004, 8560, false, 0⟩],
  -- 783 knows happy_hogan:peter_parker_is_spider_man: 0 yes
  [⟨1005, 9508, false, 0⟩],
  -- 784 knows he_who_remains_variants:tva: 0 no
  [⟨1006, 14891, false, 0⟩],
  -- 785 knows hope_van_dyne:germany_plan: 0 no
  [⟨1007, 9049, false, 0⟩],
  -- 786 knows hope_van_dyne:janet_quantum_secrets: 0 no
  [⟨1008, 15010, false, 0⟩],
  -- 787 knows hope_van_dyne:mothers_true_fate: 0 no, 1 yes
  [⟨1009, 8551, false, 0⟩, ⟨1010, 8559, true, 1⟩],
  -- 788 knows hope_van_dyne:wasp_suit_offer: 0 yes
  [⟨1011, 8596, true, 0⟩],
  -- 789 knows howard_stark:location_of_steve_body: 0 no
  [⟨1012, -62800, false, 0⟩],
  -- 790 knows ikaris:emergence: 0 yes
  [⟨1013, 13490, false, 0⟩],
  -- 791 knows isaiah_bradley:prison_30_years: 0 yes
  [⟨1014, 16013, false, 0⟩],
  -- 792 knows j_jonah_jameson:peter_parker_is_spider_man: 0 no
  [⟨1015, 13893, false, 0⟩],
  -- 793 knows james_rhodes:tony_is_iron_man: 0 yes
  [⟨1016, 1062, true, 0⟩],
  -- 794 knows james_rogers@828:father_was_captain_america: 0 no
  [⟨1017, 18014, false, 0⟩],
  -- 795 knows jane_foster:asgard_visit: 0 yes
  [⟨1018, 6031, true, 0⟩],
  -- 796 knows janet_van_dyne:multiverse_exists: 0 yes
  [⟨1019, -10000, false, 0⟩],
  -- 797 knows janet_van_dyne_family:janet_quantum_realm_experiences: 0 no
  [⟨1020, 15002, false, 0⟩],
  -- 798 knows jasper_sitwell:stephen_strange_is_hydra_target: 0 yes
  [⟨1021, 7066, false, 0⟩],
  -- 799 knows jean_grey:peter_parker_face: 0 yes
  [⟨1022, 17052, true, 0⟩],
  -- 800 knows jean_grey:peter_parker_is_spider_man: 0 yes
  [⟨1023, 17045, false, 0⟩],
  -- 801 knows liz_allan:peter_parker_is_spider_man: 0 no
  [⟨1024, 9580, false, 0⟩],
  -- 802 knows loki:dreykovs_daughter: 0 yes
  [⟨1025, 5048, false, 0⟩],
  -- 803 knows loki:frigga_adopted_him: 0 yes
  [⟨1026, 6042, false, 0⟩],
  -- 804 knows loki:is_frost_giant: 0 yes
  [⟨1027, 4035, true, 0⟩],
  -- 805 knows loki:new_york_motive_rule_earth: 0 yes
  [⟨1028, 6004, false, 0⟩],
  -- 806 knows loki:secret_paths_between_realms: 0 yes
  [⟨1029, 4060, false, 0⟩],
  -- 807 knows loki@tva:throughput_multiplier_technology: 0 yes
  [⟨1030, 14855, false, 0⟩],
  -- 808 knows loki@tva:victor_timely_is_he_who_remains_variant: 0 yes
  [⟨1031, -115000, false, 0⟩],
  -- 809 knows max_dillon@tasm:spider_man_appearance: 0 no
  [⟨1032, 13850, false, 0⟩],
  -- 810 knows may_parker:great_power_line: 0 yes
  [⟨1033, 13858, false, 0⟩],
  -- 811 knows may_parker:peter_parker_is_spider_man: 0 no, 1 yes
  [⟨1034, 9060, false, 0⟩, ⟨1035, 9099, false, 0⟩, ⟨1036, 9518, false, 0⟩, ⟨1037, 9598, true, 1⟩, ⟨1038, 12830, false, 1⟩],
  -- 812 knows michelle_jones:peter_parker_is_spider_man: 0 yes
  [⟨1039, 12862, true, 0⟩, ⟨1040, 17074, true, 0⟩],
  -- 813 knows mobius@tva:own_timeline: 0 no
  [⟨1041, 14802, false, 0⟩],
  -- 814 knows natasha_romanoff:birth_mother_searched_for_her: 0 yes
  [⟨1042, 9255, true, 0⟩],
  -- 815 knows natasha_romanoff:dreykov_alive: 0 no, 1 yes
  [⟨1043, 9234, false, 0⟩, ⟨1044, 9235, true, 1⟩],
  -- 816 knows ned_leeds:peter_parker_is_spider_man: 0 yes, 1 no
  [⟨1045, 9518, true, 0⟩, ⟨1046, 11050, false, 0⟩, ⟨1047, 12865, false, 0⟩, ⟨1048, 13895, true, 1⟩, ⟨1049, 17006, false, 1⟩],
  -- 817 knows ned_leeds:spider_man_first_name: 0 yes
  [⟨1050, 17080, true, 0⟩],
  -- 818 knows new_avengers:fantastic_four_ship: 0 no
  [⟨1051, 18015, false, 0⟩],
  -- 819 knows nick_fury:aliens_exist: 0 no, 1 yes
  [⟨1052, -12970, false, 0⟩, ⟨1053, -12969, true, 1⟩],
  -- 820 knows nick_fury:barton_family: 0 yes
  [⟨1054, 8048, false, 0⟩],
  -- 821 knows nick_fury:friends_know_of_wife: 0 yes
  [⟨1055, 7029, false, 0⟩],
  -- 822 knows nick_fury:other_superheroes_exist: 0 yes
  [⟨1056, 1099, false, 0⟩],
  -- 823 knows nick_fury:public_believes_alive: 0 no
  [⟨1057, 7095, false, 0⟩],
  -- 824 knows nova_corps:species_of_quills_father: 0 no
  [⟨1058, 7595, false, 0⟩],
  -- 825 knows odin:malekith_survived: 0 no
  [⟨1059, 6038, false, 0⟩],
  -- 826 knows others_before_tony:peter_parker_is_spider_man: 0 no
  [⟨1060, 9060, false, 0⟩],
  -- 827 knows outside_world:wakanda_technology: 0 no
  [⟨1061, 9403, false, 0⟩],
  -- 828 knows peggy_carter:husband_saved_by_steve: 0 yes
  [⟨1062, 7017, false, 0⟩],
  -- 829 knows peter_parker:multiverse_exists: 0 no
  [⟨1063, 12833, false, 0⟩],
  -- 830 knows peter_parker:peter_in_space: 0 yes
  [⟨1064, 13856, false, 0⟩],
  -- 831 knows peter_quill:father_identity: 0 no
  [⟨1065, 7607, false, 0⟩],
  -- 832 knows peter_quill:jason_quill_alive: 0 no
  [⟨1066, 15215, false, 0⟩],
  -- 833 knows public:avengers_exist: 0 yes
  [⟨1067, 5092, true, 0⟩],
  -- 834 knows public:hulk_exists: 0 yes
  [⟨1068, 3050, true, 0⟩],
  -- 835 knows public:peter_parker_is_spider_man: 0 yes
  [⟨1069, 12897, true, 0⟩],
  -- 836 knows public:tony_is_iron_man: 0 yes
  [⟨1070, 1097, true, 0⟩],
  -- 837 knows ramonda:talokan_exists: 0 yes
  [⟨1071, 14516, true, 0⟩],
  -- 838 knows reed_as_named_by_johnny:the_void: 0 yes
  [⟨1072, 15742, false, 0⟩],
  -- 839 knows reed_richards@828:parallel_earths: 0 yes
  [⟨1073, 16504, false, 0⟩],
  -- 840 knows reed_richards@828:storm_blame: 0 yes
  [⟨1074, 16502, false, 0⟩],
  -- 841 knows rocket:is_a_raccoon: 0 yes
  [⟨1075, 15280, true, 0⟩],
  -- 842 knows rocket:raccoon_identity: 0 no
  [⟨1076, 7519, false, 0⟩],
  -- 843 knows ronan:earth_threat: 0 yes
  [⟨1077, -12915, false, 0⟩],
  -- 844 knows sam_wilson:existence_of_sokovia_accords: 0 yes
  [⟨1078, 9045, false, 0⟩],
  -- 845 knows scott_lang:thor_wields_hammer: 0 yes
  [⟨1079, 15050, false, 0⟩],
  -- 846 knows scott_lang:turned_into_baby: 0 yes
  [⟨1080, 12250, false, 0⟩],
  -- 847 knows sersi:emergence: 0 yes
  [⟨1081, 13550, true, 0⟩],
  -- 848 knows shield:tesseract_recovered: 0 no
  [⟨1082, -12905, false, 0⟩],
  -- 849 knows shuri:tchalla_has_son: 0 yes
  [⟨1083, 14598, true, 0⟩],
  -- 850 knows soo:snap: 0 yes
  [⟨1084, 13005, false, 0⟩],
  -- 851 knows stephen_strange:eye_holds_infinity_stone: 0 yes
  [⟨1085, 9694, true, 0⟩],
  -- 852 knows stephen_strange:incursion_culprit_abducting_people: 0 yes
  [⟨1086, 17099, false, 0⟩],
  -- 853 knows stephen_strange:multiverse_exists: 0 yes
  [⟨1087, 9625, true, 0⟩, ⟨1088, 13835, false, 0⟩],
  -- 854 knows stephen_strange:odin_location: 0 yes
  [⟨1089, 10010, false, 0⟩],
  -- 855 knows stephen_strange:snap_no_other_way: 0 yes
  [⟨1090, 11095, false, 0⟩],
  -- 856 knows steve_rogers:bucky_killed_howard_stark: 0 no
  [⟨1091, 9088, false, 0⟩],
  -- 857 knows steve_rogers:how_to_dance: 0 no
  [⟨1092, -62850, false, 0⟩],
  -- 858 knows steve_rogers:howard_stark_was_murdered: 0 yes
  [⟨1093, 7049, true, 0⟩, ⟨1094, 9088, false, 0⟩],
  -- 859 knows steve_rogers:hydra_inside_shield: 0 yes
  [⟨1095, 7048, true, 0⟩],
  -- 860 knows steve_rogers:sharon_carter_is_peggys_great_niece: 0 yes
  [⟨1096, 9025, true, 0⟩],
  -- 861 knows steve_rogers:winter_soldier_is_bucky: 0 yes
  [⟨1097, 7056, true, 0⟩],
  -- 862 knows sue_storm@828:pregnancy: 0 yes
  [⟨1098, 16501, true, 0⟩],
  -- 863 knows sue_storm@828:victor_von_doom@828_visit: 0 yes
  [⟨1099, 16599, true, 0⟩],
  -- 864 knows tchalla:tchaka_killed_njobu: 0 yes
  [⟨1100, 9430, true, 0⟩],
  -- 865 knows thanos:earth_heroes: 0 yes
  [⟨1101, 5098, true, 0⟩],
  -- 866 knows thanos:power_stone_with_ronan: 0 yes
  [⟨1102, 7569, true, 0⟩],
  -- 867 knows thor:asgard_destruction_prophecy: 0 yes
  [⟨1103, 8041, true, 0⟩],
  -- 868 knows thor:hela_exists: 0 yes
  [⟨1104, 10013, true, 0⟩],
  -- 869 knows thor:infinity_stones: 0 yes
  [⟨1105, 8062, false, 0⟩],
  -- 870 knows thor:loki_is_alive: 0 no, 1 yes
  [⟨1106, 6097, false, 0⟩, ⟨1107, 10006, true, 1⟩],
  -- 871 knows thor:loki_survived_the_fall: 0 no
  [⟨1108, 5028, false, 0⟩],
  -- 872 knows tony_stark:bucky_killed_howard_stark: 0 yes
  [⟨1109, 9088, true, 0⟩],
  -- 873 knows tony_stark:natalie_is_natasha: 0 no, 1 yes
  [⟨1110, 2025, false, 0⟩, ⟨1111, 2058, true, 1⟩],
  -- 874 knows tony_stark:old_helicarrier_turbines: 0 yes
  [⟨1112, 7012, false, 0⟩],
  -- 875 knows tony_stark:palladium_poisoning: 0 yes
  [⟨1113, 2015, false, 0⟩],
  -- 876 knows tony_stark:peter_parker_is_spider_man: 0 yes
  [⟨1114, 9060, false, 0⟩],
  -- 877 knows tony_stark:proposed_team: 0 yes
  [⟨1115, 3098, false, 0⟩],
  -- 878 knows tony_stark:sleep_disorder_after_new_york: 0 yes
  [⟨1116, 5527, false, 0⟩],
  -- 879 knows vision:nature_of_mind_stone: 0 no
  [⟨1117, 9045, false, 0⟩],
  -- 880 knows visiting_peters:avengers: 0 no
  [⟨1118, 13798, false, 0⟩],
  -- 881 knows wong:multiverse_collapse: 0 yes
  [⟨1119, 17099, true, 0⟩],
  -- 882 knows world:peter_parker_is_spider_man: 0 yes
  [⟨1120, 13800, true, 0⟩],
  -- 883 location anton_vanko: 0 usa, 1 soviet_union
  [⟨1121, -45000, false, 0⟩, ⟨1122, -41000, false, 1⟩],
  -- 884 location bruce_banner: 0 brazil, 1 british_columbia, 2 kolkata, 3 unknown_quinjet, 4 in_transit_to_psychiatric_ward, 5 joint_base_anacostia_bolling
  [⟨1123, 3001, false, 0⟩, ⟨1124, 3095, false, 1⟩, ⟨1125, 5012, false, 2⟩, ⟨1126, 8092, true, 3⟩, ⟨1127, 17072, false, 4⟩, ⟨1128, 17099, false, 5⟩],
  -- 885 location bucky_barnes: 0 berlin, 1 wakanda
  [⟨1129, 9045, false, 0⟩, ⟨1130, 9098, true, 1⟩, ⟨1131, 9498, false, 1⟩],
  -- 886 location cap_shield: 0 arctic_ice
  [⟨1132, 4510, false, 0⟩],
  -- 887 location carol_danvers: 0 space
  [⟨1133, -12907, true, 0⟩],
  -- 888 location casket_of_ancient_winters: 0 odins_vault
  [⟨1134, 4006, false, 0⟩],
  -- 889 location darren_cross: 0 quantum_realm
  [⟨1135, 8590, true, 0⟩, ⟨1136, 8595, false, 0⟩],
  -- 890 location dormammu: 0 dark_dimension
  [⟨1137, 9690, false, 0⟩],
  -- 891 location emil_blonsky: 0 macau
  [⟨1138, 13030, false, 0⟩],
  -- 892 location eternals: 0 earth
  [⟨1139, -7008000, true, 0⟩],
  -- 893 location everett_ross: 0 wakanda
  [⟨1140, 9455, true, 0⟩],
  -- 894 location fantastic_four_multiversal_ship@828: 0 earth_616
  [⟨1141, 18015, true, 0⟩],
  -- 895 location galactus@828: 0 edge_of_universe
  [⟨1142, 16592, true, 0⟩],
  -- 896 location gamora@2014: 0 earth
  [⟨1143, 12271, true, 0⟩],
  -- 897 location harvey_elder@828: 0 subterranea@828
  [⟨1144, 16580, false, 0⟩],
  -- 898 location he_who_remains_variant_616_adjacent: 0 earth_616_adjacent_realm
  [⟨1145, 15090, false, 0⟩],
  -- 899 location heimdall: 0 valhalla
  [⟨1146, 14799, false, 0⟩],
  -- 900 location ikaris: 0 sun
  [⟨1147, 13588, true, 0⟩],
  -- 901 location jane_foster: 0 valhalla
  [⟨1148, 14799, true, 0⟩],
  -- 902 location janet_van_dyne: 0 quantum_realm, 1 earth
  [⟨1149, -21000, true, 0⟩, ⟨1150, -21000, true, 0⟩, ⟨1151, -21000, false, 0⟩, ⟨1152, 10588, true, 1⟩],
  -- 903 location johann_schmidt: 0 vormir, 1 space
  [⟨1153, -63000, false, 0⟩, ⟨1154, -62855, true, 1⟩],
  -- 904 location kaecilius: 0 dark_dimension
  [⟨1155, 9690, true, 0⟩],
  -- 905 location kang_the_conqueror@exiled: 0 quantum_realm
  [⟨1156, -10000, false, 0⟩],
  -- 906 location laura@10005: 0 earth_10005
  [⟨1157, 15798, true, 0⟩],
  -- 907 location logan@worst: 0 earth_10005
  [⟨1158, 15798, false, 0⟩],
  -- 908 location loki: 0 asgard, 1 the_void
  [⟨1159, -1042999, true, 0⟩, ⟨1160, 4093, true, 1⟩],
  -- 909 location loki@tva: 0 end_of_time
  [⟨1161, 14882, true, 0⟩],
  -- 910 location mel_gold: 0 avengers_tower
  [⟨1162, 16360, false, 0⟩],
  -- 911 location melina_vostokoff: 0 russia
  [⟨1163, 9250, false, 0⟩],
  -- 912 location mind_stone: 0 scepter
  [⟨1164, 8001, false, 0⟩],
  -- 913 location mjolnir: 0 new_mexico, 1 with_thor, 2 norway
  [⟨1165, 4021, true, 0⟩, ⟨1166, 4025, false, 0⟩, ⟨1167, 4075, true, 1⟩, ⟨1168, 10016, true, 2⟩, ⟨1169, 14716, false, 2⟩],
  -- 914 location monica_rambeau: 0 other_universe
  [⟨1170, 15589, true, 0⟩],
  -- 915 location nakia: 0 haiti
  [⟨1171, 14549, false, 0⟩],
  -- 916 location natasha_romanoff: 0 ohio, 1 budapest
  [⟨1172, -13000, false, 0⟩, ⟨1173, 9234, false, 1⟩],
  -- 917 location nick_fury: 0 space_station
  [⟨1174, 12899, false, 0⟩, ⟨1175, 13806, false, 0⟩, ⟨1176, 15510, false, 0⟩],
  -- 918 location odin: 0 norway
  [⟨1177, 10010, false, 0⟩],
  -- 919 location peggy_carter@branch1949: 0 earth_828
  [⟨1178, 12300, true, 0⟩],
  -- 920 location peter_parker: 0 germany
  [⟨1179, 9068, false, 0⟩],
  -- 921 location peter_quill: 0 space, 1 earth
  [⟨1180, -20000, true, 0⟩, ⟨1181, 15298, true, 1⟩],
  -- 922 location phil_coulson: 0 new_mexico
  [⟨1182, 4025, false, 0⟩],
  -- 923 location power_stone: 0 morag, 1 xandar
  [⟨1183, 7505, false, 0⟩, ⟨1184, 7593, true, 1⟩],
  -- 924 location quantum_band_1: 0 mb_418
  [⟨1185, 15501, false, 0⟩],
  -- 925 location ravonna_renslayer@tva: 0 void
  [⟨1186, 14895, false, 0⟩],
  -- 926 location red_room: 0 sky
  [⟨1187, 9265, false, 0⟩],
  -- 927 location sam_wilson: 0 raft
  [⟨1188, 9080, false, 0⟩],
  -- 928 location samuel_sterns: 0 camp_echo_one, 1 raft
  [⟨1189, 3099, false, 0⟩, ⟨1190, 16097, true, 1⟩],
  -- 929 location scott_lang: 0 germany, 1 quantum_realm, 2 earth
  [⟨1191, 9055, false, 0⟩, ⟨1192, 11093, true, 1⟩, ⟨1193, 12212, true, 2⟩],
  -- 930 location shalla_bal@828: 0 edge_of_universe
  [⟨1194, 16592, true, 0⟩],
  -- 931 location sling_ring_stones@void: 0 the_void
  [⟨1195, 15775, false, 0⟩],
  -- 932 location stephen_strange: 0 kamar_taj, 1 new_york_sanctum, 2 dark_dimension
  [⟨1196, 9630, true, 0⟩, ⟨1197, 9695, true, 1⟩, ⟨1198, 14098, true, 2⟩, ⟨1199, 17099, true, 1⟩],
  -- 933 location steve_rogers: 0 arctic_ice, 1 new_york, 2 past_with_peggy_carter, 3 branch_1949, 4 earth_828, 5 battleworld
  [⟨1200, -63000, false, 0⟩, ⟨1201, -62850, true, 0⟩, ⟨1202, -25000, false, 0⟩, ⟨1203, 4560, true, 1⟩, ⟨1204, 12298, true, 2⟩, ⟨1205, 12299, true, 3⟩, ⟨1206, 12300, true, 4⟩, ⟨1207, 18098, true, 5⟩],
  -- 934 location surtur_crown: 0 asgard_vault
  [⟨1208, 10002, true, 0⟩],
  -- 935 location ta_lo: 0 other_dimension
  [⟨1209, -12000, false, 0⟩],
  -- 936 location talos: 0 earth
  [⟨1210, 12810, false, 0⟩],
  -- 937 location tesseract: 0 odins_vault, 1 tonsberg_norway, 2 ocean, 3 mar_vell_orbital_laboratory, 4 earth, 5 nick_fury_desk, 6 joint_dark_energy_mission_facility, 7 asgard
  [⟨1211, -1043000, false, 0⟩, ⟨1212, -65800, false, 1⟩, ⟨1213, -62854, true, 2⟩, ⟨1214, -12940, false, 3⟩, ⟨1215, -12928, false, 3⟩, ⟨1216, -12906, true, 4⟩, ⟨1217, -12902, true, 5⟩, ⟨1218, 4099, false, 6⟩, ⟨1219, 5003, false, 6⟩, ⟨1220, 5097, true, 7⟩, ⟨1221, 6058, false, 7⟩, ⟨1222, 6099, false, 7⟩, ⟨1223, 10030, false, 7⟩],
  -- 938 location tesseract@1970: 0 camp_lehigh
  [⟨1224, -38000, false, 0⟩],
  -- 939 location thaddeus_ross: 0 raft
  [⟨1225, 16093, true, 0⟩],
  -- 940 location thor: 0 earth, 1 sakaar
  [⟨1226, 4020, true, 0⟩, ⟨1227, 5028, true, 0⟩, ⟨1228, 10018, true, 1⟩],
  -- 941 location tiamut: 0 indian_ocean
  [⟨1229, 13586, false, 0⟩],
  -- 942 location time_stone: 0 kamar_taj
  [⟨1230, 9694, true, 0⟩],
  -- 943 location tony_stark: 0 chitauri_space
  [⟨1231, 5088, true, 0⟩],
  -- 944 location trevor_slattery: 0 ten_rings_compound
  [⟨1232, 13045, false, 0⟩],
  -- 945 location venom_symbiote_fragment: 0 tijuana
  [⟨1233, 13898, true, 0⟩],
  -- 946 location xu_shang_chi: 0 san_francisco
  [⟨1234, 7000, true, 0⟩],
  -- 947 made_by adam_warlock: 0 ayesha
  [⟨1235, 7698, false, 0⟩],
  -- 948 made_by aether: 0 malekith
  [⟨1236, 6036, false, 0⟩],
  -- 949 made_by alexei_shostakov:serum: 0 soviet_union
  [⟨1237, 16362, false, 0⟩],
  -- 950 made_by arc_reactor_cave: 0 tony_stark
  [⟨1238, 1000, false, 0⟩],
  -- 951 made_by arc_reactor_miniature: 0 tony_stark_and_ho_yinsen
  [⟨1239, 1018, false, 0⟩],
  -- 952 made_by arc_reactor_original: 0 howard_stark_and_anton_vanko
  [⟨1240, -43000, false, 0⟩],
  -- 953 made_by avengers_initiative: 0 nick_fury
  [⟨1241, -12903, false, 0⟩],
  -- 954 made_by barf: 0 quentin_beck
  [⟨1242, 8995, false, 0⟩],
  -- 955 made_by billy_maximoff: 0 wanda_maximoff
  [⟨1243, 14020, false, 0⟩],
  -- 956 made_by bucky_barnes:serum: 0 hydra
  [⟨1244, 16362, false, 0⟩],
  -- 957 made_by cap_shield: 0 howard_stark
  [⟨1245, -64000, false, 0⟩, ⟨1246, 9095, false, 0⟩],
  -- 958 made_by damage_control: 0 stark_industries_and_us_government
  [⟨1247, 5099, false, 0⟩],
  -- 959 made_by darkhold_original_spells: 0 chthon
  [⟨1248, 14046, false, 0⟩],
  -- 960 made_by deviants: 0 arishem
  [⟨1249, -7008000, false, 0⟩],
  -- 961 made_by eternals: 0 arishem
  [⟨1250, -7008000, false, 0⟩],
  -- 962 made_by extremis: 0 maya_hansen
  [⟨1251, 5550, false, 0⟩],
  -- 963 made_by eye_of_agamotto: 0 agamotto
  [⟨1252, 9650, false, 0⟩],
  -- 964 made_by infinity_gauntlet: 0 eitri
  [⟨1253, 11053, false, 0⟩],
  -- 965 made_by jump_points@kree_legend: 0 quantum_bands
  [⟨1254, 15541, false, 0⟩],
  -- 966 made_by mandarin_name: 0 aldrich_killian
  [⟨1255, 5600, false, 0⟩],
  -- 967 made_by mjolnir_worthiness_rule: 0 odin
  [⟨1256, 4020, false, 0⟩],
  -- 968 made_by north_institute_brain_map: 0 hydra
  [⟨1257, -13000, false, 0⟩],
  -- 969 made_by pym_particle: 0 hank_pym
  [⟨1258, -33000, false, 0⟩],
  -- 970 made_by quantum_satellite: 0 cassie_lang
  [⟨1259, 15015, false, 0⟩],
  -- 971 made_by quantum_tunnel: 0 hank_pym_and_hope_van_dyne
  [⟨1260, 10513, false, 0⟩],
  -- 972 made_by rocket: 0 high_evolutionary
  [⟨1261, -1000, false, 0⟩],
  -- 973 made_by sanctums: 0 agamotto
  [⟨1262, 9650, false, 0⟩],
  -- 974 made_by shield: 0 howard_stark_and_peggy_carter
  [⟨1263, 2061, false, 0⟩, ⟨1264, 7018, false, 0⟩, ⟨1265, 9025, false, 0⟩],
  -- 975 made_by sovereign: 0 high_evolutionary
  [⟨1266, 15212, false, 0⟩],
  -- 976 made_by spider_man_suit: 0 tony_stark
  [⟨1267, 9068, false, 0⟩],
  -- 977 made_by spider_man_webbing: 0 peter_parker
  [⟨1268, 9060, false, 0⟩],
  -- 978 made_by stark_expo_diorama: 0 howard_stark
  [⟨1269, -34000, false, 0⟩],
  -- 979 made_by stormbreaker: 0 thor
  [⟨1270, 14745, false, 0⟩],
  -- 980 made_by super_soldier_serum: 0 abraham_erskine
  [⟨1271, -64550, false, 0⟩],
  -- 981 made_by talokan_sun: 0 namor
  [⟨1272, 14555, false, 0⟩],
  -- 982 made_by ten_rings_organization: 0 xu_wenwu
  [⟨1273, -1000000, false, 0⟩],
  -- 983 made_by thaddeus_ross_pills: 0 samuel_sterns
  [⟨1274, 16066, false, 0⟩],
  -- 984 made_by the_mandarin: 0 aldrich_killian
  [⟨1275, 5570, false, 0⟩],
  -- 985 made_by tony_stark_new_element: 0 tony_stark
  [⟨1276, 2066, false, 0⟩],
  -- 986 made_by ultron: 0 tony_stark_and_bruce_banner
  [⟨1277, 8017, false, 0⟩],
  -- 987 made_by vibranium_detector: 0 riri_williams
  [⟨1278, 14529, false, 0⟩],
  -- 988 made_by victor_timely@tva:tva_handbook: 0 ouroboros@tva
  [⟨1279, 14805, false, 0⟩],
  -- 989 made_by vision: 0 ultron_stark_banner_cho_thor
  [⟨1280, 8062, false, 0⟩],
  -- 990 memory bob_reynolds:void_attack: 0 no
  [⟨1281, 16393, false, 0⟩],
  -- 991 memory bruce_banner:fragments_of_events_as_hulk: 0 yes
  [⟨1282, 3040, false, 0⟩],
  -- 992 memory bruce_banner:peter_parker: 0 no
  [⟨1283, 17039, false, 0⟩],
  -- 993 memory bruce_banner:sokovia_aftermath: 0 no
  [⟨1284, 10061, false, 0⟩],
  -- 994 memory bucky_barnes:own_name_bucky: 0 no
  [⟨1285, 7069, false, 0⟩],
  -- 995 memory carol_danvers:complete_recollection_of_crash_morning: 0 no
  [⟨1286, -13001, false, 0⟩],
  -- 996 memory carol_danvers:earth_life: 0 no, 1 yes
  [⟨1287, -12997, false, 0⟩, ⟨1288, -12940, true, 1⟩],
  -- 997 memory clint_barton:budapest_with_natasha: 0 yes
  [⟨1289, 5075, false, 0⟩],
  -- 998 memory erik_selvig:loki_mind_control: 0 yes
  [⟨1290, 6075, false, 0⟩],
  -- 999 memory gamora@2014:formed_guardians: 0 no
  [⟨1291, 15225, false, 0⟩],
  -- 1000 memory gamora@2014:time_with_guardians: 0 no
  [⟨1292, 15220, false, 0⟩],
  -- 1001 memory happy_hogan:peter_parker: 0 no
  [⟨1293, 13893, false, 0⟩],
  -- 1002 memory happy_hogan:spider_man: 0 yes
  [⟨1294, 13893, false, 0⟩],
  -- 1003 memory michelle_jones:peter_parker: 0 no
  [⟨1295, 13890, true, 0⟩, ⟨1296, 17000, false, 0⟩, ⟨1297, 17074, false, 0⟩],
  -- 1004 memory michelle_jones:peter_parker_thoughts: 0 no
  [⟨1298, 17052, false, 0⟩],
  -- 1005 memory ned_leeds:peter_parker: 0 no
  [⟨1299, 13890, true, 0⟩],
  -- 1006 memory ned_leeds:spider_man_saved_him: 0 yes
  [⟨1300, 17006, false, 0⟩],
  -- 1007 memory peggy_carter:steve_rogers_survived: 0 no
  [⟨1301, 7018, false, 0⟩],
  -- 1008 memory peter_parker:peter_two_multiverse: 0 yes
  [⟨1302, 17036, false, 0⟩],
  -- 1009 memory ravonna_renslayer@tva:he_who_remains@tva: 0 no
  [⟨1303, 14800, true, 0⟩],
  -- 1010 memory reed_richards@828:old_world: 0 no
  [⟨1304, 18098, false, 0⟩],
  -- 1011 memory sam_wilson:received_shield_from_steve_rogers: 0 yes
  [⟨1305, 18018, false, 0⟩],
  -- 1012 memory scott_lang:quantum_realm_trip: 0 no
  [⟨1306, 8593, false, 0⟩],
  -- 1013 memory stephen_strange:peter_parker: 0 no
  [⟨1307, 13890, true, 0⟩],
  -- 1014 memory stephen_strange:spider_man: 0 yes
  [⟨1308, 14013, false, 0⟩],
  -- 1015 memory steve_rogers:old_world: 0 yes
  [⟨1309, 18098, false, 0⟩],
  -- 1016 memory steve_rogers:promised_dance_with_peggy_carter: 0 yes
  [⟨1310, 7019, false, 0⟩],
  -- 1017 memory tony_stark:james_rhodes_afghanistan_rescue: 0 yes
  [⟨1311, 5556, false, 0⟩],
  -- 1018 memory tony_stark:meeting_yinsen_in_bern: 0 no
  [⟨1312, 1010, false, 0⟩],
  -- 1019 memory tony_stark:new_york_wormhole_memory: 0 yes
  [⟨1313, 5526, false, 0⟩],
  -- 1020 memory tony_stark:vision_of_dead_avengers: 0 yes
  [⟨1314, 8057, false, 0⟩],
  -- 1021 memory wong:spider_man: 0 yes
  [⟨1315, 14013, false, 0⟩],
  -- 1022 memory world:peter_parker: 0 no
  [⟨1316, 13890, true, 0⟩],
  -- 1023 memory world:peter_parker_is_spider_man: 0 no
  [⟨1317, 17000, false, 0⟩],
  -- 1024 memory yelena_belova:red_room_mind_control: 0 yes
  [⟨1318, 17018, false, 0⟩],
  -- 1025 met adam_warlock:peter_quill: 0 yes
  [⟨1319, 15288, false, 0⟩],
  -- 1026 met aldrich_killian:tony_stark: 0 yes
  [⟨1320, -9000, true, 0⟩],
  -- 1027 met alexei_shostakov:natasha_romanoff: 0 yes
  [⟨1321, -13000, false, 0⟩],
  -- 1028 met alexei_shostakov:steve_rogers: 0 yes
  [⟨1322, -25000, false, 0⟩],
  -- 1029 met ancient_one:stephen_strange: 0 yes
  [⟨1323, 9625, true, 0⟩],
  -- 1030 met arnim_zola:steve_rogers: 0 yes
  [⟨1324, -63000, false, 0⟩],
  -- 1031 met bruce_banner:natasha_romanoff: 0 yes
  [⟨1325, 5012, false, 0⟩],
  -- 1032 met bruce_banner:samuel_sterns: 0 yes
  [⟨1326, 3065, true, 0⟩],
  -- 1033 met bruce_banner:tony_stark: 0 yes
  [⟨1327, 5035, true, 0⟩],
  -- 1034 met bruce_banner:xu_shang_chi: 0 yes
  [⟨1328, 13095, true, 0⟩],
  -- 1035 met bucky_barnes:natasha_romanoff: 0 yes
  [⟨1329, 2000, false, 0⟩],
  -- 1036 met bucky_barnes:shuri: 0 yes
  [⟨1330, 9498, false, 0⟩],
  -- 1037 met carol_danvers:kamala_khan: 0 no, 1 yes
  [⟨1331, 15512, false, 0⟩, ⟨1332, 15535, true, 1⟩],
  -- 1038 met carol_danvers:maria_rambeau: 0 yes
  [⟨1333, 12050, false, 0⟩],
  -- 1039 met carol_danvers:monica_rambeau: 0 yes
  [⟨1334, -12910, false, 0⟩],
  -- 1040 met carol_danvers:nick_fury: 0 yes
  [⟨1335, -12980, false, 0⟩],
  -- 1041 met carol_danvers:steve_rogers: 0 yes
  [⟨1336, 11098, true, 0⟩],
  -- 1042 met carol_danvers:unnamed_friend: 0 yes
  [⟨1337, 15533, false, 0⟩],
  -- 1043 met carol_danvers:xu_shang_chi: 0 yes
  [⟨1338, 13095, true, 0⟩],
  -- 1044 met cassie_lang:darren_cross: 0 yes
  [⟨1339, 8560, false, 0⟩],
  -- 1045 met christine_palmer:stephen_strange: 0 yes
  [⟨1340, 9608, false, 0⟩],
  -- 1046 met clea:stephen_strange: 0 yes
  [⟨1341, 14098, true, 0⟩],
  -- 1047 met dreykov:natasha_romanoff: 0 yes
  [⟨1342, -13000, true, 0⟩],
  -- 1048 met ego:meredith_quill: 0 yes
  [⟨1343, -28000, false, 0⟩],
  -- 1049 met ego:peter_quill: 0 yes
  [⟨1344, 7618, true, 0⟩],
  -- 1050 met emil_blonsky:wong: 0 yes
  [⟨1345, 13030, false, 0⟩],
  -- 1051 met erik_selvig:nick_fury: 0 yes
  [⟨1346, 4099, true, 0⟩],
  -- 1052 met erik_selvig:unnamed_gamma_scientist: 0 yes
  [⟨1347, 4030, false, 0⟩],
  -- 1053 met everett_ross:shuri: 0 yes
  [⟨1348, 14526, false, 0⟩],
  -- 1054 met frank_castle:peter_parker_saved_him: 0 yes
  [⟨1349, 17010, false, 0⟩],
  -- 1055 met franklin_richards@828:victor_von_doom@828: 0 yes
  [⟨1350, 16599, true, 0⟩],
  -- 1056 met frigga:jane_foster: 0 yes
  [⟨1351, 6044, true, 0⟩],
  -- 1057 met gilgamesh:odin: 0 yes
  [⟨1352, -1043000, false, 0⟩],
  -- 1058 met hank_pym:howard_stark: 0 yes
  [⟨1353, -19000, false, 0⟩],
  -- 1059 met happy_hogan:wade_wilson@10005: 0 yes
  [⟨1354, 10950, true, 0⟩],
  -- 1060 met harley_keener:tony_stark: 0 yes
  [⟨1355, 5545, true, 0⟩],
  -- 1061 met ho_yinsen:tony_stark: 0 yes
  [⟨1356, -9000, true, 0⟩, ⟨1357, -9000, false, 0⟩],
  -- 1062 met howard_stark:steve_rogers: 0 yes
  [⟨1358, -64550, true, 0⟩],
  -- 1063 met isaiah_bradley:joaquin_torres: 0 yes
  [⟨1359, 16012, true, 0⟩],
  -- 1064 met jane_foster:loki: 0 yes
  [⟨1360, 6064, true, 0⟩],
  -- 1065 met jane_foster:phil_coulson: 0 yes
  [⟨1361, 4030, true, 0⟩],
  -- 1066 met jane_foster:thor: 0 yes
  [⟨1362, 4022, true, 0⟩, ⟨1363, 14705, false, 0⟩],
  -- 1067 met janet_van_dyne:kang_the_conqueror@exiled: 0 yes
  [⟨1364, -10000, false, 0⟩],
  -- 1068 met janet_van_dyne:krylar: 0 yes
  [⟨1365, 15030, false, 0⟩],
  -- 1069 met janet_van_dyne:scott_lang: 0 yes
  [⟨1366, 10590, true, 0⟩],
  -- 1070 met kamala_khan:nick_fury: 0 yes
  [⟨1367, 15510, true, 0⟩],
  -- 1071 met kang_the_conqueror@exiled:scott_lang: 0 yes
  [⟨1368, 15050, true, 0⟩],
  -- 1072 met killmonger:shuri: 0 yes
  [⟨1369, 14580, false, 0⟩],
  -- 1073 met kingo:thor: 0 yes
  [⟨1370, -900000, false, 0⟩],
  -- 1074 met loki@tva:he_who_remains@tva: 0 yes
  [⟨1371, 14850, false, 0⟩],
  -- 1075 met loki@tva:peggy_carter@rogers_timeline: 0 yes
  [⟨1372, 12299, true, 0⟩],
  -- 1076 met loki@tva:steve_rogers: 0 yes
  [⟨1373, 12299, false, 0⟩],
  -- 1077 met loki@tva:sylvie@tva: 0 yes
  [⟨1374, 14812, false, 0⟩],
  -- 1078 met matt_murdock:peter_parker: 0 yes
  [⟨1375, 13808, false, 0⟩],
  -- 1079 met maya_hansen:tony_stark: 0 yes
  [⟨1376, -9000, true, 0⟩],
  -- 1080 met mbaku:tchalla: 0 yes
  [⟨1377, 9415, false, 0⟩],
  -- 1081 met melina_vostokoff:natasha_romanoff: 0 yes
  [⟨1378, -13000, false, 0⟩],
  -- 1082 met michelle_jones:peter_parker: 0 yes
  [⟨1379, 13897, true, 0⟩],
  -- 1083 met namor:ramonda: 0 yes
  [⟨1380, 14517, true, 0⟩],
  -- 1084 met namor:shuri: 0 yes
  [⟨1381, 14517, true, 0⟩],
  -- 1085 met natasha_romanoff:taskmaster: 0 yes
  [⟨1382, 9225, true, 0⟩],
  -- 1086 met natasha_romanoff:tony_stark: 0 yes
  [⟨1383, 2025, true, 0⟩],
  -- 1087 met natasha_romanoff:yelena_belova: 0 yes
  [⟨1384, -13000, false, 0⟩],
  -- 1088 met ned_leeds:peter_parker: 0 yes
  [⟨1385, 17097, true, 0⟩],
  -- 1089 met nick_fury:carol_danvers: 0 yes
  [⟨1386, -12904, false, 0⟩],
  -- 1090 met nick_fury:phil_coulson: 0 yes
  [⟨1387, -12980, false, 0⟩],
  -- 1091 met nick_fury:steve_rogers: 0 yes
  [⟨1388, 4560, true, 0⟩],
  -- 1092 met nick_fury:tony_stark: 0 yes
  [⟨1389, 1099, true, 0⟩],
  -- 1093 met peggy_carter:steve_rogers: 0 yes
  [⟨1390, -64560, true, 0⟩],
  -- 1094 met pepper_potts:phil_coulson: 0 yes
  [⟨1391, 1029, true, 0⟩],
  -- 1095 met peter_parker:steve_rogers: 0 yes
  [⟨1392, 9068, true, 0⟩],
  -- 1096 met peter_parker:tony_stark: 0 yes
  [⟨1393, 9060, true, 0⟩],
  -- 1097 met ramonda:toussaint: 0 yes
  [⟨1394, 14598, false, 0⟩],
  -- 1098 met reed_richards@828:sue_storm@828: 0 yes
  [⟨1395, 16502, false, 0⟩],
  -- 1099 met reed_richards@828:victor_von_doom@828: 0 yes
  [⟨1396, 18008, false, 0⟩],
  -- 1100 met riri_williams:shuri: 0 yes
  [⟨1397, 14529, true, 0⟩],
  -- 1101 met rocket:scott_lang: 0 yes
  [⟨1398, 12251, false, 0⟩],
  -- 1102 met sam_wilson:scott_lang: 0 yes
  [⟨1399, 8563, true, 0⟩],
  -- 1103 met sam_wilson:steve_rogers: 0 yes
  [⟨1400, 7000, true, 0⟩],
  -- 1104 met scott_lang:steve_rogers: 0 yes
  [⟨1401, 9064, true, 0⟩, ⟨1402, 10515, false, 0⟩],
  -- 1105 met stephen_strange:thor: 0 yes
  [⟨1403, 10009, true, 0⟩, ⟨1404, 10011, true, 0⟩],
  -- 1106 met stephen_strange:wong: 0 yes
  [⟨1405, 9640, true, 0⟩],
  -- 1107 met steve_rogers:thor: 0 yes
  [⟨1406, 5030, true, 0⟩],
  -- 1108 met steve_rogers:tony_stark: 0 yes
  [⟨1407, 5025, true, 0⟩],
  -- 1109 met talos:peter_parker: 0 yes
  [⟨1408, 12830, false, 0⟩],
  -- 1110 met thaddeus_ross:tony_stark: 0 yes
  [⟨1409, 3098, false, 0⟩],
  -- 1111 met thor:tony_stark: 0 yes
  [⟨1410, 5029, true, 0⟩],
  -- 1112 met thor:zeus: 0 yes
  [⟨1411, 14755, true, 0⟩],
  -- 1113 met tony_stark:ulysses_klaue: 0 yes
  [⟨1412, 8037, false, 0⟩],
  -- 1114 met valentina_de_fontaine:yelena_belova: 0 yes
  [⟨1413, 12905, false, 0⟩],
  -- 1115 met wong:xu_shang_chi: 0 yes
  [⟨1414, 13092, true, 0⟩],
  -- 1116 met xu_wenwu:ying_li: 0 yes
  [⟨1415, -12000, true, 0⟩],
  -- 1117 met yelena_belova:alexei_shostakov_last_year: 0 no
  [⟨1416, 16314, false, 0⟩],
  -- 1118 origin adamantium: 0 celestial_tiamut
  [⟨1417, 16025, false, 0⟩],
  -- 1119 origin aether: 0 predates_universe
  [⟨1418, 6035, false, 0⟩],
  -- 1120 origin america_chavez: 0 another_universe
  [⟨1419, 14015, false, 0⟩],
  -- 1121 origin ancient_one: 0 celtic
  [⟨1420, 9640, false, 0⟩],
  -- 1122 origin ava_starr: 0 raised_in_labs
  [⟨1421, 16341, false, 0⟩],
  -- 1123 origin avengers_compound: 0 howard_stark_storage_facility
  [⟨1422, 8562, false, 0⟩],
  -- 1124 origin avengers_initiative_name: 0 carol_danvers_call_sign
  [⟨1423, -12903, false, 0⟩],
  -- 1125 origin carol_danvers:blood: 0 yon_rogg_transfusion
  [⟨1424, -12940, false, 0⟩],
  -- 1126 origin cosmo: 0 soviet_space_program
  [⟨1425, 15262, false, 0⟩],
  -- 1127 origin counter_earth: 0 inspired_by_earth
  [⟨1426, -30000, false, 0⟩],
  -- 1128 origin emil_blonsky: 0 russia
  [⟨1427, 3012, false, 0⟩],
  -- 1129 origin infinity_stones: 0 six_singularities_before_universe
  [⟨1428, 7558, false, 0⟩],
  -- 1130 origin knowhere: 0 severed_head_of_celestial
  [⟨1429, 7548, false, 0⟩, ⟨1430, 15270, false, 0⟩],
  -- 1131 origin loki: 0 jotunheim
  [⟨1431, 6077, false, 0⟩],
  -- 1132 origin loki_scepter:immediate_source: 0 the_other
  [⟨1432, 5002, false, 0⟩],
  -- 1133 origin main_universe_name: 0 named_616_by_earth_838
  [⟨1433, 14050, false, 0⟩],
  -- 1134 origin mantis: 0 orphan
  [⟨1434, 7623, false, 0⟩],
  -- 1135 origin mjolnir: 0 heart_of_a_dying_star
  [⟨1435, 4003, false, 0⟩, ⟨1436, 10037, false, 0⟩, ⟨1437, 11050, false, 0⟩],
  -- 1136 origin natasha_romanoff: 0 russia
  [⟨1438, 5048, false, 0⟩],
  -- 1137 origin nick_fury: 0 huntsville_alabama
  [⟨1439, -12969, false, 0⟩],
  -- 1138 origin odins_infinity_gauntlet: 0 fake
  [⟨1440, 10030, false, 0⟩],
  -- 1139 origin peter_home_universe: 0 earth_616
  [⟨1441, 12832, false, 0⟩],
  -- 1140 origin quentin_beck: 0 earth_833, 1 a_story_made_up_by_his_crew
  [⟨1442, 12832, false, 0⟩, ⟨1443, 12860, false, 1⟩],
  -- 1141 origin rocket: 0 high_evolutionarys_animal_experiments
  [⟨1444, -1000, false, 0⟩, ⟨1445, 7516, false, 0⟩],
  -- 1142 origin scott_lang: 0 san_francisco
  [⟨1446, 15025, false, 0⟩],
  -- 1143 origin shalla_bal@828: 0 zenn_la
  [⟨1447, 16571, false, 0⟩],
  -- 1144 origin shocker_gauntlet: 0 lagos
  [⟨1448, 9547, false, 0⟩],
  -- 1145 origin steve_rogers: 0 brooklyn
  [⟨1449, -64570, false, 0⟩],
  -- 1146 origin steve_rogers_marriage: 0 separate_branch
  [⟨1450, 12299, false, 0⟩],
  -- 1147 origin talokan_vibranium: 0 second_meteorite
  [⟨1451, 14522, false, 0⟩],
  -- 1148 origin temporal_loom@tva: 0 failsafe_for_sacred_timeline
  [⟨1452, 14845, false, 0⟩],
  -- 1149 origin ten_rings: 0 unknown
  [⟨1453, -1000000, false, 0⟩],
  -- 1150 origin ulysses_klaue_arm_cannon: 0 modified_mining_tool
  [⟨1454, 9448, false, 0⟩],
  -- 1151 origin vibranium: 0 meteorite
  [⟨1455, -1000000, false, 0⟩],
  -- 1152 origin vibranium_used_on_sokovia: 0 ulysses_klaue
  [⟨1456, 9440, false, 0⟩],
  -- 1153 origin vision: 0 reconfigured_jarvis_matrix
  [⟨1457, 8076, false, 0⟩],
  -- 1154 origin vision:mind: 0 jarvis_ultron_tony_banner_stone
  [⟨1458, 11038, false, 0⟩],
  -- 1155 parent antonia_dreykov:father: 0 dreykov
  [⟨1459, 9268, false, 0⟩],
  -- 1156 parent axl_heimdallson:father: 0 heimdall
  [⟨1460, 14738, false, 0⟩],
  -- 1157 parent betty_ross:father: 0 thaddeus_ross
  [⟨1461, 3002, false, 0⟩],
  -- 1158 parent erik_killmonger:father: 0 njobu
  [⟨1462, 9462, false, 0⟩],
  -- 1159 parent franklin_richards@828:father: 0 reed_richards@828
  [⟨1463, 16547, false, 0⟩],
  -- 1160 parent franklin_richards@828:mother: 0 sue_storm@828
  [⟨1464, 16547, false, 0⟩],
  -- 1161 parent gamora:adoptive_father: 0 thanos
  [⟨1465, 7516, false, 0⟩],
  -- 1162 parent hela:father: 0 odin
  [⟨1466, 10013, false, 0⟩],
  -- 1163 parent hercules:father: 0 zeus
  [⟨1467, 14798, false, 0⟩],
  -- 1164 parent hope_van_dyne:father: 0 hank_pym
  [⟨1468, 8538, false, 0⟩],
  -- 1165 parent hope_van_dyne:mother: 0 janet_van_dyne
  [⟨1469, 8552, false, 0⟩],
  -- 1166 parent ivan_vanko:father: 0 anton_vanko
  [⟨1470, 2002, false, 0⟩],
  -- 1167 parent james_rogers@828:father: 0 steve_rogers
  [⟨1471, 18014, false, 0⟩],
  -- 1168 parent james_rogers@828:mother: 0 peggy_carter@branch1949
  [⟨1472, 18014, false, 0⟩],
  -- 1169 parent liz_allan:father: 0 adrian_toomes
  [⟨1473, 9580, false, 0⟩],
  -- 1170 parent loki:father: 0 laufey
  [⟨1474, -1043000, false, 0⟩],
  -- 1171 parent morgan_stark:father: 0 tony_stark
  [⟨1475, 12210, false, 0⟩],
  -- 1172 parent natasha_romanoff:father: 0 ivan
  [⟨1476, 12263, false, 0⟩],
  -- 1173 parent odin:father: 0 bor
  [⟨1477, 6001, false, 0⟩],
  -- 1174 parent peter_quill:father: 0 ego
  [⟨1478, 7618, false, 0⟩],
  -- 1175 parent peter_quill:mother: 0 meredith_quill
  [⟨1479, 7607, false, 0⟩],
  -- 1176 parent steve_rogers:mother: 0 sarah_rogers
  [⟨1480, 9055, false, 0⟩],
  -- 1177 parent toussaint:father: 0 tchalla
  [⟨1481, 14598, false, 0⟩],
  -- 1178 parent xu_shang_chi:father: 0 xu_wenwu
  [⟨1482, -8000, false, 0⟩],
  -- 1179 parent xu_shang_chi:mother: 0 ying_li
  [⟨1483, -8000, false, 0⟩],
  -- 1180 sibling cassandra_nova@void:charles_xavier: 0 yes
  [⟨1484, 15744, false, 0⟩],
  -- 1181 sibling eros:thanos: 0 yes
  [⟨1485, 13598, false, 0⟩],
  -- 1182 sibling gamora:nebula: 0 yes
  [⟨1486, 7606, false, 0⟩],
  -- 1183 sibling hela:thor: 0 yes
  [⟨1487, 10013, false, 0⟩],
  -- 1184 sibling jean_grey:sara_grey: 0 yes
  [⟨1488, 17078, false, 0⟩],
  -- 1185 sibling johnny_storm@828:sue_storm@828: 0 yes
  [⟨1489, 16502, false, 0⟩],
  -- 1186 sibling loki:thor: 0 yes
  [⟨1490, -1043000, false, 0⟩],
  -- 1187 sibling mantis:peter_quill: 0 yes
  [⟨1491, 15215, false, 0⟩],
  -- 1188 sibling natasha_romanoff:yelena_belova: 0 no
  [⟨1492, 9230, false, 0⟩],
  -- 1189 sibling njobu:tchaka: 0 yes
  [⟨1493, -16000, false, 0⟩],
  -- 1190 sibling pietro_maximoff:wanda_maximoff: 0 yes
  [⟨1494, 8084, false, 0⟩],
  -- 1191 sibling xu_shang_chi:xu_xialing: 0 yes
  [⟨1495, -7000, false, 0⟩],
  -- 1192 species asgardians: 0 mortal_not_gods
  [⟨1496, 6004, false, 0⟩],
  -- 1193 species ego: 0 celestial
  [⟨1497, 7635, false, 0⟩],
  -- 1194 species eros: 0 eternal
  [⟨1498, 13598, false, 0⟩],
  -- 1195 species eternals: 0 synthetic
  [⟨1499, -7008000, false, 0⟩],
  -- 1196 species loki: 0 frost_giant
  [⟨1500, -1043000, false, 0⟩],
  -- 1197 species mar_vell: 0 kree
  [⟨1501, -12962, false, 0⟩],
  -- 1198 species namor: 0 mutant
  [⟨1502, -437000, false, 0⟩],
  -- 1199 species peter_quill: 0 half_human_half_unknown
  [⟨1503, 7595, false, 0⟩],
  -- 1200 species rocket: 0 not_raccoon, 1 raccoon
  [⟨1504, 15201, false, 0⟩, ⟨1505, 15280, false, 1⟩],
  -- 1201 species sprite: 0 human
  [⟨1506, 13589, false, 0⟩],
  -- 1202 team adam_warlock: 0 guardians_of_the_galaxy
  [⟨1507, 15297, true, 0⟩],
  -- 1203 team ava_starr: 0 shield
  [⟨1508, 7089, false, 0⟩],
  -- 1204 team clint_barton: 0 shield, 1 retired
  [⟨1509, 4045, false, 0⟩, ⟨1510, 8096, true, 1⟩],
  -- 1205 team darren_cross: 0 avengers
  [⟨1511, 15088, false, 0⟩],
  -- 1206 team eternals: 0 disbanded
  [⟨1512, -487000, true, 0⟩],
  -- 1207 team gamora@2014: 0 ravagers
  [⟨1513, 15218, false, 0⟩, ⟨1514, 15292, false, 0⟩],
  -- 1208 team groot: 0 guardians_of_the_galaxy
  [⟨1515, 15297, false, 0⟩],
  -- 1209 team hank_pym: 0 none
  [⟨1516, -19000, true, 0⟩],
  -- 1210 team happy_hogan:may_parker: 0 couple
  [⟨1517, 12880, false, 0⟩],
  -- 1211 team howard_stark: 0 manhattan_project
  [⟨1518, -63000, false, 0⟩],
  -- 1212 team jane_foster:thor: 0 separated
  [⟨1519, 10007, false, 0⟩],
  -- 1213 team karl_mordo: 0 none
  [⟨1520, 9693, true, 0⟩],
  -- 1214 team loki: 0 chitauri
  [⟨1521, 5002, true, 0⟩],
  -- 1215 team mantis: 0 none
  [⟨1522, 15292, true, 0⟩],
  -- 1216 team miss_minutes@tva: 0 tva
  [⟨1523, 14890, false, 0⟩],
  -- 1217 team mobius@tva: 0 none
  [⟨1524, 14893, true, 0⟩],
  -- 1218 team natasha_romanoff: 0 red_room, 1 shield
  [⟨1525, -13000, true, 0⟩, ⟨1526, 2058, false, 1⟩],
  -- 1219 team nebula: 0 ronan, 1 none
  [⟨1527, 7570, true, 0⟩, ⟨1528, 7696, true, 1⟩],
  -- 1220 team pepper_potts:tony_stark: 0 engaged
  [⟨1529, 12001, false, 0⟩],
  -- 1221 team peter_parker: 0 none, 1 avengers
  [⟨1530, 9508, false, 0⟩, ⟨1531, 9596, false, 0⟩, ⟨1532, 11046, true, 1⟩, ⟨1533, 11046, false, 1⟩, ⟨1534, 12851, false, 1⟩],
  -- 1222 team peter_quill: 0 guardians_of_the_galaxy, 1 none
  [⟨1535, 7600, false, 0⟩, ⟨1536, 15292, true, 1⟩],
  -- 1223 team phil_coulson: 0 shield
  [⟨1537, -12985, false, 0⟩],
  -- 1224 team ruth_bat_seraph: 0 ex_black_widow
  [⟨1538, 16040, false, 0⟩],
  -- 1225 team scott_lang: 0 team_cap
  [⟨1539, 9050, false, 0⟩],
  -- 1226 team steve_rogers:father: 0 107th_infantry
  [⟨1540, -64570, false, 0⟩],
  -- 1227 team talos: 0 fury_ally
  [⟨1541, -12908, true, 0⟩],
  -- 1228 team thor: 0 guardians_of_the_galaxy, 1 none
  [⟨1542, 12295, true, 0⟩, ⟨1543, 14708, false, 0⟩, ⟨1544, 14724, true, 1⟩],
  -- 1229 team tony_stark: 0 shield_consultant, 1 none
  [⟨1545, 2095, true, 0⟩, ⟨1546, 8096, true, 1⟩],
  -- 1230 team tony_stark:pepper_potts: 0 separated
  [⟨1547, 9048, false, 0⟩],
  -- 1231 team valentina_allegra_de_fontaine: 0 controlled_by_new_avengers
  [⟨1548, 16395, false, 0⟩],
  -- 1232 team wanda_maximoff: 0 avengers
  [⟨1549, 8098, true, 0⟩],
  -- 1233 team yelena_belova: 0 red_room, 1 none, 2 oxe, 3 new_avengers
  [⟨1550, 9205, false, 0⟩, ⟨1551, 9208, true, 1⟩, ⟨1552, 16302, false, 2⟩, ⟨1553, 16396, true, 3⟩, ⟨1554, 17018, false, 3⟩],
  -- 1234 team yondu_udonta: 0 exiled_ravager
  [⟨1555, 7620, false, 0⟩],
  -- 1235 title aldrich_killian: 0 the_mandarin
  [⟨1556, 5594, false, 0⟩],
  -- 1236 title alexei_shostakov: 0 red_guardian
  [⟨1557, -13000, false, 0⟩],
  -- 1237 title ancient_one: 0 sorcerer_supreme
  [⟨1558, 9640, false, 0⟩],
  -- 1238 title antonia_dreykov: 0 taskmaster
  [⟨1559, 9268, false, 0⟩],
  -- 1239 title avengers_tower: 0 watchtower
  [⟨1560, 16360, false, 0⟩],
  -- 1240 title bob_reynolds: 0 sentry
  [⟨1561, 16366, true, 0⟩],
  -- 1241 title bruce_banner: 0 professor
  [⟨1562, 17039, false, 0⟩],
  -- 1242 title bucky_barnes: 0 sergeant_107th, 1 congressional_candidate, 2 congressman
  [⟨1563, -64565, false, 0⟩, ⟨1564, 16076, false, 1⟩, ⟨1565, 16308, false, 2⟩],
  -- 1243 title carol_danvers: 0 princess_of_aladna
  [⟨1566, 15555, false, 0⟩],
  -- 1244 title drax: 0 caretaker_of_star_children
  [⟨1567, 15292, true, 0⟩],
  -- 1245 title emil_blonsky: 0 royal_marine
  [⟨1568, 3010, false, 0⟩],
  -- 1246 title erik_killmonger: 0 king_of_wakanda
  [⟨1569, 9468, true, 0⟩, ⟨1570, 9470, false, 0⟩],
  -- 1247 title gamora: 0 thanos_favorite_daughter
  [⟨1571, 7531, false, 0⟩],
  -- 1248 title hank_pym: 0 ant_man
  [⟨1572, 8512, false, 0⟩],
  -- 1249 title happy_hogan: 0 head_of_security
  [⟨1573, 5515, false, 0⟩, ⟨1574, 10950, false, 0⟩],
  -- 1250 title james_rhodes: 0 iron_patriot
  [⟨1575, 5511, true, 0⟩],
  -- 1251 title jane_foster: 0 mighty_thor
  [⟨1576, 14717, true, 0⟩],
  -- 1252 title janet_van_dyne: 0 wasp
  [⟨1577, -21000, false, 0⟩],
  -- 1253 title joaquin_torres: 0 falcon
  [⟨1578, 16012, false, 0⟩],
  -- 1254 title john_walker: 0 former_captain_america
  [⟨1579, 16326, false, 0⟩],
  -- 1255 title john_walker_and_olivia: 0 a_loving_wife_and_a_son, 1 she_left_him
  [⟨1580, 16327, false, 0⟩, ⟨1581, 16355, false, 1⟩],
  -- 1256 title laufey: 0 king_of_jotunheim
  [⟨1582, 4005, false, 0⟩],
  -- 1257 title logan@worst: 0 anchor_being_10005
  [⟨1583, 15796, false, 0⟩],
  -- 1258 title loki: 0 king_of_asgard
  [⟨1584, 4037, true, 0⟩, ⟨1585, 6097, true, 0⟩, ⟨1586, 10004, false, 0⟩],
  -- 1259 title loki@tva: 0 guardian_of_multiverse
  [⟨1587, 14882, true, 0⟩, ⟨1588, 18015, false, 0⟩],
  -- 1260 title mandarin_trevor_slattery: 0 actor_posing_as_mandarin
  [⟨1589, 5569, false, 0⟩],
  -- 1261 title mbaku: 0 challenger_for_wakandan_throne
  [⟨1590, 14596, true, 0⟩],
  -- 1262 title michelle_jones: 0 decathlon_captain
  [⟨1591, 9595, true, 0⟩],
  -- 1263 title natasha_romanoff: 0 fugitive
  [⟨1592, 9201, true, 0⟩],
  -- 1264 title nebula: 0 leader_of_knowhere
  [⟨1593, 15292, true, 0⟩],
  -- 1265 title nick_fury: 0 none
  [⟨1594, 8056, false, 0⟩],
  -- 1266 title obadiah_stane: 0 stark_industries_manager
  [⟨1595, 1005, false, 0⟩],
  -- 1267 title okoye: 0 civilian
  [⟨1596, 14545, true, 0⟩],
  -- 1268 title peggy_carter@838: 0 first_avenger
  [⟨1597, 14055, false, 0⟩],
  -- 1269 title pepper_potts: 0 stark_industries_ceo
  [⟨1598, 2022, true, 0⟩],
  -- 1270 title peter_parker: 0 spider_man
  [⟨1599, 13800, false, 0⟩],
  -- 1271 title ramonda: 0 queen_of_wakanda
  [⟨1600, 14508, false, 0⟩],
  -- 1272 title ravonna_renslayer@tva: 0 commander_of_he_who_remains_army
  [⟨1601, 14800, false, 0⟩],
  -- 1273 title raza_al_wazar: 0 ten_rings_leader
  [⟨1602, 1015, false, 0⟩],
  -- 1274 title rocket: 0 rocket_raccoon, 1 guardians_captain
  [⟨1603, 15284, true, 0⟩, ⟨1604, 15292, true, 1⟩],
  -- 1275 title sam_wilson: 0 captain_america
  [⟨1605, 12299, true, 0⟩, ⟨1606, 16005, false, 0⟩],
  -- 1276 title scott_lang: 0 ant_man
  [⟨1607, 8549, true, 0⟩],
  -- 1277 title sersi: 0 prime_eternal
  [⟨1608, 13550, false, 0⟩],
  -- 1278 title shalla_bal@828: 0 herald_of_galactus
  [⟨1609, 16522, false, 0⟩],
  -- 1279 title shuri: 0 queen_of_wakanda, 1 black_panther
  [⟨1610, 14570, false, 0⟩, ⟨1611, 14582, true, 1⟩],
  -- 1280 title soren: 0 maria_hill_impersonator
  [⟨1612, 12899, false, 0⟩],
  -- 1281 title stephen_strange: 0 doctor
  [⟨1613, 9625, false, 0⟩],
  -- 1282 title steve_rogers: 0 captain_america, 1 none
  [⟨1614, -64400, true, 0⟩, ⟨1615, 9095, true, 1⟩],
  -- 1283 title talos: 0 nick_fury_impersonator
  [⟨1616, 12899, false, 0⟩],
  -- 1284 title tchalla: 0 black_panther, 1 king_of_wakanda
  [⟨1617, 9047, false, 0⟩, ⟨1618, 9415, true, 1⟩, ⟨1619, 9491, true, 1⟩, ⟨1620, 14500, false, 1⟩],
  -- 1285 title thaddeus_ross: 0 us_president, 1 red_hulk, 2 former_us_president
  [⟨1621, 16002, false, 0⟩, ⟨1622, 16085, true, 1⟩, ⟨1623, 16093, true, 2⟩, ⟨1624, 16310, false, 2⟩],
  -- 1286 title thor: 0 king_of_asgard
  [⟨1625, 10098, true, 0⟩],
  -- 1287 title thunderbolts: 0 new_avengers
  [⟨1626, 16394, true, 0⟩],
  -- 1288 title tony_stark: 0 iron_man
  [⟨1627, 1097, true, 0⟩, ⟨1628, 5598, false, 0⟩],
  -- 1289 title tva: 0 tracker_of_he_who_remains_variants
  [⟨1629, 14890, false, 0⟩],
  -- 1290 title valentina_allegra_de_fontaine: 0 cia_director
  [⟨1630, 14547, false, 0⟩, ⟨1631, 16309, false, 0⟩],
  -- 1291 title valkyrie: 0 valkyrie, 1 ruler_of_new_asgard
  [⟨1632, 10040, false, 0⟩, ⟨1633, 12294, true, 1⟩, ⟨1634, 14730, false, 1⟩],
  -- 1292 title victor_von_doom@828: 0 king_of_latveria, 1 god_emperor
  [⟨1635, 18008, false, 0⟩, ⟨1636, 18097, true, 1⟩],
  -- 1293 title wanda_maximoff: 0 scarlet_witch
  [⟨1637, 14020, false, 0⟩],
  -- 1294 title wong: 0 librarian, 1 sorcerer_supreme
  [⟨1638, 9635, false, 0⟩, ⟨1639, 13820, false, 1⟩, ⟨1640, 14012, false, 1⟩],
  -- 1295 title xu_wenwu: 0 ten_rings_leader
  [⟨1641, -1000, true, 0⟩],
  -- 1296 title xu_xialing: 0 ten_rings_leader
  [⟨1642, 13098, true, 0⟩],
  -- 1297 title yelena_belova: 0 black_widow
  [⟨1643, 17076, false, 0⟩]]

/-- Pick out numbered facts of one history. -/
def pick (g : Nat × List Nat) : List Obs := (ledger.getD g.1 []).filter fun o => decide (o.id ∈ g.2)

def GoodGroup (g : Nat × List Nat) : Prop :=
  g.1 < ledger.length ∧ (pick g).Pairwise (Clash (ledger.getD g.1 []))
instance (g) : Decidable (GoodGroup g) := inferInstanceAs (Decidable (_ ∧ _))

theorem good_rivals {g : Nat × List Nat} (h : GoodGroup g) : Rivals ledger (pick g) := by
  refine ⟨ledger.getD g.1 [], ?_, fun o ho => (List.mem_filter.1 ho).1, h.2⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1]; exact List.getElem_mem h.1

/-- Groups of facts that contradict each other, chosen so that no fact is in two groups. They prove the
lower bound. They are not the list of clashes: that is in CLASHES.md, written by build.py. -/
def groups : List (Nat × List Nat) := [(15, [17, 18]), (24, [27, 28]), (93, [105, 106]), (129, [150, 153]), (151, [184, 185]), (165, [204, 203]), (165, [206, 205]), (188, [243, 242]), (192, [252, 253]), (233, [313, 314]), (249, [338, 339]), (265, [356, 357]), (299, [397, 398]), (317, [417, 418]), (343, [446, 447]), (405, [510, 511]), (430, [536, 537]), (433, [540, 541]), (437, [545, 546]), (487, [597, 599]), (523, [635, 636]), (525, [643, 642]), (527, [646, 647]), (557, [687, 686]), (560, [693, 694]), (593, [732, 734]), (623, [768, 769]), (624, [770, 771]), (641, [788, 789]), (645, [793, 794]), (660, [816, 815]), (684, [849, 848]), (708, [890, 889]), (714, [902, 903]), (718, [914, 915]), (723, [920, 921]), (735, [938, 940]), (735, [945, 946]), (756, [975, 976]), (883, [1121, 1122]), (884, [1123, 1124, 1125]), (884, [1126, 1127, 1128]), (916, [1172, 1173]), (937, [1211, 1212]), (937, [1214, 1213]), (937, [1218, 1217]), (1140, [1442, 1443]), (1200, [1504, 1505]), (1218, [1525, 1526]), (1233, [1551, 1552]), (1242, [1563, 1564, 1565]), (1255, [1580, 1581]), (1294, [1639, 1638])]

/-- One smallest set of facts to throw out. A fact that is thrown out still marks its moment of change. -/
def wrong : List Nat := [18, 28, 106, 153, 185, 203, 205, 242, 253, 314, 339, 357, 398, 418, 447, 511, 537, 541, 546, 599, 636, 642, 647, 686, 694, 734, 769, 771, 789, 794, 815, 848, 889, 903, 915, 921, 940, 946, 976, 1122, 1124, 1125, 1127, 1128, 1173, 1212, 1213, 1217, 1443, 1505, 1526, 1552, 1564, 1565, 1581, 1638]

theorem groups_good : ∀ g, g ∈ groups → GoodGroup g := by decide +kernel
theorem groups_apart : ((groups.map pick).flatMap (·.map (·.id))).Nodup := by decide +kernel

/-- Throwing out these 56 facts leaves a story that fits all the rest. -/
theorem repaired : Repairs ledger wrong := by
  intro h hh
  exact (consistent_iff h (keep wrong h)).2
    ((by decide +kernel : ∀ h, h ∈ ledger → ∀ a, a ∈ keep wrong h → ∀ b, b ∈ keep wrong h → ¬ Clash h a b) h hh)

/-- And nothing smaller works: at least 56 facts must go. -/
theorem fewest_all {w : List Nat} (r : Repairs ledger w) : 56 ≤ w.length := by
  have := fewest r (groups.map pick) (fun g hg => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg; exact good_rivals (groups_good x hx)) groups_apart
  rwa [show cost (groups.map pick) = 56 by decide +kernel] at this

/-- The groups with no good explanation, by our own judgement (see CLASHES.md). -/
def unexplained : List (Nat × List Nat) := [(265, [356, 357]), (405, [510, 511]), (433, [540, 541]), (437, [545, 546]), (756, [975, 976])]

theorem unexplained_clash : ∀ g, g ∈ unexplained → g ∈ groups ∧ GoodGroup g := by decide +kernel

#print axioms repaired
#print axioms fewest_all
#print axioms unexplained_clash
