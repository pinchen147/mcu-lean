/-! # The MCU plot engine

Every plot fact is an observation: this thing had this value at this point in the story.
One law connects them: **a thing changes only when a film shows it changing.**
Two observations clash when they disagree and no film shows a change between them.

Lean lists every clash, and `consistent_iff` proves the list is complete: no clashes means a full story
exists that fits every fact, and any clash means none does. -/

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

/-- Every clashing pair in a history, once each. -/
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

/-! # Every logged plot fact, films 1 to 39

Written by build.py from facts/*.jsonl. 1653 facts about 1273 things. Each entry is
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
  -- 4 ability asgard_to_earth_travel: 0 no
  [⟨4, 4095, false, 0⟩],
  -- 5 ability asgardian_children:power_of_thor: 0 yes
  [⟨5, 14785, true, 0⟩],
  -- 6 ability ava_starr:body_stable_without_suit: 0 no
  [⟨6, 16341, false, 0⟩],
  -- 7 ability ava_starr:phasing: 0 yes
  [⟨7, 10550, false, 0⟩],
  -- 8 ability ava_starr:phasing_over_a_minute: 0 no
  [⟨8, 16340, false, 0⟩],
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
  -- 14 ability bruce_banner:controls_hulk: 0 no, 1 yes
  [⟨14, 3001, false, 0⟩, ⟨15, 5078, false, 1⟩],
  -- 15 ability bruce_banner:hulk_transformation: 0 yes, 1 no
  [⟨16, -3000, true, 0⟩, ⟨17, 11013, true, 1⟩, ⟨18, 12222, false, 0⟩, ⟨19, 17066, true, 0⟩],
  -- 16 ability bruce_banner:return_from_hulk: 0 no
  [⟨20, 10067, false, 0⟩],
  -- 17 ability cap_shield:withstands_mjolnir: 0 yes
  [⟨21, 5030, false, 0⟩],
  -- 18 ability cosmo:telekinesis: 0 yes
  [⟨22, 15201, false, 0⟩],
  -- 19 ability drax:star_children_language: 0 yes
  [⟨23, 15275, false, 0⟩],
  -- 20 ability drax:uses_metaphor: 0 yes
  [⟨24, 15240, false, 0⟩],
  -- 21 ability emil_blonsky:abomination: 0 yes
  [⟨25, 3074, true, 0⟩],
  -- 22 ability emil_blonsky:super_soldier_serum: 0 yes
  [⟨26, 3025, true, 0⟩],
  -- 23 ability franklin_richards@828:power_cosmic: 0 yes, 1 no
  [⟨27, 16540, false, 0⟩, ⟨28, 16540, false, 1⟩],
  -- 24 ability franklin_richards@828:resurrection: 0 yes
  [⟨29, 16595, true, 0⟩],
  -- 25 ability galactus@828:return: 0 no
  [⟨30, 16578, false, 0⟩],
  -- 26 ability guardians_held_power_stone: 0 yes
  [⟨31, 7589, false, 0⟩],
  -- 27 ability hank_pym:wear_ant_man_suit: 0 no
  [⟨32, 8548, false, 0⟩],
  -- 28 ability hela:hold_mjolnir: 0 yes
  [⟨33, 10016, false, 0⟩],
  -- 29 ability james_rhodes:walking: 0 no
  [⟨34, 9076, true, 0⟩],
  -- 30 ability janet_van_dyne:quantum_energy_healing: 0 yes
  [⟨35, 10590, true, 0⟩],
  -- 31 ability jean_grey:peter_parker_mind: 0 no
  [⟨36, 17012, false, 0⟩],
  -- 32 ability johann_schmidt:super_soldier_serum: 0 yes
  [⟨37, -67000, true, 0⟩],
  -- 33 ability jonathan_pangborn:walking: 0 no
  [⟨38, 9699, true, 0⟩],
  -- 34 ability loki@tva:time_slip_control: 0 yes
  [⟨39, 14840, false, 0⟩],
  -- 35 ability loki_scepter:close_tesseract_portal: 0 yes
  [⟨40, 5080, false, 0⟩],
  -- 36 ability loki_scepter:control_arc_reactor_wearer: 0 no
  [⟨41, 5070, false, 0⟩],
  -- 37 ability magic_in_tva: 0 no, 1 yes
  [⟨42, 14822, false, 0⟩, ⟨43, 14826, true, 1⟩],
  -- 38 ability mantis:empathy: 0 yes
  [⟨44, 7626, false, 0⟩],
  -- 39 ability mantis:sleep_induction: 0 yes
  [⟨45, 7626, false, 0⟩],
  -- 40 ability monica_rambeau:flight: 0 yes
  [⟨46, 15524, true, 0⟩],
  -- 41 ability monica_rambeau:light_powers: 0 yes
  [⟨47, 15520, false, 0⟩],
  -- 42 ability namor:flight: 0 yes
  [⟨48, -437000, false, 0⟩],
  -- 43 ability natasha_romanoff:bear_children: 0 no
  [⟨49, 8053, false, 0⟩],
  -- 44 ability ned_leeds:portal_magic: 0 yes
  [⟨50, 13862, true, 0⟩],
  -- 45 ability nick_fury:called_nick: 0 no
  [⟨51, -12968, false, 0⟩],
  -- 46 ability pepper_potts:extremis: 0 yes, 1 no
  [⟨52, 5565, true, 0⟩, ⟨53, 5597, true, 1⟩],
  -- 47 ability peter_parker:organic_webs: 0 yes
  [⟨54, 17033, true, 0⟩],
  -- 48 ability peter_parker:spider_powers: 0 yes
  [⟨55, 8500, false, 0⟩],
  -- 49 ability peter_parker:spider_sense: 0 yes
  [⟨56, 12805, false, 0⟩],
  -- 50 ability peter_quill:celestial_power: 0 no
  [⟨57, 7693, true, 0⟩],
  -- 51 ability peter_quill:hold_infinity_stone: 0 yes
  [⟨58, 7590, false, 0⟩],
  -- 52 ability peter_quill:immortality: 0 yes
  [⟨59, 7665, false, 0⟩],
  -- 53 ability reed_richards@828:teleport_matter: 0 yes
  [⟨60, 16512, true, 0⟩],
  -- 54 ability rocket:pilot: 0 yes
  [⟨61, -1000, false, 0⟩],
  -- 55 ability sam_wilson:super_soldier_serum: 0 no
  [⟨62, 16076, false, 0⟩],
  -- 56 ability samuel_sterns:gamma_exposure: 0 yes
  [⟨63, 3072, true, 0⟩],
  -- 57 ability scott_lang:giant_growth: 0 yes
  [⟨64, 9071, false, 0⟩],
  -- 58 ability shalla_bal@828:escape_neutron_star: 0 yes
  [⟨65, 16545, false, 0⟩],
  -- 59 ability shield:can_tap_tesseract: 0 no
  [⟨66, 4099, false, 0⟩, ⟨67, 5003, false, 0⟩],
  -- 60 ability soul_stone_sacrifice_reversible: 0 no
  [⟨68, 12267, false, 0⟩],
  -- 61 ability stephen_strange:dreamwalking: 0 yes
  [⟨69, 14080, true, 0⟩],
  -- 62 ability stephen_strange:steady_hands: 0 no
  [⟨70, 9612, true, 0⟩, ⟨71, 9650, false, 0⟩],
  -- 63 ability stephen_strange:time_stone: 0 yes
  [⟨72, 9648, true, 0⟩],
  -- 64 ability steve_rogers:get_drunk: 0 no
  [⟨73, -62880, false, 0⟩],
  -- 65 ability steve_rogers:lift_mjolnir: 0 no, 1 yes
  [⟨74, 8025, false, 0⟩, ⟨75, 12279, true, 1⟩],
  -- 66 ability steve_rogers:super_soldier_serum: 0 yes
  [⟨76, -64550, true, 0⟩],
  -- 67 ability thaddeus_ross:red_hulk: 0 yes
  [⟨77, 16098, false, 0⟩],
  -- 68 ability thor:flight_without_mjolnir: 0 no
  [⟨78, 10037, false, 0⟩],
  -- 69 ability thor:king_of_asgard: 0 no
  [⟨79, 6096, false, 0⟩],
  -- 70 ability thor:lift_mjolnir: 0 no
  [⟨80, 4000, false, 0⟩],
  -- 71 ability thor:lightning_without_mjolnir: 0 yes
  [⟨81, 10091, true, 0⟩],
  -- 72 ability thor:power: 0 no, 1 yes
  [⟨82, 4020, true, 0⟩, ⟨83, 4075, true, 1⟩],
  -- 73 ability thor:worthy: 0 no, 1 yes
  [⟨84, 4045, false, 0⟩, ⟨85, 4075, true, 1⟩],
  -- 74 ability vision:lift_mjolnir: 0 yes
  [⟨86, 8097, false, 0⟩],
  -- 75 ability wanda_maximoff:powers: 0 yes
  [⟨87, 7099, false, 0⟩],
  -- 76 ability wasp_prototype_suit:janet_wore_it: 0 no
  [⟨88, 8599, false, 0⟩],
  -- 77 ability xu_wenwu:immortality: 0 yes
  [⟨89, -1000000, false, 0⟩],
  -- 78 ability yelena_belova:bear_children: 0 no
  [⟨90, 9245, false, 0⟩],
  -- 79 ability ying_li:dragon_powers: 0 no
  [⟨91, -1500, false, 0⟩],
  -- 80 alive abraham_erskine: 0 no
  [⟨92, -64549, true, 0⟩],
  -- 81 alive ajak: 0 no
  [⟨93, 13490, true, 0⟩],
  -- 82 alive aldrich_killian: 0 no
  [⟨94, 5595, true, 0⟩, ⟨95, 5599, false, 0⟩],
  -- 83 alive alexander_pierce: 0 no
  [⟨96, 7090, true, 0⟩],
  -- 84 alive algrim_kurse: 0 no
  [⟨97, 6071, true, 0⟩],
  -- 85 alive ancient_one: 0 no
  [⟨98, 9678, true, 0⟩],
  -- 86 alive anton_vanko: 0 no
  [⟨99, 1098, true, 0⟩],
  -- 87 alive antonia_dreykov: 0 no, 1 yes
  [⟨100, 2, false, 0⟩, ⟨101, 9236, false, 1⟩, ⟨102, 16322, true, 0⟩],
  -- 88 alive arnim_zola: 0 yes, 1 no
  [⟨103, -38000, false, 0⟩, ⟨104, 7050, true, 1⟩],
  -- 89 alive ayesha: 0 no
  [⟨105, 15260, true, 0⟩],
  -- 90 alive ben_parker@raimi: 0 no
  [⟨106, -6000, false, 0⟩],
  -- 91 alive bob_reynolds: 0 yes, 1 no
  [⟨107, 16330, false, 0⟩, ⟨108, 16376, true, 1⟩, ⟨109, 16378, true, 0⟩],
  -- 92 alive branched_timelines: 0 yes
  [⟨110, 14884, true, 0⟩],
  -- 93 alive brock_rumlow: 0 no
  [⟨111, 9010, true, 0⟩],
  -- 94 alive bucky_barnes: 0 no, 1 yes
  [⟨112, -62900, false, 0⟩, ⟨113, 11092, true, 0⟩, ⟨114, 12292, true, 1⟩],
  -- 95 alive carina: 0 no
  [⟨115, 7542, true, 0⟩],
  -- 96 alive cassandra_nova@void: 0 no
  [⟨116, 15795, false, 0⟩],
  -- 97 alive cassie_lang: 0 yes
  [⟨117, 12100, false, 0⟩],
  -- 98 alive charles_xavier@10005: 0 no
  [⟨118, 18084, false, 0⟩],
  -- 99 alive charles_xavier@838: 0 no
  [⟨119, 14060, true, 0⟩],
  -- 100 alive charles_xavier@binary_universe: 0 yes
  [⟨120, 15596, false, 0⟩],
  -- 101 alive daniel_drumm: 0 no
  [⟨121, 9665, true, 0⟩],
  -- 102 alive dar_benn: 0 no
  [⟨122, 15585, true, 0⟩],
  -- 103 alive daredevil@void: 0 no
  [⟨123, 15760, false, 0⟩],
  -- 104 alive darren_cross: 0 no, 1 yes
  [⟨124, 8590, false, 0⟩, ⟨125, 15045, false, 1⟩, ⟨126, 15088, true, 0⟩],
  -- 105 alive death_dealer: 0 no
  [⟨127, 13078, true, 0⟩],
  -- 106 alive dennis_dunphy: 0 no
  [⟨128, 16080, true, 0⟩],
  -- 107 alive doctor_strange@void: 0 no
  [⟨129, 15775, false, 0⟩],
  -- 108 alive donna_strange: 0 no
  [⟨130, 14074, false, 0⟩],
  -- 109 alive dox@tva: 0 no
  [⟨131, 14820, true, 0⟩],
  -- 110 alive drax: 0 no, 1 yes
  [⟨132, 11093, true, 0⟩, ⟨133, 12270, true, 1⟩],
  -- 111 alive dreykov: 0 yes, 1 no
  [⟨134, 9235, false, 0⟩, ⟨135, 9288, true, 1⟩],
  -- 112 alive dweller_in_darkness: 0 no
  [⟨136, 13080, true, 0⟩],
  -- 113 alive ego: 0 no
  [⟨137, 7692, true, 0⟩],
  -- 114 alive ego_other_children: 0 no
  [⟨138, 7672, false, 0⟩],
  -- 115 alive ellen_brandt: 0 no
  [⟨139, 5549, true, 0⟩],
  -- 116 alive emil_blonsky: 0 yes
  [⟨140, 3090, false, 0⟩],
  -- 117 alive eric_savin: 0 no
  [⟨141, 5574, true, 0⟩],
  -- 118 alive erik_killmonger: 0 no
  [⟨142, 9490, true, 0⟩],
  -- 119 alive erik_lehnsherr@10005: 0 yes
  [⟨143, 18050, false, 0⟩],
  -- 120 alive fandral: 0 no
  [⟨144, 10017, true, 0⟩],
  -- 121 alive floor_batch_89: 0 no
  [⟨145, 15255, false, 0⟩],
  -- 122 alive franklin_richards@828: 0 yes
  [⟨146, 16547, true, 0⟩],
  -- 123 alive frigga: 0 no
  [⟨147, 6047, true, 0⟩],
  -- 124 alive gamma_test_subjects: 0 no
  [⟨148, 3069, false, 0⟩],
  -- 125 alive gamora: 0 no, 1 yes
  [⟨149, 11061, true, 0⟩, ⟨150, 11061, false, 0⟩, ⟨151, 15202, false, 0⟩, ⟨152, 15203, false, 1⟩],
  -- 126 alive gamora@2014: 0 yes
  [⟨153, 15218, false, 0⟩],
  -- 127 alive gamora_parents: 0 no
  [⟨154, -12000, false, 0⟩],
  -- 128 alive gilgamesh: 0 no
  [⟨155, 13562, true, 0⟩],
  -- 129 alive gorr: 0 no
  [⟨156, 14792, true, 0⟩],
  -- 130 alive gorr_daughter: 0 yes
  [⟨157, 14792, true, 0⟩],
  -- 131 alive groot: 0 no, 1 yes
  [⟨158, 7592, true, 0⟩, ⟨159, 7598, true, 1⟩, ⟨160, 11092, true, 0⟩, ⟨161, 12270, true, 1⟩],
  -- 132 alive gwen_stacy@tasm: 0 no
  [⟨162, 13798, false, 0⟩],
  -- 133 alive hank_mccoy@10005: 0 no
  [⟨163, 18052, true, 0⟩],
  -- 134 alive hank_pym: 0 no, 1 yes
  [⟨164, 11093, true, 0⟩, ⟨165, 12292, true, 1⟩],
  -- 135 alive he_who_remains@tva: 0 no
  [⟨166, 14846, false, 0⟩],
  -- 136 alive heimdall: 0 no
  [⟨167, 11004, true, 0⟩, ⟨168, 11005, false, 0⟩],
  -- 137 alive hela: 0 no
  [⟨169, 10050, false, 0⟩, ⟨170, 10097, true, 0⟩],
  -- 138 alive helmut_zemo: 0 yes
  [⟨171, 9090, false, 0⟩],
  -- 139 alive high_evolutionary: 0 yes
  [⟨172, 15285, false, 0⟩],
  -- 140 alive ho_yinsen: 0 no
  [⟨173, 1024, true, 0⟩],
  -- 141 alive hogun: 0 no
  [⟨174, 10024, true, 0⟩],
  -- 142 alive hope_van_dyne: 0 no, 1 yes
  [⟨175, 11093, true, 0⟩, ⟨176, 12284, true, 1⟩],
  -- 143 alive howard_stark: 0 yes, 1 no
  [⟨177, -19000, false, 0⟩, ⟨178, -17000, true, 1⟩, ⟨179, 1005, false, 1⟩],
  -- 144 alive ikaris: 0 no
  [⟨180, 13588, true, 0⟩],
  -- 145 alive ivan_vanko: 0 no
  [⟨181, 2090, true, 0⟩],
  -- 146 alive jackson_brice: 0 no
  [⟨182, 9535, true, 0⟩],
  -- 147 alive james_rogers@828: 0 no
  [⟨183, 18094, true, 0⟩],
  -- 148 alive jane_foster: 0 no
  [⟨184, 14792, true, 0⟩],
  -- 149 alive janet_van_dyne: 0 no, 1 yes
  [⟨185, 8560, false, 0⟩, ⟨186, 10562, false, 1⟩, ⟨187, 11093, true, 0⟩, ⟨188, 12270, true, 1⟩],
  -- 150 alive jason_quill: 0 yes
  [⟨189, 15298, false, 0⟩],
  -- 151 alive joaquin_torres: 0 yes
  [⟨190, 16074, false, 0⟩],
  -- 152 alive johann_schmidt: 0 no
  [⟨191, -62855, false, 0⟩],
  -- 153 alive johnny_storm@void: 0 yes, 1 no
  [⟨192, 15738, false, 0⟩, ⟨193, 15746, true, 1⟩],
  -- 154 alive jotun_king: 0 no
  [⟨194, -1043000, false, 0⟩],
  -- 155 alive kang_the_conqueror@exiled: 0 no
  [⟨195, 15093, false, 0⟩, ⟨196, 15098, false, 0⟩],
  -- 156 alive korath: 0 no
  [⟨197, 7580, true, 0⟩],
  -- 157 alive korg: 0 yes
  [⟨198, 14757, false, 0⟩],
  -- 158 alive kro: 0 no
  [⟨199, 13585, true, 0⟩],
  -- 159 alive kurt_wagner@10005: 0 no
  [⟨200, 18057, true, 0⟩],
  -- 160 alive laufey: 0 no
  [⟨201, 4085, true, 0⟩],
  -- 161 alive laura_barton: 0 no, 1 yes
  [⟨202, 11093, true, 0⟩, ⟨203, 12270, true, 1⟩],
  -- 162 alive logan@10005: 0 no
  [⟨204, 15702, false, 0⟩],
  -- 163 alive logan@worst: 0 yes
  [⟨205, 18075, false, 0⟩],
  -- 164 alive loki: 0 no, 1 yes
  [⟨206, 4094, false, 0⟩, ⟨207, 4099, false, 1⟩, ⟨208, 6083, false, 0⟩, ⟨209, 6090, false, 1⟩, ⟨210, 6097, false, 1⟩, ⟨211, 11005, true, 0⟩, ⟨212, 11005, false, 0⟩],
  -- 165 alive loki@tva: 0 no
  [⟨213, 17000, true, 0⟩, ⟨214, 18030, false, 0⟩],
  -- 166 alive love: 0 yes
  [⟨215, 18016, false, 0⟩],
  -- 167 alive lylla: 0 no
  [⟨216, -1000, false, 0⟩],
  -- 168 alive magneto@void: 0 no
  [⟨217, 15760, false, 0⟩],
  -- 169 alive malachi_von_doom@828: 0 no
  [⟨218, 16400, true, 0⟩],
  -- 170 alive malekith: 0 no
  [⟨219, 6091, true, 0⟩],
  -- 171 alive mantis: 0 no, 1 yes
  [⟨220, 11093, true, 0⟩, ⟨221, 12270, true, 1⟩],
  -- 172 alive mar_vell: 0 no
  [⟨222, -19000, true, 0⟩],
  -- 173 alive maria_hill: 0 no, 1 yes
  [⟨223, 11095, true, 0⟩, ⟨224, 12270, true, 1⟩],
  -- 174 alive maria_rambeau: 0 no
  [⟨225, 12100, false, 0⟩],
  -- 175 alive maria_rambeau@binary_universe: 0 yes
  [⟨226, 15596, false, 0⟩],
  -- 176 alive maria_stark: 0 no
  [⟨227, -17000, true, 0⟩],
  -- 177 alive may_parker: 0 no
  [⟨228, 13857, true, 0⟩, ⟨229, 17074, false, 0⟩],
  -- 178 alive maya_hansen: 0 no
  [⟨230, 5566, true, 0⟩],
  -- 179 alive meredith_quill: 0 no
  [⟨231, -20000, true, 0⟩, ⟨232, -20000, true, 0⟩, ⟨233, -20000, false, 0⟩],
  -- 180 alive miek: 0 yes
  [⟨234, 10099, true, 0⟩],
  -- 181 alive monica_rambeau: 0 no, 1 yes
  [⟨235, 11095, false, 0⟩, ⟨236, 12200, false, 1⟩],
  -- 182 alive namor: 0 yes
  [⟨237, 14592, false, 0⟩],
  -- 183 alive natasha_birth_mother: 0 no
  [⟨238, -14000, false, 0⟩],
  -- 184 alive natasha_romanoff: 0 no
  [⟨239, 12264, true, 0⟩, ⟨240, 12905, false, 0⟩, ⟨241, 16300, false, 0⟩, ⟨242, 16358, false, 0⟩],
  -- 185 alive nebula@2014: 0 no
  [⟨243, 12276, true, 0⟩],
  -- 186 alive nicepool@void: 0 no
  [⟨244, 15785, true, 0⟩],
  -- 187 alive nick_fury: 0 no, 1 yes
  [⟨245, 7032, false, 0⟩, ⟨246, 7063, false, 1⟩, ⟨247, 8056, false, 1⟩, ⟨248, 11096, true, 0⟩, ⟨249, 11098, false, 0⟩, ⟨250, 12270, true, 1⟩],
  -- 188 alive njobu: 0 no
  [⟨251, -16000, true, 0⟩, ⟨252, -16000, false, 0⟩],
  -- 189 alive norman_osborn@raimi: 0 no
  [⟨253, 13798, false, 0⟩],
  -- 190 alive obadiah_stane: 0 no
  [⟨254, 1090, true, 0⟩],
  -- 191 alive odin: 0 yes, 1 no
  [⟨255, -500000000, false, 0⟩, ⟨256, 4050, false, 1⟩, ⟨257, 4066, false, 0⟩, ⟨258, 10014, true, 1⟩, ⟨259, 14750, false, 1⟩],
  -- 192 alive other_winter_soldiers: 0 no
  [⟨260, 9087, true, 0⟩],
  -- 193 alive otto_octavius@raimi: 0 no
  [⟨261, 13798, false, 0⟩],
  -- 194 alive peggy_carter: 0 yes, 1 no
  [⟨262, 7020, false, 0⟩, ⟨263, 9024, true, 1⟩],
  -- 195 alive peggy_carter@838: 0 no
  [⟨264, 14058, true, 0⟩],
  -- 196 alive peter_parker: 0 no, 1 yes
  [⟨265, 11094, true, 0⟩, ⟨266, 12282, true, 1⟩],
  -- 197 alive peter_parker@1127: 0 no
  [⟨267, 18004, false, 0⟩],
  -- 198 alive peter_quill: 0 no, 1 yes
  [⟨268, 11093, true, 0⟩, ⟨269, 12284, true, 1⟩, ⟨270, 15288, false, 1⟩],
  -- 199 alive phil_coulson: 0 no
  [⟨271, 5060, true, 0⟩],
  -- 200 alive pietro_maximoff: 0 no
  [⟨272, 8086, true, 0⟩],
  -- 201 alive pyro@void: 0 no
  [⟨273, 15772, true, 0⟩],
  -- 202 alive quentin_beck: 0 no
  [⟨274, 12890, false, 0⟩, ⟨275, 12892, true, 0⟩],
  -- 203 alive ramonda: 0 no
  [⟨276, 14568, true, 0⟩],
  -- 204 alive rapu: 0 no
  [⟨277, 14701, true, 0⟩],
  -- 205 alive raven_darkholme@10005: 0 no
  [⟨278, 18055, true, 0⟩],
  -- 206 alive raza_al_wazar: 0 no
  [⟨279, 1070, true, 0⟩],
  -- 207 alive reed_richards@838: 0 no
  [⟨280, 14058, true, 0⟩],
  -- 208 alive ronan: 0 yes, 1 no
  [⟨281, -12915, false, 0⟩, ⟨282, 7590, true, 1⟩],
  -- 209 alive sabretooth@void: 0 no
  [⟨283, 15738, true, 0⟩],
  -- 210 alive sam_wilson: 0 no, 1 yes
  [⟨284, 11092, true, 0⟩, ⟨285, 12281, true, 1⟩],
  -- 211 alive samuel_sterns: 0 yes
  [⟨286, 3072, false, 0⟩],
  -- 212 alive sara: 0 no
  [⟨287, 14045, true, 0⟩],
  -- 213 alive sara_grey: 0 no
  [⟨288, 17082, false, 0⟩],
  -- 214 alive scott_lang: 0 yes, 1 no
  [⟨289, 11093, false, 0⟩, ⟨290, 18046, true, 1⟩],
  -- 215 alive scott_lang@void: 0 no
  [⟨291, 15743, false, 0⟩],
  -- 216 alive scott_summers@10005: 0 no
  [⟨292, 18055, true, 0⟩],
  -- 217 alive senator_stern: 0 yes
  [⟨293, 2097, false, 0⟩],
  -- 218 alive sentry_test_subjects: 0 no
  [⟨294, 16344, false, 0⟩],
  -- 219 alive sif: 0 yes
  [⟨295, 14728, false, 0⟩],
  -- 220 alive skurge: 0 no
  [⟨296, 10093, true, 0⟩],
  -- 221 alive spider_that_bit_peter_parker: 0 no
  [⟨297, 8501, false, 0⟩],
  -- 222 alive stephen_strange: 0 no, 1 yes
  [⟨298, 11000, false, 0⟩, ⟨299, 11000, false, 0⟩, ⟨300, 11093, true, 0⟩, ⟨301, 12282, true, 1⟩, ⟨302, 13820, false, 1⟩],
  -- 223 alive stephen_strange@838: 0 no
  [⟨303, 14038, false, 0⟩],
  -- 224 alive stephen_strange@defender: 0 no
  [⟨304, 14002, true, 0⟩],
  -- 225 alive stephen_strange@sinister: 0 no
  [⟨305, 14078, true, 0⟩],
  -- 226 alive steve_rogers: 0 no
  [⟨306, 13549, false, 0⟩],
  -- 227 alive steve_rogers_parents: 0 no
  [⟨307, -64570, false, 0⟩],
  -- 228 alive sue_storm@828: 0 no, 1 yes
  [⟨308, 16594, true, 0⟩, ⟨309, 16595, true, 1⟩],
  -- 229 alive sue_storm@828:mother: 0 no
  [⟨310, 16556, false, 0⟩],
  -- 230 alive surtur: 0 yes, 1 no
  [⟨311, -500000000, false, 0⟩, ⟨312, 10095, true, 0⟩, ⟨313, 10097, true, 1⟩],
  -- 231 alive taneleer_tivan: 0 yes
  [⟨314, 7599, false, 0⟩],
  -- 232 alive taserface: 0 no
  [⟨315, 7655, true, 0⟩],
  -- 233 alive tchaka: 0 no
  [⟨316, 9030, true, 0⟩, ⟨317, 9402, false, 0⟩, ⟨318, 14545, false, 0⟩],
  -- 234 alive tchalla: 0 no, 1 yes
  [⟨319, 9467, false, 0⟩, ⟨320, 9478, false, 1⟩, ⟨321, 11092, true, 0⟩, ⟨322, 12282, true, 1⟩, ⟨323, 14501, true, 0⟩],
  -- 235 alive thanos: 0 no
  [⟨324, 12010, true, 0⟩],
  -- 236 alive thanos@2014: 0 no
  [⟨325, 12290, true, 0⟩],
  -- 237 alive the_other: 0 no
  [⟨326, 7529, true, 0⟩],
  -- 238 alive thor: 0 no
  [⟨327, 18084, true, 0⟩],
  -- 239 alive tiamut: 0 no
  [⟨328, 13586, true, 0⟩],
  -- 240 alive tony_stark: 0 no
  [⟨329, 12290, false, 0⟩, ⟨330, 12291, true, 0⟩, ⟨331, 13549, false, 0⟩],
  -- 241 alive tony_stark@1438: 0 yes
  [⟨332, 18099, false, 0⟩],
  -- 242 alive ulysses_klaue: 0 no
  [⟨333, 9458, true, 0⟩],
  -- 243 alive valeria_von_doom@828: 0 no
  [⟨334, 16400, true, 0⟩],
  -- 244 alive victor_timely@tva: 0 no
  [⟨335, 14830, true, 0⟩],
  -- 245 alive vision: 0 no, 1 yes
  [⟨336, 11085, false, 0⟩, ⟨337, 11089, true, 0⟩, ⟨338, 12270, true, 1⟩],
  -- 246 alive void_victims: 0 yes
  [⟨339, 16380, false, 0⟩],
  -- 247 alive volstagg: 0 no
  [⟨340, 10017, true, 0⟩],
  -- 248 alive wade_wilson@10005: 0 no, 1 yes
  [⟨341, 18004, false, 0⟩, ⟨342, 18075, false, 1⟩],
  -- 249 alive wanda_maximoff: 0 no, 1 yes
  [⟨343, 11092, true, 0⟩, ⟨344, 12282, true, 1⟩, ⟨345, 14088, true, 0⟩, ⟨346, 18075, false, 1⟩],
  -- 250 alive wkabi: 0 yes
  [⟨347, 14545, false, 0⟩],
  -- 251 alive wolfgang_von_strucker: 0 no
  [⟨348, 8037, true, 0⟩],
  -- 252 alive wong: 0 no, 1 yes
  [⟨349, 9682, true, 0⟩, ⟨350, 9685, true, 1⟩],
  -- 253 alive x_men@worst_logan: 0 no
  [⟨351, 15763, false, 0⟩],
  -- 254 alive xu_wenwu: 0 no
  [⟨352, 13076, true, 0⟩],
  -- 255 alive ying_li: 0 no
  [⟨353, -1000, true, 0⟩],
  -- 256 alive yinsen_family: 0 no
  [⟨354, 1024, false, 0⟩],
  -- 257 alive yondu_udonta: 0 no
  [⟨355, 7693, true, 0⟩],
  -- 258 alive zeus: 0 yes
  [⟨356, 14758, false, 0⟩],
  -- 259 alive zuri: 0 no
  [⟨357, 9466, true, 0⟩],
  -- 260 birth_year bucky_barnes: 0 1917, 1 1922
  [⟨358, 16076, false, 0⟩, ⟨359, 16335, false, 1⟩],
  -- 261 birth_year cassie_lang: 0 2009
  [⟨360, 15008, false, 0⟩],
  -- 262 birth_year hope_van_dyne: 0 1980
  [⟨361, 8557, false, 0⟩],
  -- 263 birth_year james_rogers@828: 0 1958
  [⟨362, 18014, false, 0⟩],
  -- 264 birth_year kate_bishop: 0 2003
  [⟨363, 15593, false, 0⟩],
  -- 265 birth_year logan@worst: 0 1824
  [⟨364, 15763, false, 0⟩],
  -- 266 birth_year natasha_romanoff: 0 1984
  [⟨365, 7054, false, 0⟩],
  -- 267 birth_year riri_williams: 0 2006
  [⟨366, 14530, false, 0⟩],
  -- 268 birth_year steve_rogers: 0 1918
  [⟨367, 7054, false, 0⟩],
  -- 269 birth_year thor: 0 518
  [⟨368, -1490000, false, 0⟩],
  -- 270 birth_year tony_stark: 0 1970, 1 1969
  [⟨369, -38000, false, 0⟩, ⟨370, 5599, false, 1⟩],
  -- 271 birth_year xu_shang_chi: 0 2000
  [⟨371, -8000, false, 0⟩],
  -- 272 birth_year yelena_belova: 0 1989
  [⟨372, -19000, false, 0⟩],
  -- 273 body bucky_barnes:left_arm: 0 prosthetic, 1 missing
  [⟨373, -63000, true, 0⟩, ⟨374, 9091, true, 1⟩, ⟨375, 11040, true, 0⟩],
  -- 274 body cap_shield:disc: 0 damaged
  [⟨376, 12280, true, 0⟩],
  -- 275 body cap_shield_walker: 0 bent
  [⟨377, 16370, false, 0⟩],
  -- 276 body emil_blonsky:bones: 0 broken, 1 intact
  [⟨378, 3055, true, 0⟩, ⟨379, 3058, true, 1⟩],
  -- 277 body jane_foster:health: 0 cancer_stage_four
  [⟨380, 14712, false, 0⟩],
  -- 278 body nebula:arm: 0 prosthetic
  [⟨381, 15250, false, 0⟩],
  -- 279 body nebula:eye: 0 prosthetic
  [⟨382, 7660, false, 0⟩],
  -- 280 body nebula:eyes: 0 prosthetic
  [⟨383, 15226, false, 0⟩],
  -- 281 body nick_fury:damaged_eye_retina: 0 intact
  [⟨384, 7082, false, 0⟩],
  -- 282 body nick_fury:left_eye: 0 intact, 1 missing
  [⟨385, -12978, false, 0⟩, ⟨386, -12909, true, 1⟩, ⟨387, 7009, false, 1⟩],
  -- 283 body samuel_sterns:gamma_brain: 0 altered
  [⟨388, 3085, false, 0⟩],
  -- 284 body sif:arm: 0 missing
  [⟨389, 14728, true, 0⟩],
  -- 285 body stephen_strange:third_eye: 0 intact
  [⟨390, 14096, true, 0⟩],
  -- 286 body thaddeus_ross:heart: 0 failing
  [⟨391, 16066, false, 0⟩],
  -- 287 body thor:right_eye: 0 missing, 1 prosthetic
  [⟨392, 10010, false, 0⟩, ⟨393, 10089, true, 0⟩, ⟨394, 11051, true, 1⟩],
  -- 288 body tony_stark:blood: 0 palladium_poisoned, 1 intact
  [⟨395, 2010, false, 0⟩, ⟨396, 2066, true, 1⟩],
  -- 289 body tony_stark:chest: 0 arc_reactor
  [⟨397, 1018, true, 0⟩],
  -- 290 body tony_stark:chest_arc_reactor: 0 missing
  [⟨398, 5598, true, 0⟩],
  -- 291 body tony_stark:chest_electromagnet: 0 intact
  [⟨399, 5540, false, 0⟩],
  -- 292 body tony_stark:chest_shrapnel: 0 missing
  [⟨400, 5500, false, 0⟩],
  -- 293 body tony_stark:heart: 0 shrapnel
  [⟨401, 1008, true, 0⟩],
  -- 294 body tony_stark:shrapnel: 0 present, 1 missing
  [⟨402, 5037, false, 0⟩, ⟨403, 5597, true, 1⟩],
  -- 295 body ulysses_klaue:left_arm: 0 prosthetic
  [⟨404, 9448, false, 0⟩],
  -- 296 cause adam_warlock_immaturity: 0 removed_from_cocoon_early
  [⟨405, 15212, false, 0⟩],
  -- 297 cause air_force_colonel_spine_injury: 0 experimental_armor
  [⟨406, 9610, false, 0⟩],
  -- 298 cause ajak_death: 0 ikaris
  [⟨407, 13490, false, 0⟩],
  -- 299 cause aldrich_killian_death: 0 tony_stark
  [⟨408, 5599, false, 0⟩],
  -- 300 cause aldrich_killian_terrorist_use: 0 appropriated_ten_rings
  [⟨409, 5600, false, 0⟩],
  -- 301 cause ancient_one_longevity: 0 dark_dimension
  [⟨410, 9668, false, 0⟩],
  -- 302 cause atomic_bomb: 0 phastos_technology
  [⟨411, -63000, false, 0⟩],
  -- 303 cause ava_starr_condition: 0 elihas_starr_quantum_accident
  [⟨412, 10550, false, 0⟩],
  -- 304 cause avengers_breakup: 0 sokovia_accords
  [⟨413, 9090, false, 0⟩],
  -- 305 cause battle_of_new_york: 0 thanos
  [⟨414, 5000, false, 0⟩],
  -- 306 cause beck_death: 0 drone_misfire, 1 spider_man
  [⟨415, 12892, false, 0⟩, ⟨416, 12898, false, 1⟩],
  -- 307 cause bucky_survived_train_fall: 0 zola_experiments_1943
  [⟨417, 7070, false, 0⟩],
  -- 308 cause budapest_half_destroyed: 0 natasha_and_clint_kill_dreykov, 1 antonia_dreykov
  [⟨418, 2, false, 0⟩, ⟨419, 9200, false, 1⟩],
  -- 309 cause captain_marvel_pilot: 0 race_to_the_hangar
  [⟨420, -13000, false, 0⟩],
  -- 310 cause carol_danvers_powers: 0 tesseract_engine_explosion
  [⟨421, -19000, false, 0⟩, ⟨422, -12920, false, 0⟩],
  -- 311 cause chitauri_invasion: 0 loki
  [⟨423, 5075, false, 0⟩],
  -- 312 cause clint_barton_mind_control_break: 0 blow_to_head
  [⟨424, 5055, false, 0⟩],
  -- 313 cause collapse_of_multiverse: 0 theft_of_world_heart
  [⟨425, 17000, false, 0⟩],
  -- 314 cause doom_family_deaths: 0 steve_rogers_arrival_in_828
  [⟨426, 16400, false, 0⟩],
  -- 315 cause doom_ritual_ingredients: 0 world_heart_and_soul_and_final_incursion
  [⟨427, 18090, false, 0⟩],
  -- 316 cause drax_family_killer: 0 ronan
  [⟨428, 7524, false, 0⟩],
  -- 317 cause earth_10005_decay: 0 logan_10005_death
  [⟨429, 15720, false, 0⟩],
  -- 318 cause earth_learns_not_alone: 0 destroyer_attack_in_new_mexico
  [⟨430, 4099, false, 0⟩],
  -- 319 cause emergence_delay: 0 thanos_snap
  [⟨431, 11095, false, 0⟩],
  -- 320 cause emergence_earth: 0 blip_reversal
  [⟨432, 12290, false, 0⟩],
  -- 321 cause eternals_absent_thanos_war: 0 arishem_order
  [⟨433, 11000, false, 0⟩],
  -- 322 cause fantastic_four@828:powers: 0 cosmic_radiation
  [⟨434, 16502, false, 0⟩],
  -- 323 cause frost_giants_tonsberg_defeat: 0 odin_and_eternals
  [⟨435, -1043000, false, 0⟩],
  -- 324 cause fury_eye_loss: 0 goose, 1 kree_torture, 2 trusting_someone
  [⟨436, -12909, false, 0⟩, ⟨437, -12905, false, 1⟩, ⟨438, 7009, false, 2⟩],
  -- 325 cause harlem_battle: 0 emil_blonsky
  [⟨439, 3085, false, 0⟩],
  -- 326 cause harlem_rampage: 0 bruce_banner, 1 ross_pursuit_of_banner
  [⟨440, 3060, false, 0⟩, ⟨441, 3090, false, 1⟩],
  -- 327 cause hela_imprisonment: 0 odin
  [⟨442, 10013, false, 0⟩],
  -- 328 cause howard_and_maria_stark_deaths: 0 bucky_barnes
  [⟨443, -17000, false, 0⟩],
  -- 329 cause hulk_creation: 0 super_soldier_experiment
  [⟨444, -3000, false, 0⟩, ⟨445, -3000, false, 0⟩],
  -- 330 cause incursion_838: 0 dreamwalking
  [⟨446, 14037, false, 0⟩],
  -- 331 cause janet_van_dyne_loss: 0 soviet_missile_1987
  [⟨447, 8559, false, 0⟩],
  -- 332 cause jonathan_pangborn_recovery: 0 dimensional_energy
  [⟨448, 9678, false, 0⟩],
  -- 333 cause jotun_break_in: 0 loki
  [⟨449, 4005, false, 0⟩],
  -- 334 cause kang_exile: 0 council_of_kangs
  [⟨450, 15047, false, 0⟩],
  -- 335 cause kree_civil_war: 0 carol_danvers
  [⟨451, -12500, false, 0⟩],
  -- 336 cause loki_fall_from_bifrost: 0 thor
  [⟨452, 4093, false, 0⟩],
  -- 337 cause loki_scepter_power: 0 tesseract
  [⟨453, 5040, false, 0⟩],
  -- 338 cause loom_overload: 0 he_who_remains_killed
  [⟨454, 14845, false, 0⟩],
  -- 339 cause maximoff_parents_death: 0 stark_industries_shell
  [⟨455, 8035, false, 0⟩],
  -- 340 cause may_parker_death: 0 green_goblin
  [⟨456, 13857, false, 0⟩],
  -- 341 cause meredith_quill_death: 0 ego
  [⟨457, -20000, false, 0⟩],
  -- 342 cause mjolnir_protects_jane: 0 thor_promise
  [⟨458, 7500, false, 0⟩],
  -- 343 cause mjolnir_return: 0 thor_enchantment
  [⟨459, 14717, false, 0⟩],
  -- 344 cause multiverse_dying: 0 kang_variants
  [⟨460, 15068, false, 0⟩],
  -- 345 cause natasha_death: 0 clint_barton
  [⟨461, 12905, false, 0⟩],
  -- 346 cause natasha_joining_shield: 0 kill_dreykov_mission, 1 clint_barton_spared_her
  [⟨462, 2, false, 0⟩, ⟨463, 5048, false, 1⟩, ⟨464, 9235, false, 0⟩],
  -- 347 cause natasha_romanoff_leaving_birth_family: 0 abandoned_by_mother, 1 selected_by_red_room
  [⟨465, -24000, false, 0⟩, ⟨466, -24000, false, 1⟩],
  -- 348 cause nebula:thanos_replaced_body_parts: 0 losing_to_gamora
  [⟨467, 7644, false, 0⟩],
  -- 349 cause new_incursion: 0 stephen_strange
  [⟨468, 14098, false, 0⟩],
  -- 350 cause njobu_death: 0 tchaka
  [⟨469, -16000, false, 0⟩],
  -- 351 cause norman_osborn_death@raimi: 0 own_glider
  [⟨470, 13798, false, 0⟩],
  -- 352 cause peggy_carter_husband_origin: 0 rescued_by_steve_from_hydra_blockade
  [⟨471, 7017, false, 0⟩],
  -- 353 cause peter_parker:organic_webs: 0 emotional_trauma
  [⟨472, 17033, false, 0⟩],
  -- 354 cause peter_parker:spider_powers: 0 spider_bite
  [⟨473, 8500, false, 0⟩],
  -- 355 cause phase_2_weapons: 0 destroyer_attack_in_new_mexico
  [⟨474, 4099, false, 0⟩, ⟨475, 5045, false, 0⟩],
  -- 356 cause predicted_multiversal_war: 0 breaking_the_loom
  [⟨476, 14860, false, 0⟩],
  -- 357 cause raft_breakout: 0 natasha_romanoff
  [⟨477, 9297, false, 0⟩, ⟨478, 9297, false, 0⟩],
  -- 358 cause rocket_purpose: 0 failed_batch_never_for_new_world
  [⟨479, -1000, false, 0⟩],
  -- 359 cause snap_motive: 0 over_population
  [⟨480, 17039, false, 0⟩],
  -- 360 cause space_time_tear: 0 dar_benn_quantum_bands
  [⟨481, 15586, false, 0⟩],
  -- 361 cause stane_death_cover_story: 0 small_aircraft
  [⟨482, 1093, false, 0⟩],
  -- 362 cause stark_tower_wormhole_nuke: 0 tony_stark_carried_nuke
  [⟨483, 8031, false, 0⟩],
  -- 363 cause stephen_strange_death@838: 0 black_bolt
  [⟨484, 14038, false, 0⟩],
  -- 364 cause taskmaster_creation: 0 natasha_bomb
  [⟨485, 9268, false, 0⟩],
  -- 365 cause thanos_beheading: 0 stormbreaker
  [⟨486, 12101, false, 0⟩],
  -- 366 cause thanos_defeat@838: 0 book_of_vishanti
  [⟨487, 14037, false, 0⟩],
  -- 367 cause the_return: 0 bruce_banner_snap
  [⟨488, 12270, false, 0⟩],
  -- 368 cause thor_character_change: 0 banishment_to_earth
  [⟨489, 4090, false, 0⟩],
  -- 369 cause thor_jane_breakup: 0 jane_foster_note
  [⟨490, 14735, false, 0⟩],
  -- 370 cause titan_plan_failure: 0 peter_quill
  [⟨491, 11090, false, 0⟩],
  -- 371 cause tony_kidnapping: 0 obadiah_stane
  [⟨492, 1072, false, 0⟩],
  -- 372 cause vibranium_public_knowledge: 0 tchalla_un_reveal
  [⟨493, 9499, false, 0⟩],
  -- 373 cause vienna_un_bombing: 0 helmut_zemo
  [⟨494, 9030, false, 0⟩],
  -- 374 cause villains_arrival: 0 strange_botched_spell
  [⟨495, 13825, false, 0⟩],
  -- 375 cause wanda_maximoff_powers: 0 mind_stone
  [⟨496, 8076, false, 0⟩, ⟨497, 9045, false, 0⟩],
  -- 376 cause world_forgets_peter_parker: 0 to_stop_something_bad
  [⟨498, 13895, false, 0⟩],
  -- 377 cause ying_li_death: 0 iron_gang
  [⟨499, -1000, false, 0⟩],
  -- 378 cause yondu_hired_to_deliver_quill: 0 quills_father_hired_ravagers
  [⟨500, 7594, false, 0⟩],
  -- 379 content natasha_last_call_to_hulk: 0 ultron_is_beaten, 1 ultron_is_on_the_run
  [⟨501, 8095, false, 0⟩, ⟨502, 8099, false, 1⟩],
  -- 380 content soviet_super_soldiers: 0 more_than_one, 1 only_alexei
  [⟨503, 9070, false, 0⟩, ⟨504, 9250, false, 1⟩],
  -- 381 content what_powers_lokis_scepter: 0 the_tesseract, 1 the_mind_stone
  [⟨505, 5040, false, 0⟩, ⟨506, 8080, false, 1⟩],
  -- 382 content when_shield_got_the_tesseract: 0 1945_or_later, 1 before_1942
  [⟨507, -62800, false, 0⟩, ⟨508, 5090, false, 1⟩],
  -- 383 content year_fury_learned_aliens_exist: 0 1995, 1 2011
  [⟨509, -12969, false, 0⟩, ⟨510, 4000, false, 1⟩],
  -- 384 content year_steve_went_in_the_ice: 0 1945, 1 1940
  [⟨511, -62850, false, 0⟩, ⟨512, 8099, false, 1⟩],
  -- 385 count arc_reactor:years_since_breakthrough: 0 30
  [⟨513, 1035, false, 0⟩],
  -- 386 count asgardians:natural_lifespan_years: 0 5000
  [⟨514, 6004, false, 0⟩],
  -- 387 count bill_foster:giant_height_feet: 0 21
  [⟨515, 10535, false, 0⟩],
  -- 388 count blade_title: 0 1
  [⟨516, 15762, false, 0⟩],
  -- 389 count bruce_banner:months_without_incident: 0 5
  [⟨517, 3001, false, 0⟩],
  -- 390 count bruce_banner:years_on_run: 0 5
  [⟨518, 3001, false, 0⟩],
  -- 391 count budapest_days_in_hiding: 0 10
  [⟨519, 2, false, 0⟩],
  -- 392 count convergence_interval_years: 0 5000
  [⟨520, 6043, false, 0⟩],
  -- 393 count ego:returns_to_earth_to_see_meredith: 0 3
  [⟨521, 7640, false, 0⟩],
  -- 394 count ego_children_with_celestial_power: 0 1
  [⟨522, 7672, false, 0⟩],
  -- 395 count falcon_exo_7_wings: 0 1
  [⟨523, 7063, false, 0⟩],
  -- 396 count galactus_destroyed_planets@828: 0 5
  [⟨524, 16526, false, 0⟩],
  -- 397 count howard_stark:years_dead_in_iron_man_2: 0 20
  [⟨525, 2065, false, 0⟩],
  -- 398 count howling_commandos_killed: 0 1
  [⟨526, 7016, false, 0⟩],
  -- 399 count hydra_bases_remaining: 0 1
  [⟨527, -62870, false, 0⟩],
  -- 400 count infinity_stones: 0 6
  [⟨528, 6099, false, 0⟩, ⟨529, 7558, false, 0⟩],
  -- 401 count infinity_stones_seen_by_2015: 0 4
  [⟨530, 8097, false, 0⟩],
  -- 402 count janet_quantum_realm_years: 0 30
  [⟨531, 10562, false, 0⟩],
  -- 403 count jean_grey:jump_radius_feet: 0 33
  [⟨532, 17048, false, 0⟩],
  -- 404 count lawson_crash_year: 0 1989
  [⟨533, -19000, false, 0⟩],
  -- 405 count maximoff_twins_age_when_orphaned: 0 10
  [⟨534, 8009, false, 0⟩],
  -- 406 count natasha_age_first_in_red_room: 0 under_six
  [⟨535, -13001, false, 0⟩],
  -- 407 count natasha_romanoff_families: 0 2
  [⟨536, 9297, false, 0⟩],
  -- 408 count nebula:wins_over_gamora_before_ego: 0 0
  [⟨537, 7644, false, 0⟩],
  -- 409 count new_celestial_interval_years: 0 1000000000
  [⟨538, 13550, false, 0⟩],
  -- 410 count nine_realms: 0 9
  [⟨539, 4055, false, 0⟩],
  -- 411 count ohio_mission_years: 0 3
  [⟨540, -13000, false, 0⟩],
  -- 412 count only_people_who_know_spider_man: 0 1
  [⟨541, 9518, false, 0⟩],
  -- 413 count outsiders_who_saw_the_vibranium_mound_and_lived: 0 1
  [⟨542, 9449, false, 0⟩],
  -- 414 count peter_parker:erased_years: 0 4
  [⟨543, 17045, false, 0⟩],
  -- 415 count peter_parker:legal_age: 0 16
  [⟨544, 12850, false, 0⟩],
  -- 416 count peter_parker_age_in_homecoming: 0 15
  [⟨545, 9573, false, 0⟩],
  -- 417 count peter_parker_flights: 0 0
  [⟨546, 9058, false, 0⟩],
  -- 418 count peter_quill_age_leaving_earth: 0 8
  [⟨547, -20000, false, 0⟩],
  -- 419 count planets_banner_had_visited_before_sakaar: 0 1
  [⟨548, 10067, false, 0⟩],
  -- 420 count quantum_bands: 0 2
  [⟨549, 15541, false, 0⟩],
  -- 421 count raft_detained_avengers: 0 3
  [⟨550, 9202, false, 0⟩],
  -- 422 count refined_adamantium_sample: 0 1
  [⟨551, 16025, false, 0⟩],
  -- 423 count rocket_friends_before_guardians: 0 3, 1 0
  [⟨552, -1000, false, 0⟩, ⟨553, 7568, false, 1⟩],
  -- 424 count rocket_prison_escapes: 0 22
  [⟨554, 7518, false, 0⟩],
  -- 425 count sanctums: 0 3
  [⟨555, 9650, false, 0⟩],
  -- 426 count scott_lang:giant_height_feet_germany: 0 65
  [⟨556, 9060, false, 0⟩],
  -- 427 count scott_quantum_hours: 0 5
  [⟨557, 12216, false, 0⟩],
  -- 428 count soviet_super_soldiers: 0 1
  [⟨558, 9245, false, 0⟩],
  -- 429 count steel_pins_in_strange_hands: 0 11
  [⟨559, 9612, false, 0⟩],
  -- 430 count steve_alien_invasions_stopped: 0 2
  [⟨560, 16076, false, 0⟩],
  -- 431 count steve_years_frozen: 0 70, 1 65
  [⟨561, 4500, false, 0⟩, ⟨562, 4560, false, 0⟩, ⟨563, 9545, false, 1⟩],
  -- 432 count strucker_experiment_survivors: 0 2
  [⟨564, 8035, false, 0⟩],
  -- 433 count surviving_universes: 0 3
  [⟨565, 18030, false, 0⟩],
  -- 434 count teleport_bridge@828:open_seconds: 0 37
  [⟨566, 16578, false, 0⟩],
  -- 435 count thaddeus_ross_triple_bypass: 0 2
  [⟨567, 9202, false, 0⟩],
  -- 436 count thor:infinity_stones_found_on_quest: 0 0
  [⟨568, 10001, false, 0⟩],
  -- 437 count thor_jane_breakup_days_ago: 0 3142
  [⟨569, 14735, false, 0⟩],
  -- 438 count times_scott_lang_grew_giant_before_leipzig: 0 1
  [⟨570, 9071, false, 0⟩],
  -- 439 count tony_stark:age_at_mit_graduation: 0 17
  [⟨571, -20000, false, 0⟩],
  -- 440 count tony_stark:age_when_ceo: 0 21
  [⟨572, -16000, false, 0⟩],
  -- 441 count tony_stark:months_captive: 0 3
  [⟨573, 1028, false, 0⟩],
  -- 442 count ulysses_klaue_time_at_large: 0 30
  [⟨574, 9420, false, 0⟩],
  -- 443 count us_vibranium_supply: 0 1
  [⟨575, -64000, false, 0⟩],
  -- 444 count valkyries_surviving: 0 1
  [⟨576, 10064, false, 0⟩],
  -- 445 count vibranium_detector: 0 1
  [⟨577, 14505, false, 0⟩],
  -- 446 count wakanda:tribes: 0 5
  [⟨578, 9400, false, 0⟩],
  -- 447 count wakandan_white_boy_patients_before_ross: 0 1
  [⟨579, 9456, false, 0⟩],
  -- 448 count winning_futures: 0 1
  [⟨580, 11058, false, 0⟩],
  -- 449 count winter_soldier_assassinations: 0 24
  [⟨581, 7043, false, 0⟩],
  -- 450 count winter_soldiers: 0 6
  [⟨582, 9056, false, 0⟩],
  -- 451 count year_of_far_from_home: 0 2024
  [⟨583, 12800, false, 0⟩],
  -- 452 count years_avengers_operated_by_civil_war: 0 4
  [⟨584, 9018, false, 0⟩],
  -- 453 count years_banner_stuck_as_hulk: 0 2
  [⟨585, 10062, false, 0⟩],
  -- 454 count years_from_iron_man_reveal_to_civil_war: 0 8
  [⟨586, 9022, false, 0⟩],
  -- 455 count years_from_new_york_to_homecoming: 0 8
  [⟨587, 9540, false, 0⟩],
  -- 456 count years_from_sokovia_to_ragnarok: 0 2
  [⟨588, 10062, false, 0⟩],
  -- 457 count years_new_mexico_before_avengers: 0 1
  [⟨589, 4050, false, 0⟩],
  -- 458 count years_snapped: 0 5
  [⟨590, 11092, false, 0⟩],
  -- 459 count years_steve_slept: 0 70
  [⟨591, 5015, false, 0⟩],
  -- 460 count yelena_belova:peewee_wins: 0 0
  [⟨592, 16345, false, 0⟩],
  -- 461 exists adamantium: 0 yes
  [⟨593, 15723, false, 0⟩],
  -- 462 exists aether: 0 yes
  [⟨594, -4990000, false, 0⟩],
  -- 463 exists ajak_past_emergences: 0 yes
  [⟨595, 13550, false, 0⟩],
  -- 464 exists america_chavez_variants: 0 no
  [⟨596, 14035, false, 0⟩],
  -- 465 exists ancestral_plane: 0 yes
  [⟨597, 14581, false, 0⟩],
  -- 466 exists anchor_being_replaceable: 0 no
  [⟨598, 15720, false, 0⟩],
  -- 467 exists ant_man_suit: 0 no, 1 yes
  [⟨599, 9095, false, 0⟩, ⟨600, 10540, false, 1⟩],
  -- 468 exists asgard: 0 no
  [⟨601, 10097, true, 0⟩, ⟨602, 14706, false, 0⟩],
  -- 469 exists avengers: 0 yes, 1 no
  [⟨603, 5095, false, 0⟩, ⟨604, 10950, false, 0⟩, ⟨605, 11008, false, 1⟩, ⟨606, 16022, false, 1⟩, ⟨607, 16097, false, 1⟩, ⟨608, 16310, false, 1⟩, ⟨609, 16335, false, 1⟩],
  -- 470 exists avengers@raimi: 0 no
  [⟨610, 13798, false, 0⟩],
  -- 471 exists avengers_compound: 0 no
  [⟨611, 12271, true, 0⟩],
  -- 472 exists avengers_initiative: 0 yes, 1 no
  [⟨612, 1099, false, 0⟩, ⟨613, 5001, false, 1⟩, ⟨614, 5008, true, 0⟩],
  -- 473 exists battleworld: 0 yes
  [⟨615, 18097, true, 0⟩],
  -- 474 exists bifrost: 0 no, 1 yes
  [⟨616, 4099, false, 0⟩, ⟨617, 5028, false, 0⟩, ⟨618, 5950, true, 1⟩],
  -- 475 exists black_panther_mantle: 0 no
  [⟨619, 14502, false, 0⟩],
  -- 476 exists book_of_vishanti: 0 yes, 1 no
  [⟨620, 14016, false, 0⟩, ⟨621, 14070, true, 1⟩],
  -- 477 exists bruce_banner:hulk_inhibitor: 0 no
  [⟨622, 17066, true, 0⟩],
  -- 478 exists cap_shield_prototype: 0 yes
  [⟨623, 9586, false, 0⟩],
  -- 479 exists celestial_island: 0 yes
  [⟨624, 13550, false, 0⟩],
  -- 480 exists chitauri_fleet: 0 no
  [⟨625, 5089, true, 0⟩],
  -- 481 exists council_of_kangs: 0 yes
  [⟨626, 15098, false, 0⟩],
  -- 482 exists counter_earth: 0 no
  [⟨627, 15260, true, 0⟩],
  -- 483 exists damage_control: 0 yes
  [⟨628, 5099, true, 0⟩],
  -- 484 exists dark_elves: 0 no
  [⟨629, 6038, false, 0⟩],
  -- 485 exists darkhold: 0 no
  [⟨630, 14045, true, 0⟩, ⟨631, 14088, true, 0⟩],
  -- 486 exists destroyer: 0 no
  [⟨632, 4077, true, 0⟩],
  -- 487 exists deviants: 0 no
  [⟨633, -487000, false, 0⟩],
  -- 488 exists earth_10005: 0 yes, 1 no
  [⟨634, 15720, false, 0⟩, ⟨635, 15796, true, 0⟩, ⟨636, 18058, true, 1⟩],
  -- 489 exists earth_1127: 0 no
  [⟨637, 18004, true, 0⟩],
  -- 490 exists earth_1438: 0 no
  [⟨638, 18001, true, 0⟩],
  -- 491 exists earth_616: 0 no
  [⟨639, 18096, true, 0⟩],
  -- 492 exists earth_828: 0 no
  [⟨640, 18096, true, 0⟩],
  -- 493 exists earth_828:armies: 0 no
  [⟨641, 16504, false, 0⟩],
  -- 494 exists earth_828:native_steve_or_peggy: 0 no
  [⟨642, 12299, false, 0⟩],
  -- 495 exists earth_judgment: 0 yes
  [⟨643, 13595, false, 0⟩],
  -- 496 exists ebony_blade: 0 yes
  [⟨644, 13570, false, 0⟩],
  -- 497 exists eclector: 0 no
  [⟨645, 7655, true, 0⟩],
  -- 498 exists egos_planet: 0 no
  [⟨646, 7692, true, 0⟩],
  -- 499 exists elementals: 0 no
  [⟨647, 12860, false, 0⟩],
  -- 500 exists exo_7_falcon_wings: 0 no
  [⟨648, 7084, true, 0⟩],
  -- 501 exists extremis: 0 yes
  [⟨649, -9000, false, 0⟩],
  -- 502 exists fantastic_four@828: 0 yes
  [⟨650, 16502, false, 0⟩],
  -- 503 exists future_foundation@828: 0 yes
  [⟨651, 16504, true, 0⟩],
  -- 504 exists hala_sun: 0 yes
  [⟨652, 15591, true, 0⟩],
  -- 505 exists heart_shaped_herb: 0 no, 1 yes
  [⟨653, 9479, true, 0⟩, ⟨654, 9480, false, 0⟩, ⟨655, 14580, true, 1⟩],
  -- 506 exists hong_kong_sanctum: 0 no, 1 yes
  [⟨656, 9682, true, 0⟩, ⟨657, 9685, true, 1⟩],
  -- 507 exists hydra: 0 no, 1 yes
  [⟨658, -63000, false, 0⟩, ⟨659, -60000, false, 1⟩, ⟨660, -13000, false, 1⟩, ⟨661, 8579, false, 1⟩],
  -- 508 exists iron_legion_2012_suits: 0 yes, 1 no
  [⟨662, 5583, false, 0⟩, ⟨663, 5596, true, 1⟩],
  -- 509 exists iron_man_suits: 0 no
  [⟨664, 5590, false, 0⟩],
  -- 510 exists jarvis: 0 yes, 1 no
  [⟨665, 5590, false, 0⟩, ⟨666, 8028, false, 1⟩, ⟨667, 8076, false, 1⟩],
  -- 511 exists kang_time_ship_core: 0 no
  [⟨668, -9000, false, 0⟩],
  -- 512 exists khan_house: 0 no
  [⟨669, 15515, true, 0⟩],
  -- 513 exists knowhere: 0 yes
  [⟨670, 15202, false, 0⟩],
  -- 514 exists kof_kol_spell_used_before: 0 yes
  [⟨671, 13823, false, 0⟩],
  -- 515 exists kree_sleeper_cells: 0 yes
  [⟨672, 12884, false, 0⟩],
  -- 516 exists london_sanctum: 0 no
  [⟨673, 9651, true, 0⟩],
  -- 517 exists macchina_di_kadavus: 0 no
  [⟨674, 13888, true, 0⟩],
  -- 518 exists mark_1: 0 no
  [⟨675, 1026, true, 0⟩],
  -- 519 exists mark_42: 0 yes, 1 no
  [⟨676, 5507, true, 0⟩, ⟨677, 5594, true, 1⟩],
  -- 520 exists milano: 0 yes
  [⟨678, 7596, true, 0⟩],
  -- 521 exists mind_stone: 0 no
  [⟨679, 12008, true, 0⟩],
  -- 522 exists mjolnir: 0 no, 1 yes
  [⟨680, 10016, true, 0⟩, ⟨681, 14717, true, 1⟩],
  -- 523 exists necrosword: 0 no
  [⟨682, 14790, true, 0⟩],
  -- 524 exists new_york_portal: 0 no
  [⟨683, 5090, true, 0⟩],
  -- 525 exists north_institute: 0 no
  [⟨684, -13000, false, 0⟩],
  -- 526 exists novi_grad_sokovia: 0 no
  [⟨685, 8090, true, 0⟩],
  -- 527 exists olympia: 0 no
  [⟨686, -7008000, false, 0⟩],
  -- 528 exists oscorp: 0 no
  [⟨687, 13798, false, 0⟩],
  -- 529 exists peter_quill_walkman: 0 no
  [⟨688, 7690, true, 0⟩],
  -- 530 exists power_stone: 0 no
  [⟨689, 12008, true, 0⟩],
  -- 531 exists project_pegasus: 0 yes
  [⟨690, -12964, false, 0⟩],
  -- 532 exists pym_tech_building: 0 no
  [⟨691, 8575, true, 0⟩],
  -- 533 exists quantum_realm:inhabited: 0 yes
  [⟨692, 15020, false, 0⟩],
  -- 534 exists quantum_tunnel: 0 yes
  [⟨693, 10512, false, 0⟩],
  -- 535 exists rainbow_bridge: 0 no
  [⟨694, 4092, true, 0⟩],
  -- 536 exists reality_stone: 0 no
  [⟨695, 12008, true, 0⟩],
  -- 537 exists red_room: 0 yes, 1 no
  [⟨696, 9235, false, 0⟩, ⟨697, 9285, true, 1⟩],
  -- 538 exists saber_station: 0 yes
  [⟨698, 15502, false, 0⟩],
  -- 539 exists shield: 0 yes, 1 no
  [⟨699, 1096, false, 0⟩, ⟨700, 7088, true, 1⟩, ⟨701, 7090, false, 1⟩, ⟨702, 8080, false, 0⟩],
  -- 540 exists shield_files_public: 0 yes
  [⟨703, 7089, true, 0⟩],
  -- 541 exists sorcerer_supreme: 0 no
  [⟨704, 9695, false, 0⟩],
  -- 542 exists soul_stone: 0 no
  [⟨705, 12008, true, 0⟩],
  -- 543 exists space_time_tear: 0 no
  [⟨706, 15588, true, 0⟩],
  -- 544 exists stark_industries:weapons_manufacturing: 0 no
  [⟨707, 1032, true, 0⟩],
  -- 545 exists stark_industries_large_arc_reactor: 0 no
  [⟨708, 1090, true, 0⟩],
  -- 546 exists stark_malibu_mansion: 0 no
  [⟨709, 5535, true, 0⟩],
  -- 547 exists steve_rogers_married_life_universe: 0 no
  [⟨710, 12299, true, 0⟩],
  -- 548 exists stormbreaker: 0 yes
  [⟨711, 11068, true, 0⟩],
  -- 549 exists super_soldier_formula: 0 no
  [⟨712, -64548, true, 0⟩],
  -- 550 exists super_soldier_program: 0 no
  [⟨713, 3098, false, 0⟩],
  -- 551 exists supreme_intelligence: 0 no
  [⟨714, -12500, false, 0⟩],
  -- 552 exists talokan: 0 yes
  [⟨715, -437000, false, 0⟩],
  -- 553 exists tarnax_colony: 0 no
  [⟨716, 15528, true, 0⟩],
  -- 554 exists teleport_bridges@828: 0 no
  [⟨717, 16570, true, 0⟩],
  -- 555 exists temporal_loom@tva: 0 no
  [⟨718, 14832, true, 0⟩, ⟨719, 14880, true, 0⟩],
  -- 556 exists ten_rings: 0 yes
  [⟨720, 1015, false, 0⟩, ⟨721, 8570, false, 0⟩],
  -- 557 exists ten_rings_beacon: 0 yes
  [⟨722, 13095, false, 0⟩],
  -- 558 exists ten_rings_known_alien_tech: 0 no
  [⟨723, 13095, false, 0⟩],
  -- 559 exists ten_rings_vibranium: 0 no
  [⟨724, 13095, false, 0⟩],
  -- 560 exists tesseract: 0 no
  [⟨725, 11002, false, 0⟩, ⟨726, 11004, true, 0⟩, ⟨727, 12008, true, 0⟩],
  -- 561 exists tiamut_statue: 0 yes
  [⟨728, 13586, false, 0⟩],
  -- 562 exists time_ripper: 0 no
  [⟨729, 15794, true, 0⟩],
  -- 563 exists time_stone: 0 no
  [⟨730, 12008, true, 0⟩],
  -- 564 exists tva: 0 no
  [⟨731, 18032, false, 0⟩],
  -- 565 exists tva_pruning_policy: 0 no
  [⟨732, 15721, false, 0⟩],
  -- 566 exists ultron: 0 no
  [⟨733, 8094, true, 0⟩],
  -- 567 exists us_army_super_soldier_program: 0 yes
  [⟨734, -65000, false, 0⟩],
  -- 568 exists vibranium_left_in_wakanda_after_klaue_theft: 0 no, 1 yes
  [⟨735, -15999, false, 0⟩, ⟨736, -15999, false, 1⟩],
  -- 569 exists vibranium_outside_wakanda: 0 no, 1 yes
  [⟨737, 14516, false, 0⟩, ⟨738, 14522, false, 1⟩],
  -- 570 exists wakanda_talokan_peace: 0 yes
  [⟨739, 18022, false, 0⟩],
  -- 571 exists wall_crawling_hero_active: 0 yes
  [⟨740, 8598, false, 0⟩],
  -- 572 exists wanda_children_main_universe: 0 no
  [⟨741, 14020, false, 0⟩],
  -- 573 exists washington_monument: 0 yes
  [⟨742, 9558, false, 0⟩],
  -- 574 exists white_house: 0 no
  [⟨743, 16088, true, 0⟩],
  -- 575 exists xandar: 0 no
  [⟨744, 11000, false, 0⟩],
  -- 576 exists xu_wenwu_wearing_rings: 0 no
  [⟨745, -1100, false, 0⟩],
  -- 577 exists yellowjacket_suit: 0 no
  [⟨746, 8590, true, 0⟩],
  -- 578 exists zen_whoberi: 0 yes
  [⟨747, 11047, false, 0⟩],
  -- 579 exists zenn_la@828: 0 yes
  [⟨748, 16571, false, 0⟩],
  -- 580 first black_panther: 0 bashenga
  [⟨749, -1000000, false, 0⟩],
  -- 581 first eternal_death: 0 ajak
  [⟨750, 13520, false, 0⟩],
  -- 582 first first_ant_man: 0 hank_pym
  [⟨751, 8512, false, 0⟩],
  -- 583 first first_escape_from_cassandra: 0 deadpool_and_wolverine
  [⟨752, 15760, false, 0⟩],
  -- 584 first first_hero_fury_found: 0 carol_danvers
  [⟨753, -12904, false, 0⟩],
  -- 585 first first_soviet_super_soldier: 0 alexei_shostakov
  [⟨754, 9245, false, 0⟩],
  -- 586 first first_super_soldier: 0 steve_rogers, 1 johann_schmidt
  [⟨755, -64560, false, 0⟩, ⟨756, -64200, false, 1⟩, ⟨757, 7015, false, 0⟩],
  -- 587 first first_superhero: 0 steve_rogers
  [⟨758, -64550, false, 0⟩],
  -- 588 first first_surface_person_in_talokan: 0 shuri
  [⟨759, 14555, false, 0⟩],
  -- 589 first great_power_line: 0 may_parker
  [⟨760, 13858, false, 0⟩],
  -- 590 first kings_to_visit_jabari: 0 tchalla
  [⟨761, 9478, false, 0⟩],
  -- 591 first odin:firstborn: 0 thor, 1 hela
  [⟨762, 4003, false, 0⟩, ⟨763, 10013, false, 1⟩],
  -- 592 first rarest_metal_on_earth: 0 vibranium
  [⟨764, -64000, false, 0⟩],
  -- 593 first return_from_quantum_realm: 0 scott_lang
  [⟨765, 8592, false, 0⟩],
  -- 594 first shield_acronym_in_use: 0 1995_or_earlier
  [⟨766, -12985, false, 0⟩],
  -- 595 first sorcerer_supreme: 0 agamotto
  [⟨767, 9650, false, 0⟩],
  -- 596 first strongest_metal: 0 adamantium
  [⟨768, 16025, false, 0⟩],
  -- 597 first ten_rings_felt_at_kamar_taj: 0 xu_shang_chi
  [⟨769, 13095, false, 0⟩],
  -- 598 first thanos_favorite_daughter: 0 gamora
  [⟨770, 7531, false, 0⟩],
  -- 599 first thor_first_visit_to_earth: 0 new_mexico_2011
  [⟨771, 4030, false, 0⟩],
  -- 600 first wakanda_shares_with_outside_world: 0 tchalla
  [⟨772, 9496, false, 0⟩],
  -- 601 first world_saw_hulk: 0 johannesburg_2015
  [⟨773, 8052, false, 0⟩],
  -- 602 free adrian_toomes: 0 no
  [⟨774, 9592, true, 0⟩],
  -- 603 free alexei_shostakov: 0 yes
  [⟨775, 9245, true, 0⟩],
  -- 604 free antonia_dreykov: 0 yes
  [⟨776, 9292, true, 0⟩],
  -- 605 free arnim_zola: 0 no
  [⟨777, -62900, true, 0⟩],
  -- 606 free bill_metzger: 0 yes
  [⟨778, 17095, false, 0⟩],
  -- 607 free bruce_banner: 0 yes, 1 no
  [⟨779, 3092, false, 0⟩, ⟨780, 17072, true, 1⟩, ⟨781, 17099, false, 1⟩, ⟨782, 17900, true, 1⟩],
  -- 608 free bucky_barnes: 0 yes
  [⟨783, -64150, true, 0⟩, ⟨784, 7093, true, 0⟩],
  -- 609 free carol_danvers: 0 no
  [⟨785, 17099, false, 0⟩],
  -- 610 free clint_barton: 0 no, 1 yes
  [⟨786, 9080, true, 0⟩, ⟨787, 9099, true, 1⟩, ⟨788, 9202, false, 0⟩, ⟨789, 11037, false, 0⟩, ⟨790, 12000, false, 0⟩],
  -- 611 free clint_barton:own_mind: 0 no, 1 yes
  [⟨791, 5005, true, 0⟩, ⟨792, 5055, true, 1⟩],
  -- 612 free dweller_in_darkness: 0 yes
  [⟨793, 13072, true, 0⟩],
  -- 613 free erik_selvig:own_mind: 0 no, 1 yes
  [⟨794, 5005, true, 0⟩, ⟨795, 5080, true, 1⟩],
  -- 614 free everett_ross: 0 no, 1 yes
  [⟨796, 14575, true, 0⟩, ⟨797, 14597, true, 1⟩],
  -- 615 free franklin_richards@828: 0 no
  [⟨798, 18075, false, 0⟩],
  -- 616 free gamora: 0 no
  [⟨799, 7551, false, 0⟩],
  -- 617 free hank_pym: 0 no
  [⟨800, 10500, false, 0⟩],
  -- 618 free hela: 0 yes
  [⟨801, 10015, true, 0⟩],
  -- 619 free helen_cho:loki_scepter_control: 0 no
  [⟨802, 8050, true, 0⟩],
  -- 620 free helmut_zemo: 0 no
  [⟨803, 9096, true, 0⟩],
  -- 621 free high_evolutionary: 0 no
  [⟨804, 15285, true, 0⟩],
  -- 622 free isaiah_bradley: 0 no, 1 yes
  [⟨805, 16030, true, 0⟩, ⟨806, 16093, true, 1⟩],
  -- 623 free ivan_vanko: 0 no, 1 yes
  [⟨807, 2035, true, 0⟩, ⟨808, 2040, true, 1⟩],
  -- 624 free justin_hammer: 0 no
  [⟨809, 2085, true, 0⟩],
  -- 625 free kevin_bacon: 0 no
  [⟨810, 14990, false, 0⟩],
  -- 626 free loki: 0 yes, 1 no
  [⟨811, 5061, true, 0⟩, ⟨812, 5097, true, 1⟩, ⟨813, 5099, true, 1⟩],
  -- 627 free monica_rambeau: 0 no
  [⟨814, 17000, false, 0⟩],
  -- 628 free mr_paradox@tva: 0 no
  [⟨815, 15797, true, 0⟩],
  -- 629 free natasha_romanoff: 0 yes
  [⟨816, 9078, false, 0⟩],
  -- 630 free natasha_romanoff:dreykov_pheromone_lock: 0 yes
  [⟨817, 9285, true, 0⟩],
  -- 631 free nebula: 0 no
  [⟨818, 7606, true, 0⟩],
  -- 632 free peter_parker: 0 no
  [⟨819, 18075, false, 0⟩],
  -- 633 free raft_detained_avengers: 0 no
  [⟨820, 9297, false, 0⟩],
  -- 634 free samuel_sterns: 0 no
  [⟨821, 3099, false, 0⟩],
  -- 635 free scott_lang: 0 yes, 1 no
  [⟨822, 8505, true, 0⟩, ⟨823, 10500, false, 1⟩, ⟨824, 10595, true, 0⟩, ⟨825, 11037, false, 1⟩],
  -- 636 free sersi: 0 no
  [⟨826, 13595, true, 0⟩],
  -- 637 free steve_rogers: 0 yes
  [⟨827, 9202, false, 0⟩, ⟨828, 10900, false, 0⟩],
  -- 638 free trevor_slattery: 0 no
  [⟨829, 5597, true, 0⟩, ⟨830, 6500, false, 0⟩],
  -- 639 free vienna_bombing_suspect: 0 no
  [⟨831, 9402, false, 0⟩],
  -- 640 free wanda_maximoff: 0 no
  [⟨832, 14099, true, 0⟩],
  -- 641 free yelena_belova: 0 yes
  [⟨833, 9208, true, 0⟩],
  -- 642 holder aether: 0 jane_foster, 1 malekith, 2 taneleer_tivan
  [⟨834, 6018, true, 0⟩, ⟨835, 6068, true, 1⟩, ⟨836, 6098, true, 2⟩],
  -- 643 holder anulax_batteries: 0 rocket
  [⟨837, 7606, true, 0⟩],
  -- 644 holder avengers_tower: 0 unknown_buyer, 1 tony_stark, 2 valentina_de_fontaine
  [⟨838, 9517, false, 0⟩, ⟨839, 10950, false, 1⟩, ⟨840, 16360, false, 2⟩],
  -- 645 holder bruce_banner:hulk_inhibitor: 0 bruce_banner
  [⟨841, 17039, false, 0⟩],
  -- 646 holder cagliostro_ritual_pages: 0 kaecilius
  [⟨842, 9601, true, 0⟩],
  -- 647 holder cap_shield: 0 steve_rogers, 1 peter_parker, 2 tony_stark, 3 sam_wilson
  [⟨843, -64000, true, 0⟩, ⟨844, 9069, false, 1⟩, ⟨845, 9095, true, 2⟩, ⟨846, 12228, true, 0⟩, ⟨847, 12299, true, 3⟩, ⟨848, 12299, false, 3⟩, ⟨849, 16397, false, 3⟩, ⟨850, 18018, false, 3⟩],
  -- 648 holder casket_of_ancient_winters: 0 odin
  [⟨851, -1043000, true, 0⟩],
  -- 649 holder cloak_of_levitation: 0 stephen_strange
  [⟨852, 9660, true, 0⟩],
  -- 650 holder cross_pym_particle: 0 mitchell_carson
  [⟨853, 8574, true, 0⟩],
  -- 651 holder darkhold: 0 wanda_maximoff
  [⟨854, 14020, false, 0⟩],
  -- 652 holder edith: 0 peter_parker, 1 quentin_beck
  [⟨855, 12840, true, 0⟩, ⟨856, 12855, true, 1⟩, ⟨857, 12890, true, 0⟩],
  -- 653 holder engagement_ring_for_pepper: 0 happy_hogan
  [⟨858, 1099, false, 0⟩],
  -- 654 holder golden_daggers_club: 0 xu_xialing
  [⟨859, 13035, false, 0⟩],
  -- 655 holder heart_shaped_herb: 0 nakia
  [⟨860, 9475, true, 0⟩],
  -- 656 holder hope_van_dyne:wasp_suit: 0 hope_van_dyne
  [⟨861, 8596, true, 0⟩],
  -- 657 holder hulk_blood_samples: 0 samuel_sterns
  [⟨862, 3068, false, 0⟩],
  -- 658 holder hulkbuster_armor: 0 tony_stark
  [⟨863, 9586, false, 0⟩],
  -- 659 holder infinity_gauntlet: 0 thanos
  [⟨864, 8099, true, 0⟩],
  -- 660 holder iridium: 0 clint_barton
  [⟨865, 5025, true, 0⟩],
  -- 661 holder loki_scepter: 0 loki, 1 wolfgang_von_strucker, 2 avengers
  [⟨866, 5002, true, 0⟩, ⟨867, 7099, false, 1⟩, ⟨868, 8001, false, 1⟩, ⟨869, 8006, true, 2⟩],
  -- 662 holder mark_1: 0 obadiah_stane
  [⟨870, 1070, true, 0⟩],
  -- 663 holder mark_1_arc_reactor: 0 pepper_potts, 1 tony_stark
  [⟨871, 1040, false, 0⟩, ⟨872, 1080, true, 1⟩],
  -- 664 holder mark_2: 0 james_rhodes
  [⟨873, 2050, true, 0⟩],
  -- 665 holder megingjord: 0 tony_stark
  [⟨874, 9586, false, 0⟩],
  -- 666 holder mind_stone: 0 vision, 1 thanos
  [⟨875, 8063, true, 0⟩, ⟨876, 11089, true, 1⟩],
  -- 667 holder mind_stone@2012: 0 steve_rogers
  [⟨877, 12253, true, 0⟩],
  -- 668 holder mjolnir: 0 thor, 1 hela, 2 jane_foster, 3 steve_rogers
  [⟨878, 4003, false, 0⟩, ⟨879, 4075, true, 0⟩, ⟨880, 10020, false, 1⟩, ⟨881, 14717, true, 2⟩, ⟨882, 14796, true, 0⟩, ⟨883, 18018, true, 3⟩],
  -- 669 holder mjolnir@2013: 0 thor, 1 steve_rogers
  [⟨884, 12258, true, 0⟩, ⟨885, 12296, false, 1⟩],
  -- 670 holder natasha_romanoff_vest: 0 natasha_romanoff
  [⟨886, 9294, true, 0⟩],
  -- 671 holder necrosword: 0 gorr
  [⟨887, 14701, true, 0⟩],
  -- 672 holder power_stone: 0 peter_quill, 1 ronan, 2 thanos
  [⟨888, 7510, true, 0⟩, ⟨889, 7560, true, 1⟩, ⟨890, 11001, false, 2⟩],
  -- 673 holder power_stone@2014: 0 james_rhodes
  [⟨891, 12262, true, 0⟩],
  -- 674 holder pym_particle_formula_shared: 0 hank_pym
  [⟨892, -19000, false, 0⟩],
  -- 675 holder pym_van_dyne_company: 0 hope_van_dyne
  [⟨893, 15005, false, 0⟩],
  -- 676 holder quantum_band_2: 0 kamala_khan
  [⟨894, 15540, false, 0⟩],
  -- 677 holder reality_stone: 0 taneleer_tivan, 1 thanos
  [⟨895, 11017, false, 0⟩, ⟨896, 11032, true, 1⟩],
  -- 678 holder reality_stone@2013: 0 rocket
  [⟨897, 12258, true, 0⟩],
  -- 679 holder red_dust: 0 yelena_belova
  [⟨898, 9294, true, 0⟩],
  -- 680 holder shocker_gauntlet: 0 herman_schultz
  [⟨899, 9535, true, 0⟩],
  -- 681 holder sling_ring@void: 0 cassandra_nova@void
  [⟨900, 15775, false, 0⟩],
  -- 682 holder soul_stone: 0 thanos
  [⟨901, 11061, true, 0⟩],
  -- 683 holder soul_stone@2014: 0 clint_barton
  [⟨902, 12264, true, 0⟩],
  -- 684 holder spider_man_suit: 0 tony_stark, 1 peter_parker
  [⟨903, 9574, true, 0⟩, ⟨904, 9597, true, 1⟩],
  -- 685 holder steve_rogers:captain_america_uniform_1940s: 0 steve_rogers
  [⟨905, 7068, true, 0⟩],
  -- 686 holder stolen_wakandan_vibranium: 0 ulysses_klaue
  [⟨906, -16000, false, 0⟩],
  -- 687 holder stormbreaker: 0 thor, 1 gorr, 2 gorr_daughter
  [⟨907, 14708, false, 0⟩, ⟨908, 14775, true, 1⟩, ⟨909, 14796, true, 2⟩],
  -- 688 holder ten_rings: 0 xu_wenwu, 1 xu_shang_chi
  [⟨910, -1000000, true, 0⟩, ⟨911, 13076, true, 1⟩],
  -- 689 holder tesseract: 0 johann_schmidt, 1 howard_stark, 2 mar_vell, 3 goose, 4 nick_fury, 5 shield, 6 loki, 7 thor, 8 thanos
  [⟨912, -65790, true, 0⟩, ⟨913, -62800, true, 1⟩, ⟨914, -62500, false, 1⟩, ⟨915, -19000, false, 2⟩, ⟨916, -12918, true, 3⟩, ⟨917, -12902, true, 4⟩, ⟨918, 4099, false, 4⟩, ⟨919, 5001, false, 5⟩, ⟨920, 5005, true, 6⟩, ⟨921, 5097, true, 7⟩, ⟨922, 11003, false, 6⟩, ⟨923, 11004, true, 8⟩],
  -- 690 holder tesseract@1970: 0 tony_stark
  [⟨924, 12260, true, 0⟩],
  -- 691 holder tesseract@2012: 0 loki@2012
  [⟨925, 5095, true, 0⟩],
  -- 692 holder thunderbolt: 0 valkyrie
  [⟨926, 14758, true, 0⟩],
  -- 693 holder time_stone: 0 stephen_strange, 1 thanos, 2 none
  [⟨927, 9648, true, 0⟩, ⟨928, 11009, false, 0⟩, ⟨929, 11080, true, 1⟩, ⟨930, 11080, false, 1⟩, ⟨931, 13821, false, 2⟩],
  -- 694 holder time_stone@2012: 0 ancient_one, 1 bruce_banner
  [⟨932, 5080, false, 0⟩, ⟨933, 12250, true, 1⟩],
  -- 695 holder tony_stark:iron_man_armor: 0 tony_stark
  [⟨934, 8038, false, 0⟩],
  -- 696 holder wakanda_vibranium_artifact: 0 erik_killmonger
  [⟨935, 9424, true, 0⟩],
  -- 697 holder winter_soldier_trigger_book: 0 helmut_zemo
  [⟨936, 9021, true, 0⟩],
  -- 698 holder world_heart: 0 victor_von_doom@828
  [⟨937, 18001, false, 0⟩],
  -- 699 holder yaka_arrow: 0 kraglin
  [⟨938, 7697, true, 0⟩],
  -- 700 holder zune: 0 peter_quill, 1 rocket
  [⟨939, 7696, true, 0⟩, ⟨940, 15292, true, 1⟩],
  -- 701 knows adrian_toomes:peter_parker_is_spider_man: 0 yes
  [⟨941, 9580, true, 0⟩, ⟨942, 9599, false, 0⟩],
  -- 702 knows ancient_one:events_after_her_death: 0 no
  [⟨943, 9678, false, 0⟩],
  -- 703 knows ancient_one:strange_future: 0 no
  [⟨944, 9678, false, 0⟩],
  -- 704 knows asgard:chitauri_exist: 0 no
  [⟨945, 5033, false, 0⟩],
  -- 705 knows avengers:barton_family: 0 yes
  [⟨946, 8048, true, 0⟩],
  -- 706 knows avengers:multiverse_contact: 0 yes
  [⟨947, 15098, false, 0⟩],
  -- 707 knows avengers:shield_phase_2: 0 yes
  [⟨948, 5045, true, 0⟩],
  -- 708 knows ayesha:rocket_is_89p13: 0 yes
  [⟨949, 7600, false, 0⟩],
  -- 709 knows betty_ross:thaddeus_ross_reconciled: 0 no, 1 yes
  [⟨950, 16001, false, 0⟩, ⟨951, 16094, true, 1⟩],
  -- 710 knows bruce_banner:experiment_was_super_soldier_program: 0 no, 1 yes
  [⟨952, -3000, false, 0⟩, ⟨953, -3000, false, 1⟩],
  -- 711 knows bruce_banner:peter_parker_is_spider_man: 0 yes
  [⟨954, 17068, true, 0⟩],
  -- 712 knows bruce_banner:ten_rings_over_thousand_years_old: 0 yes
  [⟨955, 13095, false, 0⟩],
  -- 713 knows bruce_banner:tony_stark_killian_story: 0 no
  [⟨956, 5599, false, 0⟩],
  -- 714 knows bucky_barnes:sam_wilson_dispute: 0 yes
  [⟨957, 16397, false, 0⟩],
  -- 715 knows carol_danvers:lawson_is_mar_vell: 0 yes
  [⟨958, -12972, false, 0⟩],
  -- 716 knows carol_danvers:monica_rambeau_powers: 0 no
  [⟨959, 15508, false, 0⟩],
  -- 717 knows carol_danvers:monica_rambeau_promise: 0 yes
  [⟨960, -12990, false, 0⟩],
  -- 718 knows cassie_lang:father_is_ant_man: 0 yes
  [⟨961, 8589, true, 0⟩, ⟨962, 10570, false, 0⟩],
  -- 719 knows clint_barton:budapest_bombing: 0 yes
  [⟨963, 2, false, 0⟩],
  -- 720 knows dane_whitman:doctor_strange_public: 0 yes
  [⟨964, 13515, false, 0⟩],
  -- 721 knows dane_whitman:snap_reversed: 0 yes
  [⟨965, 13502, false, 0⟩],
  -- 722 knows drax:thanos_behind_family_deaths: 0 yes
  [⟨966, 7596, false, 0⟩],
  -- 723 knows ego:own_origin: 0 no
  [⟨967, 7635, false, 0⟩],
  -- 724 knows everett_ross:healed_by_shuri: 0 yes
  [⟨968, 9450, false, 0⟩],
  -- 725 knows everett_ross:tchalla_is_black_panther: 0 yes
  [⟨969, 9012, false, 0⟩],
  -- 726 knows everett_ross:wakanda_has_vibranium: 0 yes
  [⟨970, 9449, true, 0⟩],
  -- 727 knows every_world:avengers_exist: 0 yes
  [⟨971, 5097, false, 0⟩],
  -- 728 knows frank_castle:peter_parker_face: 0 yes
  [⟨972, 17093, true, 0⟩],
  -- 729 knows franklin_richards@828:powers_known: 0 yes
  [⟨973, 16596, false, 0⟩],
  -- 730 knows gamora:infinity_stone_in_orb: 0 no
  [⟨974, 7543, false, 0⟩],
  -- 731 knows gamora:soul_stone_map: 0 yes
  [⟨975, 11048, false, 0⟩],
  -- 732 knows guardians:rocket_origin: 0 no
  [⟨976, 15235, false, 0⟩],
  -- 733 knows hank_pym:alive_janet_possible: 0 no
  [⟨977, 8594, false, 0⟩],
  -- 734 knows hank_pym:hope_lost_company_vote: 0 yes
  [⟨978, 8542, false, 0⟩],
  -- 735 knows hank_pym:janet_alive: 0 no
  [⟨979, -21000, false, 0⟩],
  -- 736 knows hank_pym:quantum_realm: 0 no
  [⟨980, 8560, false, 0⟩],
  -- 737 knows hank_pym_ants:lived_thousands_of_years: 0 yes
  [⟨981, 15070, false, 0⟩],
  -- 738 knows happy_hogan:peter_parker_is_spider_man: 0 yes
  [⟨982, 9508, false, 0⟩],
  -- 739 knows he_who_remains_variants:tva: 0 no
  [⟨983, 14891, false, 0⟩],
  -- 740 knows hope_van_dyne:germany_plan: 0 no
  [⟨984, 10510, false, 0⟩],
  -- 741 knows hope_van_dyne:janet_quantum_secrets: 0 no
  [⟨985, 15010, false, 0⟩],
  -- 742 knows hope_van_dyne:mothers_true_fate: 0 no, 1 yes
  [⟨986, 8551, false, 0⟩, ⟨987, 8559, true, 1⟩],
  -- 743 knows howard_stark:location_of_steve_body: 0 no
  [⟨988, -62800, false, 0⟩],
  -- 744 knows howard_stark:wakanda_vibranium_all_taken: 0 yes
  [⟨989, 8038, false, 0⟩],
  -- 745 knows ikaris:emergence: 0 yes
  [⟨990, 13490, false, 0⟩],
  -- 746 knows isaiah_bradley:prison_30_years: 0 yes
  [⟨991, 16013, false, 0⟩],
  -- 747 knows j_jonah_jameson:peter_parker_is_spider_man: 0 no
  [⟨992, 13893, false, 0⟩],
  -- 748 knows james_rhodes:tony_is_iron_man: 0 yes
  [⟨993, 1062, true, 0⟩],
  -- 749 knows james_rogers@828:father_was_captain_america: 0 no
  [⟨994, 18014, false, 0⟩],
  -- 750 knows jane_foster:asgard_visit: 0 yes
  [⟨995, 6031, true, 0⟩],
  -- 751 knows janet_van_dyne:told_family_about_quantum_realm: 0 no
  [⟨996, 15002, false, 0⟩],
  -- 752 knows jean_grey:peter_parker_is_spider_man: 0 yes
  [⟨997, 17045, true, 0⟩],
  -- 753 knows liz_allan:peter_parker_is_spider_man: 0 no
  [⟨998, 9580, false, 0⟩],
  -- 754 knows loki:dreykovs_daughter: 0 yes
  [⟨999, 5048, false, 0⟩],
  -- 755 knows loki:frigga_adopted_him: 0 yes
  [⟨1000, 6042, false, 0⟩],
  -- 756 knows loki:is_frost_giant: 0 yes
  [⟨1001, 4035, true, 0⟩],
  -- 757 knows loki:new_york_motive_rule_earth: 0 yes
  [⟨1002, 6004, false, 0⟩],
  -- 758 knows loki:secret_paths_between_realms: 0 yes
  [⟨1003, 4060, false, 0⟩],
  -- 759 knows loki@tva:centuries_of_study: 0 yes
  [⟨1004, 14855, false, 0⟩],
  -- 760 knows mac_gargan:peter_parker_is_spider_man: 0 no
  [⟨1005, 9599, false, 0⟩],
  -- 761 knows max_dillon@tasm:peter_parker_is_spider_man: 0 no
  [⟨1006, 13850, false, 0⟩],
  -- 762 knows may_parker:peter_parker_is_spider_man: 0 no, 1 yes
  [⟨1007, 9060, false, 0⟩, ⟨1008, 9099, false, 0⟩, ⟨1009, 9518, false, 0⟩, ⟨1010, 9598, true, 1⟩, ⟨1011, 12830, false, 1⟩],
  -- 763 knows mel_gold:battle_of_new_york_witness: 0 yes
  [⟨1012, 16335, false, 0⟩],
  -- 764 knows michelle_jones:peter_parker_face: 0 yes
  [⟨1013, 17052, true, 0⟩],
  -- 765 knows michelle_jones:peter_parker_is_spider_man: 0 no, 1 yes
  [⟨1014, 9595, false, 0⟩, ⟨1015, 12862, true, 1⟩, ⟨1016, 17074, true, 1⟩],
  -- 766 knows mobius@tva:own_timeline: 0 no
  [⟨1017, 14802, false, 0⟩],
  -- 767 knows multiverse:janet_van_dyne_told: 0 yes
  [⟨1018, -10000, false, 0⟩],
  -- 768 knows natasha_romanoff:birth_mother_name: 0 no
  [⟨1019, 9270, false, 0⟩],
  -- 769 knows natasha_romanoff:birth_mother_searched_for_her: 0 yes
  [⟨1020, 9255, true, 0⟩],
  -- 770 knows natasha_romanoff:dreykov_alive: 0 yes, 1 no
  [⟨1021, 9235, true, 0⟩, ⟨1022, 9236, false, 1⟩],
  -- 771 knows natasha_romanoff:hydra_in_shield: 0 no
  [⟨1023, 5092, false, 0⟩],
  -- 772 knows ned_leeds:peter_parker_is_spider_man: 0 yes, 1 no
  [⟨1024, 9518, true, 0⟩, ⟨1025, 11050, false, 0⟩, ⟨1026, 12865, false, 0⟩, ⟨1027, 17006, false, 1⟩],
  -- 773 knows ned_leeds:spider_man_first_name: 0 yes
  [⟨1028, 17080, true, 0⟩],
  -- 774 knows new_avengers:fantastic_four_ship: 0 no
  [⟨1029, 18015, false, 0⟩],
  -- 775 knows nick_fury:aliens_exist: 0 no, 1 yes
  [⟨1030, -12970, false, 0⟩, ⟨1031, -12969, true, 1⟩],
  -- 776 knows nick_fury:barton_family: 0 yes
  [⟨1032, 8048, false, 0⟩],
  -- 777 knows nick_fury:friends_know_of_wife: 0 yes
  [⟨1033, 7029, false, 0⟩],
  -- 778 knows nick_fury:other_superheroes_exist: 0 yes
  [⟨1034, 1099, false, 0⟩],
  -- 779 knows nick_fury:public_believes_alive: 0 no
  [⟨1035, 7095, false, 0⟩],
  -- 780 knows nick_fury:tesseract_location: 0 no
  [⟨1036, -12905, false, 0⟩],
  -- 781 knows odin:malekith_survived: 0 no
  [⟨1037, 6038, false, 0⟩],
  -- 782 knows others_before_tony:peter_parker_is_spider_man: 0 no
  [⟨1038, 9060, false, 0⟩],
  -- 783 knows outside_world:wakanda_technology: 0 no, 1 yes
  [⟨1039, 9403, false, 0⟩, ⟨1040, 9496, true, 1⟩],
  -- 784 knows peggy_carter:husband_saved_by_steve: 0 yes
  [⟨1041, 7017, false, 0⟩],
  -- 785 knows peter_parker:multiverse_exists: 0 no
  [⟨1042, 12833, false, 0⟩],
  -- 786 knows peter_parker:peter_in_space: 0 yes
  [⟨1043, 13856, false, 0⟩],
  -- 787 knows peter_quill:father_identity: 0 no
  [⟨1044, 7595, false, 0⟩, ⟨1045, 7607, false, 0⟩],
  -- 788 knows peter_quill:jason_quill_alive: 0 no
  [⟨1046, 15215, false, 0⟩],
  -- 789 knows public:avengers_exist: 0 yes
  [⟨1047, 5092, true, 0⟩],
  -- 790 knows public:hulk_exists: 0 yes
  [⟨1048, 3050, true, 0⟩],
  -- 791 knows public:peter_parker_is_spider_man: 0 yes
  [⟨1049, 12897, true, 0⟩],
  -- 792 knows public:tony_is_iron_man: 0 yes
  [⟨1050, 1097, true, 0⟩],
  -- 793 knows ramonda:talokan_exists: 0 yes
  [⟨1051, 14516, true, 0⟩],
  -- 794 knows reed_richards@828:parallel_earths: 0 yes
  [⟨1052, 16504, false, 0⟩],
  -- 795 knows reed_richards@828:storm_blame: 0 yes
  [⟨1053, 16502, false, 0⟩],
  -- 796 knows reed_richards@void:the_void: 0 yes
  [⟨1054, 15742, false, 0⟩],
  -- 797 knows rocket:is_a_raccoon: 0 yes
  [⟨1055, 15280, true, 0⟩],
  -- 798 knows rocket:raccoon_identity: 0 no
  [⟨1056, 7519, false, 0⟩],
  -- 799 knows ronan:earth_threat: 0 yes
  [⟨1057, -12915, false, 0⟩],
  -- 800 knows sam_wilson:tony_stark_accords: 0 yes
  [⟨1058, 9045, false, 0⟩],
  -- 801 knows samuel_sterns:other_worlds: 0 yes
  [⟨1059, 16099, false, 0⟩],
  -- 802 knows scott_lang:turned_into_baby: 0 yes
  [⟨1060, 12250, false, 0⟩],
  -- 803 knows sersi:emergence: 0 yes
  [⟨1061, 13550, true, 0⟩],
  -- 804 knows shield:watching_for_banner: 0 yes
  [⟨1062, 3052, false, 0⟩],
  -- 805 knows shuri:tchalla_has_son: 0 yes
  [⟨1063, 14598, true, 0⟩],
  -- 806 knows soo:snap: 0 yes
  [⟨1064, 13005, false, 0⟩],
  -- 807 knows stephen_strange:eye_holds_infinity_stone: 0 yes
  [⟨1065, 9694, true, 0⟩],
  -- 808 knows stephen_strange:hydra_target: 0 yes
  [⟨1066, 7066, false, 0⟩],
  -- 809 knows stephen_strange:incursion_culprit: 0 yes
  [⟨1067, 17099, false, 0⟩],
  -- 810 knows stephen_strange:multiverse_exists: 0 yes, 1 no
  [⟨1068, 9625, true, 0⟩, ⟨1069, 13835, false, 1⟩],
  -- 811 knows stephen_strange:odin_location: 0 yes, 1 no
  [⟨1070, 10010, false, 0⟩, ⟨1071, 10011, false, 1⟩],
  -- 812 knows stephen_strange:snap_no_other_way: 0 yes
  [⟨1072, 11095, false, 0⟩],
  -- 813 knows steve_rogers:bucky_killed_howard_stark: 0 no
  [⟨1073, 9088, false, 0⟩],
  -- 814 knows steve_rogers:how_to_dance: 0 no
  [⟨1074, -62850, false, 0⟩],
  -- 815 knows steve_rogers:hydra_inside_shield: 0 yes
  [⟨1075, 7048, true, 0⟩],
  -- 816 knows steve_rogers:hydra_killed_howard_stark: 0 yes
  [⟨1076, 7049, true, 0⟩, ⟨1077, 9088, false, 0⟩],
  -- 817 knows steve_rogers:scott_lang_beat_sam: 0 no
  [⟨1078, 8565, false, 0⟩],
  -- 818 knows steve_rogers:sharon_carter_is_peggys_niece: 0 yes
  [⟨1079, 9025, true, 0⟩],
  -- 819 knows steve_rogers:winter_soldier_is_bucky: 0 yes
  [⟨1080, 7056, true, 0⟩],
  -- 820 knows steve_rogers@2012:bucky_alive: 0 yes
  [⟨1081, 5092, true, 0⟩],
  -- 821 knows sue_storm@828:pregnancy: 0 yes
  [⟨1082, 16501, true, 0⟩],
  -- 822 knows sue_storm@828:victor_von_doom@828_visit: 0 yes
  [⟨1083, 16599, true, 0⟩],
  -- 823 knows tchalla:tchaka_killed_njobu: 0 yes
  [⟨1084, 9430, true, 0⟩],
  -- 824 knows thaddeus_ross:bruce_banner_location: 0 no
  [⟨1085, 9018, false, 0⟩],
  -- 825 knows thaddeus_ross:thor_location: 0 no
  [⟨1086, 9018, false, 0⟩],
  -- 826 knows thanos:earth_heroes: 0 yes
  [⟨1087, 5098, true, 0⟩],
  -- 827 knows thanos:power_stone_with_ronan: 0 yes
  [⟨1088, 7569, true, 0⟩],
  -- 828 knows thor:asgard_destruction_prophecy: 0 yes
  [⟨1089, 8036, true, 0⟩],
  -- 829 knows thor:hela_exists: 0 yes
  [⟨1090, 10013, true, 0⟩],
  -- 830 knows thor:infinity_stones: 0 yes
  [⟨1091, 8062, true, 0⟩],
  -- 831 knows thor:loki_is_alive: 0 no, 1 yes
  [⟨1092, 6097, false, 0⟩, ⟨1093, 10006, true, 1⟩],
  -- 832 knows thor:loki_survived_the_fall: 0 no
  [⟨1094, 5028, false, 0⟩],
  -- 833 knows tony_stark:avengers_team_forming: 0 yes
  [⟨1095, 3098, false, 0⟩],
  -- 834 knows tony_stark:bucky_killed_howard_stark: 0 yes
  [⟨1096, 9088, true, 0⟩],
  -- 835 knows tony_stark:howard_founded_shield: 0 yes
  [⟨1097, 2061, true, 0⟩],
  -- 836 knows tony_stark:natalie_is_natasha: 0 no, 1 yes
  [⟨1098, 2025, false, 0⟩, ⟨1099, 2058, true, 1⟩],
  -- 837 knows tony_stark:palladium_poisoning: 0 yes
  [⟨1100, 2015, false, 0⟩],
  -- 838 knows tony_stark:peter_parker_age: 0 no
  [⟨1101, 9570, false, 0⟩],
  -- 839 knows tony_stark:peter_parker_is_spider_man: 0 yes
  [⟨1102, 9060, true, 0⟩],
  -- 840 knows tony_stark:project_insight_engines: 0 yes
  [⟨1103, 7012, false, 0⟩],
  -- 841 knows tony_stark:sleep_disorder_after_new_york: 0 yes
  [⟨1104, 5527, false, 0⟩],
  -- 842 knows vision:nature_of_mind_stone: 0 no
  [⟨1105, 9045, false, 0⟩],
  -- 843 knows wong:multiverse_collapse: 0 yes
  [⟨1106, 17099, true, 0⟩],
  -- 844 knows world:peter_parker_is_spider_man: 0 yes
  [⟨1107, 13800, true, 0⟩],
  -- 845 location anton_vanko: 0 usa, 1 soviet_union
  [⟨1108, -45000, false, 0⟩, ⟨1109, -41000, false, 1⟩],
  -- 846 location bruce_banner: 0 brazil, 1 british_columbia, 2 kolkata, 3 unknown_quinjet, 4 psychiatric_ward, 5 joint_base_anacostia_bolling
  [⟨1110, 3001, false, 0⟩, ⟨1111, 3095, false, 1⟩, ⟨1112, 5012, false, 2⟩, ⟨1113, 8092, true, 3⟩, ⟨1114, 17072, false, 4⟩, ⟨1115, 17099, false, 5⟩],
  -- 847 location bucky_barnes: 0 berlin, 1 wakanda
  [⟨1116, 9045, false, 0⟩, ⟨1117, 9098, true, 1⟩, ⟨1118, 9498, false, 1⟩],
  -- 848 location cap_shield: 0 arctic_ice
  [⟨1119, 4510, false, 0⟩],
  -- 849 location carol_danvers: 0 space
  [⟨1120, -12907, true, 0⟩],
  -- 850 location casket_of_ancient_winters: 0 odins_vault
  [⟨1121, 4006, false, 0⟩],
  -- 851 location darren_cross: 0 quantum_realm
  [⟨1122, 8595, false, 0⟩],
  -- 852 location dormammu: 0 dark_dimension
  [⟨1123, 9690, true, 0⟩],
  -- 853 location drax: 0 knowhere
  [⟨1124, 15292, true, 0⟩],
  -- 854 location emil_blonsky: 0 macau
  [⟨1125, 13030, false, 0⟩],
  -- 855 location eternals: 0 earth
  [⟨1126, -7008000, true, 0⟩],
  -- 856 location everett_ross: 0 wakanda
  [⟨1127, 9455, true, 0⟩],
  -- 857 location excelsior@828: 0 earth_616
  [⟨1128, 18015, true, 0⟩],
  -- 858 location galactus@828: 0 edge_of_universe
  [⟨1129, 16592, true, 0⟩],
  -- 859 location gamora@2014: 0 earth
  [⟨1130, 12271, true, 0⟩],
  -- 860 location harvey_elder@828: 0 subterranea@828
  [⟨1131, 16580, false, 0⟩],
  -- 861 location heimdall: 0 valhalla
  [⟨1132, 14799, false, 0⟩],
  -- 862 location jane_foster: 0 valhalla
  [⟨1133, 14799, true, 0⟩],
  -- 863 location janet_van_dyne: 0 quantum_realm, 1 earth
  [⟨1134, -21000, true, 0⟩, ⟨1135, -21000, true, 0⟩, ⟨1136, -21000, false, 0⟩, ⟨1137, 10588, true, 1⟩],
  -- 864 location johann_schmidt: 0 vormir, 1 space
  [⟨1138, -63000, true, 0⟩, ⟨1139, -62855, true, 1⟩],
  -- 865 location kaecilius: 0 dark_dimension
  [⟨1140, 9690, true, 0⟩],
  -- 866 location kang_the_conqueror@exiled: 0 quantum_realm
  [⟨1141, -10000, false, 0⟩],
  -- 867 location kang_variant_616_adjacent: 0 quantum_realm
  [⟨1142, 15090, false, 0⟩],
  -- 868 location laura@10005: 0 earth_10005
  [⟨1143, 15798, true, 0⟩],
  -- 869 location logan@worst: 0 earth_10005
  [⟨1144, 15798, true, 0⟩],
  -- 870 location loki: 0 asgard, 1 the_void
  [⟨1145, -1042999, true, 0⟩, ⟨1146, 4093, true, 1⟩],
  -- 871 location loki@tva: 0 end_of_time, 1 absent_from_tva
  [⟨1147, 14882, true, 0⟩, ⟨1148, 14894, false, 1⟩],
  -- 872 location melina_vostokoff: 0 russia
  [⟨1149, 9250, false, 0⟩],
  -- 873 location mind_stone: 0 scepter, 1 earth
  [⟨1150, 8001, false, 0⟩, ⟨1151, 11017, false, 1⟩],
  -- 874 location mjolnir: 0 new_mexico, 1 new_asgard
  [⟨1152, 4021, true, 0⟩, ⟨1153, 4025, false, 0⟩, ⟨1154, 14716, false, 1⟩],
  -- 875 location monica_rambeau: 0 other_universe
  [⟨1155, 15589, true, 0⟩],
  -- 876 location nakia: 0 haiti
  [⟨1156, 12195, false, 0⟩],
  -- 877 location natasha_romanoff: 0 ohio, 1 budapest
  [⟨1157, -13000, false, 0⟩, ⟨1158, 9234, false, 1⟩],
  -- 878 location nick_fury: 0 tony_stark_funeral, 1 earth, 2 space_station, 3 off_planet, 4 saber_station
  [⟨1159, 12295, false, 0⟩, ⟨1160, 12810, false, 1⟩, ⟨1161, 12899, false, 2⟩, ⟨1162, 13806, false, 3⟩, ⟨1163, 15510, false, 4⟩],
  -- 879 location odin: 0 norway
  [⟨1164, 10010, false, 0⟩],
  -- 880 location peggy_carter@branch1949: 0 earth_828
  [⟨1165, 12299, true, 0⟩],
  -- 881 location peter_parker: 0 germany, 1 outer_space
  [⟨1166, 9068, false, 0⟩, ⟨1167, 17099, false, 1⟩],
  -- 882 location peter_quill: 0 space, 1 earth
  [⟨1168, -20000, true, 0⟩, ⟨1169, 15298, true, 1⟩],
  -- 883 location phil_coulson: 0 new_mexico
  [⟨1170, 2067, true, 0⟩],
  -- 884 location power_stone: 0 morag, 1 xandar
  [⟨1171, 7505, false, 0⟩, ⟨1172, 7593, true, 1⟩],
  -- 885 location quantum_band_1: 0 mb_418
  [⟨1173, 15501, false, 0⟩],
  -- 886 location ravonna_renslayer@tva: 0 void
  [⟨1174, 14895, false, 0⟩],
  -- 887 location red_room: 0 sky
  [⟨1175, 9265, false, 0⟩],
  -- 888 location sam_wilson: 0 raft
  [⟨1176, 9080, false, 0⟩],
  -- 889 location samuel_sterns: 0 camp_echo_one, 1 raft
  [⟨1177, 3099, false, 0⟩, ⟨1178, 16097, true, 1⟩],
  -- 890 location scott_lang: 0 germany, 1 quantum_realm, 2 earth
  [⟨1179, 9055, false, 0⟩, ⟨1180, 11093, true, 1⟩, ⟨1181, 12212, true, 2⟩],
  -- 891 location shalla_bal@828: 0 edge_of_universe
  [⟨1182, 16592, true, 0⟩],
  -- 892 location sling_ring_stones@void: 0 the_void
  [⟨1183, 15775, false, 0⟩],
  -- 893 location stephen_strange: 0 kamar_taj, 1 new_york_sanctum, 2 dark_dimension
  [⟨1184, 9630, true, 0⟩, ⟨1185, 9695, true, 1⟩, ⟨1186, 14098, true, 2⟩, ⟨1187, 17099, true, 1⟩],
  -- 894 location steve_rogers: 0 arctic_ice, 1 ice, 2 new_york, 3 past_with_peggy_carter, 4 branch_1949, 5 earth_828, 6 battleworld
  [⟨1188, -63000, false, 0⟩, ⟨1189, -62850, true, 0⟩, ⟨1190, -25000, false, 1⟩, ⟨1191, 4560, false, 2⟩, ⟨1192, 12298, true, 3⟩, ⟨1193, 12299, true, 4⟩, ⟨1194, 12299, true, 5⟩, ⟨1195, 18098, false, 6⟩],
  -- 895 location surtur_crown: 0 asgard_vault
  [⟨1196, 10002, true, 0⟩],
  -- 896 location ta_lo: 0 other_dimension
  [⟨1197, -12000, false, 0⟩],
  -- 897 location tesseract: 0 odins_vault, 1 tonsberg_norway, 2 atlantic_ocean, 3 mar_vell_orbital_laboratory, 4 earth, 5 joint_dark_energy_mission_facility, 6 asgard, 7 asgard_vault
  [⟨1198, -1043000, false, 0⟩, ⟨1199, -65800, false, 1⟩, ⟨1200, -62854, true, 2⟩, ⟨1201, -19000, false, 3⟩, ⟨1202, -12928, false, 3⟩, ⟨1203, -12906, false, 4⟩, ⟨1204, 4099, false, 5⟩, ⟨1205, 5003, false, 5⟩, ⟨1206, 5097, false, 6⟩, ⟨1207, 6058, false, 7⟩, ⟨1208, 6099, false, 6⟩, ⟨1209, 10030, false, 7⟩],
  -- 898 location tesseract@1970: 0 camp_lehigh
  [⟨1210, -38000, false, 0⟩],
  -- 899 location thaddeus_ross: 0 raft
  [⟨1211, 16093, true, 0⟩],
  -- 900 location thor: 0 earth, 1 sakaar, 2 off_world
  [⟨1212, 4020, true, 0⟩, ⟨1213, 5028, true, 0⟩, ⟨1214, 10018, true, 1⟩, ⟨1215, 12835, false, 2⟩],
  -- 901 location tiamut: 0 indian_ocean
  [⟨1216, 13586, false, 0⟩],
  -- 902 location time_stone: 0 kamar_taj
  [⟨1217, 9694, true, 0⟩],
  -- 903 location tony_stark: 0 chitauri_space
  [⟨1218, 5088, true, 0⟩],
  -- 904 location trevor_slattery: 0 ten_rings_compound
  [⟨1219, 13045, false, 0⟩],
  -- 905 location venom_symbiote_fragment: 0 tijuana
  [⟨1220, 13898, true, 0⟩],
  -- 906 location xu_shang_chi: 0 san_francisco
  [⟨1221, 7000, true, 0⟩],
  -- 907 location yelena_belova: 0 west_chesapeake_valley
  [⟨1222, -14000, false, 0⟩],
  -- 908 made_by adam_warlock: 0 ayesha, 1 high_evolutionary
  [⟨1223, 7698, false, 0⟩, ⟨1224, 15212, false, 1⟩],
  -- 909 made_by aether: 0 malekith
  [⟨1225, 6036, false, 0⟩],
  -- 910 made_by alexei_shostakov:serum: 0 soviet_union
  [⟨1226, 16362, false, 0⟩],
  -- 911 made_by arc_reactor_cave: 0 tony_stark
  [⟨1227, 1000, false, 0⟩],
  -- 912 made_by arc_reactor_miniature: 0 tony_stark
  [⟨1228, 1018, false, 0⟩],
  -- 913 made_by arc_reactor_original: 0 howard_stark_and_anton_vanko
  [⟨1229, -43000, false, 0⟩],
  -- 914 made_by avengers_initiative: 0 nick_fury
  [⟨1230, -12903, false, 0⟩],
  -- 915 made_by barf: 0 quentin_beck
  [⟨1231, 8995, false, 0⟩],
  -- 916 made_by billy_maximoff: 0 wanda_maximoff
  [⟨1232, 14020, false, 0⟩],
  -- 917 made_by bucky_barnes:serum: 0 hydra
  [⟨1233, 16362, false, 0⟩],
  -- 918 made_by cap_shield: 0 howard_stark
  [⟨1234, -64000, false, 0⟩, ⟨1235, 9095, false, 0⟩],
  -- 919 made_by damage_control: 0 stark_industries_and_us_government
  [⟨1236, 5099, false, 0⟩],
  -- 920 made_by darkhold: 0 chthon
  [⟨1237, 14046, false, 0⟩],
  -- 921 made_by deviants: 0 arishem
  [⟨1238, -7008000, false, 0⟩],
  -- 922 made_by edith: 0 tony_stark
  [⟨1239, 12840, false, 0⟩],
  -- 923 made_by eternals: 0 arishem
  [⟨1240, -7008000, false, 0⟩],
  -- 924 made_by extremis: 0 maya_hansen
  [⟨1241, 5550, false, 0⟩],
  -- 925 made_by eye_of_agamotto: 0 agamotto
  [⟨1242, 9650, false, 0⟩],
  -- 926 made_by fury_pager: 0 carol_danvers
  [⟨1243, -12907, false, 0⟩],
  -- 927 made_by infinity_gauntlet: 0 eitri
  [⟨1244, 11053, false, 0⟩],
  -- 928 made_by jump_points: 0 quantum_bands
  [⟨1245, 15541, false, 0⟩],
  -- 929 made_by karen: 0 tony_stark
  [⟨1246, 9547, false, 0⟩],
  -- 930 made_by mandarin_name: 0 aldrich_killian
  [⟨1247, 5600, false, 0⟩],
  -- 931 made_by mjolnir_worthiness_rule: 0 odin
  [⟨1248, 4020, false, 0⟩],
  -- 932 made_by north_institute_brain_map: 0 hydra
  [⟨1249, -13000, false, 0⟩],
  -- 933 made_by pym_particle: 0 hank_pym
  [⟨1250, -33000, false, 0⟩],
  -- 934 made_by quantum_satellite: 0 cassie_lang
  [⟨1251, 15015, false, 0⟩],
  -- 935 made_by quantum_tunnel: 0 hank_pym_and_hope_van_dyne
  [⟨1252, 10513, false, 0⟩],
  -- 936 made_by rocket: 0 high_evolutionary
  [⟨1253, -1000, false, 0⟩],
  -- 937 made_by sam_wilson_suit: 0 wakanda
  [⟨1254, 16005, false, 0⟩],
  -- 938 made_by sanctums: 0 agamotto
  [⟨1255, 9650, false, 0⟩],
  -- 939 made_by shield: 0 howard_stark, 1 peggy_carter
  [⟨1256, 2061, false, 0⟩, ⟨1257, 7018, false, 1⟩, ⟨1258, 9025, false, 1⟩],
  -- 940 made_by sovereign: 0 high_evolutionary
  [⟨1259, 15212, false, 0⟩],
  -- 941 made_by spider_man_suit: 0 tony_stark
  [⟨1260, 9068, false, 0⟩],
  -- 942 made_by spider_man_webbing: 0 peter_parker
  [⟨1261, 9060, false, 0⟩],
  -- 943 made_by stark_expo_diorama: 0 howard_stark
  [⟨1262, -34000, false, 0⟩],
  -- 944 made_by starkium_new_element: 0 tony_stark
  [⟨1263, 2066, false, 0⟩],
  -- 945 made_by stormbreaker: 0 thor
  [⟨1264, 14745, false, 0⟩],
  -- 946 made_by super_soldier_serum: 0 abraham_erskine
  [⟨1265, -64550, false, 0⟩],
  -- 947 made_by talokan_sun: 0 namor
  [⟨1266, 14555, false, 0⟩],
  -- 948 made_by ten_rings_organization: 0 xu_wenwu
  [⟨1267, -1000000, false, 0⟩],
  -- 949 made_by thaddeus_ross_pills: 0 samuel_sterns
  [⟨1268, 16066, false, 0⟩],
  -- 950 made_by the_mandarin: 0 aldrich_killian
  [⟨1269, 5570, false, 0⟩],
  -- 951 made_by ultron: 0 tony_stark_and_bruce_banner
  [⟨1270, 8017, false, 0⟩],
  -- 952 made_by vibranium_detector: 0 riri_williams
  [⟨1271, 14529, false, 0⟩],
  -- 953 made_by victor_timely@tva:tva_handbook: 0 ouroboros@tva
  [⟨1272, 14805, false, 0⟩],
  -- 954 made_by vision: 0 ultron_stark_banner_cho_thor
  [⟨1273, 8062, false, 0⟩],
  -- 955 made_by vision:mind: 0 jarvis_ultron_tony_banner_stone
  [⟨1274, 11038, false, 0⟩],
  -- 956 memory bob_reynolds:void_attack: 0 no
  [⟨1275, 16393, false, 0⟩],
  -- 957 memory bruce_banner:events_as_hulk: 0 no
  [⟨1276, 3040, false, 0⟩],
  -- 958 memory bruce_banner:peter_parker: 0 no
  [⟨1277, 17039, false, 0⟩],
  -- 959 memory bruce_banner:sokovia_aftermath: 0 no
  [⟨1278, 10061, false, 0⟩],
  -- 960 memory bucky_barnes:steve_rogers: 0 no
  [⟨1279, 7069, false, 0⟩],
  -- 961 memory carol_danvers:earth_life: 0 no, 1 yes
  [⟨1280, -12997, false, 0⟩, ⟨1281, -12940, true, 1⟩],
  -- 962 memory carol_danvers:kree_stolen_memories: 0 no
  [⟨1282, 15543, false, 0⟩],
  -- 963 memory carol_danvers:morning_of_crash: 0 no
  [⟨1283, -13001, false, 0⟩],
  -- 964 memory clint_barton:budapest_with_natasha: 0 yes
  [⟨1284, 5075, false, 0⟩],
  -- 965 memory erik_selvig:loki_mind_control: 0 yes
  [⟨1285, 6075, false, 0⟩],
  -- 966 memory gamora@2014:formed_guardians: 0 no
  [⟨1286, 15225, false, 0⟩],
  -- 967 memory gamora@2014:time_with_guardians: 0 no
  [⟨1287, 15220, false, 0⟩],
  -- 968 memory happy_hogan:peter_parker: 0 no
  [⟨1288, 13893, false, 0⟩],
  -- 969 memory happy_hogan:spider_man: 0 yes
  [⟨1289, 13893, false, 0⟩],
  -- 970 memory michelle_jones:peter_parker: 0 no
  [⟨1290, 13890, true, 0⟩, ⟨1291, 17000, false, 0⟩, ⟨1292, 17074, false, 0⟩],
  -- 971 memory michelle_jones:peter_parker_thoughts: 0 no
  [⟨1293, 17052, false, 0⟩],
  -- 972 memory michelle_jones:spider_man_rescues: 0 yes
  [⟨1294, 17050, false, 0⟩],
  -- 973 memory ned_leeds:peter_parker: 0 no
  [⟨1295, 13890, true, 0⟩],
  -- 974 memory ned_leeds:spider_man_saved_him: 0 yes
  [⟨1296, 17006, false, 0⟩],
  -- 975 memory peggy_carter:steve_rogers_survived: 0 no
  [⟨1297, 7018, false, 0⟩],
  -- 976 memory peter_parker:peter_two_multiverse: 0 yes
  [⟨1298, 17036, false, 0⟩],
  -- 977 memory ravonna_renslayer@tva:he_who_remains@tva: 0 no
  [⟨1299, 14800, true, 0⟩],
  -- 978 memory reed_richards@828:old_world: 0 no
  [⟨1300, 18098, false, 0⟩],
  -- 979 memory sam_wilson:steve_rogers_old: 0 yes
  [⟨1301, 18018, false, 0⟩],
  -- 980 memory scott_lang:quantum_realm_trip: 0 no
  [⟨1302, 8593, false, 0⟩],
  -- 981 memory stephen_strange:peter_parker: 0 no
  [⟨1303, 13890, true, 0⟩],
  -- 982 memory stephen_strange:spider_man: 0 yes
  [⟨1304, 14013, false, 0⟩],
  -- 983 memory steve_rogers:dance_with_peggy_carter: 0 no
  [⟨1305, 7019, false, 0⟩],
  -- 984 memory steve_rogers:gave_sam_shield: 0 no
  [⟨1306, 18018, false, 0⟩],
  -- 985 memory steve_rogers:old_world: 0 yes
  [⟨1307, 18098, false, 0⟩],
  -- 986 memory thor:earth_visits: 0 yes
  [⟨1308, 4002, false, 0⟩],
  -- 987 memory tony_stark:james_rhodes_afghanistan_rescue: 0 yes
  [⟨1309, 5556, false, 0⟩],
  -- 988 memory tony_stark:meeting_yinsen_in_bern: 0 no
  [⟨1310, 1010, false, 0⟩],
  -- 989 memory tony_stark:new_york_wormhole_memory: 0 yes
  [⟨1311, 5526, false, 0⟩],
  -- 990 memory tony_stark:spring_break_1987: 0 yes
  [⟨1312, -20800, false, 0⟩],
  -- 991 memory tony_stark:vision_of_dead_avengers: 0 yes
  [⟨1313, 8057, false, 0⟩],
  -- 992 memory wong:spider_man: 0 yes
  [⟨1314, 14013, false, 0⟩],
  -- 993 memory world:peter_parker: 0 no
  [⟨1315, 13890, true, 0⟩],
  -- 994 memory world:peter_parker_is_spider_man: 0 no
  [⟨1316, 17000, false, 0⟩],
  -- 995 memory yelena_belova:red_room_mind_control: 0 yes
  [⟨1317, 17018, false, 0⟩],
  -- 996 met adam_warlock:peter_quill: 0 yes
  [⟨1318, 15205, true, 0⟩],
  -- 997 met aldrich_killian:tony_stark: 0 yes
  [⟨1319, -9000, true, 0⟩],
  -- 998 met alexei_shostakov:natasha_romanoff: 0 yes
  [⟨1320, -13000, false, 0⟩],
  -- 999 met alexei_shostakov:steve_rogers: 0 yes
  [⟨1321, -25000, false, 0⟩],
  -- 1000 met ancient_one:stephen_strange: 0 yes
  [⟨1322, 9625, true, 0⟩],
  -- 1001 met arnim_zola:steve_rogers: 0 yes
  [⟨1323, -63000, false, 0⟩],
  -- 1002 met bruce_banner:erik_selvig: 0 yes
  [⟨1324, 4030, false, 0⟩],
  -- 1003 met bruce_banner:natasha_romanoff: 0 yes
  [⟨1325, 5012, true, 0⟩],
  -- 1004 met bruce_banner:samuel_sterns: 0 yes
  [⟨1326, 3065, true, 0⟩],
  -- 1005 met bruce_banner:scott_lang: 0 no
  [⟨1327, 11037, false, 0⟩],
  -- 1006 met bruce_banner:tony_stark: 0 yes
  [⟨1328, 5035, true, 0⟩],
  -- 1007 met bruce_banner:xu_shang_chi: 0 yes
  [⟨1329, 13095, true, 0⟩],
  -- 1008 met bucky_barnes:natasha_romanoff: 0 yes
  [⟨1330, 2000, false, 0⟩],
  -- 1009 met bucky_barnes:shuri: 0 yes
  [⟨1331, 9498, true, 0⟩],
  -- 1010 met carol_danvers:kamala_khan: 0 no, 1 yes
  [⟨1332, 15512, false, 0⟩, ⟨1333, 15535, true, 1⟩],
  -- 1011 met carol_danvers:maria_rambeau: 0 yes
  [⟨1334, 12050, false, 0⟩],
  -- 1012 met carol_danvers:monica_rambeau: 0 yes
  [⟨1335, -12910, false, 0⟩],
  -- 1013 met carol_danvers:nick_fury: 0 yes
  [⟨1336, -12980, false, 0⟩],
  -- 1014 met carol_danvers:steve_rogers: 0 yes
  [⟨1337, 11098, true, 0⟩],
  -- 1015 met carol_danvers:valkyrie: 0 yes
  [⟨1338, 15533, false, 0⟩],
  -- 1016 met carol_danvers:xu_shang_chi: 0 yes
  [⟨1339, 13095, true, 0⟩],
  -- 1017 met cassie_lang:darren_cross: 0 yes
  [⟨1340, 8560, false, 0⟩],
  -- 1018 met christine_palmer:stephen_strange: 0 yes
  [⟨1341, 9608, false, 0⟩],
  -- 1019 met clea:stephen_strange: 0 yes
  [⟨1342, 14098, true, 0⟩],
  -- 1020 met dreykov:natasha_romanoff: 0 yes
  [⟨1343, -13000, true, 0⟩],
  -- 1021 met eddie_brock@sony:peter_parker: 0 no
  [⟨1344, 13898, false, 0⟩],
  -- 1022 met ego:meredith_quill: 0 yes
  [⟨1345, -28000, false, 0⟩],
  -- 1023 met ego:peter_quill: 0 yes
  [⟨1346, 7618, true, 0⟩],
  -- 1024 met emil_blonsky:wong: 0 yes
  [⟨1347, 13030, false, 0⟩],
  -- 1025 met erik_selvig:nick_fury: 0 yes
  [⟨1348, 4099, true, 0⟩],
  -- 1026 met everett_ross:shuri: 0 yes
  [⟨1349, 14526, false, 0⟩],
  -- 1027 met frank_castle:peter_parker_saved_him: 0 yes
  [⟨1350, 17010, false, 0⟩],
  -- 1028 met franklin_richards@828:victor_von_doom@828: 0 yes
  [⟨1351, 16599, true, 0⟩],
  -- 1029 met frigga:jane_foster: 0 yes
  [⟨1352, 6044, true, 0⟩],
  -- 1030 met gilgamesh:odin: 0 yes
  [⟨1353, -1043000, false, 0⟩],
  -- 1031 met hank_pym:howard_stark: 0 yes
  [⟨1354, -19000, false, 0⟩],
  -- 1032 met happy_hogan:wade_wilson@10005: 0 yes
  [⟨1355, 10950, true, 0⟩],
  -- 1033 met harley_keener:tony_stark: 0 yes
  [⟨1356, 5545, true, 0⟩],
  -- 1034 met ho_yinsen:tony_stark: 0 yes
  [⟨1357, -9000, true, 0⟩, ⟨1358, -9000, false, 0⟩],
  -- 1035 met howard_stark:steve_rogers: 0 yes
  [⟨1359, -64550, true, 0⟩, ⟨1360, 5038, false, 0⟩],
  -- 1036 met isaiah_bradley:joaquin_torres: 0 yes
  [⟨1361, 16012, true, 0⟩],
  -- 1037 met jane_foster:loki: 0 yes
  [⟨1362, 6064, true, 0⟩],
  -- 1038 met jane_foster:phil_coulson: 0 yes
  [⟨1363, 4030, true, 0⟩],
  -- 1039 met jane_foster:thor: 0 yes
  [⟨1364, 4022, true, 0⟩, ⟨1365, 14705, false, 0⟩],
  -- 1040 met janet_van_dyne:kang_the_conqueror@exiled: 0 yes
  [⟨1366, -10000, false, 0⟩],
  -- 1041 met janet_van_dyne:krylar: 0 yes
  [⟨1367, 15030, false, 0⟩],
  -- 1042 met janet_van_dyne:scott_lang: 0 yes
  [⟨1368, 10590, true, 0⟩],
  -- 1043 met kamala_khan:nick_fury: 0 yes
  [⟨1369, 15510, true, 0⟩],
  -- 1044 met kang_the_conqueror@exiled:scott_lang: 0 yes
  [⟨1370, 15050, true, 0⟩],
  -- 1045 met kang_the_conqueror@exiled:thor: 0 yes
  [⟨1371, 15050, false, 0⟩],
  -- 1046 met killmonger:shuri: 0 yes
  [⟨1372, 14580, true, 0⟩],
  -- 1047 met kingo:thor: 0 yes
  [⟨1373, -900000, false, 0⟩],
  -- 1048 met loki@tva:he_who_remains@tva: 0 yes
  [⟨1374, 14850, false, 0⟩],
  -- 1049 met loki@tva:peggy_carter: 0 yes
  [⟨1375, 12299, true, 0⟩],
  -- 1050 met loki@tva:steve_rogers: 0 yes
  [⟨1376, 12299, false, 0⟩],
  -- 1051 met loki@tva:sylvie@tva: 0 yes
  [⟨1377, 14812, false, 0⟩],
  -- 1052 met matt_murdock:peter_parker: 0 yes
  [⟨1378, 13808, false, 0⟩],
  -- 1053 met maya_hansen:tony_stark: 0 yes
  [⟨1379, -9000, true, 0⟩],
  -- 1054 met mbaku:tchalla: 0 yes
  [⟨1380, 9415, false, 0⟩],
  -- 1055 met melina_vostokoff:natasha_romanoff: 0 yes
  [⟨1381, -13000, false, 0⟩],
  -- 1056 met michelle_jones:peter_parker: 0 yes
  [⟨1382, 13897, true, 0⟩],
  -- 1057 met namor:ramonda: 0 yes
  [⟨1383, 14517, true, 0⟩],
  -- 1058 met namor:shuri: 0 yes
  [⟨1384, 14517, true, 0⟩],
  -- 1059 met natasha_romanoff:taskmaster: 0 yes
  [⟨1385, 9225, true, 0⟩],
  -- 1060 met natasha_romanoff:tony_stark: 0 yes
  [⟨1386, 2025, true, 0⟩],
  -- 1061 met natasha_romanoff:yelena_belova: 0 yes
  [⟨1387, -13000, false, 0⟩],
  -- 1062 met ned_leeds:peter_parker: 0 yes
  [⟨1388, 17097, true, 0⟩],
  -- 1063 met nick_fury:peter_parker: 0 no
  [⟨1389, 12830, false, 0⟩],
  -- 1064 met nick_fury:phil_coulson: 0 yes
  [⟨1390, -12980, false, 0⟩],
  -- 1065 met nick_fury:steve_rogers: 0 yes
  [⟨1391, 4560, true, 0⟩],
  -- 1066 met nick_fury:tony_stark: 0 yes
  [⟨1392, 1099, true, 0⟩],
  -- 1067 met peggy_carter:steve_rogers: 0 yes
  [⟨1393, -64560, true, 0⟩],
  -- 1068 met pepper_potts:phil_coulson: 0 yes
  [⟨1394, 1029, true, 0⟩],
  -- 1069 met peter_parker:steve_rogers: 0 yes
  [⟨1395, 9068, true, 0⟩],
  -- 1070 met peter_parker:tony_stark: 0 yes
  [⟨1396, 9060, true, 0⟩],
  -- 1071 met ramonda:toussaint: 0 yes
  [⟨1397, 14598, false, 0⟩],
  -- 1072 met reed_richards@828:sue_storm@828: 0 yes
  [⟨1398, 16502, false, 0⟩],
  -- 1073 met reed_richards@828:victor_von_doom@828: 0 yes
  [⟨1399, 18008, false, 0⟩],
  -- 1074 met riri_williams:shuri: 0 yes
  [⟨1400, 14529, true, 0⟩],
  -- 1075 met rocket:scott_lang: 0 yes
  [⟨1401, 12230, false, 0⟩],
  -- 1076 met sam_wilson:scott_lang: 0 yes
  [⟨1402, 8563, true, 0⟩],
  -- 1077 met sam_wilson:steve_rogers: 0 yes
  [⟨1403, 7000, true, 0⟩],
  -- 1078 met scott_lang:steve_rogers: 0 yes
  [⟨1404, 9064, true, 0⟩, ⟨1405, 10515, false, 0⟩],
  -- 1079 met stephen_strange:thor: 0 yes
  [⟨1406, 10009, true, 0⟩, ⟨1407, 10011, true, 0⟩],
  -- 1080 met stephen_strange:wong: 0 yes
  [⟨1408, 9640, true, 0⟩],
  -- 1081 met steve_rogers:thor: 0 yes
  [⟨1409, 5030, true, 0⟩],
  -- 1082 met steve_rogers:tony_stark: 0 yes
  [⟨1410, 5025, true, 0⟩],
  -- 1083 met thaddeus_ross:tony_stark: 0 yes
  [⟨1411, 3098, false, 0⟩],
  -- 1084 met thor:tony_stark: 0 yes
  [⟨1412, 5029, true, 0⟩],
  -- 1085 met thor:zeus: 0 yes
  [⟨1413, 14755, true, 0⟩],
  -- 1086 met tony_stark:ulysses_klaue: 0 yes
  [⟨1414, 8037, false, 0⟩],
  -- 1087 met valentina_de_fontaine:yelena_belova: 0 yes
  [⟨1415, 12905, false, 0⟩],
  -- 1088 met wong:xu_shang_chi: 0 yes
  [⟨1416, 13092, true, 0⟩],
  -- 1089 met xu_wenwu:ying_li: 0 yes
  [⟨1417, -12000, true, 0⟩],
  -- 1090 met yelena_belova:alexei_shostakov_last_year: 0 no
  [⟨1418, 16314, false, 0⟩],
  -- 1091 met yondu_udonta:quills_father: 0 yes
  [⟨1419, 7594, false, 0⟩],
  -- 1092 origin adamantium: 0 celestial_tiamut
  [⟨1420, 16025, false, 0⟩],
  -- 1093 origin aether: 0 predates_universe
  [⟨1421, 6035, false, 0⟩],
  -- 1094 origin america_chavez: 0 another_universe
  [⟨1422, 14015, false, 0⟩],
  -- 1095 origin ancient_one: 0 celtic
  [⟨1423, 9640, false, 0⟩],
  -- 1096 origin ava_starr: 0 raised_in_labs
  [⟨1424, 16341, false, 0⟩],
  -- 1097 origin avengers_compound: 0 howard_stark_storage_facility
  [⟨1425, 8562, false, 0⟩],
  -- 1098 origin avengers_initiative_name: 0 carol_danvers_call_sign
  [⟨1426, -12903, false, 0⟩],
  -- 1099 origin carol_danvers:blood: 0 yon_rogg_transfusion
  [⟨1427, -12940, false, 0⟩],
  -- 1100 origin cosmo: 0 soviet_space_program
  [⟨1428, 15262, false, 0⟩],
  -- 1101 origin counter_earth: 0 copy_of_earth
  [⟨1429, -30000, false, 0⟩],
  -- 1102 origin emil_blonsky: 0 russia
  [⟨1430, 3012, false, 0⟩],
  -- 1103 origin galactus@828: 0 man_from_another_world, 1 predates_universe
  [⟨1431, 16538, false, 0⟩, ⟨1432, 16552, false, 1⟩],
  -- 1104 origin infinity_stones: 0 six_singularities_before_universe
  [⟨1433, 7558, false, 0⟩],
  -- 1105 origin knowhere: 0 severed_head_of_celestial
  [⟨1434, 7548, false, 0⟩, ⟨1435, 15270, false, 0⟩],
  -- 1106 origin loki: 0 jotunheim
  [⟨1436, 6077, false, 0⟩],
  -- 1107 origin loki_scepter: 0 the_other
  [⟨1437, 5002, false, 0⟩],
  -- 1108 origin main_universe_name: 0 named_616_by_earth_838
  [⟨1438, 14050, false, 0⟩],
  -- 1109 origin mantis: 0 orphan
  [⟨1439, 7623, false, 0⟩],
  -- 1110 origin mjolnir: 0 heart_of_a_dying_star
  [⟨1440, 4003, false, 0⟩, ⟨1441, 10037, false, 0⟩, ⟨1442, 11050, false, 0⟩],
  -- 1111 origin natasha_romanoff: 0 russia
  [⟨1443, 5048, false, 0⟩],
  -- 1112 origin nick_fury: 0 huntsville_alabama
  [⟨1444, -12969, false, 0⟩],
  -- 1113 origin odins_infinity_gauntlet: 0 fake
  [⟨1445, 10030, false, 0⟩],
  -- 1114 origin peter_home_universe: 0 earth_616
  [⟨1446, 12832, false, 0⟩],
  -- 1115 origin peter_quill:father_species: 0 being_of_pure_light
  [⟨1447, -20000, false, 0⟩],
  -- 1116 origin quentin_beck: 0 earth_833, 1 main_earth
  [⟨1448, 12832, false, 0⟩, ⟨1449, 12860, false, 1⟩],
  -- 1117 origin rocket: 0 batch_89_animal_experiment, 1 illegal_genetic_cybernetic_experiment
  [⟨1450, -1000, false, 0⟩, ⟨1451, 7516, false, 1⟩],
  -- 1118 origin scott_lang: 0 san_francisco
  [⟨1452, 15025, false, 0⟩],
  -- 1119 origin shalla_bal@828: 0 zenn_la
  [⟨1453, 16571, false, 0⟩],
  -- 1120 origin shocker_gauntlet: 0 lagos
  [⟨1454, 9547, false, 0⟩],
  -- 1121 origin steve_rogers: 0 brooklyn
  [⟨1455, -64570, false, 0⟩],
  -- 1122 origin steve_rogers_marriage: 0 separate_branch
  [⟨1456, 12299, false, 0⟩],
  -- 1123 origin talokan_vibranium: 0 second_meteorite
  [⟨1457, 14522, false, 0⟩],
  -- 1124 origin temporal_loom@tva: 0 failsafe_for_sacred_timeline
  [⟨1458, 14845, false, 0⟩],
  -- 1125 origin ten_rings: 0 unknown
  [⟨1459, -1000000, false, 0⟩],
  -- 1126 origin vibranium: 0 meteorite
  [⟨1460, -1000000, false, 0⟩],
  -- 1127 origin vibranium_used_on_sokovia: 0 ulysses_klaue
  [⟨1461, 9440, false, 0⟩],
  -- 1128 parent antonia_dreykov:father: 0 dreykov
  [⟨1462, 9268, false, 0⟩],
  -- 1129 parent axl_heimdallson:father: 0 heimdall
  [⟨1463, 14738, false, 0⟩],
  -- 1130 parent betty_ross:father: 0 thaddeus_ross
  [⟨1464, 3002, false, 0⟩],
  -- 1131 parent erik_killmonger:father: 0 njobu
  [⟨1465, 9462, false, 0⟩],
  -- 1132 parent franklin_richards@828:father: 0 reed_richards@828
  [⟨1466, 16547, false, 0⟩],
  -- 1133 parent franklin_richards@828:mother: 0 sue_storm@828
  [⟨1467, 16547, false, 0⟩],
  -- 1134 parent gamora:thanos: 0 adopted_daughter
  [⟨1468, 7516, false, 0⟩],
  -- 1135 parent hela:father: 0 odin
  [⟨1469, 10013, false, 0⟩],
  -- 1136 parent hercules:father: 0 zeus
  [⟨1470, 14798, false, 0⟩],
  -- 1137 parent hope_van_dyne:father: 0 hank_pym
  [⟨1471, 8538, false, 0⟩],
  -- 1138 parent hope_van_dyne:mother: 0 janet_van_dyne
  [⟨1472, 8552, false, 0⟩],
  -- 1139 parent ivan_vanko:father: 0 anton_vanko
  [⟨1473, 2002, false, 0⟩],
  -- 1140 parent james_rogers@828:father: 0 steve_rogers
  [⟨1474, 18014, false, 0⟩],
  -- 1141 parent james_rogers@828:mother: 0 peggy_carter@branch1949
  [⟨1475, 18014, false, 0⟩],
  -- 1142 parent liz_allan:father: 0 adrian_toomes
  [⟨1476, 9580, false, 0⟩],
  -- 1143 parent loki:father: 0 laufey
  [⟨1477, -1043000, false, 0⟩],
  -- 1144 parent morgan_stark:father: 0 tony_stark
  [⟨1478, 12210, false, 0⟩],
  -- 1145 parent natasha_romanoff:father: 0 ivan
  [⟨1479, 12263, false, 0⟩],
  -- 1146 parent odin:father: 0 bor
  [⟨1480, 6001, false, 0⟩],
  -- 1147 parent peter_quill:father: 0 ego
  [⟨1481, 7618, false, 0⟩],
  -- 1148 parent peter_quill:mother: 0 meredith_quill
  [⟨1482, 7607, false, 0⟩],
  -- 1149 parent steve_rogers:mother: 0 sarah_rogers
  [⟨1483, 9055, false, 0⟩],
  -- 1150 parent toussaint:father: 0 tchalla
  [⟨1484, 14598, false, 0⟩],
  -- 1151 parent xu_shang_chi:father: 0 xu_wenwu
  [⟨1485, -8000, false, 0⟩],
  -- 1152 parent xu_shang_chi:mother: 0 ying_li
  [⟨1486, -8000, false, 0⟩],
  -- 1153 sibling cassandra_nova@void:charles_xavier: 0 yes
  [⟨1487, 15744, false, 0⟩],
  -- 1154 sibling eros:thanos: 0 yes
  [⟨1488, 13598, false, 0⟩],
  -- 1155 sibling gamora:nebula: 0 yes
  [⟨1489, 7606, false, 0⟩],
  -- 1156 sibling hela:thor: 0 yes
  [⟨1490, 10013, false, 0⟩],
  -- 1157 sibling jean_grey:sara_grey: 0 yes
  [⟨1491, 17078, false, 0⟩],
  -- 1158 sibling johnny_storm@828:sue_storm@828: 0 yes
  [⟨1492, 16502, false, 0⟩],
  -- 1159 sibling loki:thor: 0 no
  [⟨1493, -1043000, false, 0⟩],
  -- 1160 sibling mantis:peter_quill: 0 yes
  [⟨1494, 15215, false, 0⟩],
  -- 1161 sibling natasha_romanoff:yelena_belova: 0 no
  [⟨1495, -13000, false, 0⟩, ⟨1496, 9230, false, 0⟩],
  -- 1162 sibling njobu:tchaka: 0 yes
  [⟨1497, -16000, false, 0⟩],
  -- 1163 sibling pietro_maximoff:wanda_maximoff: 0 yes
  [⟨1498, 8092, false, 0⟩],
  -- 1164 sibling xu_shang_chi:xu_xialing: 0 yes
  [⟨1499, -7000, false, 0⟩],
  -- 1165 species asgardians: 0 mortal_not_gods
  [⟨1500, 6004, false, 0⟩],
  -- 1166 species ego: 0 celestial
  [⟨1501, 7635, false, 0⟩],
  -- 1167 species eros: 0 eternal
  [⟨1502, 13598, false, 0⟩],
  -- 1168 species eternals: 0 synthetic
  [⟨1503, -7008000, false, 0⟩],
  -- 1169 species jean_grey: 0 mutant
  [⟨1504, 17062, false, 0⟩],
  -- 1170 species loki: 0 frost_giant
  [⟨1505, -1043000, false, 0⟩, ⟨1506, 11003, false, 0⟩],
  -- 1171 species mar_vell: 0 kree
  [⟨1507, -12962, false, 0⟩],
  -- 1172 species namor: 0 mutant
  [⟨1508, -437000, false, 0⟩],
  -- 1173 species peter_quill: 0 half_human_half_unknown
  [⟨1509, 7595, false, 0⟩],
  -- 1174 species rocket: 0 not_raccoon, 1 raccoon
  [⟨1510, 15201, false, 0⟩, ⟨1511, 15280, false, 1⟩],
  -- 1175 species sprite: 0 human
  [⟨1512, 13589, false, 0⟩],
  -- 1176 species victor_timely: 0 kang_variant
  [⟨1513, -107000, false, 0⟩],
  -- 1177 team adam_warlock: 0 guardians_of_the_galaxy
  [⟨1514, 15297, true, 0⟩],
  -- 1178 team ava_starr: 0 shield
  [⟨1515, 10550, false, 0⟩],
  -- 1179 team clint_barton: 0 shield, 1 retired
  [⟨1516, 4045, false, 0⟩, ⟨1517, 8096, true, 1⟩],
  -- 1180 team darren_cross: 0 avengers
  [⟨1518, 15088, true, 0⟩],
  -- 1181 team elihas_starr: 0 shield
  [⟨1519, 10555, false, 0⟩],
  -- 1182 team eternals: 0 disbanded
  [⟨1520, -487000, true, 0⟩],
  -- 1183 team gamora@2014: 0 ravagers
  [⟨1521, 15218, false, 0⟩, ⟨1522, 15292, false, 0⟩],
  -- 1184 team groot: 0 guardians_of_the_galaxy
  [⟨1523, 15297, false, 0⟩],
  -- 1185 team hank_pym: 0 none
  [⟨1524, -19000, true, 0⟩],
  -- 1186 team happy_hogan:may_parker: 0 couple
  [⟨1525, 12880, false, 0⟩],
  -- 1187 team howard_stark: 0 manhattan_project
  [⟨1526, -63000, false, 0⟩],
  -- 1188 team jane_foster:thor: 0 separated
  [⟨1527, 10007, false, 0⟩],
  -- 1189 team karl_mordo: 0 none
  [⟨1528, 9693, true, 0⟩],
  -- 1190 team loki: 0 chitauri
  [⟨1529, 5002, true, 0⟩],
  -- 1191 team mantis: 0 none
  [⟨1530, 15292, true, 0⟩],
  -- 1192 team miss_minutes@tva: 0 tva
  [⟨1531, 14890, false, 0⟩],
  -- 1193 team mobius@tva: 0 none
  [⟨1532, 14893, true, 0⟩],
  -- 1194 team nakia: 0 none
  [⟨1533, 12195, false, 0⟩],
  -- 1195 team natasha_romanoff: 0 red_room, 1 shield
  [⟨1534, -13000, true, 0⟩, ⟨1535, 2058, false, 1⟩],
  -- 1196 team nebula: 0 ronan, 1 none
  [⟨1536, 7570, true, 0⟩, ⟨1537, 7696, true, 1⟩],
  -- 1197 team pepper_potts:tony_stark: 0 engaged
  [⟨1538, 9598, true, 0⟩],
  -- 1198 team peter_parker: 0 none, 1 avengers
  [⟨1539, 9508, false, 0⟩, ⟨1540, 9596, true, 0⟩, ⟨1541, 11046, true, 1⟩, ⟨1542, 12851, false, 1⟩, ⟨1543, 13870, false, 1⟩],
  -- 1199 team peter_quill: 0 guardians_of_the_galaxy, 1 none
  [⟨1544, 7600, false, 0⟩, ⟨1545, 15292, true, 1⟩],
  -- 1200 team phil_coulson: 0 shield
  [⟨1546, -12985, false, 0⟩],
  -- 1201 team ruth_bat_seraph: 0 ex_black_widow
  [⟨1547, 16040, false, 0⟩],
  -- 1202 team scott_lang: 0 team_cap
  [⟨1548, 9050, false, 0⟩],
  -- 1203 team talos: 0 fury_ally
  [⟨1549, -12908, true, 0⟩],
  -- 1204 team thor: 0 guardians_of_the_galaxy, 1 avengers, 2 none
  [⟨1550, 12295, true, 0⟩, ⟨1551, 13547, false, 1⟩, ⟨1552, 14708, false, 0⟩, ⟨1553, 14724, true, 2⟩],
  -- 1205 team tony_stark: 0 shield_consultant, 1 none
  [⟨1554, 2095, true, 0⟩, ⟨1555, 8096, true, 1⟩],
  -- 1206 team tony_stark:pepper_potts: 0 separated
  [⟨1556, 9048, false, 0⟩],
  -- 1207 team valentina_allegra_de_fontaine: 0 controlled_by_new_avengers
  [⟨1557, 16395, false, 0⟩],
  -- 1208 team wade_wilson@10005: 0 none
  [⟨1558, 10950, true, 0⟩],
  -- 1209 team wanda_maximoff: 0 avengers
  [⟨1559, 8098, true, 0⟩],
  -- 1210 team yelena_belova: 0 red_room, 1 oxe, 2 new_avengers
  [⟨1560, 9205, false, 0⟩, ⟨1561, 16302, false, 1⟩, ⟨1562, 17018, false, 2⟩],
  -- 1211 team yondu_udonta: 0 exiled_ravager
  [⟨1563, 7620, false, 0⟩],
  -- 1212 title aldrich_killian: 0 the_mandarin
  [⟨1564, 5594, false, 0⟩],
  -- 1213 title alexei_shostakov: 0 red_guardian
  [⟨1565, -13000, false, 0⟩],
  -- 1214 title ancient_one: 0 sorcerer_supreme
  [⟨1566, 9640, false, 0⟩],
  -- 1215 title antonia_dreykov: 0 taskmaster
  [⟨1567, 9268, false, 0⟩],
  -- 1216 title avengers_tower: 0 watchtower
  [⟨1568, 16360, false, 0⟩],
  -- 1217 title bob_reynolds: 0 sentry
  [⟨1569, 16366, true, 0⟩],
  -- 1218 title bruce_banner: 0 professor
  [⟨1570, 17039, false, 0⟩],
  -- 1219 title bucky_barnes: 0 sergeant_107th, 1 white_wolf, 2 congressional_candidate, 3 congressman
  [⟨1571, -64565, false, 0⟩, ⟨1572, 9498, false, 1⟩, ⟨1573, 16076, false, 2⟩, ⟨1574, 16308, false, 3⟩],
  -- 1220 title carol_danvers: 0 princess_of_aladna
  [⟨1575, 15555, false, 0⟩],
  -- 1221 title emil_blonsky: 0 royal_marine
  [⟨1576, 3010, false, 0⟩],
  -- 1222 title erik_killmonger: 0 king_of_wakanda
  [⟨1577, 9468, true, 0⟩, ⟨1578, 9470, false, 0⟩],
  -- 1223 title happy_hogan: 0 head_of_security
  [⟨1579, 5515, false, 0⟩, ⟨1580, 10950, false, 0⟩],
  -- 1224 title james_rhodes: 0 war_machine, 1 iron_patriot
  [⟨1581, 2075, true, 0⟩, ⟨1582, 5511, true, 1⟩],
  -- 1225 title jane_foster: 0 mighty_thor
  [⟨1583, 14717, true, 0⟩],
  -- 1226 title janet_van_dyne: 0 wasp
  [⟨1584, -21000, false, 0⟩],
  -- 1227 title joaquin_torres: 0 falcon
  [⟨1585, 16012, false, 0⟩],
  -- 1228 title john_walker: 0 former_captain_america
  [⟨1586, 16326, false, 0⟩],
  -- 1229 title john_walker_and_olivia: 0 together, 1 separated
  [⟨1587, 16327, false, 0⟩, ⟨1588, 16355, false, 1⟩],
  -- 1230 title laufey: 0 king_of_jotunheim
  [⟨1589, 4005, false, 0⟩],
  -- 1231 title logan@worst: 0 anchor_being_10005
  [⟨1590, 15796, false, 0⟩],
  -- 1232 title loki: 0 king_of_asgard
  [⟨1591, 4037, true, 0⟩, ⟨1592, 6097, true, 0⟩, ⟨1593, 10004, false, 0⟩],
  -- 1233 title loki@tva: 0 guardian_of_multiverse
  [⟨1594, 14882, true, 0⟩, ⟨1595, 18015, false, 0⟩],
  -- 1234 title mandarin_trevor_slattery: 0 actor_posing_as_mandarin
  [⟨1596, 5569, false, 0⟩],
  -- 1235 title mbaku: 0 challenger_for_wakandan_throne
  [⟨1597, 14596, true, 0⟩],
  -- 1236 title michelle_jones: 0 decathlon_captain
  [⟨1598, 9595, true, 0⟩],
  -- 1237 title natasha_romanoff: 0 fugitive
  [⟨1599, 9201, true, 0⟩],
  -- 1238 title nebula: 0 leader_of_knowhere
  [⟨1600, 15292, true, 0⟩],
  -- 1239 title nick_fury: 0 none
  [⟨1601, 8056, false, 0⟩],
  -- 1240 title obadiah_stane: 0 stark_industries_manager
  [⟨1602, 1005, false, 0⟩],
  -- 1241 title okoye: 0 civilian
  [⟨1603, 14545, true, 0⟩],
  -- 1242 title peggy_carter@838: 0 first_avenger
  [⟨1604, 14055, false, 0⟩],
  -- 1243 title pepper_potts: 0 stark_industries_ceo
  [⟨1605, 2022, true, 0⟩],
  -- 1244 title peter_parker: 0 spider_man
  [⟨1606, 13800, false, 0⟩],
  -- 1245 title ramonda: 0 queen_of_wakanda
  [⟨1607, 14508, false, 0⟩],
  -- 1246 title ravonna_renslayer@tva: 0 commander_of_he_who_remains_army
  [⟨1608, 14800, false, 0⟩],
  -- 1247 title raza_al_wazar: 0 ten_rings_leader
  [⟨1609, 1015, false, 0⟩],
  -- 1248 title rocket: 0 rocket_raccoon, 1 guardians_captain
  [⟨1610, 15284, true, 0⟩, ⟨1611, 15292, true, 1⟩],
  -- 1249 title sam_wilson: 0 captain_america
  [⟨1612, 12299, true, 0⟩, ⟨1613, 16005, false, 0⟩],
  -- 1250 title scott_lang: 0 ant_man
  [⟨1614, 8549, true, 0⟩],
  -- 1251 title sersi: 0 prime_eternal
  [⟨1615, 13550, true, 0⟩],
  -- 1252 title shalla_bal@828: 0 herald_of_galactus
  [⟨1616, 16522, false, 0⟩],
  -- 1253 title shuri: 0 queen_of_wakanda, 1 black_panther
  [⟨1617, 14570, false, 0⟩, ⟨1618, 14582, true, 1⟩],
  -- 1254 title soren: 0 maria_hill_impersonator
  [⟨1619, 12899, false, 0⟩],
  -- 1255 title stephen_strange: 0 doctor, 1 not_sorcerer_supreme
  [⟨1620, 9625, false, 0⟩, ⟨1621, 14013, false, 1⟩],
  -- 1256 title steve_rogers: 0 captain_america, 1 none
  [⟨1622, -64400, true, 0⟩, ⟨1623, 9095, true, 1⟩],
  -- 1257 title steve_rogers:father: 0 107th_infantry
  [⟨1624, -64570, false, 0⟩],
  -- 1258 title talos: 0 nick_fury_impersonator
  [⟨1625, 12899, false, 0⟩],
  -- 1259 title tchalla: 0 black_panther, 1 king_of_wakanda
  [⟨1626, 9047, false, 0⟩, ⟨1627, 9415, true, 1⟩, ⟨1628, 9491, true, 1⟩, ⟨1629, 14500, false, 1⟩],
  -- 1260 title thaddeus_ross: 0 us_president, 1 red_hulk, 2 former_us_president, 3 former_president
  [⟨1630, 16002, false, 0⟩, ⟨1631, 16085, true, 1⟩, ⟨1632, 16093, true, 2⟩, ⟨1633, 16310, false, 3⟩],
  -- 1261 title thor: 0 king_of_asgard
  [⟨1634, 10098, true, 0⟩],
  -- 1262 title thunderbolts: 0 new_avengers
  [⟨1635, 16394, true, 0⟩],
  -- 1263 title tony_stark: 0 iron_man
  [⟨1636, 1097, true, 0⟩, ⟨1637, 5598, false, 0⟩],
  -- 1264 title tva: 0 tracker_of_he_who_remains_variants
  [⟨1638, 14890, false, 0⟩],
  -- 1265 title valentina_allegra_de_fontaine: 0 cia_director
  [⟨1639, 14547, false, 0⟩, ⟨1640, 16309, false, 0⟩],
  -- 1266 title valkyrie: 0 valkyrie, 1 ruler_of_new_asgard, 2 king_of_asgard
  [⟨1641, 10040, false, 0⟩, ⟨1642, 12294, true, 1⟩, ⟨1643, 14730, false, 2⟩],
  -- 1267 title victor_von_doom@828: 0 king_of_latveria, 1 god_emperor
  [⟨1644, 18008, false, 0⟩, ⟨1645, 18097, true, 1⟩],
  -- 1268 title wanda_maximoff: 0 scarlet_witch
  [⟨1646, 14020, false, 0⟩],
  -- 1269 title wong: 0 librarian, 1 sorcerer_supreme
  [⟨1647, 9635, false, 0⟩, ⟨1648, 13820, false, 1⟩, ⟨1649, 14012, false, 1⟩],
  -- 1270 title xu_wenwu: 0 ten_rings_leader
  [⟨1650, -1000, true, 0⟩],
  -- 1271 title xu_xialing: 0 ten_rings_leader
  [⟨1651, 13098, true, 0⟩],
  -- 1272 title yelena_belova: 0 black_widow
  [⟨1652, 17076, false, 0⟩]]

/-- Pick out numbered facts of one history. -/
def pick (g : Nat × List Nat) : List Obs := (ledger.getD g.1 []).filter fun o => decide (o.id ∈ g.2)

def GoodGroup (g : Nat × List Nat) : Prop :=
  g.1 < ledger.length ∧ (pick g).Pairwise (Clash (ledger.getD g.1 []))
instance (g) : Decidable (GoodGroup g) := inferInstanceAs (Decidable (_ ∧ _))

theorem good_rivals {g : Nat × List Nat} (h : GoodGroup g) : Rivals ledger (pick g) := by
  refine ⟨ledger.getD g.1 [], ?_, fun o ho => (List.mem_filter.1 ho).1, h.2⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1]; exact List.getElem_mem h.1

/-- The groups of facts that contradict each other. -/
def groups : List (Nat × List Nat) := [(14, [14, 15]), (15, [17, 18]), (23, [27, 28]), (87, [100, 101]), (104, [124, 125]), (125, [149, 152]), (149, [185, 186]), (164, [207, 206]), (164, [209, 208]), (181, [235, 236]), (187, [246, 245]), (191, [255, 256]), (234, [319, 320]), (248, [341, 342]), (249, [345, 346]), (260, [358, 359]), (270, [369, 370]), (306, [415, 416]), (308, [418, 419]), (324, [436, 437, 438]), (326, [440, 441]), (346, [462, 463]), (347, [465, 466]), (379, [501, 502]), (380, [503, 504]), (381, [505, 506]), (382, [507, 508]), (383, [509, 510]), (384, [511, 512]), (423, [552, 553]), (431, [561, 563]), (467, [599, 600]), (469, [605, 603]), (469, [606, 604]), (472, [612, 613]), (507, [659, 658]), (510, [666, 665]), (539, [700, 702]), (568, [735, 736]), (569, [737, 738]), (586, [755, 756]), (591, [762, 763]), (610, [788, 787]), (635, [822, 823]), (635, [824, 825]), (644, [838, 839, 840]), (647, [843, 844]), (661, [867, 866]), (668, [879, 880]), (669, [884, 885]), (672, [889, 890]), (689, [913, 915]), (689, [917, 919]), (689, [921, 922]), (693, [929, 931]), (710, [952, 953]), (770, [1021, 1022]), (772, [1024, 1027]), (810, [1068, 1069]), (811, [1070, 1071]), (845, [1108, 1109]), (846, [1110, 1111, 1112]), (846, [1113, 1114, 1115]), (871, [1147, 1148]), (873, [1150, 1151]), (874, [1152, 1154]), (877, [1157, 1158]), (878, [1159, 1160, 1161, 1162, 1163]), (881, [1166, 1167]), (894, [1189, 1190, 1191]), (894, [1193, 1194, 1195]), (897, [1198, 1199]), (897, [1201, 1204, 1206, 1207, 1200, 1203]), (897, [1202, 1205, 1208, 1209]), (900, [1214, 1215]), (908, [1223, 1224]), (939, [1257, 1256]), (1103, [1431, 1432]), (1116, [1448, 1449]), (1117, [1450, 1451]), (1174, [1510, 1511]), (1195, [1534, 1535]), (1204, [1550, 1551]), (1210, [1560, 1561, 1562]), (1219, [1571, 1572, 1573, 1574]), (1229, [1587, 1588]), (1255, [1620, 1621]), (1260, [1632, 1633]), (1266, [1642, 1643]), (1269, [1648, 1647])]

/-- One smallest set of facts to throw out. -/
def wrong : List Nat := [15, 18, 28, 101, 125, 152, 186, 206, 208, 236, 245, 256, 320, 342, 346, 359, 370, 416, 419, 437, 438, 441, 463, 466, 502, 504, 506, 508, 510, 512, 553, 563, 600, 603, 604, 613, 658, 665, 702, 736, 738, 756, 763, 787, 823, 825, 839, 840, 844, 866, 880, 885, 890, 915, 919, 922, 931, 953, 1022, 1027, 1069, 1071, 1109, 1111, 1112, 1114, 1115, 1148, 1151, 1154, 1158, 1160, 1161, 1162, 1163, 1167, 1190, 1191, 1194, 1195, 1199, 1200, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1215, 1224, 1256, 1432, 1449, 1451, 1511, 1535, 1551, 1561, 1562, 1572, 1573, 1574, 1588, 1621, 1633, 1643, 1647]

theorem groups_good : ∀ g, g ∈ groups → GoodGroup g := by decide +kernel
theorem groups_apart : ((groups.map pick).flatMap (·.map (·.id))).Nodup := by decide +kernel

/-- Throwing out these 108 facts leaves a story that fits all the rest. -/
theorem repaired : Repairs ledger wrong := by
  intro h hh
  exact (consistent_iff h (keep wrong h)).2
    ((by decide +kernel : ∀ h, h ∈ ledger → ∀ a, a ∈ keep wrong h → ∀ b, b ∈ keep wrong h → ¬ Clash h a b) h hh)

/-- And nothing smaller works: at least 108 facts must go. -/
theorem fewest_all {w : List Nat} (r : Repairs ledger w) : 108 ≤ w.length := by
  have := fewest r (groups.map pick) (fun g hg => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg; exact good_rivals (groups_good x hx)) groups_apart
  rwa [show cost (groups.map pick) = 108 by decide +kernel] at this

/-- The groups with no good explanation, by our own judgement (see CLASHES.md). -/
def unexplained : List (Nat × List Nat) := [(270, [369, 370]), (379, [501, 502]), (382, [507, 508]), (384, [511, 512]), (710, [952, 953])]

theorem unexplained_clash : ∀ g, g ∈ unexplained → g ∈ groups ∧ GoodGroup g := by decide +kernel

#print axioms repaired
#print axioms fewest_all
#print axioms unexplained_clash
