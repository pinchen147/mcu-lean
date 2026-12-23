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
