/-! The example on the "What is Lean?" page, cut down from TonyBirthday.lean to whole years.

A boy who says "I'm 14" at some moment in 1983 was born in 1969, or in 1968 if his birthday had passed.
A father still expecting him in 1970 means he was born in 1970 or later. -/

/-- Iron Man 3: he is 14 in 1983. -/
abbrev IronMan3 (birth : Nat) : Prop := birth = 1968 ∨ birth = 1969

/-- Endgame: in 1970 he is not born yet. -/
abbrev Endgame (birth : Nat) : Prop := 1970 ≤ birth

/-- No year fits both films. -/
theorem no_year (birth : Nat) : ¬ (IronMan3 birth ∧ Endgame birth) := by
  intro ⟨a, b⟩
  omega

#print axioms no_year
