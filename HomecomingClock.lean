/-! The eight-year problem, in months. Fact ids are in LEDGER.md. No calendar years are used.
    Homecoming's "eight years" clashes with Infinity War's "six years", because Homecoming comes first.
    Premise: Toomes counts from the clean-up after the Battle of New York. He does not say so. -/

structure Clock where
  newYork : Int       -- the Battle of New York (The Avengers)
  homecoming : Int    -- Toomes's scene in Homecoming
  infinity : Int      -- Tony's scene in Infinity War

inductive Fact | toomes | tony | order
  deriving DecidableEq

/-- `slack` is how many months Toomes may round up, and Tony may round down. Only these two sides matter here. -/
def Holds (slack : Int) (c : Clock) : Fact → Prop
  | .toomes => 96 - slack ≤ c.homecoming - c.newYork   -- M1: "Eight years"
  | .tony   => c.infinity - c.newYork ≤ 72 + slack     -- M2: "six years"
  | .order  => c.homecoming ≤ c.infinity               -- M3: Homecoming comes first

/-- Even if both men are out by up to 11 months, the three facts cannot all hold. -/
theorem clash (c : Clock) (s : Int) (hs : s < 12) : ¬ ∀ f, Holds s c f := by
  intro h
  have a : 96 - s ≤ c.homecoming - c.newYork := h .toomes
  have b : c.infinity - c.newYork ≤ 72 + s := h .tony
  have d : c.homecoming ≤ c.infinity := h .order
  omega

/-- The limit is exact: at 12 months out each, they fit. -/
theorem limit_exact : ∃ c, ∀ f, Holds 12 c f :=
  ⟨⟨0, 84, 84⟩, by intro f; cases f <;> simp [Holds]⟩

def without : Fact → Clock
  | .toomes => ⟨0, 60, 72⟩
  | .tony   => ⟨0, 96, 100⟩
  | .order  => ⟨0, 96, 72⟩

/-- Drop any one fact and the other two fit, with no rounding at all. -/
theorem minimal (f : Fact) : (∀ g, g ≠ f → Holds 0 (without f) g) ∧ ¬ Holds 0 (without f) f := by
  cases f <;> refine ⟨fun g hg => ?_, ?_⟩ <;> (try cases g) <;> simp_all [Holds, without]

#print axioms clash
#print axioms limit_exact
#print axioms minimal
