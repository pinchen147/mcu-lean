/-! Tony Stark has no birthday that fits both films. Iron Man 3 needs a birth by 1969; Endgame needs 1970 or later.
    Premises, not proved here: the child Howard expects in 1970 is Tony, and the 1970 that the Avengers visit
    gives him the same birthday as his own. The visitors arrive after the pregnancy has begun.
    Fact ids are in LEDGER.md.
    A day is `31 * (month - 1) + (day - 1)`, which orders the days of a year correctly. -/

structure Date where
  year : Int
  day : Int

/-- A day index in range. It also lets through dates that do not exist, such as 31 February. That makes the
    impossibility below stronger, not weaker. -/
def Date.ok (d : Date) : Prop := 0 ≤ d.day ∧ d.day < 372

/-- 16 December. -/
def dec16 : Int := 31 * 11 + 15

/-- Age in completed years on date `d` for someone born on `b`. -/
def age (b d : Date) : Int := d.year - b.year - if d.day < b.day then 1 else 0

structure Life where
  birth : Date
  nanny : Date      -- the moment Tony describes in Iron Man 3
  takeover : Date   -- he becomes CEO

structure Facts (l : Life) : Prop where
  valid : l.birth.ok ∧ l.nanny.ok ∧ l.takeover.ok
  l28_29 : l.nanny.year = 1983 ∧ age l.birth l.nanny = 14             -- Iron Man 3
  l30 : age l.birth l.takeover = 21                                -- Iron Man
  l25_O11 : 1991 < l.takeover.year ∨                                   -- Civil War, and Iron Man's order:
       (l.takeover.year = 1991 ∧ dec16 ≤ l.takeover.day)          --   Howard dies, then Tony takes over

/-- Without Endgame, the three ages force the birthday: born after 16 December 1969, and CEO before the end of December 1991. -/
theorem birthday (l : Life) (h : Facts l) :
    l.birth.year = 1969 ∧ dec16 < l.birth.day ∧
    l.takeover.year = 1991 ∧ dec16 ≤ l.takeover.day ∧ l.takeover.day < l.birth.day := by
  obtain ⟨⟨hb, hn, ht⟩, ⟨h1, h2⟩, h3, h4⟩ := h
  unfold Date.ok at *
  unfold age at *
  unfold dec16 at *
  split at h2 <;> split at h3 <;> omega

/-- The facts are consistent: born 25 December 1969, CEO on 20 December 1991. -/
theorem possible : ∃ l, Facts l :=
  ⟨⟨⟨1969, 365⟩, ⟨1983, 368⟩, ⟨1991, 360⟩⟩,
    ⟨by simp [Date.ok], by decide, by decide, by decide⟩⟩

/-- CONTRADICTED: "1983 ... I'm 14 years old" (Iron Man 3) against a father still expecting him in
    1970 (Endgame). No birthday fits both, if that child is Tony. -/
theorem no_birthday (birth nanny lehigh : Date)
    (l28 : nanny.year = 1983) (l29 : age birth nanny = 14)
    (l26 : lehigh.year = 1970) (l27 : lehigh.year < birth.year ∨
      (lehigh.year = birth.year ∧ lehigh.day ≤ birth.day)) : False := by
  unfold age at l29
  split at l29 <;> omega

/-- Any birthday in 1970 contradicts the ages. (29 May 1970 is often given for him. We have no source for it.) -/
theorem not_may_1970 (l : Life) (h : Facts l) : l.birth.year ≠ 1970 := by
  have := (birthday l h).1; omega

#print axioms no_birthday
#print axioms birthday
#print axioms possible
#print axioms not_may_1970
