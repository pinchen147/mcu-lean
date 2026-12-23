/-! # Avengers: Doomsday. Who was the old Steve on the bench?

Endgame: an old Steve gives Sam the shield in 2023, after a long life with Peggy.
Doomsday: Loki warns Steve that the TVA hunts anyone who stays, sends him to Earth-828, and twelve years
later the film leaves him trapped on Battleworld. Fact ids (D1, ...) are in DOOMSDAY.md.
D2, D3 and D5 are assumptions. The plot summary of Endgame calls the old man Rogers, so answer 4 goes against it. -/

inductive Place
  | home        -- the 1949 branch where he finds Peggy
  | earth828
  | earth616
  | battleworld
  | elsewhere   -- any other universe
  deriving DecidableEq

/-- One man's life: where he is at each step of his own life, and whether the TVA erases him. -/
structure Life where
  place : Nat → Place
  dance : Nat
  bench : Option Nat     -- the step at which he sits on the bench, if he ever does
  erased : Bool
  isSteve : Bool         -- false for an impostor

/-- He never leaves the 1949 branch until the trip to the bench. -/
def Stays (l : Life) (b : Nat) : Prop := ∀ k, l.dance ≤ k → k < b → l.place k = .home

/-- He defies Loki's warning ("they will hunt you down"): he stays, and nobody erases him. -/
def DefiesWarning (l : Life) (b : Nat) : Prop := Stays l b ∧ l.erased = false

/-- What we take from the films, and assume about them. `steve` is the man in Doomsday, `old` is the man on the bench. -/
structure Films (steve old : Life) (nomad b : Nat) : Prop where
  d1 : old.bench = some b ∧ old.place b = .earth616      -- the bench, 2023; Doomsday still treats it as real
  d2 : old.erased = false                                 -- assumed: he lived to be old, so nobody erased him
  d3 : old.isSteve = true → old.dance < b ∧ old.place old.dance = .home  -- assumed: if real, he danced with Peggy first
  d4 : steve.place nomad = .battleworld                   -- how Doomsday leaves its Steve
  d5 : steve.bench = some b → nomad < b                   -- assumed: there he is younger than the man on the bench

/-- If you are somewhere now and elsewhere later, there is a step at which you leave. -/
theorem must_leave (place : Nat → Place) (p : Place) (n : Nat) : ∀ d,
    place n = p → place (n + d) ≠ p → ∃ k, n ≤ k ∧ k < n + d ∧ place k = p ∧ place (k + 1) ≠ p
  | 0, h, h' => absurd h h'
  | d + 1, h, h' => by
    by_cases hd : place (n + d) = p
    · exact ⟨n + d, by omega, by omega, hd, h'⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := must_leave place p n d h hd
      exact ⟨k, h1, by omega, h3, h4⟩

/-- He gets out of Battleworld alive and reaches Earth-616 in 2023. -/
def Escapes (l : Life) (nomad b : Nat) : Prop :=
  (∃ k, nomad ≤ k ∧ k < b ∧ l.place k = .battleworld ∧ l.place (k + 1) ≠ .battleworld) ∧ l.place b = .earth616

/-- ANSWER 1. If the man on the bench is Doomsday's Steve, then Steve escapes Battleworld. -/
theorem same_man_escapes {steve old : Life} {nomad b : Nat} (h : Films steve old nomad b)
    (same : old = steve) : Escapes steve nomad b := by
  subst same
  have hlt := h.d5 h.d1.1
  obtain ⟨k, h1, h2, h3, h4⟩ := must_leave old.place .battleworld nomad (b - nomad) h.d4 (by
    rw [show nomad + (b - nomad) = b by omega, h.d1.2]; decide)
  exact ⟨⟨k, h1, by omega, h3, h4⟩, h.d1.2⟩

/-- The four possible answers to "who was on the bench?" -/
inductive Answer (steve old : Life) (nomad b : Nat) : Prop
  /-- the same man, so Steve escapes Battleworld -/
  | same (h : old = steve) (e : Escapes steve nomad b)
  /-- another Steve, who stayed with Peggy and was never erased, against Loki's warning -/
  | stayed (h : old ≠ steve) (r : old.isSteve = true) (w : DefiesWarning old b)
  /-- another Steve, who left the 1949 branch at least once before the bench -/
  | fled (h : old ≠ steve) (r : old.isSteve = true) (k : Nat) (h1 : old.dance ≤ k) (h2 : k < b)
      (h3 : old.place k ≠ .home)
  /-- not Steve -/
  | impostor (h : old ≠ steve) (r : old.isSteve = false)

/-- THE FOUR ANSWERS. Given D1 to D5, it was one of these. -/
theorem four_answers {steve old : Life} {nomad b : Nat} (h : Films steve old nomad b) :
    Answer steve old nomad b := by
  by_cases same : old = steve
  · exact .same same (same_man_escapes h same)
  · by_cases real : old.isSteve = true
    case neg => exact .impostor same (by simpa using real)
    by_cases hs : Stays old b
    · exact .stayed same real ⟨hs, h.d2⟩
    · refine Classical.byContradiction fun hn => hs fun k h1 h2 => ?_
      exact Classical.byContradiction fun hp => hn (.fled same real k h1 h2 hp)

/-- If Steve never gets out of Battleworld and the old man was Steve, then a Steve lived a long life
    after the dance some other way: he stayed and was never erased, or he left for another universe. -/
theorem if_trapped {steve old : Life} {nomad b : Nat} (h : Films steve old nomad b)
    (t : ¬ Escapes steve nomad b) (r : old.isSteve = true) :
    old ≠ steve ∧ (DefiesWarning old b ∨ ∃ k, old.dance ≤ k ∧ k < b ∧ old.place k ≠ .home) := by
  cases four_answers h with
  | same _ e => exact absurd e t
  | stayed h' _ w => exact ⟨h', .inl w⟩
  | fled h' _ k h1 h2 h3 => exact ⟨h', .inr ⟨k, h1, h2, h3⟩⟩
  | impostor _ r' => rw [r] at r'; cases r'

/-! ## D1 to D5 do not say which. Each answer has a story that fits them while the others fail. -/

def trapped : Life := ⟨fun n => if n = 0 then .home else if n = 1 then .earth828 else .battleworld, 0, none, false, true⟩
def escapee : Life :=
  ⟨fun n => if n = 0 then .home else if n = 1 then .earth828 else if n = 2 then .battleworld else .earth616, 0, some 3, false, true⟩
def stayer : Life := ⟨fun n => if n < 3 then .home else .earth616, 0, some 3, false, true⟩
def mover : Life := ⟨fun n => if n = 0 then .home else if n < 3 then .elsewhere else .earth616, 0, some 3, false, true⟩
def impostor : Life := ⟨fun n => if n < 3 then .elsewhere else .earth616, 0, some 3, false, false⟩

theorem trapped_never_escapes : ¬ Escapes trapped 2 3 := by
  intro h; exact absurd h.2 (by decide)

theorem horn1 : Films escapee escapee 2 3 ∧ Escapes escapee 2 3 :=
  have f : Films escapee escapee 2 3 := ⟨by decide, rfl, fun _ => by decide, by decide, fun _ => by decide⟩
  ⟨f, same_man_escapes f rfl⟩

theorem horn2 : Films trapped stayer 2 3 ∧ ¬ Escapes trapped 2 3 ∧ DefiesWarning stayer 3 :=
  ⟨⟨by decide, rfl, fun _ => by decide, by decide, fun h => by cases h⟩, trapped_never_escapes,
    fun k _ h => by show (if k < 3 then Place.home else .earth616) = .home; simp [h], rfl⟩

theorem horn3 : Films trapped mover 2 3 ∧ ¬ Escapes trapped 2 3 ∧ ¬ Stays mover 3 :=
  ⟨⟨by decide, rfl, fun _ => by decide, by decide, fun h => by cases h⟩, trapped_never_escapes,
    fun h => absurd (h 1 (by decide) (by decide)) (by decide)⟩

theorem horn4 : Films trapped impostor 2 3 ∧ ¬ Escapes trapped 2 3 ∧ impostor.isSteve = false :=
  ⟨⟨by decide, rfl, (fun h => by cases h), by decide, (fun h => by cases h)⟩, trapped_never_escapes, rfl⟩

/-! ## Steve's age -/

/-- Born in 1918, leaves 2023, then at most 14 years with Peggy. If she says 126, at least 7 years are missing.
    The 126 is a press report that we could not check. -/
theorem missing_years (atDeparture withPeggy missing : Nat)
    (h1 : atDeparture ≤ 2023 - 1918) (h2 : withPeggy ≤ 13 + 1)
    (h3 : atDeparture + withPeggy + missing = 126) : 7 ≤ missing := by omega

#print axioms same_man_escapes
#print axioms four_answers
#print axioms if_trapped
#print axioms horn1
#print axioms horn2
#print axioms horn3
#print axioms horn4
#print axioms missing_years
