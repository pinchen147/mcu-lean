/-! # The MCU clock engine

Every dated line in the ledger becomes "event b came between lo and hi months after event a".
Lean then (1) searches for clashes, (2) searches for the fewest lines to delete, and
(3) proves both answers. The search is not trusted: `fewest` checks its output from scratch.

Premises: our reading of each line, the story order, and how far a spoken round number may be out.

Fact ids are in LEDGER.md. Films 1-23 only, and only claims about time. -/

inductive Ev
  | zero | announce | ice | wake | newYork | bern | ironMan3 | winterSoldier | steveBorn | ultron | civilWar
  | homecoming | ragnarok | antWasp | infinity | morag | endgame | farFromHome
  | buckyFalls | zolaCaught | vankoDefects | crash | marvel95 | parentsDie | campLehigh | tonyBorn | nanny | tonyCeo
  deriving DecidableEq, Repr
open Ev

structure Fact where
  id : String
  /-- hard facts are story order and the like; only spoken or shown lines may be deleted -/
  hard : Bool
  a : Ev
  b : Ev
  lo : Int
  hi : Int

def far : Int := 100000
/-- `b` is not before `a`. -/
def order (id : String) (a b : Ev) : Fact := ⟨id, true, a, b, 0, far⟩
/-- `b` is about `n` years after `a`, give or take `s` months. -/
def years (s : Int) (id : String) (a b : Ev) (n : Int) : Fact := ⟨id, false, a, b, 12*n - s, 12*n + s⟩
/-- `e` falls in calendar year `y`. -/
def inYear (id : String) (e : Ev) (y : Int) : Fact := ⟨id, false, zero, e, 12*y, 12*y + 11⟩

/-- The ledger. `s` is how many months a person may be out when they round to whole years. -/
def ledger (s : Int) : List Fact := [
  -- story order
  order "O1" wake newYork, order "O2" newYork ironMan3, order "O3" newYork winterSoldier,
  order "O4" winterSoldier ultron, order "O5" ultron civilWar, order "O6" civilWar homecoming,
  order "O7" homecoming infinity, order "O8" ragnarok infinity, order "O9" antWasp infinity,
  ⟨"O10", true, buckyFalls, zolaCaught, 0, 1⟩,          -- the same mission
  order "O11" parentsDie tonyCeo,                       -- Iron Man: Howard dies, then Tony takes over
  -- lines
  inYear "L1" ice 1945,                                 -- Endgame: "I went in the ice in '45"
  ⟨"L2", false, ice, wake, 12*65, 12*70 + 5⟩,           -- First Avenger: "For almost 70 years"
  years 59 "L3" ice wake 70,                            -- Endgame: "Woke up 70 years later" (round number)
  years s "L4" ice ultron 75,                           -- Ultron: "went in the ice 75 years ago"
  inYear "L5" bern 1999,                                -- Iron Man 3: "Bern, Switzerland. 1999."
  years s "L6" bern ironMan3 13,                        -- Iron Man 3: "13 years ago"
  inYear "L7" steveBorn 1918,                           -- Winter Soldier: "Rogers, Steven, born 1918"
  ⟨"L8", false, steveBorn, winterSoldier, 12*95, 12*96⟩,-- Winter Soldier: "I'm 95"
  years s "L9" announce civilWar 8,                     -- Civil War: "eight years since Mr Stark announced"
  years s "L10" newYork civilWar 4,                     -- Civil War: "For the past four years"
  ⟨"L11", false, newYork, homecoming, 12*8 - s, far⟩,   -- Homecoming: "Eight years, not a word"
  years s "L12" newYork infinity 6,                     -- Infinity War: "inside my head for six years"
  years s "L13" ultron ragnarok 2,                      -- Ragnarok: "Ultron. That was two years ago"
  years s "L14" civilWar antWasp 2,                     -- Ant-Man and the Wasp: two years' house arrest, nearly up
  inYear "L15" morag 2014,                              -- Endgame: "the only ones in 2014"
  years s "L16" morag endgame 9,                        -- Endgame: "nine years in the future"
  years s "L17" infinity endgame 5,                     -- Endgame: "Five years ago, we lost"
  ⟨"L18", false, endgame, farFromHome, 7, 9⟩,           -- Far From Home: "eight months ago"
  inYear "L19" zolaCaught 1945,                         -- Winter Soldier: "took me prisoner in 1945"
  inYear "L20" buckyFalls 1944,                         -- Winter Soldier: museum display, second-hand, not checked
  inYear "L21" vankoDefects 1963,                       -- Iron Man 2: "defected ... in 1963"
  inYear "L22" vankoDefects 1966,                       -- Iron Man 2: newspaper, second-hand, not checked
  inYear "L23" crash 1989, years s "L24" crash marvel95 6,  -- Captain Marvel: "Six years ago. 1989."
  ⟨"L25", false, zero, parentsDie, 12*1991 + 11, 12*1991 + 11⟩,  -- Civil War: "December 16, 1991"
  inYear "L26" campLehigh 1970,                         -- Endgame: "1970"
  ⟨"L27", false, campLehigh, tonyBorn, 0, 9⟩,           -- Endgame: Howard is about to become a father. Premise: of Tony
  inYear "L28" nanny 1983,                              -- Iron Man 3: "1983, all right?"
  ⟨"L29", false, tonyBorn, nanny, 12*14, 12*15⟩,        -- Iron Man 3: "I'm 14 years old"
  ⟨"L30", false, tonyBorn, tonyCeo, 12*21, 12*22⟩ ]     -- Iron Man: "at age 21 ... the new CEO"

/-! ## Meaning, and a checker for clashes -/

abbrev Clock := Ev → Int
def Sat (t : Clock) (f : Fact) : Prop := f.lo ≤ t f.b - t f.a ∧ t f.b - t f.a ≤ f.hi
instance (t f) : Decidable (Sat t f) := inferInstanceAs (Decidable (_ ∧ _))

/-- A chain of ledger lines, each used forwards (`true`) or backwards. -/
abbrev Chain := List (Nat × Bool)

/-- Follow a chain from `x`: where it ends, and the most time it allows to pass. -/
def walk (L : List Fact) : Ev → Chain → Option (Ev × Int)
  | x, [] => some (x, 0)
  | x, (i, fwd) :: r =>
    match L[i]? with
    | none => none
    | some f =>
      if fwd then if f.a = x then (walk L f.b r).map fun p => (p.1, p.2 + f.hi) else none
      else if f.b = x then (walk L f.a r).map fun p => (p.1, p.2 - f.lo) else none

/-- A clash: a chain back to its own start that allows less than no time. -/
def clashes (L : List Fact) (x : Ev) (c : Chain) : Bool :=
  match walk L x c with
  | some (y, w) => decide (y = x) && decide (w < 0)
  | none => false

theorem walk_sound (L : List Fact) (t : Clock) : ∀ (c : Chain) (x y : Ev) (w : Int),
    (∀ p, p ∈ c → ∀ f, L[p.1]? = some f → Sat t f) → walk L x c = some (y, w) → t y - t x ≤ w
  | [], x, y, w, _, h => by simp only [walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; omega
  | (i, fwd) :: r, x, y, w, hs, h => by
    have ih := walk_sound L t r
    have hr : ∀ p, p ∈ r → ∀ f, L[p.1]? = some f → Sat t f := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    unfold walk at h
    split at h
    · cases h
    · next f hf =>
      have hsat : Sat t f := hs (i, fwd) List.mem_cons_self f hf
      unfold Sat at hsat
      split at h <;> split at h
      · next hx =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨y', w'⟩, hw, rfl, rfl⟩ := h
        have := ih _ _ _ hr hw
        subst hx; simp only; omega
      · cases h
      · next hx =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨y', w'⟩, hw, rfl, rfl⟩ := h
        have := ih _ _ _ hr hw
        subst hx; simp only; omega
      · cases h

/-! ## The fewest deletions -/

def isHard (L : List Fact) (i : Nat) : Bool := match L[i]? with | some f => f.hard | none => false
/-- The deletable lines a clash uses. -/
def lines (L : List Fact) (c : Chain) : List Nat := (c.map (·.1)).filter fun i => !isHard L i

/-- Deleting the lines `D` (never story order) leaves a possible timeline. -/
def Repairs (L : List Fact) (D : List Nat) : Prop :=
  (∀ i, i ∈ D → isHard L i = false) ∧ ∃ t : Clock, ∀ i f, L[i]? = some f → i ∉ D → Sat t f

theorem clash_needs_deletion {L : List Fact} {D x c} (h : clashes L x c = true) (r : Repairs L D) :
    ∃ i, i ∈ lines L c ∧ i ∈ D := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨hD, t, ht⟩ := r
  unfold clashes at h
  split at h
  · next y w hw =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := walk_sound L t c x y w (fun p hp f hf => ht p.1 f hf fun hd => hn
      ⟨p.1, List.mem_filter.2 ⟨List.mem_map_of_mem hp, by simp [hD _ hd]⟩, hd⟩) hw
    rw [h.1] at this; omega
  · cases h

/-- Clashes that share no line need one deletion each. -/
theorem disjoint_bound : ∀ (S : List (List Nat)) (D : List Nat),
    S.Pairwise (fun a b => ∀ i, i ∈ a → i ∉ b) → (∀ s, s ∈ S → ∃ i, i ∈ s ∧ i ∈ D) → S.length ≤ D.length
  | [], _, _, _ => Nat.zero_le _
  | s :: S, D, hp, hh => by
    obtain ⟨i, his, hiD⟩ := hh s List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    have := disjoint_bound S (D.erase i) h2 fun s' hs' => by
      obtain ⟨j, hj, hjD⟩ := hh s' (List.mem_cons_of_mem _ hs')
      have : j ≠ i := fun e => h1 s' hs' i his (e ▸ hj)
      exact ⟨j, hj, (List.mem_erase_of_ne this).2 hjD⟩
    have hl := List.length_erase_of_mem hiD
    have hpos := List.length_pos_of_mem hiD
    simp only [List.length_cons]; omega

/-- An answer: the lines to delete, a timeline that then works, and clashes that share no line. -/
structure Answer where
  delete : List Nat
  timeline : List (Ev × Int)
  proof : List (Ev × Chain)

def Answer.clock (A : Answer) : Clock := fun e => (A.timeline.lookup e).getD 0

def Answer.valid (L : List Fact) (A : Answer) : Bool :=
  A.delete.all (fun i => !isHard L i) &&
  (List.range L.length).all (fun i => A.delete.contains i ||
    match L[i]? with | some f => decide (Sat A.clock f) | none => true) &&
  A.proof.all (fun p => clashes L p.1 p.2) &&
  decide ((A.proof.map fun p => lines L p.2).Pairwise fun a b => ∀ i, i ∈ a → i ∉ b) &&
  A.proof.length == A.delete.length

/-- A valid answer really is a repair, and no repair deletes fewer lines. -/
theorem fewest {L : List Fact} {A : Answer} (h : A.valid L = true) :
    Repairs L A.delete ∧ ∀ D, Repairs L D → A.delete.length ≤ D.length := by
  simp only [Answer.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', List.mem_range, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨h1, A.clock, fun i f hf hi => ?_⟩, fun D hD => ?_⟩
  · have hlt : i < L.length := (List.getElem?_eq_some_iff.1 hf).1
    rcases h2 i hlt with h | h
    · exact absurd h hi
    · rw [hf] at h; simpa using h
  · have := disjoint_bound _ D h4 fun s hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
      exact clash_needs_deletion (h3 p hp) hD
    simpa [h5] using this

/-! ## The search (untrusted) -/

def events : List Ev := [zero, announce, ice, wake, newYork, bern, ironMan3, winterSoldier, steveBorn, ultron,
  civilWar, homecoming, ragnarok, antWasp, infinity, morag, endgame, farFromHome, buckyFalls, zolaCaught,
  vankoDefects, crash, marvel95, parentsDie,
  campLehigh, tonyBorn, nanny, tonyCeo]

structure Edge where
  u : Ev
  v : Ev
  w : Int
  step : Nat × Bool

def edges (L : List Fact) (D : List Nat) : List Edge :=
  (List.range L.length).flatMap fun i => if D.contains i then [] else
    match L[i]? with
    | some f => [⟨f.a, f.b, f.hi, (i, true)⟩, ⟨f.b, f.a, -f.lo, (i, false)⟩]
    | none => []

abbrev State := List (Ev × Int × Option Edge)
def State.at (s : State) (e : Ev) : Int × Option Edge := (s.lookup e).getD (0, none)
def relax (es : List Edge) (s : State) : State := es.foldl (fun s e =>
  if (s.at e.u).1 + e.w < (s.at e.v).1 then s.map fun p => if p.1 = e.v then (e.v, (s.at e.u).1 + e.w, some e) else p
  else s) s

def back (s : State) : Nat → Ev → Ev
  | 0, x => x
  | n+1, x => match (s.at x).2 with | some e => back s n e.u | none => x
def loop (s : State) (goal : Ev) : Nat → Ev → Chain → Chain
  | 0, _, c => c
  | n+1, x, c => match (s.at x).2 with
    | some e => if e.u = goal then e.step :: c else loop s goal n e.u (e.step :: c)
    | none => c

/-- Either a clash among the lines not in `D`, or a timeline that fits them all. -/
def solve (L : List Fact) (D : List Nat) : Sum (Ev × Chain) (List (Ev × Int)) :=
  let es := edges L D
  let s := (List.range (events.length + 1)).foldl (fun s _ => relax es s) (events.map fun e => (e, 0, none))
  match es.find? fun e => (s.at e.u).1 + e.w < (s.at e.v).1 with
  | some e => let x := back s events.length e.v; .inl (x, loop s x (events.length + 1) x [])
  | none => let z := (s.at zero).1; .inr (s.map fun p => (p.1, p.2.1 - z))

/-- Clashes sharing no line, found greedily. -/
def separate (L : List Fact) : Nat → List Nat → List (Ev × Chain)
  | 0, _ => []
  | n+1, D => match solve L D with
    | .inl c => c :: separate L n (D ++ lines L c.2)
    | .inr _ => []

/-- Every way to repair the ledger with at most `n` further deletions, by branching on clashes. -/
def repairs (L : List Fact) : Nat → List Nat → List (List Nat × List (Ev × Int))
  | n, D => match solve L D with
    | .inr t => [(D, t)]
    | .inl c => match n with
      | 0 => []
      | n+1 => (lines L c.2).flatMap fun i => repairs L n (D ++ [i])

/-! ## The answers -/

/-- Rounding out by up to 6 months. Deletes [L21, L12, L4, L28]. -/
def answer6 : Answer :=
  ⟨[31, 22, 14, 38], [(zero, 0), (announce, 24090), (ice, 23345), (wake, 24126), (newYork, 24126),
   (bern, 23999), (ironMan3, 24161), (winterSoldier, 24179), (steveBorn, 23027), (ultron, 24180),
   (civilWar, 24180), (homecoming, 24216), (ragnarok, 24210), (antWasp, 24210), (infinity, 24216),
   (morag, 24168), (endgame, 24270), (farFromHome, 24277), (buckyFalls, 23339), (zolaCaught, 23340),
   (vankoDefects, 23603), (crash, 23879), (marvel95, 23957), (parentsDie, 23903), (campLehigh, 23651),
   (tonyBorn, 23660), (nanny, 23840), (tonyCeo, 23924)], [(zero, [(31, true), (32, false)]), (newYork,
   [(22, true), (6, false), (21, false)]), (ragnarok, [(23, false), (14, false), (11, false), (25,
   true), (26, true), (27, false), (7, false)]), (tonyBorn, [(37, false), (36, false), (38, true), (39,
   false)])]⟩

theorem fewest_6 : Repairs (ledger 6) answer6.delete ∧
    ∀ D, Repairs (ledger 6) D → 4 ≤ D.length :=
  fewest (A := answer6) (by decide +kernel)

/-- Rounding out by up to 11 months. Deletes [L21, L12, L10, L27]. -/
def answer11 : Answer :=
  ⟨[31, 22, 20, 37], [(zero, 0), (announce, 24144), (ice, 23340), (wake, 24157), (newYork, 24157),
   (bern, 23999), (ironMan3, 24166), (winterSoldier, 24179), (steveBorn, 23027), (ultron, 24229),
   (civilWar, 24229), (homecoming, 24242), (ragnarok, 24242), (antWasp, 24242), (infinity, 24242),
   (morag, 24179), (endgame, 24291), (farFromHome, 24298), (buckyFalls, 23339), (zolaCaught, 23340),
   (vankoDefects, 23603), (crash, 23879), (marvel95, 23962), (parentsDie, 23903), (campLehigh, 23651),
   (tonyBorn, 23639), (nanny, 23807), (tonyCeo, 23903)], [(zero, [(31, true), (32, false)]), (newYork,
   [(22, true), (6, false), (21, false)]), (newYork, [(20, true), (4, false), (14, false), (11, false),
   (15, true), (16, true), (1, false)]), (zero, [(38, true), (39, false), (37, false), (36, false)])]⟩

theorem fewest_11 : Repairs (ledger 11) answer11.delete ∧
    ∀ D, Repairs (ledger 11) D → 4 ≤ D.length :=
  fewest (A := answer11) (by decide +kernel)

/-! ## The same, without the two lines we could not check

L20 (a museum display) and L22 (a newspaper) come second-hand from an article. Without them the answer is three. -/

def checked (s : Int) : List Fact := (ledger s).filter fun f => f.id != "L20" && f.id != "L22"

/-- Rounding out by up to 6 months. Deletes [L12, L4, L28]. -/
def checked6 : Answer :=
  ⟨[22, 14, 36], [(zero, 0), (announce, 24090), (ice, 23345), (wake, 24126), (newYork, 24126),
   (bern, 23999), (ironMan3, 24161), (winterSoldier, 24179), (steveBorn, 23027), (ultron, 24180),
   (civilWar, 24180), (homecoming, 24216), (ragnarok, 24210), (antWasp, 24210), (infinity, 24216),
   (morag, 24168), (endgame, 24270), (farFromHome, 24277), (buckyFalls, 23339), (zolaCaught, 23340),
   (vankoDefects, 23556), (crash, 23879), (marvel95, 23957), (parentsDie, 23903), (campLehigh, 23651),
   (tonyBorn, 23660), (nanny, 23840), (tonyCeo, 23924)], [(newYork,
   [(22, true), (6, false), (21, false)]), (ragnarok, [(23, false), (14, false), (11, false), (25, true), (26, true), (27, false), (7, false)]), (tonyBorn, [(35, false), (34, false), (36, true), (37, false)])]⟩

theorem fewest_checked_6 : Repairs (checked 6) checked6.delete ∧
    ∀ D, Repairs (checked 6) D → 3 ≤ D.length :=
  fewest (A := checked6) (by decide +kernel)

/-- Rounding out by up to 11 months. Deletes [L12, L10, L27]. -/
def checked11 : Answer :=
  ⟨[22, 20, 35], [(zero, 0), (announce, 24144), (ice, 23340), (wake, 24157), (newYork, 24157),
   (bern, 23999), (ironMan3, 24166), (winterSoldier, 24179), (steveBorn, 23027), (ultron, 24229),
   (civilWar, 24229), (homecoming, 24242), (ragnarok, 24242), (antWasp, 24242), (infinity, 24242),
   (morag, 24179), (endgame, 24291), (farFromHome, 24298), (buckyFalls, 23339), (zolaCaught, 23340),
   (vankoDefects, 23556), (crash, 23879), (marvel95, 23962), (parentsDie, 23903), (campLehigh, 23651),
   (tonyBorn, 23639), (nanny, 23807), (tonyCeo, 23903)], [(newYork,
   [(22, true), (6, false), (21, false)]), (newYork, [(20, true), (4, false), (14, false), (11, false),
   (15, true), (16, true), (1, false)]), (zero, [(36, true), (37, false), (35, false), (34, false)])]⟩

theorem fewest_checked_11 : Repairs (checked 11) checked11.delete ∧
    ∀ D, Repairs (checked 11) D → 3 ≤ D.length :=
  fewest (A := checked11) (by decide +kernel)

#print axioms fewest
#print axioms fewest_6
#print axioms fewest_11
#print axioms fewest_checked_6
#print axioms fewest_checked_11
