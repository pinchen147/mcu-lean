/-! # Who is to blame for Avengers: Doomsday?

Each event lists what it needed. Take one event away and see what still happens.
The list is our premise: we read each link from the sources in RAT.md, and we assume that nothing else could have
done its job. Lean does not prove the links. It proves what follows from them. -/

inductive Event
  | ratFreesScott | scottSuggestsTimeTravel | timeHeist
  | steveReturnsStones | steveStaysWithPeggy
  | loki2012Escapes | lokiMeetsTVA | lokiBecomesGod
  | lokiSendsSteveTo828 | doomsReactorExplodes | doomWantsRevenge
  | doomTakesLokisHeart | multiverseCollapses
  deriving DecidableEq

open Event

/-- What each event needed. PREMISE: every link here is ours. -/
def needs : Event → List Event
  | ratFreesScott => []
  | scottSuggestsTimeTravel => [ratFreesScott]
  | timeHeist => [scottSuggestsTimeTravel]
  | steveReturnsStones => [timeHeist]
  | steveStaysWithPeggy => [steveReturnsStones]
  | loki2012Escapes => [timeHeist]
  | lokiMeetsTVA => [loki2012Escapes]
  | lokiBecomesGod => [lokiMeetsTVA]
  | lokiSendsSteveTo828 => [steveStaysWithPeggy, lokiMeetsTVA]
  | doomsReactorExplodes => [lokiSendsSteveTo828]
  | doomWantsRevenge => [doomsReactorExplodes]
  | doomTakesLokisHeart => [doomWantsRevenge, lokiBecomesGod]
  | multiverseCollapses => [doomTakesLokisHeart]

/-- An event happens if nobody took it away and everything it needed happened. -/
inductive Happens (gone : Event → Prop) : Event → Prop
  | intro (e : Event) (here : ¬ gone e) (all : ∀ n, n ∈ needs e → Happens gone n) : Happens gone e

theorem need {gone : Event → Prop} {e n : Event} (h : Happens gone e) (hn : n ∈ needs e) : Happens gone n := by
  cases h with | intro _ _ all => exact all n hn

theorem here {gone : Event → Prop} {e : Event} (h : Happens gone e) : ¬ gone e := by
  cases h with | intro _ h _ => exact h

/-- Nothing taken away: all 13 events happen. -/
theorem as_shown : ∀ e, Happens (fun _ => False) e := by
  have a := Happens.intro (gone := fun _ => False) ratFreesScott id (by simp [needs])
  have b := Happens.intro scottSuggestsTimeTravel id (by simpa [needs] using a)
  have c := Happens.intro timeHeist id (by simpa [needs] using b)
  have d := Happens.intro steveReturnsStones id (by simpa [needs] using c)
  have e := Happens.intro steveStaysWithPeggy id (by simpa [needs] using d)
  have f := Happens.intro loki2012Escapes id (by simpa [needs] using c)
  have g := Happens.intro lokiMeetsTVA id (by simpa [needs] using f)
  have h := Happens.intro lokiBecomesGod id (by simpa [needs] using g)
  have i := Happens.intro lokiSendsSteveTo828 id (by simpa [needs] using ⟨e, g⟩)
  have j := Happens.intro doomsReactorExplodes id (by simpa [needs] using i)
  have k := Happens.intro doomWantsRevenge id (by simpa [needs] using j)
  have l := Happens.intro doomTakesLokisHeart id (by simpa [needs] using ⟨k, h⟩)
  have m := Happens.intro multiverseCollapses id (by simpa [needs] using l)
  intro x; cases x <;> assumption

/-- Every event in the story rests on the rat. -/
theorem all_need_rat {gone : Event → Prop} {e : Event} (h : Happens gone e) : Happens gone ratFreesScott := by
  induction h with
  | intro e here all ih =>
    cases e
    case ratFreesScott => exact .intro _ here all
    all_goals exact ih _ (List.mem_cons_self ..)

/-- THE RAT DID IT, given the links above. Take away the rat, and nothing on the list happens. -/
theorem no_rat_no_doomsday {gone : Event → Prop} (g : gone ratFreesScott) : ∀ e, ¬ Happens gone e :=
  fun _ h => here (all_need_rat h) g

/-- The rat is the only event on the list that needed nothing before it. -/
theorem rat_comes_first : ∀ e, needs e = [] ↔ e = ratFreesScott := by
  intro e; cases e <;> simp [needs]

/-- Without the rat, Steve does not stay with Peggy and that Loki never meets the TVA. -/
theorem both_men_need_rat {gone : Event → Prop} (g : gone ratFreesScott) :
    ¬ Happens gone steveStaysWithPeggy ∧ ¬ Happens gone lokiMeetsTVA :=
  ⟨no_rat_no_doomsday g _, no_rat_no_doomsday g _⟩

/-- To be fair to the rat: every other event was needed too. Remove any one and the collapse does not happen. -/
theorem every_link_needed (x : Event) : ¬ Happens (· = x) multiverseCollapses := by
  intro m
  have l := need m (n := doomTakesLokisHeart) (by simp [needs])
  have k := need l (n := doomWantsRevenge) (by simp [needs])
  have h := need l (n := lokiBecomesGod) (by simp [needs])
  have j := need k (n := doomsReactorExplodes) (by simp [needs])
  have i := need j (n := lokiSendsSteveTo828) (by simp [needs])
  have e := need i (n := steveStaysWithPeggy) (by simp [needs])
  have g := need i (n := lokiMeetsTVA) (by simp [needs])
  have d := need e (n := steveReturnsStones) (by simp [needs])
  have f := need g (n := loki2012Escapes) (by simp [needs])
  have c := need d (n := timeHeist) (by simp [needs])
  have b := need c (n := scottSuggestsTimeTravel) (by simp [needs])
  have a := need b (n := ratFreesScott) (by simp [needs])
  cases x
  · exact here a rfl
  · exact here b rfl
  · exact here c rfl
  · exact here d rfl
  · exact here e rfl
  · exact here f rfl
  · exact here g rfl
  · exact here h rfl
  · exact here i rfl
  · exact here j rfl
  · exact here k rfl
  · exact here l rfl
  · exact here m rfl

#print axioms as_shown
#print axioms no_rat_no_doomsday
#print axioms rat_comes_first
#print axioms both_men_need_rat
#print axioms every_link_needed
