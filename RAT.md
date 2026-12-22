# The rat did it

**Question: what is to blame for *Avengers: Doomsday*?**

In *Endgame* a rat steps on some controls and frees Scott Lang from the Quantum Realm. `Rat.lean` shows everything else rests on that.

| Event | Needed | Source |
|---|---|---|
| The rat frees Scott | nothing on this list | *Endgame*: "Scott Lang escapes from the Quantum Realm when a rat activates controls" ([wiki](https://marvelcinematicuniverse.fandom.com/wiki/Avengers:_Endgame)) |
| Scott suggests time travel | the rat | *Endgame*: he proposes using the realm "to travel into the past" |
| The Time Heist | Scott's idea | *Endgame* |
| Steve returns the Stones | the heist | *Endgame* |
| Steve stays with Peggy | that trip | *Endgame* |
| The 2012 Loki escapes with the Tesseract | the heist | *Endgame* |
| That Loki meets the TVA | his escape | *Loki* ([wiki](https://marvelcinematicuniverse.fandom.com/wiki/Loki)) |
| He becomes a god holding the multiverse | the TVA | *Loki*, season 2 |
| Loki sends Steve and Peggy to Earth-828 | both men being there | *Doomsday* ([wiki](https://marvelcinematicuniverse.fandom.com/wiki/Avengers:_Doomsday), [recap](https://filmcolossus.com/avengers-doomsday-plot-summary/)) |
| Doom's reactor explodes, killing his family | their arrival | *Doomsday* ([recap](https://filmcolossus.com/avengers-doomsday-plot-summary/)) |
| Doom wants revenge | that explosion | *Doomsday* ([recap](https://filmcolossus.com/avengers-doomsday-plot-summary/)) |
| Doom takes Loki's heart | revenge, and Loki being a god | *Doomsday* ([recap](https://filmcolossus.com/avengers-doomsday-plot-summary/)) |
| The multiverse collapses | the heart | *Doomsday* ([recap](https://filmcolossus.com/avengers-doomsday-plot-summary/)) |

## What Lean proves

- Without the rat, nothing on the list happens (`no_rat_no_doomsday`).
- The rat is the only event that needed nothing before it (`rat_comes_first`).
- **The rat put both men at Peggy's door**, Steve inside and Loki knocking (`both_men_need_rat`).
- In fairness, every other link was needed too (`every_link_needed`).

## Best objections

- **"Doom's own bad sums caused the explosion."** A [fan theory](https://comicbook.com/movies/feature/doomsday-fans-break-down-the-real-reason-dooms-family-died-and-it-was-his-fault/). Recaps of the film agree that the arrival set it off. If *Secret Wars* shows the arrival played no part, this proof fails.
- **"Something else could have freed Scott, or killed Doom's family."** True. The proof is about the events as shown.
- **"The rat needed the van, and the van needed Hank."** The chain could start earlier. It starts here because every later step is somebody's choice or its result, and the rat is the accident.
- **"The rat also saved half the universe."** Also true.
