# mcu-lean

A theorem prover reads the Marvel Cinematic Universe and looks for contradictions.

We logged **1,615 plot facts from 39 films**, *Iron Man* to *Avengers: Doomsday*, and **29 from the series *Loki***: 1,644 in all. A script lists the places where they disagree, and [Lean](https://lean-lang.org) checks how many of them can be true together. There are **52 clashes**. 22 are things that moved offscreen, 14 are honest mistakes, 10 are lies and one is a rounded number. **For five we found no good explanation.**

Spoilers for every film below.

## Results

| Question | Answer | Proof |
|---|---|---|
| Which facts clash? | 52 clashes, listed in [CLASHES.md](CLASHES.md). At least 56 of the 1,644 facts must be thrown out, and 56 is enough | `AllFilms.lean` |
| Who caused *Doomsday*? | The rat that freed Ant-Man, if every link we list was needed. Take it away and nothing on the list happens. See [RAT.md](RAT.md) | `Rat.lean` |
| Who was the old Steve on the bench? | Only four answers are left, given five assumptions. See [DOOMSDAY.md](DOOMSDAY.md) | `DoomsdaySteve.lean` |
| When was Tony Stark born? | No date fits both films, if the baby Howard Stark expects in 1970 is Tony. He is 14 in 1983 | `TonyBirthday.lean` |
| Do the dates in films 1 to 23 fit? | No. At least three dated lines must go, and three is enough. It is four if you also trust a newspaper prop we could not check. See [LEDGER.md](LEDGER.md) | `Engine.lean` |

## The five

1. **Natasha's last call to Hulk.** *Age of Ultron*: "We did it. The job is finished." *Ragnarok*: "We don't know where Ultron's headed." Both ask him to "turn this bird around, okay?", so we take them to be one call.
2. **Did Banner know he was making super-soldier serum?** Ross, in *The Incredible Hulk*: "I would never have told him what the project really was." Coulson, in *The Avengers*, says Banner was after the serum's formula.
3. **Tony Stark's birthday**, above.
4. **The Tesseract** was SHIELD's "for over 70 years" in 2012, so since 1942 or earlier. Howard Stark fished it out of the sea after the crash of 1945. Pierce says "that case", and we take him to mean the cube inside.
5. **Steve** "went in the ice 75 years ago", said in 2015. That is 1940. He went in in 1945.

## How it works

One law, and it is our premise: **a thing changes only when a film shows it changing.** Two facts clash when they disagree and we logged no change between them. `Plot.lean` proves that this is the right test: no clashes means a story exists that fits every fact, and any clash means none does.

The search is not trusted. A Python script lists the clashes and proposes the smallest set of facts to throw out. Lean checks that set from scratch, and proves that nothing smaller works.

A fact we throw out still marks the moment when something changed. If you throw out those marks too, the set needs 58 facts. That second number comes from the script, not from Lean.

## What this does not prove

- **The facts are our reading.** Every quote was matched by script to a transcript or a wiki text, not to the screen. Transcripts have errors. We have no full transcript of *Doomsday*.
- **56 is not a count of plot holes.** It includes lies and offscreen moves, and it depends on what was logged.
- **The verdicts are our judgement, not Lean's.** Argue with them in an issue.
- **The rat's links are ours.** Doom's family could have died some other way. Lean proves what follows from the links, not the links.
- **20 more facts are marked unverified** in `facts/` and left out, because the sources do not support them.

## Check it

Install [elan](https://github.com/leanprover/elan), then:

```sh
./check.sh               # every proof: no errors, no shortcuts, standard axioms only
python3 build.py         # rebuild AllFilms.lean and CLASHES.md from facts/
python3 tests/check.py   # recount everything, and check the counts on this page
```

A strict reader raised 620 flags against the first version. Each has a decision in [FACTCHECK.md](FACTCHECK.md).

Found a wrong fact? Fix the line in `facts/`, rebuild and open a pull request. `build.py` holds the names we merged. `facts/*.leads.md` has possible rule-breaking that the engine cannot see yet.

## Sources and licence

Plots and articles from the [MCU Wiki](https://marvelcinematicuniverse.fandom.com/), and dialogue from public transcripts, some of which open with a plot summary. Each fact names its source. No scripts or transcripts are included. Short quotes belong to their owners and are used for commentary. This is a fan project, not affiliated with Marvel or Disney. Code and proofs: [MIT](LICENSE).
