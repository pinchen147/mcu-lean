# mcu-lean

A theorem prover reads the Marvel Cinematic Universe and looks for contradictions.

We logged **1,653 plot facts from 39 films**, *Iron Man* to *Avengers: Doomsday*, and gave them to [Lean](https://lean-lang.org). It found **87 clashes**. Most are lies, mistakes or things that moved offscreen. **Five have no good explanation.**

Spoilers for every film below.

## Results

| Question | Answer | Proof |
|---|---|---|
| Which facts clash? | 87 clashes, listed in [CLASHES.md](CLASHES.md). At least 108 of the 1,653 facts must be thrown out, and 108 is enough | `AllFilms.lean` |
| Who caused *Doomsday*? | The rat that freed Ant-Man. Take it away and nothing on the chain happens. See [RAT.md](RAT.md) | `Rat.lean` |
| Who was the old Steve on the bench? | Only four answers are left. See [DOOMSDAY.md](DOOMSDAY.md) | `DoomsdaySteve.lean` |
| When was Tony Stark born? | Never: he is 14 in 1983 and not yet born in 1970 | `TonyBirthday.lean` |
| Do the dates in films 1 to 23 fit? | No. At least four dated lines must go, and four is enough. See [LEDGER.md](LEDGER.md) | `Engine.lean` |

## The five

1. **Natasha's last call to Hulk.** *Age of Ultron*: "We did it. The job is finished." The replay in *Ragnarok*: "We don't know where Ultron's headed."
2. **Did Banner know he was making super-soldier serum?** *The Incredible Hulk*: "I would never have told him what the project really was." *The Avengers* says he was trying to recreate it.
3. **Tony Stark's birthday**, above.
4. **The Tesseract** was SHIELD's "for over 70 years" in 2012, so since before 1942. Howard Stark found it after the 1945 crash.
5. **Steve** "went in the ice 75 years ago", said in 2015. That is 1940. He went in in 1945.

## How it works

One law: **a thing changes only when a film shows it changing.** Two facts clash when they disagree and no film shows a change between them. `Plot.lean` proves this is complete: no clashes means a story exists that fits every fact, and any clash means none does.

The search is not trusted. A Python script proposes the answer and Lean checks it from scratch.

## What this does not prove

- **The facts are our reading.** Every quote was matched by script to a transcript or a wiki plot, not to the screen. Transcripts have errors. *Doomsday* has no full transcript.
- **108 is not a count of plot holes.** It includes lies, offscreen moves and labels that differ between readers, and it depends on what was logged.
- **The verdicts are our judgement, not Lean's.** Argue with them in an issue.
- The rat proof covers events as shown. Doom's family could have died some other way.

## Check it

Install [elan](https://github.com/leanprover/elan), then:

```sh
./check.sh            # every proof: no errors, no shortcuts, standard axioms only
python3 build.py      # rebuild AllFilms.lean and CLASHES.md from facts/
```

Found a wrong fact? Fix the line in `facts/`, rebuild and open a pull request. `facts/*.leads.md` has rule-breaking the engine cannot see yet, such as the Eternals helping Odin.

## Sources and licence

Plots from the [MCU Wiki](https://marvelcinematicuniverse.fandom.com/) and dialogue from public transcripts, cited per fact. No scripts or transcripts are included. Short quotes belong to their owners and are used for commentary. This is a fan project, not affiliated with Marvel or Disney. Code and proofs: [MIT](LICENSE).
