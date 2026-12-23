# Ledger

Time claims from films 1 to 23. Quotes come from viewer transcripts. **None has been checked on screen.** L20 and L22 are worse: an article describes a prop, and nothing we have confirms it.

`Engine.lean` proves that at least four of these lines must go, whether spoken round numbers may be out by 6 months or by 11. Without L20 and L22 it is three.

| id | Film or source | Quote | How we read it |
|---|---|---|---|
| L1 | [Endgame](https://scrapsfromtheloft.com/movies/avengers-endgame-transcript/) | "I went in the ice in '45" | Steve froze in 1945 |
| L2 | [The First Avenger](https://www.springfieldspringfield.co.uk/movie_script.php?movie=captain-america-the-first-avenger) | "For almost 70 years." | He woke 65 years to 70 years and 5 months later |
| L3 | [Endgame](https://scrapsfromtheloft.com/movies/avengers-endgame-transcript/) | "Woke up 70 years later." | Round number, so 59 months of leeway either way |
| L4 | [Age of Ultron](https://www.springfieldspringfield.co.uk/movie_script.php?movie=avengers-age-of-ultron) | "went in the ice 75 years ago" | Ultron is 75 years after the ice |
| L5 | [Iron Man 3](https://www.springfieldspringfield.co.uk/movie_script.php?movie=iron-man-3) | "Bern, Switzerland. 1999." |  |
| L6 | [Iron Man 3](https://www.springfieldspringfield.co.uk/movie_script.php?movie=iron-man-3) | "13 years ago" | Killian invited Tony at the 1999 party |
| L7 | [The Winter Soldier](https://www.springfieldspringfield.co.uk/movie_script.php?movie=captain-america-the-winter-soldier) | "born 1918" | Steve |
| L8 | [The Winter Soldier](https://www.springfieldspringfield.co.uk/movie_script.php?movie=captain-america-the-winter-soldier) | "I'm 95, I'm not dead." | 1,140 to 1,152 months old |
| L9 | [Civil War](https://scrapsfromtheloft.com/movies/captain-america-civil-war-transcript/) | "In the eight years since Mr Stark announced himself" |  |
| L10 | [Civil War](https://scrapsfromtheloft.com/movies/captain-america-civil-war-transcript/) | "For the past four years, you've operated with unlimited power" | Counted from New York: our reading |
| L11 | [Homecoming](https://www.springfieldspringfield.co.uk/movie_script.php?movie=spider-man-homecoming) | "Eight years, not a word from the feds" | At least eight years after New York, less rounding. He names no starting point: our reading |
| L12 | [Infinity War](https://scrapsfromtheloft.com/movies/avengers-infinity-war-transcript/) | "inside my head for six years. Since he sent an army to New York" |  |
| L13 | [Ragnarok](https://www.springfieldspringfield.co.uk/movie_script.php?movie=thor-ragnarok) | "Sokovia. Ultron. That was two years ago." |  |
| L14 | [Ant-Man and the Wasp](https://www.springfieldspringfield.co.uk/movie_script.php?movie=ant-man-and-the-wasp) | "Are my two years up already?" | Counted from Civil War: our reading |
| L15 | [Endgame](https://scrapsfromtheloft.com/movies/avengers-endgame-transcript/) | "the only ones in 2014" |  |
| L16 | [Endgame](https://scrapsfromtheloft.com/movies/avengers-endgame-transcript/) | "nine years in the future" |  |
| L17 | [Endgame](https://scrapsfromtheloft.com/movies/avengers-endgame-transcript/) | "Five years ago, we lost." |  |
| L18 | [Far From Home](https://www.springfieldspringfield.co.uk/movie_script.php?movie=spider-man-far-from-home) | "eight months ago" |  |
| L19 | [The Winter Soldier](https://www.springfieldspringfield.co.uk/movie_script.php?movie=captain-america-the-winter-soldier) | "took me prisoner in 1945" | Zola |
| L20 | [SlashFilm](https://www.slashfilm.com/1441049/mcu-timeline-mistakes-that-marvel-studios-has-officially-acknowledged) | Museum display says Bucky fell in 1944 | Second-hand, not checked. The plot summary dates the fall to 1945 |
| L21 | [Iron Man 2](https://www.springfieldspringfield.co.uk/movie_script.php?movie=iron-man-2) | "defected ... in 1963" | Vanko |
| L22 | [SlashFilm](https://www.slashfilm.com/1441049/mcu-timeline-mistakes-that-marvel-studios-has-officially-acknowledged) | Newspaper dated October 1966 | Second-hand, not checked. We take its date as the year Vanko defected |
| L23 | [Captain Marvel](https://www.springfieldspringfield.co.uk/movie_script.php?movie=captain-marvel) | "Six years ago. 1989." |  |
| L24 | [Captain Marvel](https://www.springfieldspringfield.co.uk/movie_script.php?movie=captain-marvel) | same line |  |
| L25 | [Civil War](https://scrapsfromtheloft.com/movies/captain-america-civil-war-transcript/) | "December 16, 1991" | Tony's parents die |
| L26 | [Endgame](https://scrapsfromtheloft.com/movies/avengers-endgame-transcript/) | "1970." | The Camp Lehigh visit |
| L27 | [Endgame](https://scrapsfromtheloft.com/movies/avengers-endgame-transcript/) | "my wife's expecting", "that kid's not even here yet" | Premise: the child is Tony, and he has the same birthday in both timelines |
| L28 | [Iron Man 3](https://www.springfieldspringfield.co.uk/movie_script.php?movie=iron-man-3) | "1983, all right?" | Closing talk with Banner |
| L29 | [Iron Man 3](https://www.springfieldspringfield.co.uk/movie_script.php?movie=iron-man-3) | "I'm 14 years old, I still have a nanny." | 14 full years in `TonyBirthday.lean`, 168 to 180 months here |
| L30 | [Iron Man](https://www.springfieldspringfield.co.uk/movie_script.php?movie=iron-man) | "at age 21 ... anointed the new CEO" | 21 full years in `TonyBirthday.lean`, 252 to 264 months here |

## Story order (cannot be deleted)

O1 to O9 are the order of the films' main events. O9 is loose: *Ant-Man and the Wasp* and *Infinity War* overlap at the Snap. O10: Bucky's fall and Zola's capture are the same mission, at most a month apart. O11: Tony becomes CEO after his father dies.

`HomecomingClock.lean` calls L11, L12 and O7 by the names M1, M2 and M3.

## Left out

- *The Incredible Hulk*: documents dated 2007 and 2008 are reported, but we have not checked them.
- Thor's stated age, and the loose lines about how long Asgardians live and what Odin did long ago.
