"""Turns facts/*.jsonl into AllFilms.lean and CLASHES.md.   Usage: python3 build.py

Nothing here is trusted by Lean: it merges names for the same thing, writes the ledger, lists the clashes, and proposes
a smallest set of facts to drop. Lean checks that set. The merges and verdicts below are human judgement, so argue with those."""
import json,glob,collections,os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'facts','')
FIX={'birth_year','parent','sibling','made_by','species','origin','first','cause','count','content'}
SUBJ={'space_stone':'tesseract','scepter':'loki_scepter','killmonger':'erik_killmonger','odin_firstborn':'odin:firstborn','nick_fury_eye_loss':'fury_eye_loss',
'valentina_de_fontaine':'valentina_allegra_de_fontaine','stark_tower':'avengers_tower','captain_america_years_frozen':'steve_years_frozen','steve_rogers:years_asleep':'steve_years_frozen',
'steve_rogers_ice_years':'steve_years_frozen','thor:loki_survived_svartalfheim':'thor:loki_is_alive','red_skull':'johann_schmidt',
'steve_rogers:hydra_killed_howard_stark':'steve_rogers:howard_stark_was_murdered','public:peter_is_spider_man':'world:peter_is_spider_man','world:peter_parker_identity':'world:peter_parker',
'cassie_lang:scott_is_ant_man':'cassie_lang:father_is_ant_man','stephen_strange:multiverse':'stephen_strange:multiverse_exists','quantum_band_1':'quantum_band_1','bruce_banner:hulk':'bruce_banner:hulk_transformation'}
SUF={'peter_is_spider_man':'peter_parker_is_spider_man','spider_man_identity':'peter_parker_is_spider_man','peter_parker_identity':'peter_parker_is_spider_man'}
SAMEVAL={('carol_danvers_powers','engine_blast'):'tesseract_engine_explosion',('mjolnir','nidavellir'):'heart_of_a_dying_star',('steve_rogers','frozen_atlantic'):'arctic_ice',
('nick_fury','off_planet'):'space_station',('nick_fury','saber_station'):'space_station',('tesseract','asgard_vault'):'asgard',('tesseract','remote_location'):'mar_vell_orbital_laboratory',
('mjolnir','new_asgard'):'norway',('shield','howard_stark'):'howard_stark_and_peggy_carter',('shield','peggy_carter'):'howard_stark_and_peggy_carter',
('rocket','illegal_genetic_cybernetic_experiment'):'high_evolutionarys_animal_experiments',('rocket','batch_89_animal_experiment'):'high_evolutionarys_animal_experiments',
('thaddeus_ross','former_president'):'former_us_president',('valkyrie','king_of_asgard'):'ruler_of_new_asgard',('knowhere','head_of_dead_god'):'severed_head_of_celestial'}
def load():
    """Every fact the ledger uses, filed by (attribute, subject) in story order. Facts marked unverified stay in facts/ but are left out."""
    F=[json.loads(l) for f in sorted(glob.glob(D+'[A-I].jsonl')) for l in open(f) if l.strip()]
    H=collections.defaultdict(list)
    for f in F:
        if f.get('status')=='unverified': continue
        s=str(f['subject']); f['value']=str(f['value'])
        if ':' in s and s.split(':',1)[1] in SUF: s=s.split(':',1)[0]+':'+SUF[s.split(':',1)[1]]
        s=SUBJ.get(s,s); f['subject']=s; f['value']=SAMEVAL.get((s,f['value']),f['value']); H[f['attr'],s].append(f)
    for v in H.values(): v.sort(key=lambda f:(f['pos'],f['kind']!='sets'))
    return H
def chapters(k,v):
    c=collections.defaultdict(list)
    for f in v: c[0 if k[0] in FIX else sum(g['kind']=='sets' and g['pos']<=f['pos'] for g in v)].append(f)
    return c

# ---- verdicts ----
OFF='moved offscreen'; LIE='lie or secret'; ERR='honest mistake'; RND='rounding or loose talk'; LOG='compatible, only our labels differ'; OPEN='UNEXPLAINED'
# (attribute, thing) -> verdict, reason. A clash missing from this list stops the build, so none gets a verdict by default.
V={('birth_year','tony_stark'):(OPEN,'He is 14 in 1983, so born by 1969. In 1970 Maria is still expecting. This assumes the child is Tony. See TonyBirthday.lean.'),
('content','natasha_last_call_to_hulk'):(OPEN,'Both messages ask Hulk to "turn this bird around, okay?" because of stealth mode, but the news differs. This assumes they are one call. Excuse: there were two.'),
('content','when_shield_got_the_tesseract'):(OPEN,'"Over 70 years" before 2012 is 1942 or earlier. Howard Stark fished it out after the crash of 1945. This assumes the case Pierce wants stands for the cube in it. Excuse: careless talk.'),
('content','year_steve_went_in_the_ice'):(OPEN,'Said in 2015, where 75 years ago is 1940. Excuse: a round number, but 70 was both rounder and right.'),
('knows','bruce_banner:experiment_was_super_soldier_program'):(OPEN,'Ross says Banner thought it was radiation resistance and was never told. Coulson says Banner was after Erskine\'s formula. Excuse: the SHIELD file is wrong.'),
('alive','loki'):(LIE,'He survived the fall in Thor. In The Dark World he faked his death.'),('alive','nick_fury'):(LIE,'He faked it.'),('alive','odin'):(LIE,'Loki lied.'),
('cause','beck_death'):(LIE,'Beck framed him.'),('cause','fury_eye_loss'):(LIE,'A cat did it. Fury lets the rumour live.'),('exists','ant_man_suit'):(LIE,'Scott lied to Hank.'),
('exists','vibranium_left_in_wakanda_after_klaue_theft'):(LIE,'T\'Chaka lied to the UN.'),('first','odin:firstborn'):(LIE,'Odin hid Hela. Ragnarok is about that lie.'),('origin','quentin_beck'):(LIE,'His crew made the story up.'),
('title','john_walker_and_olivia'):(LIE,'Walker paints a happy home. Bucky says she left.'),
('ability','franklin_richards@828:power_cosmic'):(ERR,'The tests missed it.'),('alive','antonia_dreykov'):(ERR,'Natasha thought she had killed her.'),('alive','gamora'):(ERR,'The first Gamora died. The living one is from 2014, and Quill talks as if they were one person.'),
('alive','janet_van_dyne'):(ERR,'Hank did not know.'),('alive','tchalla'):(ERR,'He was in a coma.'),('alive','wanda_maximoff'):(ERR,'She seemed to die in the collapse. Doomsday has her alive, and no film shows how.'),
('cause','natasha_romanoff_leaving_birth_family'):(ERR,'Corrected inside the film.'),('content','what_powers_lokis_scepter'):(ERR,'Fury thought the cube powered it.'),('exists','hydra'):(ERR,'It hid inside SHIELD.'),
('exists','jarvis'):(ERR,'Tony thought him destroyed. He had escaped into the internet.'),('exists','vibranium_outside_wakanda'):(ERR,'Ramonda did not know about Talokan.'),('first','first_super_soldier'):(ERR,'The museum skips Schmidt, who took an unfinished serum first.'),
('holder','mjolnir'):(ERR,'A child tells the story. Hela did not steal the hammer. She caught it and broke it.'),('species','rocket'):(ERR,'He denies it until he finds out in Guardians 3.'),
('count','steve_years_frozen'):(RND,'1945 to about 2011 is 66 years. Both numbers round it.'),
('ability','bruce_banner:hulk_transformation'):(OFF,'Hulk would not come out in Infinity War. The two later merged in a lab.'),('exists','avengers'):(OFF,'They assemble in Endgame. Nobody shows them part again.'),
('exists','avengers_initiative'):(OFF,'Shut down between the two films.'),('exists','shield'):(OFF,'It fell in The Winter Soldier and is back in Age of Ultron.'),('free','clint_barton'):(OFF,'He took a deal.'),('free','scott_lang'):(OFF,'He was caught again in Civil War, escaped and took a deal.'),
('holder','loki_scepter'):(OFF,'Hydra has it the next time we see it.'),('holder','power_stone'):(OFF,'Thanos stole it a week before Infinity War opens.'),('holder','reality_stone'):(OFF,'Thanos took it before the Guardians arrived.'),('holder','tesseract'):(OFF,'It changed hands between films.'),
('location','anton_vanko'):(OFF,'He was deported.'),('location','bruce_banner'):(OFF,'He travels between films. The Endgame line is from the Encore version.'),('location','natasha_romanoff'):(OFF,'The two scenes are 21 years apart.'),('location','tesseract'):(OFF,'It was moved between scenes.'),
('team','natasha_romanoff'):(OFF,'Black Widow tells how she changed sides.'),('team','yelena_belova'):(OFF,'She was hired after she got free.'),('title','bucky_barnes'):(OFF,'He ran for Congress and won between films.'),('title','wong'):(OFF,'He got the job while Strange was gone.')}
def verdict(k):
    if k not in V: raise SystemExit(f'no verdict for {k}')
    return V[k]

def main():
    here=os.path.dirname(os.path.abspath(__file__)); H=load(); keys=sorted(H); n=0; L=[]; groups=[]; wrong=[]; opens=[]; ow=[]; rows=[]; used=set()
    films=dict(enumerate('Iron Man|The Incredible Hulk|Iron Man 2|Thor|The First Avenger|The Avengers|Iron Man 3|The Dark World|The Winter Soldier|Guardians of the Galaxy|Age of Ultron|Ant-Man|Civil War|Doctor Strange|Guardians 2|Homecoming|Ragnarok|Black Panther|Infinity War|Ant-Man and the Wasp|Captain Marvel|Endgame|Far From Home|Black Widow|Shang-Chi|Eternals|No Way Home|Multiverse of Madness|Love and Thunder|Wakanda Forever|Quantumania|Guardians 3|The Marvels|Deadpool & Wolverine|Brave New World|Thunderbolts*|First Steps|Brand New Day|Doomsday|Loki'.split('|'),1))
    for i,k in enumerate(keys):
        v=H[k]; vals={}
        for f in v: f['n']=n; n+=1; vals.setdefault(f['value'],len(vals))
        L.append(f'  -- {i} {k[0]} {k[1]}: '+', '.join(f'{b} {a}' for a,b in vals.items())+'\n  ['+', '.join(f"⟨{f['n']}, {f['pos']}, {'true' if f['kind']=='sets' and k[0] not in FIX else 'false'}, {vals[f['value']]}⟩" for f in v)+']')
        for c in chapters(k,v).values():
            by=collections.defaultdict(list)
            for f in c: by[f['value']].append(f)
            if len(by)<2: continue
            top=max(by.values(),key=len); bad=[f['n'] for f in c if f not in top]; cl=[]
            cols=sorted(by.values(),key=len,reverse=True)
            for r in range(len(cols[0])):
                g=[c[r]['n'] for c in cols if r<len(c)]
                if len(g)>1: cl.append((i,g))
            groups+=cl; wrong+=bad; ver=verdict(k); used.add(k)
            if ver[0]==OPEN: opens+=cl; ow+=bad
            rows.append((ver,k,c))
    if set(V)-used: raise SystemExit(f'verdicts without a clash: {set(V)-used}')
    if sum(len(g)-1 for _,g in groups)!=len(wrong): raise SystemExit('bound does not meet')
    fmt=lambda G:'['+', '.join(f'({i}, {g})' for i,g in G)+']'
    eng=open(here+'/Plot.lean').read()
    open(here+'/AllFilms.lean','w').write(eng+f"""
/-! # Every logged plot fact: films 1 to 39 and the series Loki

Written by build.py from facts/*.jsonl, after the merges listed there. {n} facts about {len(keys)} things.
A "thing" is one question about one subject, such as where the Tesseract is. Each entry is
⟨fact number, story position, is a change shown here, value⟩. -/

set_option maxRecDepth 100000

def ledger : List History := [
"""+',\n'.join(L)+f"""]

/-- Pick out numbered facts of one history. -/
def pick (g : Nat × List Nat) : List Obs := (ledger.getD g.1 []).filter fun o => decide (o.id ∈ g.2)

def GoodGroup (g : Nat × List Nat) : Prop :=
  g.1 < ledger.length ∧ (pick g).Pairwise (Clash (ledger.getD g.1 []))
instance (g) : Decidable (GoodGroup g) := inferInstanceAs (Decidable (_ ∧ _))

theorem good_rivals {{g : Nat × List Nat}} (h : GoodGroup g) : Rivals ledger (pick g) := by
  refine ⟨ledger.getD g.1 [], ?_, fun o ho => (List.mem_filter.1 ho).1, h.2⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1]; exact List.getElem_mem h.1

/-- Groups of facts that contradict each other, chosen so that no fact is in two groups. They prove the
lower bound. They are not the list of clashes: that is in CLASHES.md, written by build.py. -/
def groups : List (Nat × List Nat) := {fmt(groups)}

/-- One smallest set of facts to throw out. A fact that is thrown out still marks its moment of change. -/
def wrong : List Nat := {wrong}

theorem groups_good : ∀ g, g ∈ groups → GoodGroup g := by decide +kernel
theorem groups_apart : ((groups.map pick).flatMap (·.map (·.id))).Nodup := by decide +kernel

/-- Throwing out these {len(wrong)} facts leaves a story that fits all the rest. -/
theorem repaired : Repairs ledger wrong := by
  intro h hh
  exact (consistent_iff h (keep wrong h)).2
    ((by decide +kernel : ∀ h, h ∈ ledger → ∀ a, a ∈ keep wrong h → ∀ b, b ∈ keep wrong h → ¬ Clash h a b) h hh)

/-- And nothing smaller works: at least {len(wrong)} facts must go. -/
theorem fewest_all {{w : List Nat}} (r : Repairs ledger w) : {len(wrong)} ≤ w.length := by
  have := fewest r (groups.map pick) (fun g hg => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg; exact good_rivals (groups_good x hx)) groups_apart
  rwa [show cost (groups.map pick) = {len(wrong)} by decide +kernel] at this

/-- The groups with no good explanation, by our own judgement (see CLASHES.md). -/
def unexplained : List (Nat × List Nat) := {fmt(opens)}

theorem unexplained_clash : ∀ g, g ∈ unexplained → g ∈ groups ∧ GoodGroup g := by decide +kernel

#print axioms repaired
#print axioms fewest_all
#print axioms unexplained_clash
""")
    order=[OPEN,LIE,ERR,RND,OFF,LOG]; cnt=collections.Counter(r[0][0] for r in rows)
    out=['# Every clash in the ledger','',f'{n} facts about {len(keys)} things. {len(rows)} clashes. At least {len(wrong)} facts must be thrown out, proved in `AllFilms.lean`. build.py lists the clashes. The verdicts are our judgement, not Lean\'s.','','| Verdict | Clashes |','|---|---|']+[f'| {o} | {cnt[o]} |' for o in order if cnt[o]]
    for o in order:
        if not cnt[o]: continue
        out+=['',f'## {o}','']
        for ver,k,c in rows:
            if ver[0]!=o: continue
            out.append(f'**{k[1].replace("_"," ")}** ({k[0].replace("_"," ")}). {ver[1]}'.rstrip())
            out+=[f'- {films[f["film"]]}: {f["value"].replace("_"," ")}. "{f["quote"].strip(chr(34))}"' for f in c]+['']
    open(here+'/CLASHES.md','w').write('\n'.join(out)+'\n')
    print(n,'facts',len(keys),'things',len(rows),'clashes',len(wrong),'must go;',dict(cnt))
if __name__=='__main__': main()
