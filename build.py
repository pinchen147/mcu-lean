"""Turns facts/*.jsonl into AllFilms.lean and CLASHES.md.   Usage: python3 build.py

Nothing here is trusted: it merges names for the same thing, writes the ledger, and proposes an answer.
Lean checks the answer. The merges and verdicts below are human judgement, so argue with those."""
import json,glob,collections,os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'facts','')
FIX={'birth_year','parent','sibling','made_by','species','origin','first','cause','count','content'}
SUBJ={'space_stone':'tesseract','scepter':'loki_scepter','killmonger':'erik_killmonger','odin_firstborn':'odin:firstborn','nick_fury_eye_loss':'fury_eye_loss',
'valentina_de_fontaine':'valentina_allegra_de_fontaine','stark_tower':'avengers_tower','captain_america_years_frozen':'steve_years_frozen','steve_rogers:years_asleep':'steve_years_frozen',
'steve_rogers_ice_years':'steve_years_frozen','thor:loki_survived_svartalfheim':'thor:loki_is_alive','red_skull':'johann_schmidt',
'steve_rogers:howard_stark_was_murdered':'steve_rogers:hydra_killed_howard_stark','public:peter_is_spider_man':'world:peter_is_spider_man','world:peter_parker_identity':'world:peter_parker',
'cassie_lang:scott_is_ant_man':'cassie_lang:father_is_ant_man','stephen_strange:multiverse':'stephen_strange:multiverse_exists','quantum_band_1':'quantum_band_1','bruce_banner:hulk':'bruce_banner:hulk_transformation'}
SUF={'peter_is_spider_man':'peter_parker_is_spider_man','spider_man_identity':'peter_parker_is_spider_man','peter_parker_identity':'peter_parker_is_spider_man'}
SAMEVAL={('carol_danvers_powers','engine_blast'):'tesseract_engine_explosion',('mjolnir','nidavellir'):'heart_of_a_dying_star',('steve_rogers','frozen_atlantic'):'arctic_ice'}
# facts filed under the wrong question, or whose clash needs a shared name: id -> (attr, subject, value)
REKEY={'F17-031':('content','natasha_last_call_to_hulk','ultron_is_on_the_run'),'F22-020':('content','when_shield_got_the_tesseract','before_1942'),
'F11-036':('content','year_steve_went_in_the_ice','1940')}
# the same reading applied to lines the readers did not file: attr, subject, value, kind, film, pos, by, quote, src
EXTRA=[('content','natasha_last_call_to_hulk','ultron_is_beaten','shows',11,8095,'natasha_romanoff','We did it. The job is finished.','11.dlg.txt'),
('content','when_shield_got_the_tesseract','1945_or_later','shows',5,-62800,'','Stark later recovers the Tesseract from the ocean floor','05.wiki.txt'),
('content','year_steve_went_in_the_ice','1945','says',22,-62850,'steve_rogers','I went in the ice in ’45','22.dlg.txt'),
('content','year_fury_learned_aliens_exist','2011','says',6,4000,'nick_fury','We learned that not only are we not alone','06.new.txt'),
('content','year_fury_learned_aliens_exist','1995','shows',21,-12969,'nick_fury','but I can\'t unsee that','21.dlg.txt'),
('content','what_powers_lokis_scepter','the_tesseract','says',6,5040,'nick_fury','it is powered by the cube','06.new.txt'),
('content','what_powers_lokis_scepter','the_mind_stone','says',11,8080,'thor','It\'s the Mind Stone','11.dlg.txt'),
('content','soviet_super_soldiers','only_alexei','says',24,9250,'alexei_shostakov','Soviet Union\'s first and only super soldier','24.new.txt'),
('content','soviet_super_soldiers','more_than_one','says',13,9070,'bucky_barnes','there are five more super soldiers just like him','13.dlg.txt')]
def rekey(F):
    for f in F:
        if f['id'] in REKEY: f['attr'],f['subject'],f['value']=REKEY[f['id']]
    return F+[dict(id=f'X-{i:02}',film=x[4],pos=x[5],subject=x[1],attr=x[0],value=x[2],kind=x[3],by=x[6],quote=x[7],src=x[8],note='added after the readers finished') for i,x in enumerate(EXTRA,1)]
def load():
    F=[json.loads(l) for f in sorted(glob.glob(D+'[A-H].jsonl')) for l in open(f) if l.strip()]
    for f in F:
        s=str(f['subject']); f['value']=str(f['value'])
        if ':' in s and s.split(':',1)[1] in SUF: s=s.split(':',1)[0]+':'+SUF[s.split(':',1)[1]]
        s=SUBJ.get(s,s); f['subject']=s; f['value']=SAMEVAL.get((s,f['value']),f['value'])
        # the Blip: everyone snapped comes back on screen in Endgame
        if f['attr']=='alive' and f['film']==22 and f['value']=='yes' and 12270<=f['pos']<=12299: f['kind']='sets'; f['blip']=1
    F=rekey(F)
    H=collections.defaultdict(list)
    for f in F: H[f['attr'],f['subject']].append(f)
    # snapped people whose return was not logged separately
    n=0
    for (a,s),v in list(H.items()):
        if a=='alive' and any(f['kind']=='sets' and f['value']=='no' and 11085<=f['pos']<=11099 and f['film'] in(19,20,22,33) for f in v) and not any(f.get('blip') for f in v):
            n+=1; v.append(dict(id=f'B-{n:03}',film=22,pos=12270,subject=s,attr=a,value='yes',kind='sets',by='',quote='(Endgame: Banner brings back everyone who was snapped)',src='22.wiki.txt',note='added by hand: the Blip',blip=1))
    for v in H.values(): v.sort(key=lambda f:(f['pos'],f['kind']!='sets'))
    return H
def chapters(k,v):
    c=collections.defaultdict(list)
    for f in v: c[0 if k[0] in FIX else sum(g['kind']=='sets' and g['pos']<=f['pos'] for g in v)].append(f)
    return c

# ---- verdicts ----
OFF='moved offscreen'; LIE='lie or secret'; ERR='honest mistake'; RND='rounding or loose talk'; LOG='compatible, only our labels differ'; OPEN='UNEXPLAINED'
V={'natasha_last_call_to_hulk':(OPEN,'Same call, same closing words, different news. Excuse: an earlier call we never saw.'),
'bruce_banner:experiment_was_super_soldier_program':(OPEN,'Ross says Banner was never told. Steve and Coulson say he was trying to do it. Excuse: the SHIELD file is wrong.'),
'when_shield_got_the_tesseract':(OPEN,'"Over 70 years" before 2012 is before 1942. Howard found it after the 1945 crash. Excuse: careless talk.'),
'tony_stark':(OPEN,'14 in 1983, but not yet born in 1970. Proved in TonyBirthday.lean.'),
'year_steve_went_in_the_ice':(OPEN,'Said in 2015: 75 years ago is 1940. Excuse: a round number, but 70 was both rounder and right.'),
'year_fury_learned_aliens_exist':(LIE,'He met Skrulls in 1995. Fury keeping secrets from the Avengers is in character.'),
'what_powers_lokis_scepter':(ERR,'Fury guessed.'),'soviet_super_soldiers':(ERR,'Alexei brags, and the others were secret.'),
'steve_years_frozen':(RND,'1945 to about 2011 is 66 years; 65 and 70 both round it.'),'rocket_friends_before_guardians':(LIE,'He hides his past; Guardians 3 is about it.'),
'bucky_barnes':(RND,'A joke: "I was, like, 90."'),'odin:firstborn':(LIE,'Odin hid Hela. Ragnarok is about that lie.'),'first_super_soldier':(ERR,'The museum does not know about Schmidt.'),
'beck_death':(LIE,'Beck framed him.'),'fury_eye_loss':(LIE,'Fury lets the rumour live.'),'loki':(LIE,'He faked it.'),'nick_fury':(LIE,'He faked it.'),'odin':(LIE,'Loki lied.'),
'janet_van_dyne':(ERR,'Hank did not know.'),'tchalla':(ERR,'He was in a coma.'),'wade_wilson@10005':(ERR,'He turns up later.'),'darren_cross':(ERR,'He shrank instead; Quantumania.'),
'wanda_maximoff':(ERR,'She survived the collapse, says the wiki on Doomsday.'),'antonia_dreykov':(ERR,'Natasha thought she had killed her.'),'gamora':(ERR,'The living one is the 2014 Gamora.'),
'monica_rambeau':(LOG,'Snapped and returned.'),'hydra':(ERR,'It hid inside SHIELD.'),'jarvis':(ERR,'He survived in the network, then became Vision.'),'ant_man_suit':(LIE,'Scott lied to Hank.'),
'vibranium_left_in_wakanda_after_klaue_theft':(LIE,'T\'Chaka lied to the UN.'),'vibranium_outside_wakanda':(ERR,'Shuri did not know about Talokan.'),
'quentin_beck':(LIE,'His whole story is fake.'),'galactus@828':(ERR,'Reed was guessing.'),'franklin_richards@828:power_cosmic':(ERR,'Reed\'s tests missed it.'),
'natasha_romanoff:dreykov_alive':(ERR,'She thought he was dead.'),'natasha_romanoff_leaving_birth_family':(ERR,'Corrected inside the film.'),'rocket':(LOG,'He denies being a raccoon until Guardians 3.'),
'john_walker_and_olivia':(LIE,'Walker lied.'),'mjolnir':(ERR,'A child tells it wrong, or it moved offscreen.'),'ned_leeds:peter_parker_is_spider_man':(OFF,'The memory spell.')}
def verdict(k):
    if k[1] in V and not(k==('location','tony_stark')) and k[0] not in('location','team','title','free','holder'): return V[k[1]]
    if k==('title','john_walker_and_olivia'): return V[k[1]]
    if k==('holder','mjolnir'): return V[k[1]]
    if k[0] in('location','team','title','free','holder','exists','ability','knows'): return (OFF,'')
    return (LOG,'')

def main():
    here=os.path.dirname(os.path.abspath(__file__)); H=load(); keys=sorted(H); n=0; L=[]; groups=[]; wrong=[]; opens=[]; ow=[]; rows=[]; films={}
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
            groups+=cl; wrong+=bad; ver=verdict(k)
            if ver[0]==OPEN: opens+=cl; ow+=bad
            rows.append((ver,k,c))
    if sum(len(g)-1 for _,g in groups)!=len(wrong): raise SystemExit('bound does not meet')
    fmt=lambda G:'['+', '.join(f'({i}, {g})' for i,g in G)+']'
    eng=open(here+'/Plot.lean').read()
    open(here+'/AllFilms.lean','w').write(eng+f"""
/-! # Every logged plot fact, films 1 to 39

Written by build.py from facts/*.jsonl. {n} facts about {len(keys)} things. Each entry is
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

/-- The groups of facts that contradict each other. -/
def groups : List (Nat × List Nat) := {fmt(groups)}

/-- One smallest set of facts to throw out. -/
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
    out=['# Every clash Lean found','',f'{n} facts about {len(keys)} things. {len(rows)} clashes. At least {len(wrong)} facts must be thrown out, proved in `AllFilms.lean`. The verdicts are our judgement, not Lean\'s.','','| Verdict | Clashes |','|---|---|']+[f'| {o} | {cnt[o]} |' for o in order]
    for o in order:
        out+=['',f'## {o}','']
        for ver,k,c in rows:
            if ver[0]!=o: continue
            out.append(f'**{k[1].replace("_"," ")}** ({k[0].replace("_"," ")}). {ver[1]}'.rstrip())
            out+=[f'- {films[f["film"]]}: {f["value"].replace("_"," ")}. "{f["quote"].strip(chr(34))}"' for f in c]+['']
    open(here+'/CLASHES.md','w').write('\n'.join(out)+'\n')
    print(n,'facts',len(keys),'things',len(rows),'clashes',len(wrong),'must go;',dict(cnt))
if __name__=='__main__': main()
