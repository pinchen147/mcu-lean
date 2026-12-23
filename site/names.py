"""Plain English for the ledger's machine names. Only the site uses this; Lean never sees it."""
import re, collections

# Applied to whole phrases after capitals, longest first.
PHRASE = {
 'spider man': 'Spider-Man', 'ant man': 'Ant-Man', 'x men': 'X-Men', 'xu shang chi': 'Xu Shang-Chi', 'shang chi': 'Shang-Chi',
 'mar vell': 'Mar-Vell', 'lawson': 'Lawson', 'shalla bal': 'Shalla-Bal', 'mbaku': 'M’Baku', 'tchalla': 'T’Challa', 'tchaka': 'T’Chaka', 'njobu': 'N’Jobu', 'nyobu': 'N’Yobu',
 'wkabi': 'W’Kabi', 'ho yinsen': 'Ho Yinsen', 'ta lo': 'Ta Lo', 'kamar taj': 'Kamar-Taj', 'shield': 'SHIELD', 'tva': 'TVA', 'usa': 'USA', 'us': 'US',
 'nyc': 'NYC', 'mit': 'MIT', 'fbi': 'FBI', 'cia': 'CIA', 'un': 'UN', 'oxe': 'OXE', 'edith': 'EDITH', 'barf': 'BARF', 'jarvis': 'JARVIS', 'saber': 'SABER',
 'cap shield': 'Cap’s shield', 'loki scepter': 'Loki’s scepter', 'zen whoberi': 'Zen-Whoberi', 'zenn la': 'Zenn-La', 'sr 71': 'SR-71',
 'iron man': 'Iron Man', 'who remains': 'Who Remains', 'one above': 'One Above', 'j jonah': 'J. Jonah', 'red skull': 'Red Skull', 'winter soldier': 'Winter Soldier',
 'winter soldiers': 'Winter Soldiers', 'black widow': 'Black Widow', 'black widows': 'Black Widows', 'black panther': 'Black Panther', 'captain america': 'Captain America', 'captain marvel': 'Captain Marvel',
 'super soldier': 'super-soldier', 'super soldiers': 'super-soldiers', 'new york': 'New York', 'ten rings': 'Ten Rings', 'red room': 'Red Room', 'quantum realm': 'Quantum Realm',
 'sorcerer supreme': 'Sorcerer Supreme', 'infinity stone': 'Infinity Stone', 'infinity stones': 'Infinity Stones', 'high evolutionary': 'High Evolutionary', 'the mandarin': 'the Mandarin',
 'mind stone': 'Mind Stone', 'time stone': 'Time Stone', 'space stone': 'Space Stone', 'power stone': 'Power Stone', 'soul stone': 'Soul Stone', 'reality stone': 'Reality Stone',
 'earth 616': 'Earth-616', 'earth 828': 'Earth-828', 'earth 833': 'Earth-833', 'earth 838': 'Earth-838', 'earth 1438': 'Earth-1438', 'earth 1127': 'Earth-1127', 'earth 10005': 'Earth-10005',
 'ancient one': 'Ancient One', 'odins': 'Odin’s', 'lokis': 'Loki’s', 'egos': 'Ego’s', 'tonys': 'Tony’s', 'strange hands': 'Strange’s hands', 'ii': 'II',
}
PHRASE.update({'stark industries': 'Stark Industries', 'civil war': 'Civil War', 'homecoming': 'Homecoming', 'far from home': 'Far From Home', 'ragnarok': 'Ragnarok', 'avengers initiative': 'Avengers Initiative',
 'avengers compound': 'Avengers Compound', 'infinity gauntlet': 'Infinity Gauntlet', 'green goblin': 'Green Goblin', 'fantastic four': 'Fantastic Four', 'future foundation': 'Future Foundation', 'new mexico': 'New Mexico',
 'white house': 'White House', 'mccoy': 'McCoy', 'van dyne': 'van Dyne', 'von doom': 'von Doom', 'von strucker': 'von Strucker', 'quills': 'Quill’s', 'aladna': 'Aladna', 'earth': 'Earth', 'damage control': 'Damage Control',
 'supreme intelligence': 'Supreme Intelligence', 'iron legion': 'Iron Legion', 'howling commandos': 'Howling Commandos', 'north institute': 'North Institute', 'novi grad': 'Novi Grad', 'golden daggers': 'Golden Daggers',
 'kadavus': 'Kadavus', 'casket of ancient winters': 'Casket of Ancient Winters', 'cloak of levitation': 'Cloak of Levitation', 'council of kangs': 'Council of Kangs', 'dark elves': 'Dark Elves', 'nine realms': 'Nine Realms',
 'world heart': 'World Heart', 'dweller in darkness': 'Dweller-in-Darkness', 'counter earth': 'Counter-Earth', 'yellowjacket': 'Yellowjacket', 'stark tower': 'Stark Tower', 'baron zemo': 'Baron Zemo', 'white wolf': 'White Wolf',
 'dark dimension': 'Dark Dimension', 'arc reactor original': 'original arc reactor', 'arc reactor miniature': 'miniature arc reactor', 'falcon': 'Falcon', 'iron gang': 'Iron Gang', 'mighty thor': 'Mighty Thor', 'war machine': 'War Machine'})
RX = re.compile(r'(?<![\w’-])(' + '|'.join(re.escape(k) for k in sorted(PHRASE, key=len, reverse=True)) + r')(?![\w’-])', re.I)
PROPER = set('''tony stark bruce banner steve rogers thor natasha romanoff nick fury stephen strange peter parker carol danvers loki quill bucky barnes scott lang jane foster hank pym
yelena belova emil blonsky sam wilson rocket nebula janet van dyne hope franklin richards thaddeus ross michelle jones howard samuel sterns happy hogan gamora ego mantis ned leeds everett
alexei shostakov bob reynolds reed odin clint barton wanda maximoff drax wong hela ava starr namor monica rambeau jean grey james pepper potts mjolnir peggy carter arnim zola avengers cassie
antonia dreykov wenwu xu ramonda kang logan sue storm rhodes ivan vanko phil coulson tesseract erik selvig johann schmidt thanos aldrich killian yondu udonta darren cross adam warlock killmonger
sersi darkhold isaiah bradley galactus ravonna renslayer obadiah stane raza wazar anton betty laufey maya hansen extremis trevor slattery frigga ronan groot knowhere pietro ultron may helmut zemo
adrian toomes liz allan asgard ulysses klaue heimdall talos quentin beck melina vostokoff ying li gilgamesh dane whitman ikaris tiamut eros america chavez sif riri williams valentina allegra fontaine nakia
shuri ayesha wade cassandra nova joaquin torres frank castle mobius victor timely cosmo hulk hydra wakanda wakandan vision budapest sokovia vormir titan xandar sakaar jotunheim dormammu kaecilius mordo karl
london hong kong vienna leipzig berlin germany brooklyn russia soviet union norway tonsberg mexico ohio india kolkata brazil siberia lagos seoul johannesburg harlem mojave ireland morocco talokan
asgardian asgardians kree skrull skrulls chitauri eternal eternals celestial deviants arishem hercules zeus kingo makkari phastos druig sprite thena ajak guardians starkium pegasus insight oscorp
doom deadpool wolverine magneto daredevil doc blade elektra laura gorr valkyrie korg miek surtur skurge fenris volstagg fandral hogun jotun svartalfheim malekith kurse algrim aether cap
matt murdock norman osborn otto octavius max dillon gwen stacy ben eddie brock charles xavier hank mccoy jj jameson morgan laura olivia walker john sentry void taskmaster thunderbolts thunderbolt
kate bishop kamala khan dar benn hala tarnax maria hill christine palmer pangborn jonathan drumm daniel cagliostro agamotto vishanti sanctum bill elihas soren goose lylla teefs floor
cooper clea donna sara billy tommy rintrah everett okoye zuri bashenga jabari attuma aneka strucker wolfgang helen cho brock rumlow alexander pierce senator stern justin hammer karen herman schultz mac gargan
jackson brice aaron davis stormbreaker megingjord nidavellir eitri tivan taneleer korath carina nova meredith jason kevin bacon taserface eclector milano benatar walkman zune kraglin contraxia sovereign
yinsen gulmira afghanistan malibu eric savin ellen brandt harley keener rose mandarin fisk joe dennis dunphy mel gold ruth bat seraph celestial indian ocean arctic atlantic europe washington monument
venice prague morita flash bernie watanabe miss minutes ouroboros sylvie paradox dox brad wolfe loom gambit pyro sabretooth johnny ben grimm harvey elder mole valeria malachi battleworld secret wars
hydra's marvel disney stark's milo ultron's leviathan leviathans yaka anulax peewee hercules gravik raava aliens-x pinky africa african american english british french chinese japan tokyo macau san francisco
california york queens manhattan dc antarctica iceland greenland cambridge oxford culver university virginia nebraska iowa vault bifrost mark kamar taj zemo's nomad starlord convergence expo snap blip jotun'''.split())
SMALL = set('of the de and in to at on from by a an is for or his her'.split())
SUFFIX = {'2012':'in 2012','2013':'in 2013','2014':'in 2014','1970':'in 1970','828':'Earth-828','838':'Earth-838','10005':'Earth-10005','1127':'Earth-1127','1438':'Earth-1438',
 'tva':'the Loki series','void':'the Void','worst':'the Void','worst_logan':'the other Logan’s world','sinister':'the Sinister version','defender':'the Defender version','exiled':'in exile','raimi':'the 2002 to 2007 films',
 'tasm':'the 2012 to 2014 films','sony':'the Venom films','branch1949':'the 1949 branch','binary_universe':'the other universe'}
PERSON_ATTR = {'alive','birth_year','team','free','title','species','sibling','parent'}

def words(s, person=False):
    """Capitals, hyphens and apostrophes for one name or value without a universe suffix."""
    toks = s.split('_'); out = []
    for i, t in enumerate(toks):
        cap = t in PROPER or (person and not (t in SMALL and i))
        out.append(t[:1].upper() + t[1:] if cap else t)
    r = ' '.join(out)
    return RX.sub(lambda m: PHRASE[m[0].lower()], r)

def split(s):
    m = re.match(r'(.+?)@(\w+)$', s); return (m[1], SUFFIX.get(m[2], m[2].replace('_', ' '))) if m else (s, '')

class Names:
    def __init__(self, H):
        self.people = {k[1] .split('@')[0] for k in H if k[0] in PERSON_ATTR and ':' not in k[1]}
        for k, v in H.items():
            if k[0] == 'met' and ':' in k[1]: self.people |= {p.split('@')[0] for p in k[1].split(':')[:1]}
            self.people |= {f['by'].split('@')[0] for f in v if f.get('by')}
        self.people -= {'gamora_parents','steve_rogers_parents','ego_other_children','ego_children_with_celestial_power','natasha_birth_mother','void_victims','sentry_test_subjects','gamma_test_subjects','yinsen_family','gorr_daughter','spider_that_bit_peter_parker','vienna_bombing_suspect','branched_timelines','infinity_stones','narrator','raft_detained_avengers','blipped_people','he_who_remains_variants'}
    def one(self, s, suffix=True):
        b, x = split(s); r = words(b, b in self.people)
        return f'{r} ({x})' if x and suffix else r
    def top(self, s): r = self.one(s); return r[:1].upper() + r[1:]

QUESTION = {'alive':'Alive','exists':'Exists','free':'Free','holder':'Held by','made_by':'Made by','location':'Where','origin':'From','cause':'Cause','count':'How many','title':'Role','team':'With',
 'species':'Species','birth_year':'Born','body':'Condition','first':'First','content':'What we are told'}

def says(N, attr, rest, val):
    """One fact as a short plain statement: ('Alive', 'no') -> 'Dead'."""
    yes, no = val == 'yes', val == 'no'; r = N.one(rest) if rest else ''; v = N.one(val)
    up = lambda s: s[:1].upper() + s[1:]
    if attr == 'alive' and (yes or no): return up(f'{r}: ' if r else '') + ('alive' if yes else 'dead') if r else ('Alive' if yes else 'Dead')
    if attr == 'exists' and (yes or no): return (up(r) + ': ' if r else '') + ('exists' if r else 'Exists') if yes else ((up(r) + ': does not exist') if r else 'Does not exist')
    if attr == 'free' and (yes or no): return 'Free' if yes else 'Not free'
    if attr == 'knows': return (f'Knows: {r}' if yes else f'Does not know: {r}' if no else f'Knows {r}: {v}')
    if attr == 'met': return (f'Has met {r}' if yes else f'Has not met {r}' if no else f'Met {r}: {v}')
    if attr == 'memory': return (f'Remembers: {r}' if yes else f'Does not remember: {r}' if no else f'Memory of {r}: {v}') if r else f'Memory: {v}'
    if attr == 'ability':
        r = re.sub(r'^can ', '', r)
        return (f'Can: {r}' if yes else f'Cannot: {r}' if no else f'{up(r)}: {v}') if r else ('True' if yes else 'Not true' if no else up(v))
    if attr == 'sibling': return f'Sibling of {r}' if yes else f'Not a sibling of {r}' if no else f'{up(r)}: {v}'
    if attr == 'parent': return f'{up(r)}: {v}'
    q = QUESTION.get(attr, up(attr.replace('_', ' ')))
    return f'{up(r)}: {v}' if r else f'{q}: {v}'

SHORT = {'alive':'Is {} alive?','location':'Where is {}?','holder':'Who has {}?','team':'Whose side is {} on?','title':'What is {}’s role?','free':'Is {} free?','exists':'Does {} still exist?','made_by':'Who made {}?','origin':'Where does {} come from?','species':'What is {}?'}
TITLE = {
 ('ability','bruce_banner:controls_hulk'):'Can Bruce Banner control the Hulk?', ('ability','bruce_banner:hulk_transformation'):'Can Bruce Banner still turn into the Hulk?',
 ('ability','franklin_richards@828:power_cosmic'):'Does baby Franklin Richards have powers?', ('birth_year','bucky_barnes'):'When was Bucky Barnes born?', ('birth_year','tony_stark'):'When was Tony Stark born?',
 ('cause','beck_death'):'Who killed Quentin Beck?', ('cause','budapest_half_destroyed'):'Who wrecked half of Budapest?', ('cause','fury_eye_loss'):'How did Nick Fury lose his eye?', ('cause','harlem_rampage'):'Who caused the Harlem rampage?',
 ('cause','natasha_joining_shield'):'Why did Natasha join SHIELD?', ('cause','natasha_romanoff_leaving_birth_family'):'How did Natasha lose her birth family?', ('content','natasha_last_call_to_hulk'):'What did Natasha tell the Hulk on their last call?',
 ('content','soviet_super_soldiers'):'How many Soviet super-soldiers were there?', ('content','what_powers_lokis_scepter'):'What powers Loki’s scepter?', ('content','when_shield_got_the_tesseract'):'When did SHIELD get the Tesseract?',
 ('content','year_fury_learned_aliens_exist'):'When did Nick Fury learn that aliens exist?', ('content','year_steve_went_in_the_ice'):'When did Steve Rogers go into the ice?', ('count','rocket_friends_before_guardians'):'Did Rocket have friends before the Guardians?',
 ('count','steve_years_frozen'):'How long was Steve Rogers frozen?', ('exists','ant_man_suit'):'Was the Ant-Man suit destroyed?', ('exists','avengers'):'Are there still Avengers?', ('exists','avengers_initiative'):'Is the Avengers Initiative running?',
 ('exists','hydra'):'Is Hydra finished?', ('exists','jarvis'):'Did JARVIS survive Ultron?', ('exists','shield'):'Is SHIELD still standing?', ('exists','vibranium_left_in_wakanda_after_klaue_theft'):'Did Klaue steal all of Wakanda’s vibranium?',
 ('exists','vibranium_outside_wakanda'):'Is there vibranium outside Wakanda?', ('first','first_super_soldier'):'Who was the first super-soldier?', ('first','odin:firstborn'):'Who is Odin’s firstborn?', ('free','clint_barton'):'Is Clint Barton free?',
 ('holder','mjolnir@2013'):'Who has the 2013 Mjolnir?', ('holder','mjolnir'):'Who took Thor’s hammer?', ('knows','bruce_banner:experiment_was_super_soldier_program'):'Did Bruce Banner know he was making super-soldier serum?',
 ('knows','natasha_romanoff:dreykov_alive'):'Does Natasha know that Dreykov is alive?', ('knows','ned_leeds:peter_parker_is_spider_man'):'Does Ned know that Peter is Spider-Man?', ('knows','stephen_strange:multiverse_exists'):'How much does Stephen Strange know about the multiverse?',
 ('knows','stephen_strange:odin_location'):'Does Stephen Strange know where Odin is?', ('location','loki@tva'):'Where is Loki, after the series?', ('made_by','adam_warlock'):'Who made Adam Warlock?', ('made_by','shield'):'Who founded SHIELD?',
 ('origin','galactus@828'):'Where does Galactus come from?', ('origin','quentin_beck'):'Which Earth is Quentin Beck from?', ('origin','rocket'):'Where does Rocket come from?', ('species','rocket'):'Is Rocket a raccoon?',
 ('title','john_walker_and_olivia'):'Is John Walker still with his wife?', ('holder','tesseract'):'Who has the Tesseract?', ('location','tesseract'):'Where is the Tesseract?', ('holder','cap_shield'):'Who has Cap’s shield?',
 ('holder','loki_scepter'):'Who has Loki’s scepter?', ('holder','avengers_tower'):'Who owns Avengers Tower?', ('holder','power_stone'):'Who has the Power Stone?', ('holder','reality_stone'):'Who has the Reality Stone?', ('holder','time_stone'):'Who has the Time Stone?', ('location','mind_stone'):'Where is the Mind Stone?',
}
def title(N, k): return TITLE.get(k) or SHORT[k[0]].format(N.one(k[1], suffix=False))
