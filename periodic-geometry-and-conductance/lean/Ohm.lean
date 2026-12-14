import Shells

/- Exact Kirchhoff witnesses for the two-level conductance law.
   The vertical voltage increment is zero, so one unknown suffices per
   occupied column. All horizontal cell rises and voltages are integers.
   Conductances have been multiplied by 15000. -/
namespace CrystalPDD.Ohm

structure Data where
  rise : Int
  flux : Int
  volts : List Int

-- A table uses the 84 horizontal residues in order. Values at unoccupied
-- residues are padding and never contribute to a bond.
-- BEGIN generated witnesses
def A : Data where
  rise := 9440362756347988973364829888088262219587184152755023968327403986077547524523892254925810744
  flux := 18821917748038228346741392132548263006038322087254784413704446561202929365077162919970346932196
  volts := [
    0, -- x = 0
    -106106337372623205722526366744593245457917480262956844009553036979001234109819813491441853, -- x = 1
    80401757279759657556851165351940014303662606737793518342821007393986293688576226898003695, -- x = 2
    160465604712564070483479983079701921082363258282679882493855460184956556323436254008059437, -- x = 3
    0, -- x = 4
    0, -- x = 5
    267247761779097765466451045072651381590204648931451034886981606369989852540688467075397196, -- x = 6
    560784841876586135116624071718511454975866516007111703249027724139807869497736389558338147, -- x = 7
    0, -- x = 8
    0, -- x = 9
    0, -- x = 10
    0, -- x = 11
    1900717549309694166901628107156618894003895799382910698383374081022551389829338361005429392, -- x = 12
    0, -- x = 13
    1815470460426632651805954535417590057544260409080733900185091068721692989733728007563432607, -- x = 14
    1986063626246520153428092720968476981211318266179269844881612069857509935506027416278422883, -- x = 15
    0, -- x = 16
    2178684555407661382212729005397240824351017272034448768624295551754764479182386280467170749, -- x = 17
    2049366530373219106471174076801825189611439537099145862555118544172929210937460789984871588, -- x = 18
    0, -- x = 19
    0, -- x = 20
    2217205659346114966705479230462867001112025063781516523417118441382595053449418808086362883, -- x = 21
    0, -- x = 22
    0, -- x = 23
    2825316500645820032652944463335444892276043084031577712082537634639095206285296380422763784, -- x = 24
    0, -- x = 25
    3311402608643203119283950895547155633806069855375365417369731502375118111491123634158697822, -- x = 26
    0, -- x = 27
    0, -- x = 28
    3605325743404523351665117327407225270932346633121208882692747895866933165448718471650853702, -- x = 29
    3503565581879265973533790895898796738209819848973309657333908976619325962739356050402475980, -- x = 30
    3593979692578903272741972116864780794358842200053779518912623446227135576700849717373520894, -- x = 31
    0, -- x = 32
    0, -- x = 33
    0, -- x = 34
    3984223963736598865163833751702478243669404733780237005190364612031398543574702777179893702, -- x = 35
    4012329830635365569399855486889881567156472157542337001946561150465075379838336085715018176, -- x = 36
    0, -- x = 37
    4051466673228308140694174145979958826706596700362564337263558111978925005456174907211617302, -- x = 38
    0, -- x = 39
    0, -- x = 40
    0, -- x = 41
    4279144918385173949520233171503578136653890347702311097846882247235535843328658797373120372, -- x = 42
    4408319072116099006157346434930289086534837178513231719522821470721516490803988763972618294, -- x = 43
    0, -- x = 44
    4387654960805499046644976202939075391694374062734157062421359103935479683838327158416533366, -- x = 45
    0, -- x = 46
    0, -- x = 47
    4635290173603047318911576671369811943061434365693168184836631714122402680390951074744752568, -- x = 48
    4564053966694866817941550590911738965515111721399509972636901975619018399211862248780558294, -- x = 49
    4954136196312052207876868598111555820642680127771262630659609109216315222750072489486814066, -- x = 50
    0, -- x = 51
    0, -- x = 52
    0, -- x = 53
    5372390379679184758322252377220815731526756002307357152200685126930300106323156607396054764, -- x = 54
    0, -- x = 55
    0, -- x = 56
    5790627389467063138051616916125123376575261370943046124101005258688338437020403752540086410, -- x = 57
    0, -- x = 58
    6468834451467583826981647851573215574530454146454229548559196684385995726642229965028408330, -- x = 59
    6367094274567882938021531157355807053549666145004790730903027878936490669809953618183136960, -- x = 60
    0, -- x = 61
    6604475863867687964767654038662834014121492701556466233450834969525527184566595207526072714, -- x = 62
    6604465012699378200566820502615014148911194889109557346634534522468676780055354741512886410, -- x = 63
    0, -- x = 64
    0, -- x = 65
    6977509716735906893500616643107299279494655625657287307706580792310945561758842505379859156, -- x = 66
    0, -- x = 67
    0, -- x = 68
    0, -- x = 69
    0, -- x = 70
    8489187760880394228806582162920918497551178990852716201902203539856741013255884661186625316, -- x = 71
    8417705995864557079989926034091241052221762823791393297311120473268592890621450098894611352, -- x = 72
    8232208220186513539937610164651117883779028624327730661554236927079077009608729192871647968, -- x = 73
    8531794198306066136878341390130292964205940372454233641416923150338118052226537666915078700, -- x = 74
    0, -- x = 75
    0, -- x = 76
    8744843429145643360512584593005837625421605308883022859434356679620987530180931031982065316, -- x = 77
    8775025585453222475145003995982349762056126114416305186882698131865191817465693349640443548, -- x = 78
    0, -- x = 79
    0, -- x = 80
    0, -- x = 81
    0, -- x = 82
    0] -- x = 83

def B : Data where
  rise := 69708836037857645948417468782811275069200437285799249786313509117350479332326041720014821160
  flux := 69681525661107962686992408496125235400639530485270038710929422668130131397303211342173162940
  volts := [
    0, -- x = 0
    0, -- x = 1
    586567542673711073371147431284977837066229988837275405044310668168855683632630546274102, -- x = 2
    0, -- x = 3
    0, -- x = 4
    0, -- x = 5
    1566292579440969600805422152215817074927227573280752907582388852905196572292851090157940, -- x = 6
    2292723056940503605561096806757328095720877452686626761298198799244981431034030147361455, -- x = 7
    0, -- x = 8
    0, -- x = 9
    0, -- x = 10
    3639750440997274824213989892671095213827876355705172293862882811931446953466715332490425, -- x = 11
    3598982040083599366044848537256714739937770710679825202250950216095005595470105236045880, -- x = 12
    3192438576444086660970461962232990925277668237330428268477363714438226388402977491461455, -- x = 13
    3964789226289136425021281224465368383273102095708272256980378254482269315379396236974515, -- x = 14
    0, -- x = 15
    0, -- x = 16
    0, -- x = 17
    5149819305229048063472260932643073924929963282120708980307523075396752037047067550608820, -- x = 18
    0, -- x = 19
    0, -- x = 20
    5915021938040306029865029215231007399944456535726872035685350909787203486855481663879055, -- x = 21
    0, -- x = 22
    0, -- x = 23
    7465646679137558673272337484010913029643854911389580135590684975323270210428624821071760, -- x = 24
    7079664616248890770661251887261092604013103361405330802209665219450046741037889996094225, -- x = 25
    8433934371944429562051614435464592498565401288123106026497698779821151549782032777532435, -- x = 26
    8433900786893111524645017368955876166981840789666386832967068356921856421076243167379055, -- x = 27
    0, -- x = 28
    0, -- x = 29
    10756525405498157279627851001630488193622806090031126335223376567589432826585373125584700, -- x = 30
    0, -- x = 31
    0, -- x = 32
    0, -- x = 33
    0, -- x = 34
    69693694731377751316193231976237718905566810159592367074134648586956059472108342478002030090, -- x = 35
    69692282186513460844272036347126865888833153291360069837264646044697720830129796715298747640, -- x = 36
    0, -- x = 37
    69693898551024389140031401969158364966841862588097267428328813264337528933875454915780817100, -- x = 38
    69693898551024389140031401969158364966841862588097267428328813264337528933875454915780817100, -- x = 39
    0, -- x = 40
    69694917730790872467298992317784365049626728725192809228776612782191225253763127423671130090, -- x = 41
    69694699555415471932361347235484510023340758176243823573139345643505110179500553046151360580, -- x = 42
    0, -- x = 43
    0, -- x = 44
    0, -- x = 45
    0, -- x = 46
    0, -- x = 47
    69697174347232533864848558481358990017892035542903918514786455087531081978853157135967903520, -- x = 48
    69697088209031763261528748085059901772102523908740621616714122159046860398383720041004744258, -- x = 49
    69697837159112251184348080489339375088737663889835242057581404980653047530430631467070128714, -- x = 50
    0, -- x = 51
    0, -- x = 52
    69698641656622710874482030997270028759280859415783223150931954471544805806605522462522020618, -- x = 53
    69698444423561996736532984393668579805675236691913204947893088204489441937880126228785846460, -- x = 54
    69698854370309614386155799885607889153781676852928177876640916459988332573624504654458744258, -- x = 55
    0, -- x = 56
    0, -- x = 57
    0, -- x = 58
    0, -- x = 59
    69700984121097928803844542132674397976107195735498869255830240553546346592708629921290639400, -- x = 60
    0, -- x = 61
    69701157171565301258834600806920661231437354371308644063369496529341396669304228842866770034, -- x = 62
    69701639919355107127381364535887318015472666068570651042513494365530060459230298316450727086, -- x = 63
    0, -- x = 64
    0, -- x = 65
    69701920491217675341563647097426537387817060574424718086448875599556334954907234433138912340, -- x = 66
    69702497843737090367048811687471200810155151225946602754204504748922659896780645389935083630, -- x = 67
    0, -- x = 68
    69702386955846180635227650383007163624008172625120804055413955668085908766050476888994827086, -- x = 69
    0, -- x = 70
    0, -- x = 71
    69703972366667088311697398359266729722997026695907021327833805825276747266430253568610045280, -- x = 72
    0, -- x = 73
    69705557731168559927226854288360587047370661126117971330815957557894648711006587389800312238, -- x = 74
    0, -- x = 75
    0, -- x = 76
    69707142468052696746998010743461499916244703784196877345881038645050665572566003268634205526, -- x = 77
    69706719033657415386211857106738541286471601446398366134695104645052996629596149078349718220, -- x = 78
    0, -- x = 79
    0, -- x = 80
    69707456943728508824178193544864963500984822478140989091465333925170174189659885643472508534, -- x = 81
    0, -- x = 82
    69709029447906226112036776802952914185636708748192480859621059660502080702804646760563485526] -- x = 83

-- END generated witnesses

def steps : List Int := [1, 2, 3, 4, 6, 7]

def weight (d : Int) : Int := if d = 6 then 1 else 15000

/-- The unique possible vertical offset for a short rightward bond. -/
def height (d : Int) : Int := (4*d + 7) % 14 - 7

private theorem small_square (x : Int) (h : x*x ≤ 52) : -7 ≤ x ∧ x ≤ 7 := by
  have big (a : Int) (ha : 8 ≤ a) : 64 ≤ a*a := by
    calc
      (64 : Int) = 8 * 8 := by decide
      _ ≤ a * 8 := Int.mul_le_mul_of_nonneg_right ha (by decide)
      _ ≤ a * a := Int.mul_le_mul_of_nonneg_left ha (by omega)
  have hn := big (-x)
  rw [Int.neg_mul_neg] at hn
  have hp := big x
  omega

theorem no_short_vertical (t : Int) (ht : t % 14 = 0) (hs : t*t ≤ 52) :
    t = 0 := by
  have := small_square t hs
  omega

theorem step_iff (d t : Int) :
    (0 < d ∧ t % 14 = (4*d) % 14 ∧ d*d + t*t ≤ 52) ↔
      d ∈ steps ∧ t = height d := by
  constructor
  · rintro ⟨hd, ht, hs⟩
    have h1 := Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)
    have h2 : 0 ≤ t*t := by
      by_cases h : 0 ≤ t
      · exact Int.mul_nonneg h h
      · have ht' : 0 ≤ -t := by omega
        simpa only [Int.neg_mul_neg] using Int.mul_nonneg ht' ht'
    have bd := small_square d (by omega)
    have bt := small_square t (by omega)
    have h5 : d ≠ 5 := by
      intro hx
      subst d
      have he : t = 6 := by omega
      subst t
      exact (by decide : ¬ ((5 : Int)*5 + 6*6 ≤ 52)) hs
    constructor
    · simp only [steps, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · unfold height
      omega
  · rintro ⟨hd, rfl⟩
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem height_unique (d t u : Int)
    (ht : 0 < d ∧ t % 14 = (4*d) % 14 ∧ d*d + t*t ≤ 52)
    (hu : 0 < d ∧ u % 14 = (4*d) % 14 ∧ d*d + u*u ≤ 52) : t = u :=
  ((step_iff d t).mp ht).2.trans ((step_iff d u).mp hu).2.symm

theorem step_weight (d t : Int)
    (h : 0 < d ∧ t % 14 = (4*d) % 14 ∧ d*d + t*t ≤ 52) :
    weight d = if d*d + t*t ≤ 49 then 15000 else 1 := by
  obtain ⟨hd, rfl⟩ := (step_iff d t).mp h
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def active (f : Int → Nat) (x d : Int) : Bool :=
  (f x == 1) && (f (x+d) == 1)

/-- Each bond orbit is oriented rightward, with its tail in [0,84). -/
def bonds (f : Int → Nat) : List (Int × Int) :=
  (List.range 84).flatMap fun (x : Nat) =>
    steps.filterMap fun d =>
      if active f x d then some ((x : Int), d) else none

theorem mem_bonds (f : Int → Nat) (x d : Int) :
    (x, d) ∈ bonds f ↔
      0 ≤ x ∧ x < 84 ∧ d ∈ steps ∧ f x = 1 ∧ f (x+d) = 1 := by
  rw [bonds, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hi'⟩
    obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp hi'
    split at h
    · rename_i ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := List.mem_range.mp hi
      simp [active] at ha
      exact ⟨by omega, by omega, ht, ha⟩
    · contradiction
  · rintro ⟨h0, h84, hd, hx, hy⟩
    refine ⟨x.toNat, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
    exact ⟨d, hd, by simp [active, Int.toNat_of_nonneg h0, hx, hy]⟩

def voltage (c : Data) (x : Int) : Int :=
  c.volts.getD (x % 84).toNat 0 + (x / 84) * c.rise

def jump (c : Data) (x d : Int) : Int :=
  voltage c (x+d) - voltage c x

/-- Use the positive sign for a voltage increase to the right. -/
def current (f : Int → Nat) (c : Data) (x d : Int) : Int :=
  if active f x d then weight d * jump c x d else 0

def net (f : Int → Nat) (c : Data) (x : Int) : Int :=
  (steps.map fun d => current f c x d - current f c (x-d) d).sum

/-- The factor (x+d)/84 is one for a crossing, zero otherwise. -/
def cut (f : Int → Nat) (c : Data) : Int :=
  ((bonds f).map fun (x,d) => ((x+d)/84) * weight d * jump c x d).sum

def power (f : Int → Nat) (c : Data) : Int :=
  ((bonds f).map fun (x,d) => weight d * jump c x d * jump c x d).sum

theorem voltage_shift (c : Data) (x n : Int) :
    voltage c (x + 84*n) = voltage c x + n * c.rise := by
  unfold voltage
  rw [show (x + 84*n) % 84 = x % 84 by omega,
      show (x + 84*n) / 84 = x / 84 + n by omega,
      Int.add_mul, Int.add_assoc]

private theorem periodic_current (f : Int → Nat) (c : Data)
    (hf : ∀ x n, f (x + 84*n) = f x) (x d n : Int) :
    current f c (x + 84*n) d = current f c x d := by
  unfold current active jump
  rw [show x + 84*n + d = x + d + 84*n by omega, hf, hf,
      voltage_shift, voltage_shift,
      show voltage c (x+d) + n*c.rise - (voltage c x + n*c.rise) =
           voltage c (x+d) - voltage c x by omega]

private theorem extend_balance (f : Int → Nat) (c : Data)
    (hf : ∀ x n, f (x + 84*n) = f x)
    (check : ∀ i : Fin 84, net f c i.val = 0) (x : Int) : net f c x = 0 := by
  let i : Fin 84 := ⟨(x % 84).toNat, by omega⟩
  let n := x / 84
  have hx : x = (i.val : Int) + 84*n := by dsimp [i, n]; omega
  have shift (d : Int) :
      current f c x d - current f c (x-d) d =
        current f c i.val d - current f c ((i.val : Int)-d) d := by
    rw [hx, show (i.val : Int) + 84*n - d = (i.val : Int) - d + 84*n by omega,
        periodic_current f c hf, periodic_current f c hf]
  unfold net
  rw [funext shift]
  exact check i

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem no_duplicate_bonds :
    (bonds S).Nodup ∧ (bonds T).Nodup := by
  decide +kernel

theorem inventory_A :
    A.volts.length = 84 ∧ 0 < A.rise ∧ (bonds S).length = 100 ∧
    ((bonds S).filter fun b => b.2 == 6).length = 20 := by
  decide +kernel

theorem inventory_B :
    B.volts.length = 84 ∧ 0 < B.rise ∧ (bonds T).length = 100 ∧
    ((bonds T).filter fun b => b.2 == 6).length = 20 := by
  decide +kernel

private theorem cell_A : ∀ i : Fin 84, net S A i.val = 0 := by
  decide +kernel

private theorem cell_B : ∀ i : Fin 84, net T B i.val = 0 := by
  decide +kernel

theorem kirchhoff_A (x : Int) : net S A x = 0 := by
  apply extend_balance S A _ cell_A x
  intro y n
  unfold S evenLayer oddLayer
  rw [show (y + 84*n) % 12 = y % 12 by omega,
      show (y + 84*n) % 14 = y % 14 by omega]

theorem kirchhoff_B (x : Int) : net T B x = 0 := by
  apply extend_balance T B _ cell_B x
  intro y n
  unfold T evenLayer oddLayer
  rw [show (y + 84*n) % 12 = y % 12 by omega,
      show -(y + 84*n) % 14 = (-y) % 14 by omega]

theorem flux_A : cut S A = A.flux ∧ power S A = A.rise * A.flux := by
  decide +kernel

theorem flux_B : cut T B = B.flux ∧ power T B = B.rise * B.flux := by
  decide +kernel

/-- Each unit-rise conductance is cut / (15000 * rise). The common 15000
    cancels in their ratio. These integers enclose it strictly between
    1994.55202456 and 1994.55202457 by exact cross multiplication. -/
theorem ratio_interval :
    0 < A.rise ∧ 0 < B.rise ∧ 0 < cut S A ∧ 0 < cut T B ∧
    199455202456 * (cut T B * A.rise) < 100000000 * (cut S A * B.rise) ∧
    100000000 * (cut S A * B.rise) < 199455202457 * (cut T B * A.rise) := by
  rw [flux_A.1, flux_B.1]
  decide +kernel

#print axioms no_short_vertical
#print axioms step_iff
#print axioms height_unique
#print axioms step_weight
#print axioms mem_bonds
#print axioms no_duplicate_bonds
#print axioms voltage_shift
#print axioms inventory_A
#print axioms inventory_B
#print axioms kirchhoff_A
#print axioms kirchhoff_B
#print axioms flux_A
#print axioms flux_B
#print axioms ratio_interval

end CrystalPDD.Ohm
