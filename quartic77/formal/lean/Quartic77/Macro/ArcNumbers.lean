import Quartic77.Macro.PackScore

/-! # Inputs to the packed integral enclosures -/
namespace Low77.Packed.Data
def C : Bool → ℤ := (fun i => if i then (18102470220625987761875715113459970842156393069540644247900490806313809) else (1748241339719776205054770228062686802619282440822072594029800537292709))
def invC : Bool → ℤ := (fun i => if i then (164459953720716901438560414194716753124388417107787131145341725599894) else (1702929307913521331601168388967934166394166092579206441631049664427919))
def invD : ℤ := (182040464053346344713492848655765971179986840460482867451109699497526)
def a : Bool → ℤ := (fun i => if i then (19536711534389229320501668904245247790525774485140753629818037288635) else (800711053236290573630960673424871708247766565408137611339677699475652))
def b : Bool → ℤ := (fun i => if i then (-43065549100152064255701801444557744222245588809068670909492332852433) else (7435303305429858295593670601449210614744513349583162555156834749521571))
def c : Bool → ℤ := (fun i => if i then (23732568898821080549007335017988976342469854027032715199893973946240) else (1725745804723930846669953963591759814073908565129163412381812172626517))

def lit (n : ℤ) := Model.literal n 16
def w : Coeff := ⟨lit ∘ C,lit ∘ invC,lit invD,lit ∘ a,lit ∘ b,lit ∘ c⟩

structure Sample where
  start : ℤ
  stop : ℤ
  r : ℤ
  q : ℤ
  k : ℤ
  mass : ℤ
  deriv : ℤ
  tree : Tree

def width (v : Bool) := if v then 1000000 else S/10^22
def tol (v : Bool) : ℤ := if v then S/10^36 else S/10^12
def Sample.inputs (j : Sample) (v : Bool) : Chord :=
  let f := fun u => Model.literal u (width v)
  ⟨f j.start,f j.stop,⟨f j.r,f j.q,f j.k⟩⟩
def Sample.value (j : Sample) (v : Bool) : ℤ := if v then j.mass else j.deriv
def Sample.ok (j : Sample) (v : Bool) : Prop :=
  score (result j.tree w (j.inputs v) v) (j.value v) (tol v)
  deriving Decidable

def j5 : Sample where
  start := (-27596386831779528563847998321237361352757868426364018565278968218329)
  stop := (1192602565738909135873547405954091731060243873442732340767798269840099)
  r := (1560976632976924045420128551374539609988388825934809507645289330349929)
  q := (815232448669905504925604995464526326800446781565096263884530648088247)
  k := (787961685905259255730957227350572390586042945477872416794966325579236)
  mass := -3610756945312189063521363177365798006725652341594904378924190799355147952
  deriv := -3608390296151692201513873964462886535356022354107526673026825005355848934
  tree := (.split (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf
   .leaf) .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf)
   (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf
   .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf
   .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split (.split
   .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf (.split
   .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))
   (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
   (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split
   .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf)
   (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split
   (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split (.split .leaf .leaf) (.split
   .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split
   .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf
   .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf
   .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf
   .leaf) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))))))))))))))))))

def j6 : Sample where
  start := (-27596386831779528563847998321237361352757868426364018565278968218329)
  stop := (615682111214759655740990468338569016854349960044706708805592721851535)
  r := (1560976632976924045420128551374539609988388825934809507645289330349929)
  q := (1362224651536525436973278018016715251681018897574442993148147566969764)
  k := (1042994235724310692461154629968505508423367319022896348749327250877498)
  mass := -663086930303269325984830129230136659197098637136651991367146189291316486
  deriv := -661290940840486979080052608759808331647710017049829753181896683163940188
  tree := (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
   (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))
   (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf)
   (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split
   .leaf .leaf))) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
   (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split
   .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf)
   (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
   (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf
   .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf
   .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split
   (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split
   (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))))))))))))

def j7 : Sample where
  start := (-27596386831779528563847998321237361352757868426364018528083579256752)
  stop := (366862493921933451350663587235541084243995278054857139189404018726121)
  r := (1560976632976924045420128551374539609988388825934809507646121804340187)
  q := (1490409085415941268396742837402510382186486724160454899609136388245646)
  k := (943549782678667448189594615931695898100878524061302064997235097886049)
  mass := -221373924369107879169291304005390393301448575414643535289736397053438456
  deriv := -219651188086979433230635691507997426209119777493140325338129568549482920
  tree := (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
   .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split (.split
   .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split
   (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))))
   (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf))
   (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split
   .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf
   .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf)
   (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
   (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split
   .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split
   .leaf .leaf) (.split .leaf .leaf)))))))))))

def j8 : Sample where
  start := (-27596386831779528563835656007586364099345362648089426520369605248955)
  stop := (239034072491698878173093222111538727228530430627146945743140933890892)
  r := (1560976632976924045420128827609185379475321372789794022862759027727226)
  q := (1531018274167055636135043997034397024717929356564864824827796465178825)
  k := (859840052084443774282845628063169074366594255465349575000194496827717)
  mass := -92776652395134486675705186370865258801500593759227030508763776653366510
  deriv := -91074647274530363870681326385095420622926431549697816648590638948473154
  tree := (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split
   (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split
   (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf)
   (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split
   .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split
   (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf)
   (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split
   .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split
   .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf
   .leaf))))))))))

def j9 : Sample where
  start := (-27596386740449552880600420365404994751176932968226133005235292081601)
  stop := (160878981601335825030727445757903234381179366940832003788668029118838)
  r := (1560976632978968111416626513929517328521198004585911481727989107034207)
  q := (1547406096607750973045595351900174199383048719737638178304169161903129)
  k := (808157570775412293366949288996487542209999252789001486670168762787967)
  mass := -42256377665274012558500353740235772666965760466578328891520320285666542
  deriv := -40562467169198790525990069456493034918330257297158806427792747047306810
  tree := (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
   .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
   (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split
   .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))
   (.split (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split (.split
   .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split
   (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split
   (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf
   .leaf)))))))))

def j10 : Sample where
  start := (-27560600535291824091459863675282915233400599160903027179197177903865)
  stop := (110371510594857945084361047534314790132125058866718102264220171786686)
  r := (1560977436045410337689926878141203362908763403069938015818033386793851)
  q := (1554590205487585303050662892250694219100704648692396666846307919514948)
  k := (779756044631153763821592330916587594021809745024488935346945121097021)
  mass := -20328086212150289494130974997351113926508752266514593171068032493716818
  deriv := -18662988455629073272714742616956570484625968483292987408129162969454420
  tree := (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split
   (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf
   .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))
   (.split (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split (.split
   .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split
   (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split
   (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))))

def j11 : Sample where
  start := (-20412251156026857717973319193497205664602194325001351998385326628419)
  stop := (77095416998965316620230685010549160566833517839572706085532576229729)
  r := (1561253068434828528455228690477027790371117822751391623734394335977035)
  q := (1558136099864393683335940251978086071096494737667334758586807794792261)
  k := (763920553004713147933020212798119539011803285417073745457995907359328)
  mass := -9498962404834575376494457895076416753158676093054267415246817874126850
  deriv := -9275411742818997162686256813360981677731254046324679878948163533853948
  tree := (.split (.split (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
   (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split
   .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))
   (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
   .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
   .leaf))))))

end Low77.Packed.Data
