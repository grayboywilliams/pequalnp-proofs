import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126154__k7
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 3 → Bool) : Bool := (172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7]

def F : List (List ℕ) := enc2 3 3 (rowFun 3 fn) rows

def kw : List Nat := [
0x10d434000000cc00000320c4300bc2e0b400000000b0000ac000002a0a42809c00098000942408c000000008821080000000000000000000000007c1e074000001c06c1a064000001805c160540000000000000001404c000480000000000110000000000000000001003c0003800034000300b0280902007018050100300801,
0x1000001846017c5e174001705b168591600015c5615454000000000000000000530000000052000001440000000140000000013c00138001344c12c001284900000120000000000000000000004711845000440000010c00108410004000000000000fc3e0f40000000000000003c00000000000ec000e8390e0000dc0000036,
0x100087218850000000000210000000000000000000000020c82204801fc7e1f4001f07b1e879000781dc001d8751d0000000000000000000000000000000001cc72000711c06f1b8001b40000000000001b0001ac000000000000000000000000000000001a8691a0670000019865000640000018c0018800000000000000000,
0x1000002a0000000000000000000000029c00000a6000a5000a428ca228400000a027c00278000009d2700026c000009a26400000000000000000000000009825c0025895000000009400000000000000024c0000092000002440000000000000000000000000002400023c000008e000000008d2308b22800000890000022000,
0x1000000000000000000d00000033cce33400000cc0000032c0000000328c9000c80000031cc63140000000000000000000000000c430c00000c200000000c1300002fc00000be2f4bc00000000bb2e8002e4b82dc000000000000000002d800000002d4b4000002ccb22c4b0000af00000000002b8002b4ac000ab000002a8a9,
0x10000000107001064140041103000000000000102405003fc003f8fd3f0fb3e80000000000f93e0f73d8f53d0f33c8f13c000000ef3b8ed3b0eb000003a8e93a0e700000398e5390e300000388e1000e00000037c00000000000037800000dd3700000000000db00000000da36400000d8000d700000358d5350d3348d100000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004680000000000000000000000000000000000000464000000000000000000000000000000000011845c000000045915451130000044911440000010f4390d0000000000000000010c42d0a42508,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]


noncomputable def kk : List Nat := unpack 10 kw

def pw : List Nat := [
0x170cd4c30d1c24d260885018e1e08edc2cd36889b098e5c3cd9c14dcc0cd5c1cd7003a3b3d1b014c70b8c544cc344a422e84800843302c71bd46020cb3c54b3c8c93bd493c1c6360cd3ad4d3b3c33a4472e5c3351431f045339cf37b0c347093498221406387823b70b34da226c263970f36705373033570735c00e8ecf5111a,
0x1114bd31d0431503b1c6db106b5080851c7e5147db3d1b534ec334ebf0ce911cb9718d8714d670cd4c30d1c24d260885c2cd3524f0324ef018e16889b52cf232cf1e08ed098e5c1cd7c0cd5c14dcc3cd9003a3470053142d30d12908ba1200210cc931d05b34775111a114ce50c7c32cf1324ef730dd73cde334ebf0ce911cb9,
0x1001d04b0dec3121001cf4acddc3121001cc4a8dbc3121001cb4a4dac3121001c84a0d8c3121001c649cd6c3121001c5498d4c3121001c3494ecf0d200014d490ebf0d20000cd48ceaf0d2000047488e0f0d200030c484eee8d1c003c3480e8e8d1c0012b47ce7e8d1c000ab478e6e8d1c00027474ba90c2c120023080510cc0,
0x149532270283e623050a2010a93f8a73f0a53eba3470ab47800689234c402114c510cbf9283c91c3711d2272d29719270004831d3000845334433224e10e4d0fc47489cf4adcc4a800120c54bc0210cbf114bc91c369103211d2271927715260004830d2e014c3408cb41cc9418c7410c540ccd48fc348000121434b4dfc3121,
0x10a00108c9d094a9a945aaa8624a00749d334953248d312ad1e09d1d4ad1f001ae6098b6a984695a24d016298048889c2951028d0f0a001094a908c9d2a500aa861a945948d312ad1e09d1de8d1c001aa695a2491274cc15290048889c28d0f0a001094b208c9d2a4ff29cfdab866a945848d312ad1e09d1de8d1c001ae695a2,
0x1094b208c992a4ff29cfdab866a8c532ad1e09d1de8d1c001ae6a9a3489254dca10a0f989018288042a4fe29cfc294fae8d1c2ad1e001a548d36094a80122d2b8a7444a5440a343c28004252a52518d271792317023266aa18aac196a6182a3154ab47827474006b58261d8d62daa68d294d4172a0048889c29d112951028d0f,
0x16a9a448d3a068a601224280a5440a343c28004252a42328d251752315ca9402aa186a717aa5164ab47827477a34700069daa691274e424298048b4ae2951028d0f0a001094a908c992a500aa861a8c54498074953748d364a535689342ad1e09d1de8d1c4ad1f001ad6b98261d8d62daa611a54e020290048a8aa28d0f0a001,
0x1010a7078a307226288a940422004ab47ba3470274740069d29090a40a13d004232ac294422d08c27474006b524090a54f01929004890a028d0f0a001094b208cac2a4ff29cfdab866ab4632ad1e09d1de8d1c001ad6b9a4489254ecaa8ac1f0a0012880408ca30949f2a4fe29cfc294faa9c5ca905709d1d2ad1ee8d1c001a7,
0x14f0252a6aa1892801d254ed234e9274e5a51b2c52ee440d1844f9ab1d6cb3118a0f5860e2462fda61c6c63018c1024c320ab4792b47dc5499cb4a5cc4a9c649c0052dad6b8c96084392d3f06ca801224280a7444a343c284f4a54f0252a6aa1892801d254ed234e9274e5a54e0ab4792b47c006b5ae6098769d8d62daa6113e,
0x149c0052dae3240610d8a491220a0a350c032141020d0d82891020000149500c9221cf7a3852a3451224e3003820198d6298e409055089783c12020002080300c8c0148821cf6214f4a1c4da104a224e300382019876398440d41010a9094a70922d2b8a343cab478006b58d488a40a540094a80122d2b8a7444a343c284f4a5,
0x10184362924488a451401094b108ca28b82889c1e09d1d001ae69c2829d4400c87034834348543a042240800005240032328a14287139060190550903505850d18f1a6452ed2801ec41b12717aaf2c9a427aa6294240042328a27072240608938d09393833bd860e2462fda61c6c63018c1024c321c54992b47c27475cc4a9c6,
0x10014b6b5ae3258210d482ce2f09828004a20102328c2527da54d8a93f8a73f2a7172a415d22514a5519a61c6c630027474ab47ba3471c649c0052dad6b8c9018436292451cb10913c8b827001ad6b9242954601d2940527400a8010a7510a350c29501a61c6c63018c1024c3212b47fa3470ab479cc4a9c649c0052dad6b8c9,
0x10fa4b3158f1164f335234c5a31aac32e1c649d2b47cab479c3495cf4adcb4a5c54980052dae32406115242902808ead8bd4a010a7090a90a62d2ba2e2cca343cab478006b5ae63922290295241d2914089ca60a001094b208cac48c57ab866ab463a94584914762c3e92d3f6304069871930c8b18c001c8509d1d7312a71927,
0x1715260014b32406114a408ead298a85300321c0d20d0d2150e81089020000149000c8ca2850a1c4e4180600006221086118a61d024114b00c87034834348543a042240800005240032328a14287139060190550903505860e2463058c192c71c52801da75112719ca6012af2c0a90a4a30988938d09393833bd850d2452f18b,
0x1060a2011a51b2c52f427474ab479c54980052dad32406114a40a0a82994e01d29405274012b47fa347000489240a0a95340000c8b0250d81c0e20803215184a464014956354221cf7a38524114b40d4161838918c1b1c7169ca289c1c28804224e3424e4e0cef61434914bc62c3e92cc563c4593ccd719272ad1e73d2b72d29,
0x1f0d2070d25002ceb36425414aab0ac08801094a88b8288a8212994e2a54d0a549295464953b48d3163c456ac756946c68c6a93ccdb2cc6b14bdb0cb81100210d4801c8560c30320056bc826b07a5290c30d2e3152f31d30124ba09d1d73d2b72d297152670d2511d2233523e8d1c002ceb36423294f532ac2b0220042527a24,
0x1541af2094a5452b47c27474ab479c3495cc4a9c649c47488cd48c00b3acd555326913b48d31001ae6b5a2495541e18d105484564d32dcc4a800b34c91255332e4c1084842dcc4abc34800052dad32d52021494294341cca431451f5471f94d493c3483a347000b394a5440852d0b5250a3294f50d2d124ba5147d51c7e53524,
0x111d22002cc630ca12157004252b42328a2c08a27070a2010a7511af209ad1ed4a546cd55427474ab47800b38a40a0a869d5601d291592717aa326aa6294240042328a27070a2010a9534a751029500a551925551234c5a31a98c101a61c6c32da4c322c6300420084954d820bcc8014cb549ac1e8452dcc70b8c50b4c30b242,
0x1554cd48c00b38ca1255b014c91118f200c7450c544cc344a4e33d485604855d451f5471f9431dacd554cd48dcf4ac00b38ca6315a2e84842e430c5c3497c34800052da232d59014c9454c7450c544cc34484855d451f5471f9431dacd554cd48c00b398c520ca56040930ca320051100231d303152f30d2e10cc97312a33523,
0x15295173d2bf0d20002ce32d5d5090452d03505093908938c07215860e18f1158b0f9850d3833bd830c2463064f3364b316452f2432dcc801444008c74c0c54bcc34b84956d8c56843326cd555c649dcf4adcb4a5c5499c3494cd48c47489cc4a800b3ac63295c014c9454c7450c544cc3449451f5471f9431d9491e58c56acd,
0x10a4a74462e2cca343daf2098f1164f334c8014c74c0c54bcc34b9234c5a31aac32e1274e5a51b2c52f5ab1d6cb318440084956c43326cd555a61c6c6570cb5754a544ab479cb4a5cc4a847489c5499c3494cd48dcf4ac00b38a40a55f535233f8a8559a61c6c6570cb5754a547a347000b38a449028578cf93c461210b6bc82,
0x16143468c6ae0cef60c3093ccdb2cc692cc5b14bd914bcb0cb890cb732005698711100231d303152f30d2eb195c1255b6315a32d5d10cc9b35556bc827312a11d223352370d257152672d2973d2be8d1c09d1d4ad1f002ce52d625802957da61c6c6570cb5754a54400b38a4584ff4915e2a156e8d1c002ce69ca40a160010a9,
0x142dc649fc34814a5980069ccb5a081b396352966001ae59c085250a51d09515083290c50d6453524f0d20e8d1c0014a598ce73d2bb3963000455947cb3963001435916252951002ce58d424114b40d416185fa98a34a00708801494fb094b10a49c8b82788c152916149d3948d31424e4224e301c8563c456ac7562c3e6946c,
0x1a905b9103452966715260004332529095855b486020f380c092080321cf6214f4224e300382609035b04a40942a144be0ce101c960018e6358a4156b26aa2159a31a9820bec32d94a599c34940010cc94a42590d6a014c50b4c9454c7450c344a422e9471bec61c8cb5a0cd48d43591c34954a5980069d481256930a460e848,
0x1418066116e224e3424e4e0ce101c964156b0018e61d8d2198a409701d5aa2a6cb312aa18a4a0f98a5b9855b5035b1830c2435a824004232beaf1a38338407259860e2462fd8c1024c3214a599cb4a427475ae59dcc4a9c649c000a18e10cc94a56f52d055ac8938d0939383384072580063987635026118a5b86c6909fb14bb,
0x192cc4b28756a8a9aa86121d19498070913c4a56f6b07a6304061838b30c9930c8918bf320051080231d303152f30d2e12569224e3e0ce15247f01c962a54d494fb48cfa0a4b48b82732d6872d29529664ad1f7312a719273352311d2211565b39636b967e8d1c000a569d8e5c40320d0d2150e020000149000c87a2850a144c,
0x14884559427475c649dae59c0029575014c50b4c7450c344a422e8485ccc95c98e5c4cb5a1471bec61c8cd48d43591c34954a59800295a75d00531d303152f30d2e33523000ca320485cc7061c395211591cc21200210ccc938457192711d221156573d2bb3963002c763cc95c88a020f38100c2080361141214f44097062c3e,
0x110cbf124ba91c3890c2f61c8b60c8380d76224e3e0cef11d22115657192770d25000c9818035dc0321c0b2140a20c090008880d761cd8a0f548454c8014c70bacb1d0cb564c544cc344a4a31e422e9ab29da3260480082200443301451b825292c71c5a75d0292d22e09e2b0822607623054cd48d4a59943591cb4a5c349447,
0x15e5825e0035de0f04a0703b833bdc649c474884559400324835e80641c4941448a08840100040cf301ce2424e480d76224e30038220c0260c085e4064145241c4ea3c95a188d63d7261838b18c0918bf1080201000124ba0248640d6c90c2f01ce2424e480d76224e3e0cef00d777192711d221156570d25000c9819825e002,
0x17212871526000c92157e00843300492eac75ca430bd8e251835ec040000738b833be0e04c095f20603c4748845595c649dc349400324850097d2fe470e0420098723849459c649c474884559400326070257c1250601a82211053d4040000738909392035d88938d033d000e0885009830217b3004200ac75c8494598e25c08,
0x11218000244608ba70d2512180002426057332d0b3257ff0d205296600048600c893440108026349312516020f841806414f740cf683011218032157e20d7a424e4224e3e0cef7312a11d2211565000c95fc0210cc3124be9243b914336248f614870097da244fa144c41806414f50257c40cf48180f424e4e0cef11d2211565,
0x12a58d2ad1e002236394d494ff48d8c0a588e8d1c000a9635366918b00123630359118232987001a462c479458332987001b1629595296632987001a262517121803298700029620053158530d843257f3352331d86000ca61c2e90981000c76182d90981000c56151250d6412180000c3610d07412c121800025160cbe71526,
0x1010ab478a9634a55d4a3648a764c006502b8c591000a764c2a8c591000a3648b56c58a0919000231644010a58809d1d08d8f00024640986898988d8e0002363c0429c1628c1429575]


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F kk 10 pw (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    4 ≤ t :=
  size_of_unsat2 3 3 fn rows (by decide) unsat

-- gate elimination by restriction: the lemma and its helpers are adapted from the public proof of L-meta-70670
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive WVal where
  | const (b : Bool)
  | wire (idx : ℕ)

def evalWVal (w : List Bool) : WVal → Bool
  | .const b => b
  | .wire idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .wire idx :: rest => idx :: extractWires rest
  | .const _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .const c :: rest => (c == b) || hasConst b rest
  | .wire _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.const false))
  match g.op with
  | .not =>
    match vs.headD (.const false) with
    | .const b => (gs', m ++ [.const (!b)])
    | .wire idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.wire (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.const false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const true])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.wire (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.const true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const false])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.wire (n + gs'.length)])
  | _ => (gs', m ++ [.const false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .const c else if k < i then .wire k else .wire (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .wire a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | const _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | wire idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .const b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .const _ => True | .wire idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | const c => rfl
  | wire idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .const _ => True | .wire idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.const false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | const _ => trivial
  | wire idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.const false) ∈ m ∨ m.getD k (.const false) = .const false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.const false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.const false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.const false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .const _ => True | .wire idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.wire (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.const false) with | .const _ => True | .wire idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.const false) with
    | const b =>
      simpa [hop] using hsame (.const (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | wire idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.const false) = .const b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.const false) = .const b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.const false) = .const b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.const false) = .const c →
            (l.foldl (stepGate n) a).2.getD i.val (.const false) = .const c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.const false) = .const c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

def f0 (x : Fin 6 → Bool) : Bool := (18229723537206987992 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (4008487596 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (60588 : ℕ).testBit (tableIndex x)

theorem e0 : (fun x : Fin 5 → Bool => f0 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem e1 : (fun x : Fin 4 → Bool => f1 (insertBit ⟨2, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem e2 : (fun x : Fin 3 → Bool => f2 (insertBit ⟨3, by omega⟩ false x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lo2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 3 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    4 (by rw [e2]; exact sub_lower)
  exact h

theorem lo1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    5 (by rw [e1]; exact lo2)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    6 (by rw [e0]; exact lo1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩], 12⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f0 7 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126154__k7

theorem PEqualNP.Outside.V_meta_126154__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723537206987992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723537206987992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126154__k7.upper, PEqualNP.Outside.V_meta_126154__k7.lower⟩
