module

public import Papers.arxiv_2203_08714.TreeAdjCert

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Dołęga, Jonathan Novak, "Procesi's
   Conjecture on the Formanek-Weingarten Function is False", arXiv:2203.08714,
   https://arxiv.org/abs/2203.08714, DOI: https://doi.org/10.5802/crmath.391. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Join--Cut Certificates for `d = 11` and `d = 12`

Kernel-verified join--cut evaluation of $M_\\alpha(1/d)$ and strict dictionary
monotonicity for degrees $d = 11$ and $d = 12$.

## Main declarations

- `Papers.arxiv_2203_08714.procesiMonotoneAt_11`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_12`

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
- Section 1, Section 2 (`d = 6`), and Section 3 (`d ≤ 12`, lines 193--230 and 305--314):
  exact join--cut verification of Procesi's monotonicity inequality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08714

private def trie_11_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_11_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 121)]),(2,.leaf 11)]
private def trie_11_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 14399)]),(2,.leaf 1331)]),(3,.leaf 242)]
private def trie_11_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 1655159)]),(2,.leaf 155727)]),(3,
    .leaf 28919)]),(2,.node 0 [(2,.leaf 15367)]),(4,.leaf 6655)]
private def trie_11_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 25724237)]),(2,
    .leaf 2466343)]),(3,.leaf 468512)]),(2,.node 0 [(2,.leaf 248897)]),(4,.leaf 110473)]),(2,
    .node 0 [(3,.leaf 50578)]),(5,.leaf 29282)]
private def trie_11_6 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 1292229301)]),
    (2,.leaf 126425035)]),(3,.leaf 24611521)]),(2,.node 0 [(2,.leaf 13074413)]),(4,
    .leaf 5958887)]),(2,.node 0 [(3,.leaf 2737867)]),(5,.leaf 1625151)]),(2,.node 0 [(2,
    .node 0 [(2,.leaf 1449459)]),(4,.leaf 717409)]),(3,.node 0 [(3,.leaf 629563)]),(6,
    .leaf 483153)]
private def trie_11_7 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 813233305489)]),(2,.leaf 81320930889)]),(3,.leaf 16259386858)]),(2,.node 0 [(2,
    .leaf 8639902997)]),(4,.leaf 4052848415)]),(2,.node 0 [(3,.leaf 1870768416)]),(5,
    .leaf 1140885284)]),(2,.node 0 [(2,.node 0 [(2,.leaf 991913109)]),(4,.leaf 508438007)]),(3,
    .node 0 [(3,.leaf 448204933)]),(6,.leaf 351252231)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 237389174)]),(5,.leaf 156863674)]),(3,.node 0 [(4,.leaf 134960738)]),(7,
    .leaf 116923026)]
private def trie_11_8 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.leaf 1628504333074201)]),(2,.leaf 166778205312389)]),(3,
    .leaf 34342654227013)]),(2,.node 0 [(2,.leaf 18262868223193)]),(4,.leaf 8842557174473)]),(2,
    .node 0 [(3,.leaf 4107057698447)]),(5,.leaf 2579988060496)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 2183479049037)]),(4,.leaf 1163974038513)]),(3,.node 0 [(3,.leaf 1031672091472)]),(6,
    .leaf 826879639872)]),(2,.node 0 [(2,.node 0 [(3,.leaf 549752581081)]),(5,
    .leaf 376180348984)]),(3,.node 0 [(4,.leaf 326819344841)]),(7,.leaf 288039874551)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 294279312393)]),(4,.leaf 175598897881)]),(3,
    .node 0 [(3,.leaf 158040956810)]),(6,.leaf 134450850534)]),(3,.node 0 [(5,
    .leaf 117796405573)]),(4,.node 0 [(4,.leaf 114905218021)]),(8,.leaf 108679952667)]
private def trie_11_9 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.leaf 100511168258195321)]),(2,.leaf 10568829250328063)]),(3,
    .leaf 2249421927916196)]),(2,.node 0 [(2,.leaf 1198057194484733)]),(4,
    .leaf 600997117737005)]),(2,.node 0 [(3,.leaf 281561130705998)]),(5,
    .leaf 182813448957986)]),(2,.node 0 [(2,.node 0 [(2,.leaf 150391560141515)]),(4,
    .leaf 83857787720135)]),(3,.node 0 [(3,.leaf 74827540743956)]),(6,.leaf 61457860412960)]),
    (2,.node 0 [(2,.node 0 [(3,.leaf 40272938730464)]),(5,.leaf 28668707514018)]),(3,
    .node 0 [(4,.leaf 25202368510880)]),(7,.leaf 22622150147454)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.leaf 21814082713841)]),(4,.leaf 13772187848001)]),(3,.node 0 [(3,
    .leaf 12515167882646)]),(6,.leaf 10925014729046)]),(3,.node 0 [(5,.leaf 9715791479471)]),(4,
    .node 0 [(4,.leaf 9510938794797)]),(8,.leaf 9092889373139)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(3,.leaf 6930222622730)]),(5,.leaf 5434047237058)]),(3,.node 0 [(4,
    .leaf 4914342102098)]),(7,.leaf 4592424666544)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 4544557088324)]),(6,.leaf 4159965367712)]),(4,.node 0 [(5,.leaf 4071844380450)]),(9,
    .leaf 3984931597790)]
private def trie_11_10 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 4411437364130818637)]),(2,
    .leaf 477877441314784863)]),(3,.leaf 105651811291476857)]),(2,.node 0 [(2,
    .leaf 56437623105047437)]),(4,.leaf 29487863082382243)]),(2,.node 0 [(3,
    .leaf 13993447779328743)]),(5,.leaf 9437541369700587)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 7538979492984863)]),(4,.leaf 4435519324624025)]),(3,.node 0 [(3,
    .leaf 3992698034407511)]),(6,.leaf 3370066668656897)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 2187268504822489)]),(5,.leaf 1631176045477033)]),(3,.node 0 [(4,
    .leaf 1455645703463611)]),(7,.leaf 1332978483042283)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.leaf 1210958977210653)]),(4,.leaf 819096795056507)]),(3,.node 0 [(3,
    .leaf 753895410120105)]),(6,.leaf 677134625089923)]),(3,.node 0 [(5,
    .leaf 613500905111787)]),(4,.node 0 [(4,.leaf 603050052227513)]),(8,
    .leaf 582995492756677)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 433494242996639)]),(5,
    .leaf 358015129203127)]),(3,.node 0 [(4,.leaf 329953408091417)]),(7,
    .leaf 314024399644307)]),(3,.node 0 [(3,.node 0 [(3,.leaf 309573023121461)]),(6,
    .leaf 290220625396097)]),(4,.node 0 [(5,.leaf 285590200746103)]),(9,
    .leaf 281336170803974)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .leaf 254398411254031)]),(4,.leaf 198427943322961)]),(3,.node 0 [(3,
    .leaf 187309148165491)]),(6,.leaf 176886746550877)]),(3,.node 0 [(5,
    .leaf 165687976043623)]),(4,.node 0 [(4,.leaf 164015898823139)]),(8,
    .leaf 161389729710495)]),(3,.node 0 [(3,.node 0 [(4,.leaf 156188681719279)]),(7,
    .leaf 151936717417276)]),(4,.node 0 [(6,.leaf 150140604353377)]),(5,.node 0 [(5,
    .leaf 149794414760562)]),(10,.leaf 149036441757346)]
/-- Cleared common denominator for `M_α(1/11)` over `α : 11.Partition`. -/
@[expose] def certDenom_11 : ℕ := 60380204384747520000

/-- Integer prefix trie of scaled numerators `certDenom_11 * M_α(1/11)` on `11.Partition`. -/
@[expose] def certTrie_11 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 103157772554561447987)]),(2,
    .leaf 11569346698595682271)]),(3,.leaf 2678337903332339666)]),(2,.node 0 [(2,
    .leaf 1439556116771565287)]),(4,.leaf 790377942433046473)]),(2,.node 0 [(3,
    .leaf 383573528717920420)]),(5,.leaf 271132206189609512)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 210622038724929755)]),(4,.leaf 132988694995795837)]),(3,.node 0 [(3,
    .leaf 121262382332659403)]),(6,.leaf 105758554297295141)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 69066305843895734)]),(5,.leaf 54717888039678666)]),(3,.node 0 [(4,
    .leaf 49892697066305434)]),(7,.leaf 46767982513355290)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.leaf 40235082007837387)]),(4,.leaf 29903433668569725)]),(3,.node 0 [(3,
    .leaf 28054194328321447)]),(6,.leaf 26062700432592901)]),(3,.node 0 [(5,
    .leaf 24231162420019841)]),(4,.node 0 [(4,.leaf 23942586921086735)]),(8,
    .leaf 23427382210087427)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,
    .leaf 17514420449954384)]),(5,.leaf 15439758309422172)]),(3,.node 0 [(4,
    .leaf 14604366595308688)]),(7,.leaf 14179367531176276)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 13982260252919156)]),(6,.leaf 13455619066900736)]),(4,.node 0 [(5,
    .leaf 13323366496807928)]),(9,.leaf 13211642219312966)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(2,.leaf 11369507375457671)]),(4,.leaf 9774955538645209)]),(3,
    .node 0 [(3,.leaf 9427788898050611)]),(6,.leaf 9142081520945285)]),(3,.node 0 [(5,
    .leaf 8787941357233995)]),(4,.node 0 [(4,.leaf 8738481046467579)]),(8,
    .leaf 8668053864832791)]),(3,.node 0 [(3,.node 0 [(4,.leaf 8481379862031703)]),(7,
    .leaf 8361782397196492)]),(4,.node 0 [(6,.leaf 8308277777422249)]),(5,.node 0 [(5,
    .leaf 8298368609430262)]),(10,.leaf 8278296901248946)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(3,.leaf 6629854813035322)]),(5,.leaf 6273673524059150)]),(3,
    .node 0 [(4,.leaf 6098826986876118)]),(7,.leaf 6033464676881598)]),(3,.node 0 [(3,
    .node 0 [(3,.leaf 5961075682767898)]),(6,.leaf 5875317553963990)]),(4,.node 0 [(5,
    .leaf 5850831767705122)]),(9,.leaf 5834736845484118)]),(3,.node 0 [(3,.node 0 [(5,
    .leaf 5732174695280858)]),(4,.node 0 [(4,.leaf 5714482370678642)]),(8,
    .leaf 5694835093081706)]),(4,.node 0 [(7,.leaf 5672792998066238)]),(5,.node 0 [(6,
    .leaf 5667954489404306)]),(11,.leaf 5663384786779148)]

private def chain_11 : List (ℕ × PartTrie) :=
  [
    (1, trie_11_1), (120, trie_11_2), (14040, trie_11_3), (1572480, trie_11_4), (23587200,
     trie_11_5), (1132185600, trie_11_6), (673650432000, trie_11_7), (1261073608704000,
     trie_11_8), (71881195696128000, trie_11_9), (2875247827845120000, trie_11_10),
     (60380204384747520000, certTrie_11)
  ]

private lemma joinCutChainOk_11 : joinCutChainOk 11 0 1 (.leaf 1) chain_11 = true := by rfl

/-- Positivity of `certDenom_11`. -/
theorem certDenom_11_pos : 0 < certDenom_11 := by decide

/-- Exact join--cut certification of `M_α(1/11)` for every `α : 11.Partition`. -/
theorem certTrie_11_sound : ∀ α : (11 : ℕ).Partition,
    ((certTrie_11.getInt (ascParts α) : ℚ) / (certDenom_11 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (11 : ℝ)) :=
  (joinCutTower_sound (d := 11) (D_out := certDenom_11) (t_out := certTrie_11) (by decide)
    chain_11 rfl rfl joinCutChainOk_11).2

/-- Procesi monotonicity holds at `d = 11`. -/
theorem procesiMonotoneAt_11 :
    ∀ α β : (11 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (11 : ℝ)) < α.monotoneWalkSeries (1 / (11 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_11_pos certTrie_11 certTrie_11_sound
    (by exact (rfl : (ascPartsTree 11).adjAll
      (fun a b ↦ decide (certTrie_11.getInt b < certTrie_11.getInt a)) = true))
private def trie_12_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_12_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 144)]),(2,.leaf 12)]
private def trie_12_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 5112)]),(2,.leaf 432)]),(3,.leaf 72)]
private def trie_12_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 5224)]),(2,.leaf 448)]),(3,
    .leaf 76)]),(2,.node 0 [(2,.leaf 40)]),(4,.leaf 16)]
private def trie_12_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 26901)]),(2,.leaf 2343)]),
    (3,.leaf 405)]),(2,.node 0 [(2,.leaf 213)]),(4,.leaf 87)]),(2,.node 0 [(3,.leaf 39)]),(5,
    .leaf 21)]
private def trie_12_6 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 67901256)]),
    (2,.leaf 6011820)]),(3,.leaf 1060146)]),(2,.node 0 [(2,.leaf 557184)]),(4,.leaf 232704)]),
    (2,.node 0 [(3,.leaf 104490)]),(5,.leaf 57486)]),(2,.node 0 [(2,.node 0 [(2,.leaf 54612)]),
    (4,.leaf 24540)]),(3,.node 0 [(3,.leaf 21276)]),(6,.leaf 15444)]
private def trie_12_7 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 497730696)]),(2,.leaf 44843808)]),(3,.leaf 8079000)]),(2,.node 0 [(2,.leaf 4243704)]),
    (4,.leaf 1815096)]),(2,.node 0 [(3,.leaf 816816)]),(5,.leaf 459816)]),(2,.node 0 [(2,
    .node 0 [(2,.leaf 426864)]),(4,.leaf 197376)]),(3,.node 0 [(3,.leaf 171672)]),(6,
    .leaf 126984)]),(2,.node 0 [(2,.node 0 [(3,.leaf 89160)]),(5,.leaf 54048)]),(3,.node 0 [(4,
    .leaf 45480)]),(7,.leaf 37752)]
private def trie_12_8 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.leaf 49959619560)]),(2,.leaf 4586063040)]),(3,.leaf 845522820)]),(2,
    .node 0 [(2,.leaf 443953944)]),(4,.leaf 194829552)]),(2,.node 0 [(3,.leaf 87931296)]),(5,
    .leaf 50738760)]),(2,.node 0 [(2,.node 0 [(2,.leaf 45966528)]),(4,.leaf 21930048)]),(3,
    .node 0 [(3,.leaf 19145484)]),(6,.leaf 14447808)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 9962100)]),(5,.leaf 6217920)]),(3,.node 0 [(4,.leaf 5269896)]),(7,.leaf 4445298)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 5200776)]),(4,.leaf 2740464)]),(3,.node 0 [(3,
    .leaf 2420352)]),(6,.leaf 1940148)]),(3,.node 0 [(5,.leaf 1649790)]),(4,.node 0 [(4,
    .leaf 1597464)]),(8,.leaf 1472328)]
private def trie_12_9 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.leaf 53286971832)]),(2,.leaf 4991028408)]),(3,.leaf 943624152)]),
    (2,.node 0 [(2,.leaf 495389352)]),(4,.leaf 223572168)]),(2,.node 0 [(3,.leaf 101299896)]),
    (5,.leaf 60045672)]),(2,.node 0 [(2,.node 0 [(2,.leaf 53006328)]),(4,.leaf 26182176)]),(3,
    .node 0 [(3,.leaf 22959396)]),(6,.leaf 17700984)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 11985960)]),(5,.leaf 7726008)]),(3,.node 0 [(4,.leaf 6603336)]),(7,.leaf 5665572)]),
    (2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 6280920)]),(4,.leaf 3457416)]),(3,.node 0 [(3,
    .leaf 3073464)]),(6,.leaf 2522340)]),(3,.node 0 [(5,.leaf 2169282)]),(4,.node 0 [(4,
    .leaf 2106696)]),(8,.leaf 1963104)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,
    .leaf 1620216)]),(5,.leaf 1146792)]),(3,.node 0 [(4,.leaf 1004064)]),(7,.leaf 901560)]),(3,
    .node 0 [(3,.node 0 [(3,.leaf 906480)]),(6,.leaf 788472)]),(4,.node 0 [(5,.leaf 763848)]),
    (9,.leaf 736164)]
private def trie_12_10 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 2009323593216)]),(2,.leaf 192372772128)]),(3,
    .leaf 37393709040)]),(2,.node 0 [(2,.leaf 19636273728)]),(4,.leaf 9139852032)]),(2,
    .node 0 [(3,.leaf 4163801424)]),(5,.leaf 2542422096)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 2183310240)]),(4,.leaf 1121645088)]),(3,.node 0 [(3,.leaf 988928352)]),(6,
    .leaf 780351648)]),(2,.node 0 [(2,.node 0 [(3,.leaf 519217200)]),(5,.leaf 347031168)]),(3,
    .node 0 [(4,.leaf 299620608)]),(7,.leaf 261789264)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .leaf 273920640)]),(4,.leaf 158620416)]),(3,.node 0 [(3,.leaf 142156752)]),(6,
    .leaf 119690304)]),(3,.node 0 [(5,.leaf 104335200)]),(4,.node 0 [(4,.leaf 101666688)]),(8,
    .leaf 95821440)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 76007472)]),(5,
    .leaf 56164368)]),(3,.node 0 [(4,.leaf 49852656)]),(7,.leaf 45590424)]),(3,.node 0 [(3,
    .node 0 [(3,.leaf 45470736)]),(6,.leaf 40501680)]),(4,.node 0 [(5,.leaf 39426432)]),(9,
    .leaf 38280528)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 41001504)]),(4,
    .leaf 27262176)]),(3,.node 0 [(3,.leaf 24968736)]),(6,.leaf 22354944)]),(3,.node 0 [(5,
    .leaf 20136264)]),(4,.node 0 [(4,.leaf 19776480)]),(8,.leaf 19109376)]),(3,.node 0 [(3,
    .node 0 [(4,.leaf 18325248)]),(7,.leaf 17332128)]),(4,.node 0 [(6,.leaf 16956384)]),(5,
    .node 0 [(5,.leaf 16879776)]),(10,.leaf 16686384)]
private def trie_12_11 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 2188180391616)]),(2,
    .leaf 214628158080)]),(3,.leaf 43039722816)]),(2,.node 0 [(2,.leaf 22623148224)]),(4,
    .leaf 10902544704)]),(2,.node 0 [(3,.leaf 5006361600)]),(5,.leaf 3161134656)]),(2,
    .node 0 [(2,.node 0 [(2,.leaf 2636174592)]),(4,.leaf 1417962240)]),(3,.node 0 [(3,
    .leaf 1258868736)]),(6,.leaf 1019300544)]),(2,.node 0 [(2,.node 0 [(3,.leaf 667819584)]),(5,
    .leaf 465609600)]),(3,.node 0 [(4,.leaf 407160000)]),(7,.leaf 362908800)]),(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(2,.leaf 356863680)]),(4,.leaf 219761856)]),(3,.node 0 [(3,
    .leaf 199081152)]),(6,.leaf 172483488)]),(3,.node 0 [(5,.leaf 152909136)]),(4,.node 0 [(4,
    .leaf 149590080)]),(8,.leaf 142691328)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,
    .leaf 109206144)]),(5,.leaf 84901824)]),(3,.node 0 [(4,.leaf 76688640)]),(7,
    .leaf 71531712)]),(3,.node 0 [(3,.node 0 [(3,.leaf 70883424)]),(6,.leaf 64784448)]),(4,
    .node 0 [(5,.leaf 63411264)]),(9,.leaf 62034336)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.leaf 60833664)]),(4,.leaf 43667712)]),(3,.node 0 [(3,.leaf 40597056)]),(6,
    .leaf 37379520)]),(3,.node 0 [(5,.leaf 34365600)]),(4,.node 0 [(4,.leaf 33895296)]),(8,
    .leaf 33081984)]),(3,.node 0 [(3,.node 0 [(4,.leaf 31866048)]),(7,.leaf 30615696)]),(4,
    .node 0 [(6,.leaf 30120192)]),(5,.node 0 [(5,.leaf 30021696)]),(10,.leaf 29787264)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 23798592)]),(5,.leaf 20489472)]),(3,
    .node 0 [(4,.leaf 19151424)]),(7,.leaf 18490176)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 18157824)]),(6,.leaf 17338464)]),(4,.node 0 [(5,.leaf 17130240)]),(9,
    .leaf 16960320)]),(3,.node 0 [(3,.node 0 [(5,.leaf 16334496)]),(4,.node 0 [(4,
    .leaf 16191936)]),(8,.leaf 15994368)]),(4,.node 0 [(7,.leaf 15814080)]),(5,.node 0 [(6,
    .leaf 15770304)]),(11,.leaf 15721056)]
/-- Cleared common denominator for `M_α(1/12)` over `α : 12.Partition`. -/
@[expose] def certDenom_12 : ℕ := 4657068309018125

/-- Integer prefix trie of scaled numerators `certDenom_12 * M_α(1/12)` on `12.Partition`. -/
@[expose] def certTrie_12 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 7929598808455632)]),(2,
    .leaf 799280182287936)]),(3,.leaf 166176337899960)]),(2,.node 0 [(2,.leaf 87562818728208)]),
    (4,.leaf 43950632247072)]),(2,.node 0 [(3,.leaf 20446547244552)]),(5,
    .leaf 13436511554592)]),(2,.node 0 [(2,.node 0 [(2,.leaf 10868174522208)]),(4,
    .leaf 6194272338432)]),(3,.node 0 [(3,.leaf 5553242052984)]),(6,.leaf 4634825667408)]),(2,
    .node 0 [(2,.node 0 [(3,.leaf 3013031030760)]),(5,.leaf 2216724619176)]),(3,.node 0 [(4,
    .leaf 1973555524080)]),(7,.leaf 1800516361644)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .leaf 1659073856976)]),(4,.leaf 1110624969600)]),(3,.node 0 [(3,.leaf 1022508043776)]),(6,
    .leaf 917011193688)]),(3,.node 0 [(5,.leaf 832320413460)]),(4,.node 0 [(4,
    .leaf 818411233104)]),(8,.leaf 791196943680)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,
    .leaf 594240485976)]),(5,.leaf 493579735488)]),(3,.node 0 [(4,.leaf 457090013952)]),(7,
    .leaf 436133303892)]),(3,.node 0 [(3,.node 0 [(3,.leaf 430732997892)]),(6,
    .leaf 405531748692)]),(4,.node 0 [(5,.leaf 399602751192)]),(9,.leaf 394064038368)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 356755557888)]),(4,
    .leaf 283753234944)]),(3,.node 0 [(3,.leaf 269585179560)]),(6,.leaf 256230899712)]),(3,
    .node 0 [(5,.leaf 242120061612)]),(4,.node 0 [(4,.leaf 240030503424)]),(8,
    .leaf 236703227904)]),(3,.node 0 [(3,.node 0 [(4,.leaf 230196465000)]),(7,
    .leaf 224878338828)]),(4,.node 0 [(6,.leaf 222658122240)]),(5,.node 0 [(5,
    .leaf 222230753352)]),(10,.leaf 221279655168)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(3,.leaf 175983479064)]),(5,.leaf 161208445608)]),(3,.node 0 [(4,
    .leaf 154684118592)]),(7,.leaf 151853382252)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 149700405636)]),(6,.leaf 146111995476)]),(4,.node 0 [(5,.leaf 145151811072)]),(9,
    .leaf 144440195328)]),(3,.node 0 [(3,.node 0 [(5,.leaf 141018185844)]),(4,.node 0 [(4,
    .leaf 140344915032)]),(8,.leaf 139502274912)]),(4,.node 0 [(7,.leaf 138657935988)]),(5,
    .node 0 [(6,.leaf 138462569388)]),(11,.leaf 138258826992)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 120248853264)]),(4,.leaf 108623068128)]),(3,
    .node 0 [(3,.leaf 105831214416)]),(6,.leaf 103907625768)]),(3,.node 0 [(5,
    .leaf 101047456260)]),(4,.node 0 [(4,.leaf 100682179920)]),(8,.leaf 100232877888)]),(3,
    .node 0 [(3,.node 0 [(4,.leaf 98526163968)]),(7,.leaf 97710043860)]),(4,.node 0 [(6,
    .leaf 97315835544)]),(5,.node 0 [(5,.leaf 97247048616)]),(10,.leaf 97123856544)]),(3,
    .node 0 [(3,.node 0 [(3,.node 0 [(3,.leaf 96508197144)]),(6,.leaf 95410839384)]),(4,
    .node 0 [(5,.leaf 95079024180)]),(9,.leaf 94888862640)]),(4,.node 0 [(4,.node 0 [(4,
    .leaf 94814485632)]),(8,.leaf 94550227200)]),(5,.node 0 [(7,.leaf 94473383004)]),(6,
    .node 0 [(6,.leaf 94457635272)]),(12,.leaf 94420662336)]

private def chain_12 : List (ℕ × PartTrie) :=
  [
    (1, trie_12_1), (143, trie_12_2), (5005, trie_12_3), (5005, trie_12_4), (25025, trie_12_5),
     (60835775, trie_12_6), (425850425, trie_12_7), (40455790375, trie_12_8), (40455790375,
     trie_12_9), (1415952663125, trie_12_10), (1415952663125, trie_12_11), (4657068309018125,
     certTrie_12)
  ]

private lemma joinCutChainOk_12 : joinCutChainOk 12 0 1 (.leaf 1) chain_12 = true := by rfl

/-- Positivity of `certDenom_12`. -/
theorem certDenom_12_pos : 0 < certDenom_12 := by decide

/-- Exact join--cut certification of `M_α(1/12)` for every `α : 12.Partition`. -/
theorem certTrie_12_sound : ∀ α : (12 : ℕ).Partition,
    ((certTrie_12.getInt (ascParts α) : ℚ) / (certDenom_12 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (12 : ℝ)) :=
  (joinCutTower_sound (d := 12) (D_out := certDenom_12) (t_out := certTrie_12) (by decide)
    chain_12 rfl rfl joinCutChainOk_12).2

/-- Procesi monotonicity holds at `d = 12`. -/
theorem procesiMonotoneAt_12 :
    ∀ α β : (12 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (12 : ℝ)) < α.monotoneWalkSeries (1 / (12 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_12_pos certTrie_12 certTrie_12_sound
    (by exact (rfl : (ascPartsTree 12).adjAll
      (fun a b ↦ decide (certTrie_12.getInt b < certTrie_12.getInt a)) = true))

end Papers.arxiv_2203_08714
