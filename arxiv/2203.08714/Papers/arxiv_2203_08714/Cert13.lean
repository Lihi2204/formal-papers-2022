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
# Join--Cut Certificate and Minimal Counterexample Analysis at `d = 13`

Kernel-verified join--cut evaluation of $M_\alpha(1/13)$ for all partitions of $13$, together with
exact Section 3 values at `(1^6, 7)` and `(1^5, 2^4)`, consecutive failure count `|G_13| = 1`,
and uniqueness of the violating pair among all dictionary-ordered pairs at `d = 13`.

## Main declarations

- `Papers.arxiv_2203_08714.certDenom_13`, `Papers.arxiv_2203_08714.certTrie_13`,
  `Papers.arxiv_2203_08714.certTrie_13_sound`.
- `Papers.arxiv_2203_08714.monotoneWalkSeries_part13One6Seven_eq`,
  `Papers.arxiv_2203_08714.monotoneWalkSeries_part13One5Two4_eq`,
  `Papers.arxiv_2203_08714.monotoneWalkSeries_part13One6Seven_lt_part13One5Two4`.
- `Papers.arxiv_2203_08714.adjCount_13_eq`, `Papers.arxiv_2203_08714.adjKeys_13_eq`,
  `Papers.arxiv_2203_08714.unique_pair_violation_13`.

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
- Section 3 (lines 305--311): unique violating pair at `d = 13` and exact rational values of
  $M_{(1^6, 7)}(1/13)$ and $M_{(1^5, 2^4)}(1/13)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08714

private def trie_13_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_13_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 169)]),(2,.leaf 13)]
private def trie_13_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 28223)]),(2,.leaf 2197)]),(3,.leaf 338)]
private def trie_13_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 919867)]),(2,.leaf 72501)]),(3,
    .leaf 11323)]),(2,.node 0 [(2,.leaf 5915)]),(4,.leaf 2197)]
private def trie_13_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 721422299)]),(2,
    .leaf 57603143)]),(3,.leaf 9139520)]),(2,.node 0 [(2,.leaf 4769687)]),(4,.leaf 1803737)]),
    (2,.node 0 [(3,.leaf 795314)]),(5,.leaf 399854)]
private def trie_13_6 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 125093238582)]),(2,.leaf 10125160110)]),(3,.leaf 1633460712)]),(2,.node 0 [(2,
    .leaf 851631898)]),(4,.leaf 328223012)]),(2,.node 0 [(3,.leaf 144804270)]),(5,
    .leaf 74172917)]),(2,.node 0 [(2,.node 0 [(2,.leaf 75001186)]),(4,.leaf 30845880)]),(3,
    .node 0 [(3,.leaf 26476047)]),(6,.leaf 18193357)]
private def trie_13_7 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 2470389807054)]),(2,.leaf 202839593658)]),(3,.leaf 33304982100)]),(2,.node 0 [(2,
    .leaf 17347551546)]),(4,.leaf 6821394996)]),(2,.node 0 [(3,.leaf 3011928816)]),(5,
    .leaf 1573539734)]),(2,.node 0 [(2,.node 0 [(2,.leaf 1558688014)]),(4,.leaf 656446024)]),(3,
    .node 0 [(3,.leaf 564736653)]),(6,.leaf 394684459)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 289608540)]),(5,.leaf 161883748)]),(3,.node 0 [(4,.leaf 133665480)]),(7,
    .leaf 106189798)]
private def trie_13_8 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.leaf 6828324921796365)]),(2,.leaf 569206543608495)]),(3,
    .leaf 95226690852345)]),(2,.node 0 [(2,.leaf 49555366172637)]),(4,.leaf 19906778772699)]),
    (2,.node 0 [(3,.leaf 8799914772597)]),(5,.leaf 4694844041940)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 4550710698391)]),(4,.leaf 1966157204869)]),(3,.node 0 [(3,.leaf 1695889688532)]),(6,
    .leaf 1206528484876)]),(2,.node 0 [(2,.node 0 [(3,.leaf 869622043485)]),(5,
    .leaf 498223224980)]),(3,.node 0 [(4,.leaf 413575475547)]),(7,.leaf 333489060619)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 447334177693)]),(4,.leaf 210772268603)]),(3,
    .node 0 [(3,.leaf 183351166674)]),(6,.leaf 138365306794)]),(3,.node 0 [(5,
    .leaf 114612579705)]),(4,.node 0 [(4,.leaf 110210529897)]),(8,.leaf 98703417241)]
private def trie_13_9 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.leaf 453842414040585323)]),(2,.leaf 38444158947048283)]),(3,
    .leaf 6561664610148908)]),(2,.node 0 [(2,.leaf 3411762979328743)]),(4,
    .leaf 1402220339639873)]),(2,.node 0 [(3,.leaf 620863820989126)]),(5,
    .leaf 338754443138358)]),(2,.node 0 [(2,.node 0 [(2,.leaf 320904637981863)]),(4,
    .leaf 142548706981109)]),(3,.node 0 [(3,.leaf 123325433323664)]),(6,.leaf 89409859885164)]),
    (2,.node 0 [(2,.node 0 [(3,.leaf 63267495503680)]),(5,.leaf 37227063674658)]),(3,
    .node 0 [(4,.leaf 31091137191296)]),(7,.leaf 25465481648178)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.leaf 32561629379955)]),(4,.leaf 15879955442741)]),(3,.node 0 [(3,
    .leaf 13875077576074)]),(6,.leaf 10694229752310)]),(3,.node 0 [(5,.leaf 8934988195653)]),(4,
    .node 0 [(4,.leaf 8612721465959)]),(8,.leaf 7797569962039)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(3,.leaf 7116811301106)]),(5,.leaf 4565881359078)]),(3,.node 0 [(4,
    .leaf 3888351833366)]),(7,.leaf 3340731045080)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 3440645991380)]),(6,.leaf 2829707122632)]),(4,.node 0 [(5,.leaf 2712869383978)]),(9,
    .leaf 2566288848266)]
private def trie_13_10 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 38610797773851136132)]),(2,
    .leaf 3327140050872892644)]),(3,.leaf 580252860937058530)]),(2,.node 0 [(2,
    .leaf 301484233506181856)]),(4,.leaf 127001012919425086)]),(2,.node 0 [(3,
    .leaf 56358826478103552)]),(5,.leaf 31503868762037867)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 29125246233211440)]),(4,.leaf 13337707935781346)]),(3,.node 0 [(3,
    .leaf 11580055398434809)]),(6,.leaf 8566123022286999)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 5948283945610370)]),(5,.leaf 3603764482791239)]),(3,.node 0 [(4,
    .leaf 3031174539146104)]),(7,.leaf 2524097623914438)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.leaf 3065891285649660)]),(4,.leaf 1554046965115658)]),(3,.node 0 [(3,
    .leaf 1365074096055111)]),(6,.leaf 1076253088557933)]),(3,.node 0 [(5,
    .leaf 908193798225350)]),(4,.node 0 [(4,.leaf 877820880559636)]),(8,
    .leaf 803715007479670)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 703529344770096)]),(5,
    .leaf 467569507700711)]),(3,.node 0 [(4,.leaf 402124247685602)]),(7,
    .leaf 351581572212442)]),(3,.node 0 [(3,.node 0 [(3,.leaf 358372530464767)]),(6,
    .leaf 301438542044055)]),(4,.node 0 [(5,.leaf 290207686974361)]),(9,
    .leaf 276692597640316)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .leaf 364257400131612)]),(4,.leaf 208681864507662)]),(3,.node 0 [(3,
    .leaf 186392022556337)]),(6,.leaf 156924691487967)]),(3,.node 0 [(5,
    .leaf 136315882307072)]),(4,.node 0 [(4,.leaf 132779626883020)]),(8,
    .leaf 125281555592622)]),(3,.node 0 [(3,.node 0 [(4,.leaf 120063451667419)]),(7,
    .leaf 109614631365096)]),(4,.node 0 [(6,.leaf 106039283614953)]),(5,.node 0 [(5,
    .leaf 105279838313702)]),(10,.leaf 103118151903052)]
private def trie_13_11 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 2857043154622226033308)]),(2,
    .leaf 250767540694446932260)]),(3,.leaf 44770541600620454008)]),(2,.node 0 [(2,
    .leaf 23249040024198063712)]),(4,.leaf 10060244927396504698)]),(2,.node 0 [(3,
    .leaf 4478498537904983800)]),(5,.leaf 2570437261530798478)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 2315361451318294704)]),(4,.leaf 1096921070217844170)]),(3,.node 0 [(3,
    .leaf 956437934591989993)]),(6,.leaf 723032911549567203)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 492594912413678152)]),(5,.leaf 308309912520915500)]),(3,.node 0 [(4,
    .leaf 261519467847440140)]),(7,.leaf 221654650411019670)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.leaf 254695880366275140)]),(4,.leaf 134942827164391142)]),(3,.node 0 [(3,
    .leaf 119316662553801349)]),(6,.leaf 96421899171704379)]),(3,.node 0 [(5,
    .leaf 82329587296501168)]),(4,.node 0 [(4,.leaf 79823084984238700)]),(8,
    .leaf 73946467876852506)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,
    .leaf 62009343485645088)]),(5,.leaf 42894483752211962)]),(3,.node 0 [(4,
    .leaf 37333972087981920)]),(7,.leaf 33256537184679094)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 33567051609473512)]),(6,.leaf 28924323473824896)]),(4,.node 0 [(5,
    .leaf 27977490142807218)]),(9,.leaf 26889574552131148)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(2,.leaf 32433606824335548)]),(4,.leaf 19681401033782046)]),(3,
    .node 0 [(3,.leaf 17753606645572213)]),(6,.leaf 15348899369983335)]),(3,.node 0 [(5,
    .leaf 13540355024415050)]),(4,.node 0 [(4,.leaf 13237426895325932)]),(8,
    .leaf 12627562136384702)]),(3,.node 0 [(3,.node 0 [(4,.leaf 12096202486301791)]),(7,
    .leaf 11226655562445258)]),(4,.node 0 [(6,.leaf 10917479751764001)]),(5,.node 0 [(5,
    .leaf 10852920375311898)]),(10,.leaf 10677415910688748)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(3,.leaf 9489800079830616)]),(5,.leaf 7312523423640864)]),(3,
    .node 0 [(4,.leaf 6570081213538388)]),(7,.leaf 6120067046684318)]),(3,.node 0 [(3,
    .node 0 [(3,.leaf 6045688719543538)]),(6,.leaf 5513460316242762)]),(4,.node 0 [(5,
    .leaf 5391996380424420)]),(9,.leaf 5274465898142740)]),(3,.node 0 [(3,.node 0 [(5,
    .leaf 5002989082732498)]),(4,.node 0 [(4,.leaf 4923626640886408)]),(8,
    .leaf 4792512610638636)]),(4,.node 0 [(7,.leaf 4691536567608930)]),(5,.node 0 [(6,
    .leaf 4665194991166398)]),(11,.leaf 4630942458191608)]
private def trie_13_12 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 2522463642300802870396129)]),(2,.leaf 225864869607078504892583)]),(3,
    .leaf 41377966259121769320745)]),(2,.node 0 [(2,.leaf 21482811187453774172001)]),(4,
    .leaf 9575980239380665709391)]),(2,.node 0 [(3,.leaf 4282464418882403490581)]),(5,
    .leaf 2531124925781417676074)]),(2,.node 0 [(2,.node 0 [(2,.leaf 2217267312096627202399)]),
    (4,.leaf 1092023602714408811629)]),(3,.node 0 [(3,.leaf 957242344143603289798)]),(6,
    .leaf 741104959804613055574)]),(2,.node 0 [(2,.node 0 [(3,.leaf 495594909824124035445)]),(5,
    .leaf 321983460969442376078)]),(3,.node 0 [(4,.leaf 275984459448032769915)]),(7,
    .leaf 238470846054118909543)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .leaf 257910264545387839697)]),(4,.leaf 144053071928517710335)]),(3,.node 0 [(3,
    .leaf 128470021405363260428)]),(6,.leaf 106721255083489475156)]),(3,.node 0 [(5,
    .leaf 92461167310147733045)]),(4,.node 0 [(4,.leaf 89973476635826549493)]),(8,
    .leaf 84395047651873884185)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,
    .leaf 67811923855577112913)]),(5,.leaf 49176207635784105786)]),(3,.node 0 [(4,
    .leaf 43458589687677605779)]),(7,.leaf 39510783395082993851)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 39525232566308174374)]),(6,.leaf 34975267592376704086)]),(4,.node 0 [(5,
    .leaf 34013253708416589126)]),(9,.leaf 32963901485755427356)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(2,.leaf 36174716439992775879)]),(4,.leaf 23559078405674051253)]),(3,
    .node 0 [(3,.leaf 21532372880105230650)]),(6,.leaf 19172524705557251106)]),(3,.node 0 [(5,
    .leaf 17242271301167617211)]),(4,.node 0 [(4,.leaf 16928627028536100267)]),(8,
    .leaf 16333425450221897303)]),(3,.node 0 [(3,.node 0 [(4,.leaf 15678791665673173830)]),(7,
    .leaf 14807342560557339676)]),(4,.node 0 [(6,.leaf 14484186539795212890)]),(5,.node 0 [(5,
    .leaf 14418082841519649994)]),(10,.leaf 14247338206440071044)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(3,.leaf 11944210964562918353)]),(5,.leaf 9717153444636078974)]),(3,
    .node 0 [(4,.leaf 8905170204435775231)]),(7,.leaf 8453087204167565219)]),(3,.node 0 [(3,
    .node 0 [(3,.leaf 8319807448826343548)]),(6,.leaf 7776320153916489812)]),(4,.node 0 [(5,
    .leaf 7646909354731012834)]),(9,.leaf 7530034303926349124)]),(3,.node 0 [(3,.node 0 [(5,
    .leaf 7198699138842821168)]),(4,.node 0 [(4,.leaf 7112591208390525429)]),(8,
    .leaf 6980388774745106201)]),(4,.node 0 [(7,.leaf 6871259525999465389)]),(5,.node 0 [(6,
    .leaf 6843667944193341014)]),(11,.leaf 6809800884770759564)]),(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 6773502881725409713)]),(4,
    .leaf 5188082102243755039)]),(3,.node 0 [(3,.leaf 4880337123217937368)]),(6,
    .leaf 4597892814789696136)]),(3,.node 0 [(5,.leaf 4293713704723043445)]),(4,.node 0 [(4,
    .leaf 4249069610722663285)]),(8,.leaf 4180299729214740729)]),(3,.node 0 [(3,.node 0 [(4,
    .leaf 4037431873347423616)]),(7,.leaf 3926591079611979350)]),(4,.node 0 [(6,
    .leaf 3879570877855088572)]),(5,.node 0 [(5,.leaf 3870618156513425798)]),(10,
    .leaf 3851359855427089148)]),(3,.node 0 [(3,.node 0 [(3,.node 0 [(3,
    .leaf 3843972018848901238)]),(6,.leaf 3703557927487003222)]),(4,.node 0 [(5,
    .leaf 3665598496315886715)]),(9,.leaf 3638336502350275180)]),(4,.node 0 [(4,.node 0 [(4,
    .leaf 3636355444008906931)]),(8,.leaf 3599796093076509495)]),(5,.node 0 [(7,
    .leaf 3589995319315488538)]),(6,.node 0 [(6,.leaf 3587864578465470394)]),(12,
    .leaf 3582033991411208788)]

/-- Cleared common denominator for `M_α(1/13)` over `α : 13.Partition`. -/
@[expose] def certDenom_13 : ℕ := 283974460793290358784000000

/-- Integer prefix trie of scaled numerators `certDenom_13 * M_α(1/13)` on `13.Partition`. -/
@[expose] def certTrie_13 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 482168335474373424174556531)]),(2,.leaf 44131964577710665343170119)]),(3,
    .leaf 8322473094169565935150456)]),(2,.node 0 [(2,.leaf 4322801496579591896028431)]),(4,
    .leaf 1992822106878302647061569)]),(2,.node 0 [(3,.leaf 897645629340824890119594)]),(5,
    .leaf 548771078277690071719006)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 466555185839257355823619)]),(4,.leaf 240781003964519954507481)]),(3,.node 0 [(3,
    .leaf 212575856553510927655906)]),(6,.leaf 169136068146464482248094)]),(2,.node 0 [(2,
    .node 0 [(3,.leaf 111327414781810558806956)]),(5,.leaf 75719210103560472576894)]),(3,
    .node 0 [(4,.leaf 65826667439228404649044)]),(7,.leaf 58155552123729612730906)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 58828298699942564567931)]),(4,
    .leaf 35211530011796777089269)]),(3,.node 0 [(3,.leaf 31799966272262357890344)]),(6,
    .leaf 27303631601027648568156)]),(3,.node 0 [(5,.leaf 24133482074991334687681)]),(4,
    .node 0 [(4,.leaf 23593743381001816749831)]),(8,.leaf 22443047704996374425619)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 17388703437843064204774)]),(5,
    .leaf 13410447097136765141206)]),(3,.node 0 [(4,.leaf 12113374604544783976146)]),(7,
    .leaf 11279933780077965062424)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 11204562507190343358496)]),(6,.leaf 10230571287383340516844)]),(4,.node 0 [(5,
    .leaf 10016321648556906731594)]),(9,.leaf 9796109036890771761946)]),(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 9728100938937872608559)]),(4,
    .leaf 6983466177313528669741)]),(3,.node 0 [(3,.leaf 6510222550139961131726)]),(6,
    .leaf 6003902560796600999474)]),(3,.node 0 [(5,.leaf 5546072490428458870869)]),(4,
    .node 0 [(4,.leaf 5474607854515740949619)]),(8,.leaf 5348003615453401729151)]),(3,
    .node 0 [(3,.node 0 [(4,.leaf 5168988081162426194674)]),(7,.leaf 4977705939762132686746)]),
    (4,.node 0 [(6,.leaf 4903377328145874752746)]),(5,.node 0 [(5,
    .leaf 4888556249916623546106)]),(10,.leaf 4852417159387714858084)]),(2,.node 0 [(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 3923094695913849995136)]),(5,
    .leaf 3418712375224088563894)]),(3,.node 0 [(4,.leaf 3219829544009909273664)]),(7,
    .leaf 3120223243167219107646)]),(3,.node 0 [(3,.node 0 [(3,.leaf 3072838591553843735844)]),
    (6,.leaf 2950775113438668181536)]),(4,.node 0 [(5,.leaf 2920305868065393100306)]),(9,
    .leaf 2894929054999000649214)]),(3,.node 0 [(3,.node 0 [(5,.leaf 2803753950672698853856)]),
    (4,.node 0 [(4,.leaf 2783046700845272524416)]),(8,.leaf 2753887340265376396224)]),(4,
    .node 0 [(7,.leaf 2727796513679263598754)]),(5,.node 0 [(6,.leaf 2721452391335600201344)]),
    (11,.leaf 2714158327206435915936)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(2,.leaf 2468442673035139417591)]),(4,.leaf 2097165083605798104249)]),(3,
    .node 0 [(3,.leaf 2018206609652632199164)]),(6,.leaf 1954399836227539677496)]),(3,
    .node 0 [(5,.leaf 1875237046339359124981)]),(4,.node 0 [(4,.leaf 1864367636285657193171)]),
    (8,.leaf 1849148490558324064239)]),(3,.node 0 [(3,.node 0 [(4,
    .leaf 1807149003971319752796)]),(7,.leaf 1781435984372175797484)]),(4,.node 0 [(6,
    .leaf 1769896120222140031524)]),(5,.node 0 [(5,.leaf 1767784435551450174794)]),(10,
    .leaf 1763572690162386185316)]),(3,.node 0 [(3,.node 0 [(3,.node 0 [(3,
    .leaf 1754276813477667761386)]),(6,.leaf 1720911985860143430874)]),(4,.node 0 [(5,
    .leaf 1711431251277242386619)]),(9,.leaf 1705271866619156717206)]),(4,.node 0 [(4,
    .node 0 [(4,.leaf 1704009646261476064069)]),(8,.leaf 1695630787445801182561)]),(5,
    .node 0 [(7,.leaf 1693305632346945445556)]),(6,.node 0 [(6,.leaf 1692813120477550626646)]),
    (12,.leaf 1691546667174877749964)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .node 0 [(3,.leaf 1390002974460958777634)]),(5,.leaf 1313315332192218527406)]),(3,
    .node 0 [(4,.leaf 1275874746937744816486)]),(7,.leaf 1262345400295665886564)]),(3,
    .node 0 [(3,.node 0 [(3,.leaf 1246445081422823696336)]),(6,.leaf 1228819885922910296444)]),
    (4,.node 0 [(5,.leaf 1223776656966070476594)]),(9,.leaf 1220551728854775080426)]),(3,
    .node 0 [(3,.node 0 [(5,.leaf 1198613380913495468844)]),(4,.node 0 [(4,
    .leaf 1194983162897730181274)]),(8,.leaf 1191083665614119258306)]),(4,.node 0 [(7,
    .leaf 1186601214673252963676)]),(5,.node 0 [(6,.leaf 1185637117853526004056)]),(11,
    .leaf 1184747901906533649464)]),(3,.node 0 [(3,.node 0 [(3,.node 0 [(4,
    .leaf 1171713519360702548464)]),(7,.leaf 1164141893701219323436)]),(4,.node 0 [(6,
    .leaf 1160235028156936055116)]),(5,.node 0 [(5,.leaf 1159585088782774270656)]),(10,
    .leaf 1158561140974528051384)]),(4,.node 0 [(4,.node 0 [(5,.leaf 1156618063856577130406)]),
    (9,.leaf 1154756151477136275574)]),(5,.node 0 [(8,.leaf 1153903728307316516894)]),(6,
    .node 0 [(7,.leaf 1153681554183267750004)]),(13,.leaf 1153414945234409229736)]

private def chain_13 : List (ℕ × PartTrie) :=
  [
    (1, trie_13_1), (168, trie_13_2), (27720, trie_13_3), (887040, trie_13_4), (678585600,
     trie_13_5), (114002380800, trie_13_6), (2166045235200, trie_13_7), (5718359420928000,
     trie_13_8), (360256643518464000, trie_13_9), (28820531481477120000, trie_13_10),
     (1988616672221921280000, trie_13_11), (1622711204533087764480000, trie_13_12),
     (283974460793290358784000000, certTrie_13)
  ]

private lemma joinCutChainOk_13 : joinCutChainOk 13 0 1 (.leaf 1) chain_13 = true := by rfl

/-- Positivity of `certDenom_13`. -/
theorem certDenom_13_pos : 0 < certDenom_13 := by decide

/-- Exact join--cut certification of `M_α(1/13)` for every `α : 13.Partition`. -/
theorem certTrie_13_sound : ∀ α : (13 : ℕ).Partition,
    ((certTrie_13.getInt (ascParts α) : ℚ) / (certDenom_13 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (13 : ℝ)) :=
  (joinCutTower_sound (d := 13) (D_out := certDenom_13) (t_out := certTrie_13) (by decide)
    chain_13 rfl rfl joinCutChainOk_13).2

/-- Exact Section 3 evaluation
$M_{(1^6, 7)}(1/13) = \frac{13^{13}}{(13!)^2} \frac{30132115571}{1149266300}$. -/
theorem monotoneWalkSeries_part13One6Seven_eq :
    part13One6Seven.monotoneWalkSeries (1 / (13 : ℝ)) =
      ((13 : ℝ) ^ 13 / ((Nat.factorial 13 : ℝ) ^ 2)) *
        ((30132115571 : ℝ) / (1149266300 : ℝ)) := by
  rw [← certTrie_13_sound part13One6Seven, ascParts_part13One6Seven]
  have hv : certTrie_13.getInt [1, 1, 1, 1, 1, 1, 7] = 58155552123729612730906 := by rfl
  have hfac : Nat.factorial 13 = 6227020800 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  rw [hv, hfac, certDenom_13]
  norm_num

/-- Exact Section 3 evaluation
$M_{(1^5, 2^4)}(1/13) = \frac{13^{13}}{(13!)^2} \frac{426729597219}{16089728200}$. -/
theorem monotoneWalkSeries_part13One5Two4_eq :
    part13One5Two4.monotoneWalkSeries (1 / (13 : ℝ)) =
      ((13 : ℝ) ^ 13 / ((Nat.factorial 13 : ℝ) ^ 2)) *
        ((426729597219 : ℝ) / (16089728200 : ℝ)) := by
  rw [← certTrie_13_sound part13One5Two4, ascParts_part13One5Two4]
  have hv : certTrie_13.getInt [1, 1, 1, 1, 1, 2, 2, 2, 2] = 58828298699942564567931 := by rfl
  have hfac : Nat.factorial 13 = 6227020800 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  rw [hv, hfac, certDenom_13]
  norm_num

/-- Strict Section 3 counterexample inequality at `d = 13`:
$M_{(1^6, 7)}(1/13) < M_{(1^5, 2^4)}(1/13)$. -/
theorem monotoneWalkSeries_part13One6Seven_lt_part13One5Two4 :
    part13One6Seven.monotoneWalkSeries (1 / (13 : ℝ)) <
      part13One5Two4.monotoneWalkSeries (1 / (13 : ℝ)) := by
  rw [← certTrie_13_sound part13One6Seven, ← certTrie_13_sound part13One5Two4,
    ascParts_part13One6Seven, ascParts_part13One5Two4]
  have hlt : certTrie_13.getInt [1, 1, 1, 1, 1, 1, 7] <
      certTrie_13.getInt [1, 1, 1, 1, 1, 2, 2, 2, 2] :=
    of_decide_eq_true (rfl : decide (certTrie_13.getInt [1, 1, 1, 1, 1, 1, 7] <
      certTrie_13.getInt [1, 1, 1, 1, 1, 2, 2, 2, 2]) = true)
  have hD : (0 : ℝ) < ((certDenom_13 : ℚ) : ℝ) := by exact_mod_cast certDenom_13_pos
  rw [div_lt_div_iff_of_pos_right hD]
  exact_mod_cast hlt

/-- Exact failure count `|G_13| = 1` from the bounded-depth adjacent tree count. -/
theorem adjCount_13_eq :
    (ascPartsTree 13).adjCount (fun a b ↦ decide (certTrie_13.getInt a < certTrie_13.getInt b)) =
      1 := by rfl

/-- Exact failing key list at `d = 13`: `[[1, 1, 1, 1, 1, 1, 7]]`. -/
theorem adjKeys_13_eq :
    (ascPartsTree 13).adjKeys (fun a b ↦ decide (certTrie_13.getInt a < certTrie_13.getInt b)) =
      [[1, 1, 1, 1, 1, 1, 7]] := by rfl

private lemma punctured_ok_13_a :
    ((ascPartsTree 13).filterTree (fun l ↦ l != [1, 1, 1, 1, 1, 1, 7])).adjAll
      (fun a b ↦ decide (certTrie_13.getInt b < certTrie_13.getInt a)) = true := by rfl

private lemma punctured_ok_13_b :
    ((ascPartsTree 13).filterTree (fun l ↦ l != [1, 1, 1, 1, 1, 2, 2, 2, 2])).adjAll
      (fun a b ↦ decide (certTrie_13.getInt b < certTrie_13.getInt a)) = true := by rfl

/-- Global uniqueness at `d = 13`: `(part13One6Seven, part13One5Two4)` is the unique pair
`(α, β)` with `ProcesiGT α β` violating `M_β(1/13) < M_α(1/13)`. -/
theorem unique_pair_violation_13 :
    ∀ {α β : (13 : ℕ).Partition}, ProcesiGT α β → ¬ (α = part13One6Seven ∧ β = part13One5Two4) →
      β.monotoneWalkSeries (1 / (13 : ℝ)) < α.monotoneWalkSeries (1 / (13 : ℝ)) :=
  unique_pair_violation_of_treeAdjAll certDenom_13_pos certTrie_13 certTrie_13_sound
    isDictSucc_part13One6Seven_part13One5Two4
    (by simpa only [ascParts_part13One6Seven] using punctured_ok_13_a)
    (by simpa only [ascParts_part13One5Two4] using punctured_ok_13_b)

end Papers.arxiv_2203_08714
