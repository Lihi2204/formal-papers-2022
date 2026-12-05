module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Leśniak, Magdalena Nowak, "Split
   square and split carpet as examples of non-metrizable IFS attractors", arXiv:2208.14253,
   https://arxiv.org/abs/2208.14253, DOI: https://doi.org/10.4064/bc125-6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.InductiveDimension.Classes
public import Papers.arxiv_2208_14253.TrimmedSplitIntervalProps

import Mathlib.Topology.Constructions.SumProd

/-!
# The Split Square $\mathbb{Q}$ and Its Basic Properties

This module constructs the four-quadrant split square $\mathbb{Q}$ (`SplitSquare`) from Section 2
of Krzysztof Leśniak and Magdalena Nowak, *Split square and split carpet as examples of
non-metrizable IFS attractors* (`arXiv:2208.14253`), inside `namespace Papers.arxiv_2208_14253`.

We define the carrier $\mathbb{Q}$ and its clopen basic split rectangles $Q(a, b; c, d)$, construct
the explicit homeomorphism $h : \mathbb{Q} \simeq \mathbb{I}^2$ sending $Q(a, b; c, d)$ onto
$I(a, b) \times I(c, d)$, deduce that $\mathbb{Q}$ is a non-metrizable zero-dimensional compact
separable Hausdorff space, and establish continuity and $h$-conjugacy of coordinatewise strictly
increasing continuous maps $g_1 \times g_2 \times \mathrm{id}$.

## Main declarations

- `Papers.arxiv_2208_14253.splitSquareSet`,
  `Papers.arxiv_2208_14253.SplitSquare`,
  `Papers.arxiv_2208_14253.SplitSquare.basicQ`,
  `Papers.arxiv_2208_14253.SplitSquare.basicQ_inter`,
  `Papers.arxiv_2208_14253.SplitSquare.compl_basicQ`,
  `Papers.arxiv_2208_14253.SplitSquare.isTopologicalBasis_basicQ`,
  `Papers.arxiv_2208_14253.SplitSquare.isClopen_basicQ`:
  carrier $\mathbb{Q}$, basic split rectangles $Q(a, b; c, d)$, intersection/complement laws, and
  clopenness.
- `Papers.arxiv_2208_14253.SplitSquare.homeomorphProd`,
  `Papers.arxiv_2208_14253.SplitSquare.image_homeomorphProd_basicQ`,
  `Papers.arxiv_2208_14253.SplitSquare.nonempty_homeomorph_prod`:
  explicit homeomorphism $\mathbb{Q} \simeq_t \mathbb{I}^2$ mapping $Q(a, b; c, d)$ onto
  $I(a, b) \times I(c, d)$.
- `Papers.arxiv_2208_14253.SplitSquare.not_metrizableSpace`,
  `Papers.arxiv_2208_14253.SplitSquare.properties_of_splitSquare`:
  non-metrizability, zero-dimensionality, compactness, separability, and Hausdorffness of
  $\mathbb{Q}$.
- `Papers.arxiv_2208_14253.SplitSquare.mapCoords`,
  `Papers.arxiv_2208_14253.SplitSquare.preimage_mapCoords_basicQ`,
  `Papers.arxiv_2208_14253.SplitSquare.continuous_mapCoords`,
  `Papers.arxiv_2208_14253.SplitSquare.homeomorphProd_comp_mapCoords`:
  continuity of strictly increasing coordinate maps $g_1 \times g_2 \times \mathrm{id}$ and
  conjugacy via $h$.

## Source correspondence

- `NonmetrizIFS-Quadrat_ver22_arxive.tex` Section 2:
  - lines 157–207, : `splitSquareSet`, `SplitSquare`, `basicQ`, `basicQ_inter`,
    `compl_basicQ`, `isTopologicalBasis_basicQ`, `isClopen_basicQ`;
  - , , : `homeomorphProd`,
    `image_homeomorphProd_basicQ`, `nonempty_homeomorph_prod`;
  - : `properties_of_splitSquare`;
  -  part (b): `preimage_mapCoords_basicQ`, `continuous_mapCoords`;
  - : `homeomorphProd_mapCoords_apply`, `homeomorphProd_comp_mapCoords`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14253

open Filter Set Topology

/-- Underlying four-quadrant subset of $\mathbb{R} \times \mathbb{R} \times \mathbb{N}$
defining the split square $\mathbb{Q}$. -/
@[expose] def splitSquareSet : Set (ℝ × ℝ × ℕ) :=
  Set.Ico 0 1 ×ˢ (Set.Ioc 0 1 ×ˢ {1}) ∪ Set.Ioc 0 1 ×ˢ (Set.Ioc 0 1 ×ˢ {2}) ∪
  Set.Ioc 0 1 ×ˢ (Set.Ico 0 1 ×ˢ {3}) ∪ Set.Ico 0 1 ×ˢ (Set.Ico 0 1 ×ˢ {4})

/-- Definitional expansion of `splitSquareSet`. -/
lemma splitSquareSet_def :
    splitSquareSet =
      Set.Ico 0 1 ×ˢ (Set.Ioc 0 1 ×ˢ {1}) ∪ Set.Ioc 0 1 ×ˢ (Set.Ioc 0 1 ×ˢ {2}) ∪
      Set.Ioc 0 1 ×ˢ (Set.Ico 0 1 ×ˢ {3}) ∪ Set.Ico 0 1 ×ˢ (Set.Ico 0 1 ×ˢ {4}) := (rfl)

/-- Membership characterization for `splitSquareSet`. -/
@[simp, grind =] lemma mem_splitSquareSet_iff {p : ℝ × ℝ × ℕ} :
    p ∈ splitSquareSet ↔
      (p.1 ∈ Set.Ico 0 1 ∧ p.2.1 ∈ Set.Ioc 0 1 ∧ p.2.2 = 1) ∨
      (p.1 ∈ Set.Ioc 0 1 ∧ p.2.1 ∈ Set.Ioc 0 1 ∧ p.2.2 = 2) ∨
      (p.1 ∈ Set.Ioc 0 1 ∧ p.2.1 ∈ Set.Ico 0 1 ∧ p.2.2 = 3) ∨
      (p.1 ∈ Set.Ico 0 1 ∧ p.2.1 ∈ Set.Ico 0 1 ∧ p.2.2 = 4) := by
  simp [splitSquareSet, or_assoc]

/-- The split square $\mathbb{Q}$: four copies of unit half-open squares indexed by
$t \in \{1, 2, 3, 4\}$. -/
@[expose] def SplitSquare : Type := ↥splitSquareSet

namespace SplitSquare

/-- Horizontal coordinate projection $\mathbb{Q} \to \mathbb{R}$. -/
def x (p : SplitSquare) : ℝ := p.1.1

/-- Definitional expansion of `SplitSquare.x`. -/
lemma x_def (p : SplitSquare) : p.x = p.1.1 := (rfl)

/-- Vertical coordinate projection $\mathbb{Q} \to \mathbb{R}$. -/
def y (p : SplitSquare) : ℝ := p.1.2.1

/-- Definitional expansion of `SplitSquare.y`. -/
lemma y_def (p : SplitSquare) : p.y = p.1.2.1 := (rfl)

/-- Quadrant index projection $\mathbb{Q} \to \mathbb{N}$ taking values in $\{1, 2, 3, 4\}$. -/
def sheet (p : SplitSquare) : ℕ := p.1.2.2

/-- Definitional expansion of `SplitSquare.sheet`. -/
lemma sheet_def (p : SplitSquare) : p.sheet = p.1.2.2 := (rfl)

/-- Defining four-quadrant disjunction for a point of `SplitSquare`. -/
theorem mem_cases (p : SplitSquare) :
    (p.x ∈ Set.Ico 0 1 ∧ p.y ∈ Set.Ioc 0 1 ∧ p.sheet = 1) ∨
    (p.x ∈ Set.Ioc 0 1 ∧ p.y ∈ Set.Ioc 0 1 ∧ p.sheet = 2) ∨
    (p.x ∈ Set.Ioc 0 1 ∧ p.y ∈ Set.Ico 0 1 ∧ p.sheet = 3) ∨
    (p.x ∈ Set.Ico 0 1 ∧ p.y ∈ Set.Ico 0 1 ∧ p.sheet = 4) :=
  mem_splitSquareSet_iff.mp p.2

/-- Every point of `SplitSquare` lies on one of the four sheets `1, 2, 3, 4`. -/
theorem sheet_mem (p : SplitSquare) :
    p.sheet = 1 ∨ p.sheet = 2 ∨ p.sheet = 3 ∨ p.sheet = 4 := by
  rcases p.mem_cases with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp [h]

/-- Every point of `SplitSquare` has horizontal coordinate in $[0, 1]$. -/
theorem x_mem_Icc (p : SplitSquare) : p.x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases p.mem_cases with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
  exacts [Set.Ico_subset_Icc_self hx, Set.Ioc_subset_Icc_self hx,
    Set.Ioc_subset_Icc_self hx, Set.Ico_subset_Icc_self hx]

/-- Every point of `SplitSquare` has vertical coordinate in $[0, 1]$. -/
theorem y_mem_Icc (p : SplitSquare) : p.y ∈ Set.Icc (0 : ℝ) 1 := by
  rcases p.mem_cases with ⟨-, hy, -⟩ | ⟨-, hy, -⟩ | ⟨-, hy, -⟩ | ⟨-, hy, -⟩
  exacts [Set.Ioc_subset_Icc_self hy, Set.Ioc_subset_Icc_self hy,
    Set.Ico_subset_Icc_self hy, Set.Ico_subset_Icc_self hy]

/-- Horizontal coordinate projection of `SplitSquare` into `Set.Icc (0 : ℝ) 1`. -/
def xIcc (p : SplitSquare) : Set.Icc (0 : ℝ) 1 := ⟨p.x, p.x_mem_Icc⟩

/-- Definitional expansion of `SplitSquare.xIcc`. -/
lemma xIcc_def (p : SplitSquare) : p.xIcc = ⟨p.x, p.x_mem_Icc⟩ := (rfl)

/-- Coercion of `p.xIcc` to `ℝ` equals `p.x`. -/
@[simp, grind =] lemma coe_xIcc (p : SplitSquare) : (p.xIcc : ℝ) = p.x := (rfl)

/-- Vertical coordinate projection of `SplitSquare` into `Set.Icc (0 : ℝ) 1`. -/
def yIcc (p : SplitSquare) : Set.Icc (0 : ℝ) 1 := ⟨p.y, p.y_mem_Icc⟩

/-- Definitional expansion of `SplitSquare.yIcc`. -/
lemma yIcc_def (p : SplitSquare) : p.yIcc = ⟨p.y, p.y_mem_Icc⟩ := (rfl)

/-- Coercion of `p.yIcc` to `ℝ` equals `p.y`. -/
@[simp, grind =] lemma coe_yIcc (p : SplitSquare) : (p.yIcc : ℝ) = p.y := (rfl)

/-- Construct a point on the first quadrant sheet $[0, 1) \times (0, 1] \times \{1\}$ of
$\mathbb{Q}$. -/
def mk1 (x y : ℝ) (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ioc 0 1) : SplitSquare :=
  ⟨(x, y, 1), mem_splitSquareSet_iff.mpr (Or.inl ⟨hx, hy, rfl⟩)⟩

/-- Construct a point on the second quadrant sheet $(0, 1] \times (0, 1] \times \{2\}$ of
$\mathbb{Q}$. -/
def mk2 (x y : ℝ) (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) : SplitSquare :=
  ⟨(x, y, 2), mem_splitSquareSet_iff.mpr (Or.inr (Or.inl ⟨hx, hy, rfl⟩))⟩

/-- Construct a point on the third quadrant sheet $(0, 1] \times [0, 1) \times \{3\}$ of
$\mathbb{Q}$. -/
def mk3 (x y : ℝ) (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ico 0 1) : SplitSquare :=
  ⟨(x, y, 3), mem_splitSquareSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨hx, hy, rfl⟩)))⟩

/-- Construct a point on the fourth quadrant sheet $[0, 1) \times [0, 1) \times \{4\}$ of
$\mathbb{Q}$. -/
def mk4 (x y : ℝ) (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1) : SplitSquare :=
  ⟨(x, y, 4), mem_splitSquareSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨hx, hy, rfl⟩)))⟩

/-- Construct an interior-coordinate point $(x, y, t) \in \mathbb{Q}$ for $x, y \in (0, 1)$ and
$t \in \{1, 2, 3, 4\}$. -/
def mkOfMemIoo {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) {t : ℕ}
    (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) : SplitSquare :=
  ⟨(x, y, t), mem_splitSquareSet_iff.mpr <| by
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨Set.Ioo_subset_Ico_self hx, Set.Ioo_subset_Ioc_self hy, rfl⟩
    · exact Or.inr (Or.inl ⟨Set.Ioo_subset_Ioc_self hx, Set.Ioo_subset_Ioc_self hy, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Set.Ioo_subset_Ioc_self hx, Set.Ioo_subset_Ico_self hy, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Set.Ioo_subset_Ico_self hx, Set.Ioo_subset_Ico_self hy, rfl⟩))⟩

@[simp, grind =] lemma x_mk1 (x y : ℝ) (hx) (hy) : (mk1 x y hx hy).x = x := (rfl)
@[simp, grind =] lemma y_mk1 (x y : ℝ) (hx) (hy) : (mk1 x y hx hy).y = y := (rfl)
@[simp, grind =] lemma sheet_mk1 (x y : ℝ) (hx) (hy) : (mk1 x y hx hy).sheet = 1 := (rfl)
@[simp, grind =] lemma x_mk2 (x y : ℝ) (hx) (hy) : (mk2 x y hx hy).x = x := (rfl)
@[simp, grind =] lemma y_mk2 (x y : ℝ) (hx) (hy) : (mk2 x y hx hy).y = y := (rfl)
@[simp, grind =] lemma sheet_mk2 (x y : ℝ) (hx) (hy) : (mk2 x y hx hy).sheet = 2 := (rfl)
@[simp, grind =] lemma x_mk3 (x y : ℝ) (hx) (hy) : (mk3 x y hx hy).x = x := (rfl)
@[simp, grind =] lemma y_mk3 (x y : ℝ) (hx) (hy) : (mk3 x y hx hy).y = y := (rfl)
@[simp, grind =] lemma sheet_mk3 (x y : ℝ) (hx) (hy) : (mk3 x y hx hy).sheet = 3 := (rfl)
@[simp, grind =] lemma x_mk4 (x y : ℝ) (hx) (hy) : (mk4 x y hx hy).x = x := (rfl)
@[simp, grind =] lemma y_mk4 (x y : ℝ) (hx) (hy) : (mk4 x y hx hy).y = y := (rfl)
@[simp, grind =] lemma sheet_mk4 (x y : ℝ) (hx) (hy) : (mk4 x y hx hy).sheet = 4 := (rfl)
@[simp, grind =] lemma x_mkOfMemIoo {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) : (mkOfMemIoo hx hy ht).x = x := (rfl)
@[simp, grind =] lemma y_mkOfMemIoo {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) : (mkOfMemIoo hx hy ht).y = y := (rfl)
@[simp, grind =] lemma sheet_mkOfMemIoo {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) : (mkOfMemIoo hx hy ht).sheet = t := (rfl)

/-- Points of `SplitSquare` are determined by `(x, y, sheet)`. -/
@[ext] theorem ext {p q : SplitSquare} (hx : p.x = q.x) (hy : p.y = q.y) (hs : p.sheet = q.sheet) :
    p = q := Subtype.ext (Prod.ext hx (Prod.ext hy hs))

/-- `SplitSquare` is inhabited by $(0, 0, 4)$. -/
instance instInhabited : Inhabited SplitSquare :=
  ⟨mk4 0 0 ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩⟩

/-- `SplitSquare` is nontrivial, witnessed by $(0, 0, 4) \ne (1, 1, 2)$. -/
instance instNontrivial : Nontrivial SplitSquare :=
  ⟨⟨mk4 0 0 ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩,
    mk2 1 1 ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩,
    fun h ↦ zero_ne_one (congrArg x h)⟩⟩

/-! #### Basic neighborhoods `basicQ` and topology on `SplitSquare` -/

/-- Basic split rectangle $Q(a, b; c, d)$ in `SplitSquare`. -/
def basicQ (a b c d : ℝ) : Set SplitSquare :=
  {p | (p.x ∈ Set.Ico a b ∧ p.y ∈ Set.Ioc c d ∧ p.sheet = 1) ∨
    (p.x ∈ Set.Ioc a b ∧ p.y ∈ Set.Ioc c d ∧ p.sheet = 2) ∨
    (p.x ∈ Set.Ioc a b ∧ p.y ∈ Set.Ico c d ∧ p.sheet = 3) ∨
    (p.x ∈ Set.Ico a b ∧ p.y ∈ Set.Ico c d ∧ p.sheet = 4)}

/-- Definitional expansion of `SplitSquare.basicQ`. -/
lemma basicQ_def (a b c d : ℝ) :
    basicQ a b c d =
      {p | (p.x ∈ Set.Ico a b ∧ p.y ∈ Set.Ioc c d ∧ p.sheet = 1) ∨
        (p.x ∈ Set.Ioc a b ∧ p.y ∈ Set.Ioc c d ∧ p.sheet = 2) ∨
        (p.x ∈ Set.Ioc a b ∧ p.y ∈ Set.Ico c d ∧ p.sheet = 3) ∨
        (p.x ∈ Set.Ico a b ∧ p.y ∈ Set.Ico c d ∧ p.sheet = 4)} := (rfl)

@[simp, grind =] lemma mem_basicQ_iff {p : SplitSquare} {a b c d : ℝ} :
    p ∈ basicQ a b c d ↔
      (p.x ∈ Set.Ico a b ∧ p.y ∈ Set.Ioc c d ∧ p.sheet = 1) ∨
      (p.x ∈ Set.Ioc a b ∧ p.y ∈ Set.Ioc c d ∧ p.sheet = 2) ∨
      (p.x ∈ Set.Ioc a b ∧ p.y ∈ Set.Ico c d ∧ p.sheet = 3) ∨
      (p.x ∈ Set.Ico a b ∧ p.y ∈ Set.Ico c d ∧ p.sheet = 4) := Iff.rfl

/-- When $b \le a$, the basic split rectangle $Q(a, b; c, d)$ is empty. -/
theorem basicQ_eq_empty_of_le_left {a b c d : ℝ} (hab : b ≤ a) : basicQ a b c d = ∅ := by
  ext p; simp only [mem_basicQ_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩) <;> linarith

/-- When $d \le c$, the basic split rectangle $Q(a, b; c, d)$ is empty. -/
theorem basicQ_eq_empty_of_le_right {a b c d : ℝ} (hcd : d ≤ c) : basicQ a b c d = ∅ := by
  ext p; simp only [mem_basicQ_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨-, ⟨h1, h2⟩, -⟩ | ⟨-, ⟨h1, h2⟩, -⟩ | ⟨-, ⟨h1, h2⟩, -⟩ | ⟨-, ⟨h1, h2⟩, -⟩) <;> linarith

/-- For $0 \le a$, $b \le 1$, $0 \le c$, and $d \le 1$, $Q(a, b; c, d)$ is nonempty iff
$a < b$ and $c < d$. -/
theorem nonempty_basicQ_iff {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1) :
    (basicQ a b c d).Nonempty ↔ a < b ∧ c < d := by
  refine ⟨fun hne ↦ ⟨?_, ?_⟩, fun ⟨hab, hcd⟩ ↦
      ⟨mk4 a c ⟨ha, hab.trans_le hb⟩ ⟨hc, hcd.trans_le hd⟩,
       Or.inr (Or.inr (Or.inr ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩, rfl⟩))⟩⟩
  · exact by_contra fun hba ↦
      Set.not_nonempty_empty (basicQ_eq_empty_of_le_left (not_lt.mp hba) ▸ hne)
  · exact by_contra fun hdc ↦
      Set.not_nonempty_empty (basicQ_eq_empty_of_le_right (not_lt.mp hdc) ▸ hne)

/-- For $0 \le a$, $b \le 1$, $0 \le c$, and $d \le 1$, $Q(a, b; c, d) = \emptyset$ iff
$b \le a$ or $d \le c$. -/
theorem basicQ_eq_empty_iff {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1) :
    basicQ a b c d = ∅ ↔ b ≤ a ∨ d ≤ c := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_basicQ_iff ha hb hc hd, not_and_or, not_lt, not_lt]

/-- The unit basic split rectangle $Q(0, 1; 0, 1)$ is all of `SplitSquare`. -/
@[simp] theorem basicQ_zero_one : basicQ 0 1 0 1 = Set.univ := by
  ext p; simp only [mem_basicQ_iff, Set.mem_univ, iff_true]; exact p.mem_cases

/-- Monotonicity of $Q(a, b; c, d)$ under interval inclusion. -/
theorem basicQ_mono {a a' b b' c c' d d' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c' ≤ c) (hd : d ≤ d') :
    basicQ a b c d ⊆ basicQ a' b' c' d' := by
  rintro p (⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩)
  · exact Or.inl ⟨Set.Ico_subset_Ico ha hb hx, Set.Ioc_subset_Ioc hc hd hy, hs⟩
  · exact Or.inr (Or.inl ⟨Set.Ioc_subset_Ioc ha hb hx, Set.Ioc_subset_Ioc hc hd hy, hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Set.Ioc_subset_Ioc ha hb hx, Set.Ico_subset_Ico hc hd hy, hs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Set.Ico_subset_Ico ha hb hx, Set.Ico_subset_Ico hc hd hy, hs⟩))

/-- Every point with $p.x \in (a, b)$ and $p.y \in (c, d)$ lies in $Q(a, b; c, d)$. -/
theorem mem_basicQ_of_mem_Ioo {p : SplitSquare} {a b c d : ℝ}
    (hx : p.x ∈ Set.Ioo a b) (hy : p.y ∈ Set.Ioo c d) : p ∈ basicQ a b c d := by
  rcases p.sheet_mem with hs | hs | hs | hs
  · exact Or.inl ⟨Set.Ioo_subset_Ico_self hx, Set.Ioo_subset_Ioc_self hy, hs⟩
  · exact Or.inr (Or.inl ⟨Set.Ioo_subset_Ioc_self hx, Set.Ioo_subset_Ioc_self hy, hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Set.Ioo_subset_Ioc_self hx, Set.Ioo_subset_Ico_self hy, hs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Set.Ioo_subset_Ico_self hx, Set.Ioo_subset_Ico_self hy, hs⟩))

/-- Intersection formula $Q(a, b; c, d) \cap Q(a', b'; c', d') =
Q(a \vee a', b \wedge b'; c \vee c', d \wedge d')$. -/
theorem basicQ_inter (a b c d a' b' c' d' : ℝ) :
    basicQ a b c d ∩ basicQ a' b' c' d' = basicQ (a ⊔ a') (b ⊓ b') (c ⊔ c') (d ⊓ d') := by
  ext p
  simp only [Set.mem_inter_iff, mem_basicQ_iff, ← Set.Ico_inter_Ico, ← Set.Ioc_inter_Ioc,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩,
      ⟨hx', hy', hs'⟩ | ⟨hx', hy', hs'⟩ | ⟨hx', hy', hs'⟩ | ⟨hx', hy', hs'⟩⟩
    · exact Or.inl ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hs⟩
    all_goals first
      | omega
      | exact Or.inr (Or.inl ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hs⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hs⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hs⟩))
  · rintro (⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hs⟩ | ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hs⟩ |
      ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hs⟩ | ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hs⟩)
    · exact ⟨Or.inl ⟨hx, hy, hs⟩, Or.inl ⟨hx', hy', hs⟩⟩
    · exact ⟨Or.inr (Or.inl ⟨hx, hy, hs⟩), Or.inr (Or.inl ⟨hx', hy', hs⟩)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨hx, hy, hs⟩)), Or.inr (Or.inr (Or.inl ⟨hx', hy', hs⟩))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨hx, hy, hs⟩)), Or.inr (Or.inr (Or.inr ⟨hx', hy', hs⟩))⟩

/-- Topology on `SplitSquare` generated by $Q(a, b; c, d)$ for
$0 \le a < b \le 1$ and $0 \le c < d \le 1$. -/
@[instance_reducible]
def instTopologicalSpace : TopologicalSpace SplitSquare :=
  TopologicalSpace.generateFrom
    {s | ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧ s = basicQ a b c d}

attribute [instance] instTopologicalSpace

/-- Definitional expansion of `SplitSquare.instTopologicalSpace`. -/
lemma instTopologicalSpace_def :
    instTopologicalSpace =
      TopologicalSpace.generateFrom
        {s | ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧
          s = basicQ a b c d} := (rfl)

/-- The family $\{Q(a, b; c, d) \mid 0 \le a < b \le 1,\, 0 \le c < d \le 1\}$ is a topological
basis for `SplitSquare`. -/
theorem isTopologicalBasis_basicQ :
    TopologicalSpace.IsTopologicalBasis
      {s | ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧
        s = basicQ a b c d} where
  exists_subset_inter := by
    rintro _ ⟨a, b, c, d, ha, -, hb, hc, -, hd, rfl⟩
      _ ⟨a', b', c', d', ha', -, hb', hc', -, hd', rfl⟩ p hp
    have hinter := basicQ_inter a b c d a' b' c' d'
    have ⟨hlt1, hlt2⟩ := (nonempty_basicQ_iff (le_sup_of_le_left ha) (inf_le_of_left_le hb)
      (le_sup_of_le_left hc) (inf_le_of_left_le hd)).mp ⟨p, hinter ▸ hp⟩
    exact ⟨basicQ (a ⊔ a') (b ⊓ b') (c ⊔ c') (d ⊓ d'),
      ⟨a ⊔ a', b ⊓ b', c ⊔ c', d ⊓ d', le_sup_of_le_left ha, hlt1, inf_le_of_left_le hb,
        le_sup_of_le_left hc, hlt2, inf_le_of_left_le hd, rfl⟩,
      hinter ▸ hp, hinter.symm.subset⟩
  sUnion_eq := by
    ext p; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨basicQ 0 1 0 1, ⟨0, 1, 0, 1, le_rfl, zero_lt_one, le_rfl, le_rfl, zero_lt_one, le_rfl,
      rfl⟩, basicQ_zero_one ▸ Set.mem_univ p⟩
  eq_generateFrom := (rfl)

/-- Every basic split rectangle $Q(a, b; c, d)$ is open in `SplitSquare`. -/
theorem isOpen_basicQ (a b c d : ℝ) : IsOpen (basicQ a b c d) := by
  rw [show basicQ a b c d = basicQ (a ⊔ 0) (b ⊓ 1) (c ⊔ 0) (d ⊓ 1) by
    rw [← basicQ_inter, basicQ_zero_one, Set.inter_univ]]
  by_cases h1 : a ⊔ 0 < b ⊓ 1
  · by_cases h2 : c ⊔ 0 < d ⊓ 1
    · exact isTopologicalBasis_basicQ.isOpen
        ⟨_, _, _, _, le_sup_right, h1, inf_le_right, le_sup_right, h2, inf_le_right, rfl⟩
    · rw [basicQ_eq_empty_of_le_right (not_lt.mp h2)]; exact isOpen_empty
  · rw [basicQ_eq_empty_of_le_left (not_lt.mp h1)]; exact isOpen_empty

/-! #### Homeomorphism $\mathbb{Q} \simeq_t \mathbb{I}^2$ and clopenness of `basicQ` -/

/-- Forward map of $h : \mathbb{Q} \simeq \mathbb{I} \times \mathbb{I}$. -/
def toProdFun (p : SplitSquare) : TrimmedSplitInterval × TrimmedSplitInterval :=
  if h1 : p.sheet = 1 then
    (TrimmedSplitInterval.mk1 p.x (p.mem_cases.elim (fun h ↦ h.1)
      (by rintro (⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩) <;> omega)),
     TrimmedSplitInterval.mk0 p.y (p.mem_cases.elim (fun h ↦ h.2.1)
      (by rintro (⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩) <;> omega)))
  else if h2 : p.sheet = 2 then
    (TrimmedSplitInterval.mk0 p.x (p.mem_cases.elim (fun h ↦ absurd h.2.2 h1)
      (fun h ↦ h.elim (fun h' ↦ h'.1) (by rintro (⟨-, -, hs⟩ | ⟨-, -, hs⟩) <;> omega))),
     TrimmedSplitInterval.mk0 p.y (p.mem_cases.elim (fun h ↦ absurd h.2.2 h1)
      (fun h ↦ h.elim (fun h' ↦ h'.2.1) (by rintro (⟨-, -, hs⟩ | ⟨-, -, hs⟩) <;> omega))))
  else if h3 : p.sheet = 3 then
    (TrimmedSplitInterval.mk0 p.x (p.mem_cases.elim (fun h ↦ absurd h.2.2 h1)
      (fun h ↦ h.elim (fun h' ↦ absurd h'.2.2 h2)
        (fun h' ↦ h'.elim (fun h'' ↦ h''.1) (fun h'' ↦ by omega)))),
     TrimmedSplitInterval.mk1 p.y (p.mem_cases.elim (fun h ↦ absurd h.2.2 h1)
      (fun h ↦ h.elim (fun h' ↦ absurd h'.2.2 h2)
        (fun h' ↦ h'.elim (fun h'' ↦ h''.2.1) (fun h'' ↦ by omega)))))
  else
    (TrimmedSplitInterval.mk1 p.x (p.mem_cases.elim (fun h ↦ absurd h.2.2 h1)
      (fun h ↦ h.elim (fun h' ↦ absurd h'.2.2 h2)
        (fun h' ↦ h'.elim (fun h'' ↦ absurd h''.2.2 h3) (fun h'' ↦ h''.1)))),
     TrimmedSplitInterval.mk1 p.y (p.mem_cases.elim (fun h ↦ absurd h.2.2 h1)
      (fun h ↦ h.elim (fun h' ↦ absurd h'.2.2 h2)
        (fun h' ↦ h'.elim (fun h'' ↦ absurd h''.2.2 h3) (fun h'' ↦ h''.2.1)))))

/-- Inverse map of $h : \mathbb{Q} \simeq \mathbb{I} \times \mathbb{I}$. -/
def ofProdFun (q : TrimmedSplitInterval × TrimmedSplitInterval) : SplitSquare :=
  if h1 : q.1.sheet = 0 then
    if h2 : q.2.sheet = 0 then
      mk2 q.1.x q.2.x (q.1.mem_Ioc_of_sheet_eq_zero h1) (q.2.mem_Ioc_of_sheet_eq_zero h2)
    else
      mk3 q.1.x q.2.x (q.1.mem_Ioc_of_sheet_eq_zero h1)
        (q.2.mem_Ico_of_sheet_eq_one (q.2.sheet_eq_zero_or_one.resolve_left h2))
  else
    if h2 : q.2.sheet = 0 then
      mk1 q.1.x q.2.x (q.1.mem_Ico_of_sheet_eq_one (q.1.sheet_eq_zero_or_one.resolve_left h1))
        (q.2.mem_Ioc_of_sheet_eq_zero h2)
    else
      mk4 q.1.x q.2.x (q.1.mem_Ico_of_sheet_eq_one (q.1.sheet_eq_zero_or_one.resolve_left h1))
        (q.2.mem_Ico_of_sheet_eq_one (q.2.sheet_eq_zero_or_one.resolve_left h2))

@[simp] lemma fst_x_toProdFun (p : SplitSquare) : (toProdFun p).1.x = p.x := by
  by_cases h1 : p.sheet = 1
  · simp [toProdFun, h1]
  · by_cases h2 : p.sheet = 2
    · simp [toProdFun, h2]
    · by_cases h3 : p.sheet = 3 <;> simp [toProdFun, h1, h2, h3]

@[simp] lemma snd_x_toProdFun (p : SplitSquare) : (toProdFun p).2.x = p.y := by
  by_cases h1 : p.sheet = 1
  · simp [toProdFun, h1]
  · by_cases h2 : p.sheet = 2
    · simp [toProdFun, h2]
    · by_cases h3 : p.sheet = 3 <;> simp [toProdFun, h1, h2, h3]

@[simp] lemma fst_sheet_toProdFun (p : SplitSquare) :
    (toProdFun p).1.sheet = if p.sheet = 1 ∨ p.sheet = 4 then 1 else 0 := by
  rcases p.sheet_mem with h | h | h | h <;> simp [toProdFun, h]

@[simp] lemma snd_sheet_toProdFun (p : SplitSquare) :
    (toProdFun p).2.sheet = if p.sheet = 1 ∨ p.sheet = 2 then 0 else 1 := by
  rcases p.sheet_mem with h | h | h | h <;> simp [toProdFun, h]

/-- Left inverse identity for `toProdFun` and `ofProdFun`. -/
lemma ofProdFun_toProdFun (p : SplitSquare) : ofProdFun (toProdFun p) = p := by
  rcases p.sheet_mem with h | h | h | h <;> ext <;> simp [ofProdFun, h]

/-- Right inverse identity for `toProdFun` and `ofProdFun`. -/
lemma toProdFun_ofProdFun (q : TrimmedSplitInterval × TrimmedSplitInterval) :
    toProdFun (ofProdFun q) = q := by
  rcases q with ⟨q₁, q₂⟩
  rcases q₁.sheet_eq_zero_or_one with h1 | h1 <;> rcases q₂.sheet_eq_zero_or_one with h2 | h2 <;>
    ext <;> simp [ofProdFun, h1, h2]

private lemma image_toProdFun_basicQ (a b c d : ℝ) :
    toProdFun '' basicQ a b c d =
      TrimmedSplitInterval.basicI a b ×ˢ TrimmedSplitInterval.basicI c d := by
  ext q
  simp only [Set.mem_image, Set.mem_prod, mem_basicQ_iff, TrimmedSplitInterval.mem_basicI_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [fst_x_toProdFun, snd_x_toProdFun, fst_sheet_toProdFun, snd_sheet_toProdFun]
    rcases hp with ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩
    · exact ⟨Or.inr ⟨hx, by simp [hs]⟩, Or.inl ⟨hy, by simp [hs]⟩⟩
    · exact ⟨Or.inl ⟨hx, by simp [hs]⟩, Or.inl ⟨hy, by simp [hs]⟩⟩
    · exact ⟨Or.inl ⟨hx, by simp [hs]⟩, Or.inr ⟨hy, by simp [hs]⟩⟩
    · exact ⟨Or.inr ⟨hx, by simp [hs]⟩, Or.inr ⟨hy, by simp [hs]⟩⟩
  · rintro ⟨hq1, hq2⟩
    refine ⟨ofProdFun q, ?_, toProdFun_ofProdFun q⟩
    rcases hq1 with ⟨hx, hs1⟩ | ⟨hx, hs1⟩ <;> rcases hq2 with ⟨hy, hs2⟩ | ⟨hy, hs2⟩
    · exact Or.inr (Or.inl (by simp [ofProdFun, hs1, hs2, hx, hy]))
    · exact Or.inr (Or.inr (Or.inl (by simp [ofProdFun, hs1, hs2, hx, hy])))
    · exact Or.inl (by simp [ofProdFun, hs1, hs2, hx, hy])
    · exact Or.inr (Or.inr (Or.inr (by simp [ofProdFun, hs1, hs2, hx, hy])))

/-- Explicit homeomorphism $h : \mathbb{Q} \simeq_t \mathbb{I} \times \mathbb{I}$ sending
quadrants $t = 1, 2, 3, 4$ to $(x, 1, y, 0)$, $(x, 0, y, 0)$, $(x, 0, y, 1)$, $(x, 1, y, 1)$. -/
def homeomorphProd : SplitSquare ≃ₜ TrimmedSplitInterval × TrimmedSplitInterval where
  toFun := toProdFun
  invFun := ofProdFun
  left_inv := ofProdFun_toProdFun
  right_inv := toProdFun_ofProdFun
  continuous_toFun := by
    have hbasis_prod := TrimmedSplitInterval.isTopologicalBasis_basicI.prod
      TrimmedSplitInterval.isTopologicalBasis_basicI
    rw [hbasis_prod.eq_generateFrom, continuous_generateFrom_iff]
    rintro _ ⟨s, ⟨a, b, -, -, -, rfl⟩, t, ⟨c, d, -, -, -, rfl⟩, rfl⟩
    have hpre : toProdFun ⁻¹' (TrimmedSplitInterval.basicI a b ×ˢ
        TrimmedSplitInterval.basicI c d) = basicQ a b c d := by
      ext p; rw [Set.mem_preimage, ← image_toProdFun_basicQ a b c d]
      refine ⟨fun ⟨p', hp', heq⟩ ↦ ?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
      exact ((ofProdFun_toProdFun p').symm.trans ((congrArg ofProdFun heq).trans
        (ofProdFun_toProdFun p))) ▸ hp'
    rw [hpre]; exact isOpen_basicQ a b c d
  continuous_invFun := by
    have hopen : IsOpenMap toProdFun := isTopologicalBasis_basicQ.isOpenMap_iff.mpr <| by
      rintro _ ⟨a, b, c, d, -, -, -, -, -, -, rfl⟩; rw [image_toProdFun_basicQ]
      exact (TrimmedSplitInterval.isOpen_basicI a b).prod (TrimmedSplitInterval.isOpen_basicI c d)
    rw [continuous_def]; intro U hU; convert hopen U hU using 1; ext q
    exact ⟨fun hq ↦ ⟨ofProdFun q, hq, toProdFun_ofProdFun q⟩,
      fun ⟨p, hp, heq⟩ ↦ heq ▸ by simpa [ofProdFun_toProdFun] using hp⟩

lemma homeomorphProd_apply (p : SplitSquare) :
    homeomorphProd p = toProdFun p := (rfl)

lemma homeomorphProd_symm_apply (q : TrimmedSplitInterval × TrimmedSplitInterval) :
    homeomorphProd.symm q = ofProdFun q := (rfl)

@[simp, grind =] lemma homeomorphProd_apply_fst_x (p : SplitSquare) :
    (homeomorphProd p).1.x = p.x := fst_x_toProdFun p

@[simp, grind =] lemma homeomorphProd_apply_snd_x (p : SplitSquare) :
    (homeomorphProd p).2.x = p.y := snd_x_toProdFun p

@[simp, grind =] lemma homeomorphProd_apply_fst_sheet (p : SplitSquare) :
    (homeomorphProd p).1.sheet = if p.sheet = 1 ∨ p.sheet = 4 then 1 else 0 :=
  fst_sheet_toProdFun p

@[simp, grind =] lemma homeomorphProd_apply_snd_sheet (p : SplitSquare) :
    (homeomorphProd p).2.sheet = if p.sheet = 1 ∨ p.sheet = 2 then 0 else 1 :=
  snd_sheet_toProdFun p

@[simp, grind =] lemma homeomorphProd_symm_apply_x
    (q : TrimmedSplitInterval × TrimmedSplitInterval) : (homeomorphProd.symm q).x = q.1.x := by
  rcases q with ⟨q₁, q₂⟩; change (ofProdFun (q₁, q₂)).x = q₁.x
  by_cases h1 : q₁.sheet = 0 <;> by_cases h2 : q₂.sheet = 0 <;> simp [ofProdFun, h1, h2]

@[simp, grind =] lemma homeomorphProd_symm_apply_y
    (q : TrimmedSplitInterval × TrimmedSplitInterval) : (homeomorphProd.symm q).y = q.2.x := by
  rcases q with ⟨q₁, q₂⟩; change (ofProdFun (q₁, q₂)).y = q₂.x
  by_cases h1 : q₁.sheet = 0 <;> by_cases h2 : q₂.sheet = 0 <;> simp [ofProdFun, h1, h2]

@[simp, grind =] lemma homeomorphProd_symm_apply_sheet
    (q : TrimmedSplitInterval × TrimmedSplitInterval) : (homeomorphProd.symm q).sheet =
      if q.1.sheet = 0 then (if q.2.sheet = 0 then 2 else 3)
      else (if q.2.sheet = 0 then 1 else 4) := by
  rcases q with ⟨q₁, q₂⟩; change (ofProdFun (q₁, q₂)).sheet = _
  by_cases h1 : q₁.sheet = 0 <;> by_cases h2 : q₂.sheet = 0 <;> simp [ofProdFun, h1, h2]

/-- The homeomorphism $h : \mathbb{Q} \simeq_t \mathbb{I} \times \mathbb{I}$ maps $Q(a, b; c, d)$
onto $I(a, b) \times I(c, d)$. -/
theorem image_homeomorphProd_basicQ (a b c d : ℝ) :
    homeomorphProd '' basicQ a b c d =
      TrimmedSplitInterval.basicI a b ×ˢ TrimmedSplitInterval.basicI c d :=
  image_toProdFun_basicQ a b c d

/-- Preimage of $I(a, b) \times I(c, d)$ under `homeomorphProd` equals $Q(a, b; c, d)$. -/
theorem preimage_homeomorphProd_basicI_prod (a b c d : ℝ) :
    homeomorphProd ⁻¹' (TrimmedSplitInterval.basicI a b ×ˢ TrimmedSplitInterval.basicI c d) =
      basicQ a b c d := by
  rw [← image_homeomorphProd_basicQ, homeomorphProd.preimage_image]

/-- Complement formula $\mathbb{Q} \setminus Q(a, b; c, d) =
Q(0, 1; 0, c) \cup Q(0, 1; d, 1) \cup Q(0, a; 0, 1) \cup Q(b, 1; 0, 1)$. -/
theorem compl_basicQ (a b c d : ℝ) :
    (basicQ a b c d)ᶜ =
      basicQ 0 1 0 c ∪ basicQ 0 1 d 1 ∪ basicQ 0 a 0 1 ∪ basicQ b 1 0 1 := by
  have heq : ∀ u v w z : ℝ, basicQ u v w z =
      homeomorphProd ⁻¹' (TrimmedSplitInterval.basicI u v ×ˢ TrimmedSplitInterval.basicI w z) :=
    fun u v w z ↦ (preimage_homeomorphProd_basicI_prod u v w z).symm
  rw [heq a b c d, heq 0 1 0 c, heq 0 1 d 1, heq 0 a 0 1, heq b 1 0 1,
    ← Set.preimage_compl, ← Set.preimage_union, ← Set.preimage_union, ← Set.preimage_union]
  congr 1; ext ⟨p, q⟩
  simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union,
    TrimmedSplitInterval.basicI_zero_one, Set.mem_univ, true_and, and_true]
  have h1 : p ∉ TrimmedSplitInterval.basicI a b ↔
      p ∈ TrimmedSplitInterval.basicI 0 a ∨ p ∈ TrimmedSplitInterval.basicI b 1 := by
    simpa using congrArg (p ∈ ·) (TrimmedSplitInterval.compl_basicI a b)
  have h2 : q ∉ TrimmedSplitInterval.basicI c d ↔
      q ∈ TrimmedSplitInterval.basicI 0 c ∨ q ∈ TrimmedSplitInterval.basicI d 1 := by
    simpa using congrArg (q ∈ ·) (TrimmedSplitInterval.compl_basicI c d)
  tauto

/-- Every basic split rectangle $Q(a, b; c, d)$ is closed in `SplitSquare`. -/
theorem isClosed_basicQ (a b c d : ℝ) : IsClosed (basicQ a b c d) := by
  rw [← isOpen_compl_iff, compl_basicQ]
  exact (((isOpen_basicQ _ _ _ _).union (isOpen_basicQ _ _ _ _)).union
    (isOpen_basicQ _ _ _ _)).union (isOpen_basicQ _ _ _ _)

/-- Every basic split rectangle $Q(a, b; c, d)$ is clopen in `SplitSquare`. -/
theorem isClopen_basicQ (a b c d : ℝ) : IsClopen (basicQ a b c d) :=
  ⟨isClosed_basicQ a b c d, isOpen_basicQ a b c d⟩

/-- The split square $\mathbb{Q}$ is homeomorphic to $\mathbb{I}^2$. -/
theorem nonempty_homeomorph_prod :
    Nonempty (SplitSquare ≃ₜ TrimmedSplitInterval × TrimmedSplitInterval) := ⟨homeomorphProd⟩

/-! #### Topological properties of $\mathbb{Q}$ -/

/-- `SplitSquare` is Hausdorff. -/
instance instT2Space : T2Space SplitSquare := homeomorphProd.isEmbedding.t2Space

/-- `SplitSquare` is compact. -/
instance instCompactSpace : CompactSpace SplitSquare := homeomorphProd.symm.compactSpace

/-- `SplitSquare` is separable. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace SplitSquare :=
  homeomorphProd.symm.surjective.denseRange.separableSpace homeomorphProd.symm.continuous

/-- `SplitSquare` is zero-dimensional. -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace SplitSquare :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (by rintro _ ⟨a, b, c, d, -, -, -, -, -, -, rfl⟩; exact isClopen_basicQ a b c d)
    isTopologicalBasis_basicQ

/-- `SplitSquare` is not metrizable. -/
theorem not_metrizableSpace : ¬ TopologicalSpace.MetrizableSpace SplitSquare := fun _ ↦
  TrimmedSplitInterval.not_metrizableSpace
    ((homeomorphProd.symm.isEmbedding.comp
      (isEmbedding_prodMkLeft (default : TrimmedSplitInterval))).metrizableSpace)

/-- $\mathbb{Q}$ is a non-metrizable, zero-dimensional, compact, separable Hausdorff space. -/
theorem properties_of_splitSquare :
    ¬ TopologicalSpace.MetrizableSpace SplitSquare ∧ ZeroDimensionalSpace SplitSquare ∧
      CompactSpace SplitSquare ∧ TopologicalSpace.SeparableSpace SplitSquare ∧
      T2Space SplitSquare :=
  ⟨not_metrizableSpace, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! #### Continuity of strictly increasing coordinate maps on $\mathbb{Q}$ -/

/-- Apply strictly increasing maps $g_1, g_2 : [0, 1] \to [0, 1]$ to the coordinates of
`SplitSquare`, preserving the quadrant index (`g₁ × g₂ × id`). -/
def mapCoords (g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (p : SplitSquare) : SplitSquare :=
  homeomorphProd.symm
    (TrimmedSplitInterval.mapCoord g₁ hg₁ (homeomorphProd p).1,
     TrimmedSplitInterval.mapCoord g₂ hg₂ (homeomorphProd p).2)

/-- Definitional expansion of `SplitSquare.mapCoords`. -/
lemma mapCoords_def (g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (p : SplitSquare) :
    mapCoords g₁ g₂ hg₁ hg₂ p =
      homeomorphProd.symm
        (TrimmedSplitInterval.mapCoord g₁ hg₁ (homeomorphProd p).1,
         TrimmedSplitInterval.mapCoord g₂ hg₂ (homeomorphProd p).2) := (rfl)

@[simp, grind =] lemma x_mapCoords (g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (p : SplitSquare) :
    (mapCoords g₁ g₂ hg₁ hg₂ p).x = (g₁ p.xIcc : ℝ) := by
  simp only [mapCoords, homeomorphProd_symm_apply_x, TrimmedSplitInterval.x_mapCoord]
  have hx : (homeomorphProd p).1.xIcc = p.xIcc := Subtype.ext <| by
    rw [TrimmedSplitInterval.coe_xIcc, coe_xIcc, homeomorphProd_apply_fst_x]
  rw [hx]

@[simp, grind =] lemma y_mapCoords (g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (p : SplitSquare) :
    (mapCoords g₁ g₂ hg₁ hg₂ p).y = (g₂ p.yIcc : ℝ) := by
  simp only [mapCoords, homeomorphProd_symm_apply_y, TrimmedSplitInterval.x_mapCoord]
  have hy : (homeomorphProd p).2.xIcc = p.yIcc := Subtype.ext <| by
    rw [TrimmedSplitInterval.coe_xIcc, coe_yIcc, homeomorphProd_apply_snd_x]
  rw [hy]

@[simp, grind =] lemma sheet_mapCoords (g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (p : SplitSquare) :
    (mapCoords g₁ g₂ hg₁ hg₂ p).sheet = p.sheet := by
  simp only [mapCoords, homeomorphProd_symm_apply_sheet, TrimmedSplitInterval.sheet_mapCoord,
    homeomorphProd_apply_fst_sheet, homeomorphProd_apply_snd_sheet]
  rcases p.sheet_mem with h | h | h | h <;> simp [h]

/-- Pointwise identification of $h \circ (g_1 \times g_2 \times \mathrm{id})$ with
$((g_1 \times \mathrm{id}) \times (g_2 \times \mathrm{id})) \circ h$. -/
@[simp] theorem homeomorphProd_mapCoords_apply (g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (p : SplitSquare) :
    homeomorphProd (mapCoords g₁ g₂ hg₁ hg₂ p) =
      Prod.map (TrimmedSplitInterval.mapCoord g₁ hg₁) (TrimmedSplitInterval.mapCoord g₂ hg₂)
        (homeomorphProd p) := by
  rw [mapCoords, homeomorphProd.apply_symm_apply, Prod.map_apply]

/-- Functional conjugacy identity $h \circ (g_1 \times g_2 \times \mathrm{id}) =
((g_1 \times \mathrm{id}) \times (g_2 \times \mathrm{id})) \circ h$. -/
theorem homeomorphProd_comp_mapCoords (g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) :
    homeomorphProd ∘ mapCoords g₁ g₂ hg₁ hg₂ =
      Prod.map (TrimmedSplitInterval.mapCoord g₁ hg₁) (TrimmedSplitInterval.mapCoord g₂ hg₂) ∘
        homeomorphProd := by
  ext p : 1; exact homeomorphProd_mapCoords_apply g₁ g₂ hg₁ hg₂ p

/-- Preimage of a basic split rectangle $Q(a, b; c, d)$ under `mapCoords g₁ g₂` is a basic split
rectangle $Q(a', b'; c', d')$. -/
theorem preimage_mapCoords_basicQ {g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hg₁_mono : StrictMono g₁) (hg₁_cont : Continuous g₁)
    (hg₂_mono : StrictMono g₂) (hg₂_cont : Continuous g₂) {a b c d : ℝ} :
    ∃ a' b' c' d' : ℝ, 0 ≤ a' ∧ b' ≤ 1 ∧ 0 ≤ c' ∧ d' ≤ 1 ∧
      mapCoords g₁ g₂ hg₁_mono hg₂_mono ⁻¹' basicQ a b c d = basicQ a' b' c' d' := by
  obtain ⟨a', b', ha', hb', h1⟩ :=
    TrimmedSplitInterval.preimage_mapCoord_basicI hg₁_mono hg₁_cont (a := a) (b := b)
  obtain ⟨c', d', hc', hd', h2⟩ :=
    TrimmedSplitInterval.preimage_mapCoord_basicI hg₂_mono hg₂_cont (a := c) (b := d)
  refine ⟨a', b', c', d', ha', hb', hc', hd', ?_⟩
  rw [← preimage_homeomorphProd_basicI_prod a b c d,
    ← preimage_homeomorphProd_basicI_prod a' b' c' d']
  ext p
  change (homeomorphProd (mapCoords g₁ g₂ hg₁_mono hg₂_mono p)).1 ∈
        TrimmedSplitInterval.basicI a b ∧
      (homeomorphProd (mapCoords g₁ g₂ hg₁_mono hg₂_mono p)).2 ∈
        TrimmedSplitInterval.basicI c d ↔
      (homeomorphProd p).1 ∈ TrimmedSplitInterval.basicI a' b' ∧
      (homeomorphProd p).2 ∈ TrimmedSplitInterval.basicI c' d'
  rw [homeomorphProd_mapCoords_apply, Prod.map_apply]
  exact and_congr (Set.ext_iff.mp h1 (homeomorphProd p).1)
    (Set.ext_iff.mp h2 (homeomorphProd p).2)

/-- For strictly increasing continuous maps $g_1, g_2 : [0, 1] \to [0, 1]$, the coordinate map
$g_1 \times g_2 \times \mathrm{id} : \mathbb{Q} \to \mathbb{Q}$ is continuous. -/
theorem continuous_mapCoords {g₁ g₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hg₁_mono : StrictMono g₁) (hg₁_cont : Continuous g₁)
    (hg₂_mono : StrictMono g₂) (hg₂_cont : Continuous g₂) :
    Continuous (mapCoords g₁ g₂ hg₁_mono hg₂_mono) := by
  have hcomp : mapCoords g₁ g₂ hg₁_mono hg₂_mono =
      homeomorphProd.symm ∘
        Prod.map (TrimmedSplitInterval.mapCoord g₁ hg₁_mono)
          (TrimmedSplitInterval.mapCoord g₂ hg₂_mono) ∘
        homeomorphProd := by ext p : 1; simp [mapCoords, Prod.map]
  rw [hcomp]
  exact homeomorphProd.symm.continuous.comp
    (((TrimmedSplitInterval.continuous_mapCoord hg₁_mono hg₁_cont).prodMap
      (TrimmedSplitInterval.continuous_mapCoord hg₂_mono hg₂_cont)).comp
      homeomorphProd.continuous)

end SplitSquare

end Papers.arxiv_2208_14253
