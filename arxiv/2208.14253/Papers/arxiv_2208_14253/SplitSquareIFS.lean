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

public import PaperLib.Dynamics.IteratedFunctionSystem.StrictAttractor
public import Papers.arxiv_2208_14253.SplitSquare

import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Iterated Function Systems on the Split Interval $\mathbb{I}$ and Split Square $\mathbb{Q}$

This module formalizes Section 3 of Krzysztof Leśniak and Magdalena Nowak, *Split square and split
carpet as examples of non-metrizable IFS attractors* (`arXiv:2208.14253`), inside
`namespace Papers.arxiv_2208_14253`.

We establish that $[0, 1]$ is a strict Vietoris attractor with full basin of the dyadic
contraction IFS $\mathcal{G} = ([0, 1]; g_0, g_1)$ with $g_i(x) = (x + i)/2$ (and likewise on
$\mathbb{R}$ and $[0, 1]^2 \subseteq \mathbb{R}^2$), prove that the trimmed split interval
$\mathbb{I}$ is a strict attractor with full basin of
$\mathcal{F} = (\mathbb{I}; f_0, f_1)$, $f_i(x, t) = ((x + i)/2, t)$, formalize the product strict
attractor basin lemma, and deduce that $\mathbb{Q}$ is a strict attractor (with full basin) of
$f_{ij}(x, y, t) = ((x + i)/2, (y + j)/2, t)$ for $i, j \in \{0, 1\}$.

## Main declarations

- `Papers.arxiv_2208_14253.gReal`,
  `Papers.arxiv_2208_14253.isStrictAttractorFullBasin_gReal`,
  `Papers.arxiv_2208_14253.gIcc`,
  `Papers.arxiv_2208_14253.isStrictAttractorFullBasin_gIcc`,
  `Papers.arxiv_2208_14253.squareRealIFS`,
  `Papers.arxiv_2208_14253.isStrictAttractorFullBasin_squareRealIFS`:
  dyadic strict attractors $[0, 1]$ on $\mathbb{R}$ and $[0, 1]$, and $[0, 1]^2$ on $\mathbb{R}^2$.
- `Papers.arxiv_2208_14253.intervalIFS`,
  `Papers.arxiv_2208_14253.continuous_intervalIFS`,
  `Papers.arxiv_2208_14253.isStrictAttractorFullBasin_intervalIFS`:
  strict attractor with full basin $\mathbb{I}$ for $(\mathbb{I}; f_0, f_1)$.
- `Papers.arxiv_2208_14253.prodIFS_isStrictAttractor`:
  product of strict attractors on Hausdorff spaces with basin containment $U_1 \times U_2$.
- `Papers.arxiv_2208_14253.splitSquareIFS`,
  `Papers.arxiv_2208_14253.continuous_splitSquareIFS`,
  `Papers.arxiv_2208_14253.isStrictAttractorFullBasin_splitSquare`,
  `Papers.arxiv_2208_14253.isStrictAttractor_splitSquare`:
  main theorem showing that $\mathbb{Q}$ is a strict attractor (with full basin) of
  $(\mathbb{Q}; f_{ij} : i, j \in \{0, 1\})$.

## Source correspondence

- `NonmetrizIFS-Quadrat_ver22_arxive.tex` Section 3:
  - lines 488–504, , : `gReal`, `unitIntervalCompacts`,
    `isStrictAttractorFullBasin_gReal`, `gIcc`, `isStrictAttractorFullBasin_gIcc`,
    `squareRealIFS`, `isStrictAttractorFullBasin_squareRealIFS`;
  - : `intervalIFS`, `continuous_intervalIFS`,
    `mem_iterate_intervalIFS_singleton`, `exists_mem_iterate_intervalIFS_singleton`,
    `isStrictAttractorFullBasin_intervalIFS`;
  - : `prodIFS_isStrictAttractor`;
  - Section 3 Theorem (lines 610–631): `splitSquareIFS`, `continuous_splitSquareIFS`,
    `homeomorphProd_splitSquareIFS`, `isStrictAttractorFullBasin_splitSquare`,
    `isStrictAttractor_splitSquare`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14253

open Dynamics Filter Set TopologicalSpace
open scoped Topology

/-! #### Dyadic IFSs on $\mathbb{R}$, $[0, 1]$, and $\mathbb{R}^2$ -/

/-- Dyadic contraction map $g_i(x) = (x + i) / 2$ on $\mathbb{R}$ for $i \in \{0, 1\}$. -/
noncomputable def gReal (i : Fin 2) (x : ℝ) : ℝ := (x + ((i : ℕ) : ℝ)) / 2

lemma gReal_def (i : Fin 2) (x : ℝ) : gReal i x = (x + ((i : ℕ) : ℝ)) / 2 := (rfl)

@[simp, grind =] lemma gReal_apply (i : Fin 2) (x : ℝ) :
    gReal i x = (x + ((i : ℕ) : ℝ)) / 2 := (rfl)

/-- Each branch `gReal i` is a contracting similarity of ratio $1/2$ on $\mathbb{R}$. -/
theorem isContractingSimilarity_gReal (i : Fin 2) :
    IsContractingSimilarity (1 / 2) (gReal i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [gReal_apply, Real.dist_eq]
  have hsub : (x + ((i : ℕ) : ℝ)) / 2 - (y + ((i : ℕ) : ℝ)) / 2 = (1 / 2 : ℝ) * (x - y) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

/-- `gReal` is a hyperbolic IFS on $\mathbb{R}$ with contraction factor $1/2$. -/
theorem isHyperbolicIFSWith_gReal : IsHyperbolicIFSWith (1 / 2) gReal := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(isContractingSimilarity_gReal i).dist_eq x y]; push_cast; exact le_rfl

/-- `gReal` is a hyperbolic IFS on $\mathbb{R}$. -/
theorem isHyperbolicIFS_gReal : IsHyperbolicIFS gReal :=
  isHyperbolicIFSWith_gReal.isHyperbolicIFS

/-- The unit interval $[0, 1]$ as a nonempty compact subset of $\mathbb{R}$. -/
def unitIntervalCompacts : NonemptyCompacts ℝ where
  carrier := Set.Icc (0 : ℝ) 1
  isCompact' := isCompact_Icc
  nonempty' := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

@[simp, grind =] lemma coe_unitIntervalCompacts :
    (unitIntervalCompacts : Set ℝ) = Set.Icc (0 : ℝ) 1 := (rfl)

lemma gReal_mem_Icc {i : Fin 2} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gReal i x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [gReal_apply, Set.mem_Icc]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] <;>
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma iUnion_image_gReal_Icc :
    (⋃ i : Fin 2, gReal i '' (unitIntervalCompacts : Set ℝ)) =
      (unitIntervalCompacts : Set ℝ) := by
  ext y; simp only [coe_unitIntervalCompacts, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨i, x, hx, rfl⟩; exact gReal_mem_Icc hx
  · by_cases hyhalf : y ≤ 1 / 2
    · refine ⟨0, 2 * y, ⟨by linarith [hy.1], by linarith⟩, ?_⟩
      simp only [gReal_apply, Fin.val_zero, Nat.cast_zero]; ring
    · refine ⟨1, 2 * y - 1, ⟨by linarith, by linarith [hy.2]⟩, ?_⟩
      simp only [gReal_apply, Fin.val_one, Nat.cast_one]; ring

/-- $[0, 1]$ is a strict attractor with full basin of $(\mathbb{R}; g_0, g_1)$ where
$g_i(x) = (x + i) / 2$. -/
theorem isStrictAttractorFullBasin_gReal :
    IsStrictAttractorFullBasin gReal isHyperbolicIFS_gReal.continuous unitIntervalCompacts :=
  isStrictAttractorFullBasin_of_isHyperbolicIFS_of_iUnion_image_eq isHyperbolicIFS_gReal
    iUnion_image_gReal_Icc

/-- Restriction of $g_i(x) = (x + i) / 2$ to the closed unit interval $[0, 1]$. -/
noncomputable def gIcc (i : Fin 2) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨gReal i x, gReal_mem_Icc x.2⟩

lemma gIcc_def (i : Fin 2) (x : Set.Icc (0 : ℝ) 1) :
    gIcc i x = ⟨gReal i x, gReal_mem_Icc x.2⟩ := (rfl)

@[simp, grind =] lemma coe_gIcc (i : Fin 2) (x : Set.Icc (0 : ℝ) 1) :
    (gIcc i x : ℝ) = ((x : ℝ) + ((i : ℕ) : ℝ)) / 2 := (rfl)

/-- Each branch `gIcc i` is strictly increasing on $[0, 1]$. -/
theorem strictMono_gIcc (i : Fin 2) : StrictMono (gIcc i) := fun _ _ h ↦ by
  rw [← Subtype.coe_lt_coe, coe_gIcc, coe_gIcc]
  linarith [Subtype.coe_lt_coe.mpr h]

/-- Each branch `gIcc i` is continuous on $[0, 1]$. -/
theorem continuous_gIcc (i : Fin 2) : Continuous (gIcc i) :=
  Continuous.subtype_mk (((continuous_subtype_val.add continuous_const).div_const 2)) _

private theorem isContractingSimilarity_gIcc (i : Fin 2) :
    IsContractingSimilarity (1 / 2) (gIcc i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_gIcc, coe_gIcc]
  exact (isContractingSimilarity_gReal i).dist_eq x y

private theorem iUnion_image_gIcc_univ :
    (⋃ i : Fin 2, gIcc i '' ((⊤ : NonemptyCompacts (Set.Icc (0 : ℝ) 1)) : Set _)) =
      ((⊤ : NonemptyCompacts (Set.Icc (0 : ℝ) 1)) : Set _) := by
  ext y
  simp only [NonemptyCompacts.coe_top, Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hy := y.2
  have hex := (Set.ext_iff.mp iUnion_image_gReal_Icc (y : ℝ)).mpr hy
  simp only [coe_unitIntervalCompacts, Set.mem_iUnion, Set.mem_image] at hex
  rcases hex with ⟨i, x, hx, hxy⟩
  exact ⟨i, ⟨x, hx⟩, Subtype.ext hxy⟩

/-- $[0, 1]$ is a strict attractor with full basin of $\mathcal{G} = ([0, 1]; g_0, g_1)$. -/
theorem isStrictAttractorFullBasin_gIcc :
    IsStrictAttractorFullBasin gIcc continuous_gIcc ⊤ := by
  let _ : CompleteSpace (Set.Icc (0 : ℝ) 1) :=
    completeSpace_coe_iff_isComplete.mpr isClosed_Icc.isComplete
  have hhyp : IsHyperbolicIFS gIcc := isHyperbolicIFS_of_isContractingSimilarity
    isContractingSimilarity_gIcc
  exact isStrictAttractorFullBasin_of_isHyperbolicIFS_of_iUnion_image_eq hhyp
    iUnion_image_gIcc_univ

/-- Product dyadic IFS $(\mathbb{R}^2; g_i \times g_j : i, j \in \{0, 1\})$ on $\mathbb{R}^2$. -/
noncomputable def squareRealIFS : Fin 2 × Fin 2 → ℝ × ℝ → ℝ × ℝ :=
  prodIFS gReal gReal

lemma squareRealIFS_def : squareRealIFS = prodIFS gReal gReal := (rfl)

@[simp, grind =] lemma squareRealIFS_apply (p : Fin 2 × Fin 2) (x : ℝ × ℝ) :
    squareRealIFS p x = (gReal p.1 x.1, gReal p.2 x.2) := (rfl)

/-- Continuity of all branches of `squareRealIFS`. -/
theorem continuous_squareRealIFS : ∀ p : Fin 2 × Fin 2, Continuous (squareRealIFS p) :=
  continuous_prodIFS isHyperbolicIFS_gReal.continuous isHyperbolicIFS_gReal.continuous

/-- $[0, 1]^2$ is a strict attractor with full basin of `squareRealIFS` on $\mathbb{R}^2$. -/
theorem isStrictAttractorFullBasin_squareRealIFS :
    IsStrictAttractorFullBasin squareRealIFS continuous_squareRealIFS
      (unitIntervalCompacts ×ˢ unitIntervalCompacts) :=
  isStrictAttractorFullBasin_gReal.prod isStrictAttractorFullBasin_gReal

/-! #### IFS on the trimmed split interval $\mathbb{I}$ -/

/-- Dyadic IFS $(\mathbb{I}; f_0, f_1)$ on the trimmed split interval, defined by
$f_i(x, t) = ((x + i)/2, t)$. -/
noncomputable def intervalIFS (i : Fin 2) : TrimmedSplitInterval → TrimmedSplitInterval :=
  TrimmedSplitInterval.mapCoord (gIcc i) (strictMono_gIcc i)

lemma intervalIFS_def (i : Fin 2) :
    intervalIFS i = TrimmedSplitInterval.mapCoord (gIcc i) (strictMono_gIcc i) := (rfl)

@[simp, grind =] lemma x_intervalIFS (i : Fin 2) (p : TrimmedSplitInterval) :
    (intervalIFS i p).x = (p.x + ((i : ℕ) : ℝ)) / 2 := by
  simp [intervalIFS]

@[simp, grind =] lemma xIcc_intervalIFS (i : Fin 2) (p : TrimmedSplitInterval) :
    (intervalIFS i p).xIcc = gIcc i p.xIcc := by
  ext; simp [intervalIFS]

@[simp, grind =] lemma sheet_intervalIFS (i : Fin 2) (p : TrimmedSplitInterval) :
    (intervalIFS i p).sheet = p.sheet := by
  simp [intervalIFS]

/-- Continuity of each branch of `intervalIFS` on `TrimmedSplitInterval`. -/
theorem continuous_intervalIFS (i : Fin 2) : Continuous (intervalIFS i) :=
  TrimmedSplitInterval.continuous_mapCoord (strictMono_gIcc i) (continuous_gIcc i)

/-- Forward inclusion $F^n(\{p\}) \subseteq G^n(\{p.x\}) \times \{p.\mathrm{sheet}\}$. -/
theorem mem_iterate_intervalIFS_singleton (p : TrimmedSplitInterval) (n : ℕ)
    {q : TrimmedSplitInterval}
    (hq : q ∈ ((hutchinsonOp intervalIFS continuous_intervalIFS)^[n] {p} :
      Set TrimmedSplitInterval)) :
    q.xIcc ∈ ((hutchinsonOp gIcc continuous_gIcc)^[n] {p.xIcc} : Set (Set.Icc (0 : ℝ) 1)) ∧
      q.sheet = p.sheet := by
  induction n generalizing q with
  | zero =>
    rw [Function.iterate_zero_apply] at hq ⊢
    obtain rfl : q = p := by simpa using hq
    exact ⟨by simp, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hq ⊢
    rw [SetLike.mem_coe, mem_hutchinsonOp] at hq
    obtain ⟨i, q', hq', rfl⟩ := hq
    obtain ⟨hx', hs'⟩ := ih hq'
    refine ⟨?_, (sheet_intervalIFS i q').trans hs'⟩
    rw [SetLike.mem_coe, mem_hutchinsonOp]
    exact ⟨i, q'.xIcc, hx', (xIcc_intervalIFS i q').symm⟩

/-- Reverse lifting $G^n(\{p.x\}) \times \{p.\mathrm{sheet}\} \subseteq F^n(\{p\})$. -/
theorem exists_mem_iterate_intervalIFS_singleton (p : TrimmedSplitInterval) (n : ℕ) :
    ∀ y ∈ ((hutchinsonOp gIcc continuous_gIcc)^[n] {p.xIcc} : Set (Set.Icc (0 : ℝ) 1)),
      ∃ q ∈ ((hutchinsonOp intervalIFS continuous_intervalIFS)^[n] {p} :
        Set TrimmedSplitInterval), q.xIcc = y ∧ q.sheet = p.sheet := by
  induction n with
  | zero =>
    intro y hy
    rw [Function.iterate_zero_apply] at hy ⊢
    obtain rfl : y = p.xIcc := by simpa using hy
    exact ⟨p, by simp, rfl, rfl⟩
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply', SetLike.mem_coe, mem_hutchinsonOp] at hy
    obtain ⟨i, y', hy', rfl⟩ := hy
    obtain ⟨q', hq', rfl, hs'⟩ := ih y' hy'
    refine ⟨intervalIFS i q', ?_, xIcc_intervalIFS i q', (sheet_intervalIFS i q').trans hs'⟩
    rw [Function.iterate_succ_apply', SetLike.mem_coe, mem_hutchinsonOp]
    exact ⟨i, q', hq', rfl⟩

private theorem tendstoLowerVietoris_intervalIFS_singleton (p : TrimmedSplitInterval) :
    NonemptyCompacts.TendstoLowerVietoris
      (fun n ↦ (hutchinsonOp intervalIFS continuous_intervalIFS)^[n] {p}) atTop ⊤ := by
  refine NonemptyCompacts.tendstoLowerVietoris_of_isTopologicalBasis
    TrimmedSplitInterval.isTopologicalBasis_basicI ?_
  rintro _ ⟨a, b, ha, hab, hb, rfl⟩ -
  let U : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo a b
  have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hmid : (a + b) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hU_ne : (((⊤ : NonemptyCompacts (Set.Icc (0 : ℝ) 1)) : Set _) ∩ U).Nonempty :=
    ⟨⟨(a + b) / 2, hmid⟩, trivial, by simp [U]; constructor <;> linarith⟩
  have hlow := (NonemptyCompacts.tendsto_iff_upper_and_lower.mp
    (isStrictAttractorFullBasin_gIcc {p.xIcc})).2 U hU_open hU_ne
  refine hlow.mono fun n ⟨y, hyG, hyU⟩ ↦ ?_
  obtain ⟨q, hqF, hqx, -⟩ := exists_mem_iterate_intervalIFS_singleton p n y hyG
  have hqx_Ioo : q.x ∈ Set.Ioo a b := by
    rw [← q.coe_xIcc, hqx]
    exact hyU
  refine ⟨q, hqF, TrimmedSplitInterval.mem_basicI_iff.mpr ?_⟩
  rcases q.sheet_eq_zero_or_one with hs | hs
  · exact Or.inl ⟨Set.Ioo_subset_Ioc_self hqx_Ioo, hs⟩
  · exact Or.inr ⟨Set.Ioo_subset_Ico_self hqx_Ioo, hs⟩

/-- The trimmed split interval $\mathbb{I}$ is a strict attractor with full basin of
$\mathcal{F} = (\mathbb{I}; f_0, f_1)$, where $f_i(x, t) = ((x + i) / 2, t)$. -/
theorem isStrictAttractorFullBasin_intervalIFS :
    IsStrictAttractorFullBasin intervalIFS continuous_intervalIFS ⊤ := by
  intro K
  obtain ⟨p, hpK⟩ := K.nonempty
  have hLK : ∀ n : ℕ,
      (hutchinsonOp intervalIFS continuous_intervalIFS)^[n] {p} ≤
        (hutchinsonOp intervalIFS continuous_intervalIFS)^[n] K := fun n ↦
    iterate_hutchinsonOp_mono intervalIFS continuous_intervalIFS n
      (NonemptyCompacts.singleton_le_iff.mpr hpK)
  have hKM : ∀ n : ℕ,
      (hutchinsonOp intervalIFS continuous_intervalIFS)^[n] K ≤
        (⊤ : NonemptyCompacts TrimmedSplitInterval) := fun _ ↦ le_top
  exact NonemptyCompacts.tendsto_of_eventually_le (Eventually.of_forall hLK)
    (Eventually.of_forall hKM) (tendstoLowerVietoris_intervalIFS_singleton p)
    (NonemptyCompacts.tendstoUpperVietoris_top _ _)

/-! #### Product IFS lemma and strict attractor theorem for $\mathbb{Q}$ -/

/-- Product of strict attractors on topological spaces: if $A_1 \in \mathcal{K}(X_1)$ and
$A_2 \in \mathcal{K}(X_2)$ are strict attractors of $w_1$ and $w_2$ with basins $U_1$ and $U_2$,
then $A_1 \times A_2$ is a strict attractor of `prodIFS w₁ w₂` whose basin contains
$U_1 \times U_2$. -/
theorem prodIFS_isStrictAttractor {ι₁ ι₂ X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    [Finite ι₁] [Nonempty ι₁] [Finite ι₂] [Nonempty ι₂]
    {w₁ : ι₁ → X₁ → X₁} {hw₁ : ∀ i : ι₁, Continuous (w₁ i)} {A₁ : NonemptyCompacts X₁}
    {w₂ : ι₂ → X₂ → X₂} {hw₂ : ∀ j : ι₂, Continuous (w₂ j)} {A₂ : NonemptyCompacts X₂}
    (h₁ : IsStrictAttractor w₁ hw₁ A₁) (h₂ : IsStrictAttractor w₂ hw₂ A₂) :
    IsStrictAttractor (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) (A₁ ×ˢ A₂) ∧
      strictAttractorBasin w₁ hw₁ A₁ ×ˢ strictAttractorBasin w₂ hw₂ A₂ ⊆
        strictAttractorBasin (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) (A₁ ×ˢ A₂) :=
  ⟨h₁.prod h₂, prod_strictAttractorBasin_subset A₁ A₂⟩

/-- On Hausdorff spaces $X_1$ and $X_2$, the product of the maximal basins of strict attractors
$A_1$ and $A_2$ is an attracting open neighborhood of $A_1 \times A_2$ for `prodIFS w₁ w₂`. -/
theorem prodIFS_isStrictAttractorOn_basin {ι₁ ι₂ X₁ X₂ : Type*}
    [TopologicalSpace X₁] [T2Space X₁] [TopologicalSpace X₂] [T2Space X₂]
    [Finite ι₁] [Nonempty ι₁] [Finite ι₂] [Nonempty ι₂]
    {w₁ : ι₁ → X₁ → X₁} {hw₁ : ∀ i : ι₁, Continuous (w₁ i)} {A₁ : NonemptyCompacts X₁}
    {w₂ : ι₂ → X₂ → X₂} {hw₂ : ∀ j : ι₂, Continuous (w₂ j)} {A₂ : NonemptyCompacts X₂}
    (h₁ : IsStrictAttractor w₁ hw₁ A₁) (h₂ : IsStrictAttractor w₂ hw₂ A₂) :
    IsStrictAttractorOn (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂)
      (strictAttractorBasin w₁ hw₁ A₁ ×ˢ strictAttractorBasin w₂ hw₂ A₂) (A₁ ×ˢ A₂) :=
  h₁.isStrictAttractorOn_prod_basin h₂

/-- The four-map IFS $(\mathbb{Q}; f_{ij} : i, j \in \{0, 1\})$ on the split square $\mathbb{Q}$,
defined by $f_{ij}(x, y, t) = ((x + i) / 2, (y + j) / 2, t)$. -/
noncomputable def splitSquareIFS (ij : Fin 2 × Fin 2) : SplitSquare → SplitSquare :=
  SplitSquare.mapCoords (gIcc ij.1) (gIcc ij.2) (strictMono_gIcc ij.1) (strictMono_gIcc ij.2)

lemma splitSquareIFS_def (ij : Fin 2 × Fin 2) :
    splitSquareIFS ij =
      SplitSquare.mapCoords (gIcc ij.1) (gIcc ij.2)
        (strictMono_gIcc ij.1) (strictMono_gIcc ij.2) := (rfl)

@[simp, grind =] lemma x_splitSquareIFS (ij : Fin 2 × Fin 2) (p : SplitSquare) :
    (splitSquareIFS ij p).x = (p.x + ((ij.1 : ℕ) : ℝ)) / 2 := by
  simp [splitSquareIFS]

@[simp, grind =] lemma y_splitSquareIFS (ij : Fin 2 × Fin 2) (p : SplitSquare) :
    (splitSquareIFS ij p).y = (p.y + ((ij.2 : ℕ) : ℝ)) / 2 := by
  simp [splitSquareIFS]

@[simp, grind =] lemma sheet_splitSquareIFS (ij : Fin 2 × Fin 2) (p : SplitSquare) :
    (splitSquareIFS ij p).sheet = p.sheet := by
  simp [splitSquareIFS]

/-- Continuity of each branch of `splitSquareIFS` on `SplitSquare`. -/
theorem continuous_splitSquareIFS (ij : Fin 2 × Fin 2) : Continuous (splitSquareIFS ij) :=
  SplitSquare.continuous_mapCoords (strictMono_gIcc ij.1) (continuous_gIcc ij.1)
    (strictMono_gIcc ij.2) (continuous_gIcc ij.2)

/-- Conjugacy relation identifying `splitSquareIFS` with `prodIFS intervalIFS intervalIFS`
via `SplitSquare.homeomorphProd`. -/
theorem homeomorphProd_splitSquareIFS (ij : Fin 2 × Fin 2) (p : SplitSquare) :
    SplitSquare.homeomorphProd (splitSquareIFS ij p) =
      prodIFS intervalIFS intervalIFS ij (SplitSquare.homeomorphProd p) := by
  rw [splitSquareIFS, SplitSquare.homeomorphProd_mapCoords_apply, Prod.map_apply,
    prodIFS_apply, intervalIFS, intervalIFS]

/-- The split square $\mathbb{Q}$ is a strict attractor with full basin of
$(\mathbb{Q}; f_{ij} : i, j \in \{0, 1\})$, $f_{ij}(x, y, t) = ((x + i)/2, (y + j)/2, t)$. -/
theorem isStrictAttractorFullBasin_splitSquare :
    IsStrictAttractorFullBasin splitSquareIFS continuous_splitSquareIFS ⊤ := by
  have hprod : IsStrictAttractorFullBasin (prodIFS intervalIFS intervalIFS)
      (continuous_prodIFS continuous_intervalIFS continuous_intervalIFS)
      ((⊤ : NonemptyCompacts TrimmedSplitInterval) ×ˢ
        (⊤ : NonemptyCompacts TrimmedSplitInterval)) :=
    isStrictAttractorFullBasin_intervalIFS.prod isStrictAttractorFullBasin_intervalIFS
  have htop_prod :
      ((⊤ : NonemptyCompacts TrimmedSplitInterval) ×ˢ
        (⊤ : NonemptyCompacts TrimmedSplitInterval)) = ⊤ := by
    apply NonemptyCompacts.ext; simp
  have hconj : ∀ (ij : Fin 2 × Fin 2) (q : TrimmedSplitInterval × TrimmedSplitInterval),
      SplitSquare.homeomorphProd.symm (prodIFS intervalIFS intervalIFS ij q) =
        splitSquareIFS ij (SplitSquare.homeomorphProd.symm q) := fun ij q ↦ by
    apply SplitSquare.homeomorphProd.injective
    rw [SplitSquare.homeomorphProd.apply_symm_apply, homeomorphProd_splitSquareIFS,
      SplitSquare.homeomorphProd.apply_symm_apply]
  have hmap : IsStrictAttractorFullBasin splitSquareIFS continuous_splitSquareIFS
      ((⊤ : NonemptyCompacts (TrimmedSplitInterval × TrimmedSplitInterval)).map
        SplitSquare.homeomorphProd.symm SplitSquare.homeomorphProd.symm.continuous) :=
    (htop_prod ▸ hprod).map_homeomorph (wY := splitSquareIFS) (hwY := continuous_splitSquareIFS)
      SplitSquare.homeomorphProd.symm hconj
  have htop_symm :
      (⊤ : NonemptyCompacts (TrimmedSplitInterval × TrimmedSplitInterval)).map
          SplitSquare.homeomorphProd.symm SplitSquare.homeomorphProd.symm.continuous = ⊤ := by
    apply NonemptyCompacts.ext
    simp [Set.image_univ, SplitSquare.homeomorphProd.symm.surjective.range_eq]
  exact htop_symm ▸ hmap

/-- The split square $\mathbb{Q}$ is a strict attractor of
$(\mathbb{Q}; f_{ij} : i, j \in \{0, 1\})$, $f_{ij}(x, y, t) = ((x + i)/2, (y + j)/2, t)$. -/
theorem isStrictAttractor_splitSquare :
    IsStrictAttractor splitSquareIFS continuous_splitSquareIFS ⊤ :=
  isStrictAttractorFullBasin_splitSquare.isStrictAttractor

end Papers.arxiv_2208_14253
