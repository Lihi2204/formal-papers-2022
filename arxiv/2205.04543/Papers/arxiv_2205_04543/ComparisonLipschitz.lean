module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Piotr Kasprzak, Piotr
   Maćkowiak, "Compactness in Lipschitz spaces and around", arXiv:2205.04543,
   https://arxiv.org/abs/2205.04543, DOI: https://doi.org/10.4064/sm221020-16-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Monotone

/-!
# Comparison Functions, Generalized Lipschitz Spaces, and de Leeuw's Map

This module formalizes concave comparison functions, generalized $\varphi$-Lipschitz function
spaces on arbitrary metric spaces, and de Leeuw's difference-quotient map in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2205_04543.OffDiag`, `Papers.arxiv_2205_04543.ComparisonFunction`,
  `Papers.arxiv_2205_04543.rpowComparison`, `Papers.arxiv_2205_04543.idComparison`,
  `Papers.arxiv_2205_04543.logOneAddComparison`, `Papers.arxiv_2205_04543.ComparisonMetric`.
* `Papers.arxiv_2205_04543.eLipSeminorm`, `Papers.arxiv_2205_04543.IsPhiLipschitz`,
  `Papers.arxiv_2205_04543.lipSeminorm`.
* `Papers.arxiv_2205_04543.LipSpace`, `Papers.arxiv_2205_04543.BLipSpace`,
  `Papers.arxiv_2205_04543.LipZeroSpace`, `Papers.arxiv_2205_04543.lipZeroSubmodule`,
  `Papers.arxiv_2205_04543.lipQuotientLipZeroLIE`.
* `Papers.arxiv_2205_04543.deLeeuwFun`, `Papers.arxiv_2205_04543.deLeeuwBCF`,
  `Papers.arxiv_2205_04543.deLeeuwMap`, `Papers.arxiv_2205_04543.lipToProd`,
  `Papers.arxiv_2205_04543.blipToProd`.

## Source correspondence

* Section 5, Notation ($\tilde{X}$, lines 428–430): `OffDiag`, `OffDiag.dist_def`,
  `OffDiag.nndist_def`.
* Section 5.1, Comparison function & Lemma 21 (`\label{lem:comparision_function}`, lines 432–448):
  `ComparisonFunction`, `ComparisonFunction.continuous`, `ComparisonFunction.antitoneOn_div_id`,
  `ComparisonFunction.div_le_div_of_le`, `ComparisonFunction.apply_add_le`,
  `ComparisonFunction.monotone`, `ComparisonFunction.apply_pos`,
  `ComparisonFunction.tendsto_div_nhdsGT_zero`,
  `ComparisonFunction.tendsto_ennreal_div_nhdsGT_zero`, `rpowComparison`, `idComparison`,
  `logOneAddComparison`, `ComparisonMetric`.
* Section 5.2, Lipschitz spaces (lines 451–470): `eLipSeminorm`, `IsPhiLipschitz`, `lipSeminorm`,
  `LipSpace`, `LipSpace.changeBasepointCLE`, `LipSpace.comparisonMetricLIE`, `BLipSpace`,
  `BLipSpace.toLipSpaceCLM`, `BLipSpace.equivLipSpaceCLE`, `BLipSpace.equivLipSpaceOfCompactCLE`,
  `lipZeroSubmodule`, `LipZeroSpace`, `LipZeroSpace.toLipSpaceLIE`, `lipQuotientLipZeroLIE`.
* Section 5.3, De Leeuw's map & Section 5.5 embeddings (lines 471–477, 505, 543): `deLeeuwFun`,
  `deLeeuwBCF`, `deLeeuwMap`, `deLeeuwMap_eq_iff`, `lipToProd`, `isometry_lipToProd`, `blipToProd`,
  `isometry_blipToProd`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2205_04543

/-! ### Off-diagonal metric space $\tilde{X}$ -/

/-- The off-diagonal subset $\tilde{X} = \{(x, y) \in X \times X \mid x \neq y\}$ of a type $X$,
inheriting the product (maximum) metric when $X$ is a metric space. -/
abbrev OffDiag (X : Type*) : Type _ := {p : X × X // p.1 ≠ p.2}

namespace OffDiag
theorem fst_ne_snd {X : Type*} (p : OffDiag X) : p.1.1 ≠ p.1.2 := p.2
/-- Explicit formula for the maximum metric on `OffDiag X` inherited from `X × X`. -/
theorem dist_def {X : Type*} [MetricSpace X] (p q : OffDiag X) :
    dist p q = max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) := rfl
/-- Explicit formula for the non-negative maximum distance on `OffDiag X`. -/
theorem nndist_def {X : Type*} [MetricSpace X] (p q : OffDiag X) :
    nndist p q = max (nndist p.1.1 q.1.1) (nndist p.1.2 q.1.2) := rfl
theorem dist_fst_snd_pos {X : Type*} [MetricSpace X] (p : OffDiag X) :
    0 < dist p.1.1 p.1.2 := dist_pos.mpr p.2
theorem nndist_fst_snd_pos {X : Type*} [MetricSpace X] (p : OffDiag X) :
    0 < nndist p.1.1 p.1.2 := by exact_mod_cast dist_pos.mpr p.2
theorem isOpen_setOf_ne {X : Type*} [MetricSpace X] :
    IsOpen {p : X × X | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
end OffDiag

/-! ### Concave comparison functions and their properties -/

/-- A comparison function $\varphi \colon [0, +\infty) \to \mathbb{R}$: a non-identically-zero,
non-negative, concave map on $[0, +\infty)$ vanishing at $0$ and continuous at $0$. -/
@[ext] structure ComparisonFunction where
  /-- Underlying map `[0, +∞) → ℝ` of a comparison function. -/
  toFun : ℝ≥0 → ℝ
  /-- A comparison function vanishes at `0`. -/
  map_zero' : toFun 0 = 0
  /-- A comparison function takes non-negative values on `[0, +∞)`. -/
  nonneg' : ∀ t : ℝ≥0, 0 ≤ toFun t
  /-- A comparison function is concave on `[0, +∞)`. -/
  concaveOn' : ConcaveOn ℝ≥0 Set.univ toFun
  /-- A comparison function is right-continuous at `0` (continuous at `0` in `ℝ≥0`). -/
  continuousAt_zero' : ContinuousAt toFun 0
  /-- A comparison function is not identically zero on `[0, +∞)`. -/
  exists_ne_zero' : ∃ t : ℝ≥0, toFun t ≠ 0

instance instFunLikeComparisonFunction : FunLike ComparisonFunction ℝ≥0 ℝ where
  coe := ComparisonFunction.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Concavity of `f : ℝ≥0 → ℝ` on `Set.univ` over `ℝ≥0` is equivalent to concavity of its
extension `x ↦ f (Real.toNNReal x)` on `[0, +∞)` over `ℝ`. -/
theorem concaveOn_univ_nnreal_iff_concaveOn_Ici (f : ℝ≥0 → ℝ) :
    ConcaveOn ℝ≥0 Set.univ f ↔ ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ f (Real.toNNReal x)) := by
  refine ⟨fun hf ↦ ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩,
    fun hf ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
  · have hcomb : Real.toNNReal (a • x + b • y) =
        Real.toNNReal a • Real.toNNReal x + Real.toNNReal b • Real.toNNReal y := by
      ext; simp only [smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal x hx,
        Real.coe_toNNReal y hy, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb]
      exact Real.coe_toNNReal _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
    have hab' : Real.toNNReal a + Real.toNNReal b = 1 := by
      ext; simp [Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, hab]
    have hle := hf.2 (Set.mem_univ (Real.toNNReal x)) (Set.mem_univ (Real.toNNReal y))
      zero_le zero_le hab'
    dsimp only; rw [hcomb]
    simpa [NNReal.smul_def, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb] using hle
  · have hle := hf.2 x.coe_nonneg y.coe_nonneg a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
    dsimp only at hle
    have hcomb : Real.toNNReal ((a : ℝ) • (x : ℝ) + (b : ℝ) • (y : ℝ)) = a • x + b • y := by
      ext; simp only [smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
      exact Real.coe_toNNReal _ (by positivity)
    rw [hcomb, Real.toNNReal_coe, Real.toNNReal_coe] at hle; simpa [NNReal.smul_def] using hle

/-- Concavity of `t ↦ g (t : ℝ)` on `ℝ≥0` is equivalent to concavity of `g` on `[0, +∞)`. -/
theorem concaveOn_comp_coe_iff_concaveOn_Ici (g : ℝ → ℝ) :
    ConcaveOn ℝ≥0 Set.univ (fun t : ℝ≥0 ↦ g t) ↔ ConcaveOn ℝ (Set.Ici (0 : ℝ)) g := by
  rw [concaveOn_univ_nnreal_iff_concaveOn_Ici]
  refine ⟨fun h ↦ ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩,
    fun h ↦ ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩⟩
  · have hxy : 0 ≤ a • x + b • y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hle := h.2 hx hy ha hb hab; dsimp only at hle
    rwa [Real.coe_toNNReal x hx, Real.coe_toNNReal y hy, Real.coe_toNNReal _ hxy] at hle
  · have hxy : 0 ≤ a • x + b • y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hle := h.2 hx hy ha hb hab; dsimp only
    rwa [Real.coe_toNNReal x hx, Real.coe_toNNReal y hy, Real.coe_toNNReal _ hxy]

namespace ComparisonFunction

@[simp, grind =]
theorem coe_mk (f : ℝ≥0 → ℝ) (h₀ hn hc hcont hex) : ⇑(mk f h₀ hn hc hcont hex) = f := rfl
@[simp, grind =] theorem map_zero (φ : ComparisonFunction) : φ 0 = 0 := φ.map_zero'
theorem apply_nonneg (φ : ComparisonFunction) (t : ℝ≥0) : 0 ≤ φ t := φ.nonneg' t
theorem concaveOn (φ : ComparisonFunction) : ConcaveOn ℝ≥0 Set.univ φ := φ.concaveOn'
theorem continuousAt_zero (φ : ComparisonFunction) : ContinuousAt φ 0 := φ.continuousAt_zero'
theorem exists_ne_zero (φ : ComparisonFunction) : ∃ t : ℝ≥0, φ t ≠ 0 := φ.exists_ne_zero'
theorem concaveOn_Ici (φ : ComparisonFunction) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ φ (Real.toNNReal x)) :=
  (concaveOn_univ_nnreal_iff_concaveOn_Ici φ).mp φ.concaveOn'

/-- Concave scaling inequality: `(c : ℝ) * φ t ≤ φ (c * t)` for `c ≤ 1` in `ℝ≥0`. -/
theorem mul_apply_le (φ : ComparisonFunction) {c : ℝ≥0} (hc : c ≤ 1) (t : ℝ≥0) :
    (c : ℝ) * φ t ≤ φ (c * t) := by
  have h : c • φ t + (1 - c) • φ 0 ≤ φ (c • t + (1 - c) • 0) :=
    φ.concaveOn'.2 (Set.mem_univ t) (Set.mem_univ 0) zero_le zero_le (add_tsub_cancel_of_le hc)
  simpa [NNReal.smul_def, φ.map_zero] using h

/-- For `0 < s ≤ t` in `ℝ≥0`, the difference quotient satisfies `φ t / t ≤ φ s / s`. -/
theorem div_le_div_of_le (φ : ComparisonFunction) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    φ t / (t : ℝ) ≤ φ s / (s : ℝ) := by
  have ht : 0 < t := hs.trans_le hst
  have hs_real : 0 < (s : ℝ) := by exact_mod_cast hs
  have ht_real : 0 < (t : ℝ) := by exact_mod_cast ht
  have hmul := φ.mul_apply_le (div_le_one_of_le₀ hst zero_le) t
  rw [div_mul_cancel₀ _ ht.ne', NNReal.coe_div, div_mul_eq_mul_div, div_le_iff₀ ht_real] at hmul
  rw [div_le_div_iff₀ ht_real hs_real]; linarith

/-- On `(0, +∞)`, the quotient `t ↦ φ(t) / t` is non-increasing. -/
theorem antitoneOn_div_id (φ : ComparisonFunction) :
    AntitoneOn (fun t : ℝ ↦ φ (Real.toNNReal t) / t) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
  simpa [Real.coe_toNNReal x hx.le, Real.coe_toNNReal y hy.le] using
    φ.div_le_div_of_le (Real.toNNReal_pos.mpr hx) (Real.toNNReal_le_toNNReal hxy)

/-- Subadditivity of a comparison function: `φ (t + s) ≤ φ t + φ s` for all `t, s ≥ 0`. -/
theorem apply_add_le (φ : ComparisonFunction) (t s : ℝ≥0) : φ (t + s) ≤ φ t + φ s := by
  by_cases hts : t + s = 0
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.mp hts; simp
  · have hpos_real : (t + s : ℝ) ≠ 0 := by exact_mod_cast hts
    have hc₁ : t / (t + s) ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
    have hc₂ : s / (t + s) ≤ 1 := div_le_one_of_le₀ le_add_self zero_le
    have h₁ := φ.mul_apply_le hc₁ (t + s); have h₂ := φ.mul_apply_le hc₂ (t + s)
    rw [div_mul_cancel₀ _ hts] at h₁ h₂
    calc
      φ (t + s) = (((t : ℝ) + (s : ℝ)) / ((t : ℝ) + (s : ℝ))) * φ (t + s) := by
        rw [div_self hpos_real, one_mul]
      _ = ((t / (t + s) : ℝ≥0) : ℝ) * φ (t + s) + ((s / (t + s) : ℝ≥0) : ℝ) * φ (t + s) := by
        simp only [NNReal.coe_div, NNReal.coe_add]; ring
      _ ≤ φ t + φ s := add_le_add h₁ h₂

/-- A comparison function is non-decreasing on `[0, +∞)`. -/
theorem monotone (φ : ComparisonFunction) : Monotone φ := by
  intro s t hst; rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · by_contra! hgt
    set δ : ℝ := φ s - φ t; have hδ : 0 < δ := sub_pos.mpr hgt
    set d : ℝ≥0 := t - s; have hd : 0 < d := tsub_pos_of_lt hlt
    have hd_real : 0 < (d : ℝ) := by exact_mod_cast hd
    set M : ℝ≥0 := Real.toNNReal ((d : ℝ) * φ s / δ) + 1
    have hM_gt_quot : (d : ℝ) * φ s / δ < (M : ℝ) := by
      have hnn : 0 ≤ (d : ℝ) * φ s / δ := by
        have : 0 ≤ φ s := (φ.apply_nonneg t).trans hgt.le; positivity
      calc
        (d : ℝ) * φ s / δ = (Real.toNNReal ((d : ℝ) * φ s / δ) : ℝ) :=
          (Real.coe_toNNReal _ hnn).symm
        _ < (Real.toNNReal ((d : ℝ) * φ s / δ) : ℝ) + 1 := lt_add_one _
        _ = (M : ℝ) := by simp [M]
    have hdM_lt : d < M := by
      have hd_le : (d : ℝ) ≤ (d : ℝ) * φ s / δ := (le_div_iff₀ hδ).mpr
        (mul_le_mul_of_nonneg_left (sub_le_self _ (φ.apply_nonneg t)) hd_real.le)
      exact_mod_cast hd_le.trans_lt hM_gt_quot
    have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hd.trans hdM_lt
    set a : ℝ≥0 := (M - d) / M; set b : ℝ≥0 := d / M
    have hab : a + b = 1 := by
      rw [← add_div, tsub_add_cancel_of_le hdM_lt.le, div_self (hd.trans hdM_lt).ne']
    have hcomb : a • s + b • (s + M) = t := by
      ext; simp only [a, b, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
        NNReal.coe_sub hdM_lt.le]
      rw [NNReal.coe_sub hlt.le]; field_simp [hM_pos.ne']; ring
    have hconc : a • φ s + b • φ (s + M) ≤ φ (a • s + b • (s + M)) :=
      φ.concaveOn'.2 (Set.mem_univ s) (Set.mem_univ (s + M)) zero_le zero_le hab
    rw [hcomb, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul] at hconc
    have hb_nonneg : 0 ≤ (b : ℝ) * φ (s + M) := mul_nonneg b.coe_nonneg (φ.apply_nonneg _)
    have ha_eq : (a : ℝ) * φ s = φ s - (d : ℝ) * φ s / (M : ℝ) := by
      simp only [a, NNReal.coe_div, NNReal.coe_sub hdM_lt.le]; field_simp [hM_pos.ne']
    have hM_le : δ * (M : ℝ) ≤ (d : ℝ) * φ s := (le_div_iff₀ hM_pos).mp (by linarith)
    have hM_lt : (d : ℝ) * φ s < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM_gt_quot
    linarith

/-- Strict positivity of a comparison function on `(0, +∞)`. -/
theorem apply_pos (φ : ComparisonFunction) {t : ℝ≥0} (ht : 0 < t) : 0 < φ t := by
  obtain ⟨t₀, ht₀_ne⟩ := φ.exists_ne_zero
  have ht₀_pos : 0 < φ t₀ := lt_of_le_of_ne (φ.apply_nonneg t₀) (Ne.symm ht₀_ne)
  have ht₀ : 0 < t₀ := pos_iff_ne_zero.mpr fun h ↦ ht₀_ne (by simp [h])
  rcases le_total t₀ t with hle | hle
  · exact ht₀_pos.trans_le (φ.monotone hle)
  · have hmul := φ.mul_apply_le (div_le_one_of_le₀ hle zero_le) t₀
    rw [div_mul_cancel₀ _ ht₀.ne'] at hmul
    have hc_pos : 0 < ((t / t₀ : ℝ≥0) : ℝ) := by exact_mod_cast div_pos ht ht₀
    exact (mul_pos hc_pos ht₀_pos).trans_le hmul

@[simp, grind =] theorem apply_eq_zero_iff (φ : ComparisonFunction) {t : ℝ≥0} : φ t = 0 ↔ t = 0 :=
  ⟨fun h ↦ by by_contra ht; exact (φ.apply_pos (pos_iff_ne_zero.mpr ht)).ne' h,
    fun h ↦ by simp [h]⟩

@[simp, grind =] theorem apply_pos_iff (φ : ComparisonFunction) {t : ℝ≥0} : 0 < φ t ↔ 0 < t :=
  ⟨fun h ↦ pos_iff_ne_zero.mpr fun ht ↦ by simp [ht] at h, φ.apply_pos⟩

/-- Modulus inequality `|φ t - φ s| ≤ φ (nndist t s)`. -/
theorem abs_apply_sub_apply_le (φ : ComparisonFunction) (t s : ℝ≥0) :
    |φ t - φ s| ≤ φ (nndist t s) := by
  have one_side : ∀ u v : ℝ≥0, v ≤ u → φ u - φ v ≤ φ (u - v) := fun u v huv ↦ by
    have h := φ.apply_add_le v (u - v); rw [add_tsub_cancel_of_le huv] at h; linarith
  rcases le_total s t with hst | hts
  · have hdist : nndist t s = t - s := by
      ext; rw [coe_nndist, NNReal.dist_eq, NNReal.coe_sub hst,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    rw [abs_of_nonneg (sub_nonneg.mpr (φ.monotone hst)), hdist]; exact one_side t s hst
  · have hdist : nndist t s = s - t := by
      ext; rw [nndist_comm, coe_nndist, NNReal.dist_eq, NNReal.coe_sub hts,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
    rw [abs_of_nonpos (sub_nonpos.mpr (φ.monotone hts)), neg_sub, hdist]; exact one_side s t hts

/-- Every comparison function is uniformly continuous on `[0, +∞)`. -/
theorem uniformContinuous (φ : ComparisonFunction) : UniformContinuous φ := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp φ.continuousAt_zero ε hε
  refine ⟨δ, hδ, fun {t s} hts ↦ ?_⟩
  have hnndist : dist (nndist t s) 0 < δ := by
    simpa [NNReal.dist_eq, abs_of_nonneg (nndist t s).coe_nonneg] using hts
  have hφd := hball hnndist
  rw [φ.map_zero, Real.dist_0_eq_abs, abs_of_nonneg (φ.apply_nonneg _)] at hφd
  rw [Real.dist_eq]; exact (φ.abs_apply_sub_apply_le t s).trans_lt hφd

/-- Every comparison function is continuous on `[0, +∞)`. -/
@[fun_prop] theorem continuous (φ : ComparisonFunction) : Continuous φ :=
  φ.uniformContinuous.continuous

/-- As `t → 0⁺` in `ℝ≥0`, `ENNReal.ofReal (φ t / t)` converges to a positive limit in `ℝ≥0∞`. -/
theorem tendsto_ennreal_div_nhdsGT_zero (φ : ComparisonFunction) :
    ∃ L : ℝ≥0∞, 0 < L ∧ Filter.Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal (φ t / (t : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let h : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (φ t / (t : ℝ))
  have h1 : 0 < h 1 := by simp [h, ENNReal.ofReal_pos, φ.apply_pos zero_lt_one]
  refine ⟨⨆ t : Set.Ioi (0 : ℝ≥0), h t,
    h1.trans_le (le_iSup (fun t : Set.Ioi (0 : ℝ≥0) ↦ h t) ⟨1, zero_lt_one⟩),
    tendsto_order.mpr ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩⟩
  · obtain ⟨⟨t₀, ht₀⟩, hmt₀⟩ := lt_iSup_iff.mp hm
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact hmt₀.trans_le (ENNReal.ofReal_le_ofReal (φ.div_le_div_of_le ht.1 ht.2.le))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (le_iSup (fun s : Set.Ioi (0 : ℝ≥0) ↦ h s) ⟨t, ht⟩).trans_lt hu

/-- As `t → 0⁺` in `ℝ`, the difference quotient `φ(t)/t` either converges to a strictly positive
real number or diverges to `+∞`. -/
theorem tendsto_div_nhdsGT_zero (φ : ComparisonFunction) :
    (∃ L : ℝ, 0 < L ∧ Filter.Tendsto (fun t : ℝ ↦ φ (Real.toNNReal t) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) ∨
    Filter.Tendsto (fun t : ℝ ↦ φ (Real.toNNReal t) / t) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
  let g : ℝ → ℝ := fun t ↦ φ (Real.toNNReal t) / t
  let S : Set ℝ := g '' Set.Ioi 0
  by_cases hbdd : BddAbove S
  · left; have hS_ne : S.Nonempty := ⟨g 1, 1, zero_lt_one, rfl⟩
    have hg1 : 0 < g 1 := by simp [g]
    refine ⟨sSup S, hg1.trans_le (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩),
      tendsto_order.mpr ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩⟩
    · obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hmy⟩ := (lt_csSup_iff hbdd hS_ne).mp hm
      filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
      exact hmy.trans_le (φ.antitoneOn_div_id ht.1 ht₀ ht.2.le)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hu
  · right; rw [Filter.tendsto_atTop]; intro B; rw [not_bddAbove_iff] at hbdd
    obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hBy⟩ := hbdd B
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact hBy.le.trans (φ.antitoneOn_div_id ht.1 ht₀ ht.2.le)

end ComparisonFunction

/-! ### Concrete comparison functions and deformed metric space -/

/-- The H\"older / power comparison function $\varphi(t) = t^\alpha$ for $\alpha \in (0, 1]$. -/
noncomputable def rpowComparison (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) : ComparisonFunction where
  toFun t := (t : ℝ) ^ α
  map_zero' := by simp [Real.zero_rpow hα₀.ne']
  nonneg' := by intro t; exact Real.rpow_nonneg t.coe_nonneg α
  concaveOn' := by
    exact (concaveOn_comp_coe_iff_concaveOn_Ici (fun x : ℝ ↦ x ^ α)).mpr
      (Real.concaveOn_rpow hα₀.le hα₁)
  continuousAt_zero' := by
    exact (Real.continuous_rpow_const hα₀.le).continuousAt.comp NNReal.continuous_coe.continuousAt
  exists_ne_zero' := by exact ⟨1, by simp⟩

@[simp, grind =] theorem rpowComparison_apply (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (t : ℝ≥0) :
    rpowComparison α hα₀ hα₁ t = (t : ℝ) ^ α := rfl

/-- The identity comparison function $\varphi(t) = t$ for classical Lipschitz mappings. -/
def idComparison : ComparisonFunction where
  toFun t := (t : ℝ)
  map_zero' := by rfl
  nonneg' := by intro t; exact t.coe_nonneg
  concaveOn' := by exact (concaveOn_comp_coe_iff_concaveOn_Ici id).mpr (concaveOn_id (convex_Ici 0))
  continuousAt_zero' := by exact NNReal.continuous_coe.continuousAt
  exists_ne_zero' := by exact ⟨1, one_ne_zero⟩

@[simp, grind =] theorem idComparison_apply (t : ℝ≥0) : idComparison t = (t : ℝ) := rfl

/-- The logarithmic comparison function $\varphi(t) = \ln(1 + t)$. -/
noncomputable def logOneAddComparison : ComparisonFunction where
  toFun t := Real.log (1 + (t : ℝ))
  map_zero' := by simp
  nonneg' := by intro t; exact Real.log_nonneg (by linarith [t.coe_nonneg])
  concaveOn' := by
    refine (concaveOn_comp_coe_iff_concaveOn_Ici (fun x : ℝ ↦ Real.log (1 + x))).mpr ?_
    let L : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 1 + AffineMap.id ℝ ℝ
    refine (strictConcaveOn_log_Ioi.concaveOn.comp_affineMap L).subset ?_ (convex_Ici 0)
    intro x (hx : 0 ≤ x); change 0 < 1 + x; linarith
  continuousAt_zero' := by
    have hcont : ContinuousAt (fun t : ℝ≥0 ↦ (1 : ℝ) + (t : ℝ)) 0 :=
      continuousAt_const.add NNReal.continuous_coe.continuousAt
    exact ContinuousAt.comp (g := Real.log) (f := fun t : ℝ≥0 ↦ (1 : ℝ) + (t : ℝ))
      (Real.continuousAt_log (by norm_num)) hcont
  exists_ne_zero' := by exact ⟨1, ne_of_gt (Real.log_pos (by norm_num))⟩

@[simp, grind =] theorem logOneAddComparison_apply (t : ℝ≥0) :
    logOneAddComparison t = Real.log (1 + (t : ℝ)) := rfl

/-- Copy of a metric space `X` endowed with the deformed metric $d_\varphi(x, y) = \varphi(d(x, y))$
induced by a comparison function $\varphi$. -/
def ComparisonMetric (_φ : ComparisonFunction) (X : Type*) : Type _ := X

namespace ComparisonMetric
/-- Equivalence mapping `X` to `ComparisonMetric φ X`. -/
def toMetric (φ : ComparisonFunction) {X : Type*} : X ≃ ComparisonMetric φ X := Equiv.refl X
/-- Equivalence mapping `ComparisonMetric φ X` back to `X`. -/
def ofMetric {φ : ComparisonFunction} {X : Type*} : ComparisonMetric φ X ≃ X := Equiv.refl X
@[simp, grind =] theorem ofMetric_toMetric (φ : ComparisonFunction) {X : Type*} (x : X) :
    ofMetric (toMetric φ x) = x := rfl
@[simp, grind =] theorem toMetric_ofMetric {φ : ComparisonFunction} {X : Type*}
    (x : ComparisonMetric φ X) : toMetric φ (ofMetric x) = x := rfl

instance instMetricSpace (φ : ComparisonFunction) (X : Type*) [MetricSpace X] :
    MetricSpace (ComparisonMetric φ X) where
  dist x y := φ (nndist (ofMetric x) (ofMetric y))
  dist_self x := by simp
  dist_comm x y := by simp [nndist_comm]
  dist_triangle x y z := by
    exact (φ.monotone (nndist_triangle (ofMetric x) (ofMetric y) (ofMetric z))).trans
      (φ.apply_add_le _ _)
  eq_of_dist_eq_zero {x y} h := by
    change φ (nndist (ofMetric x) (ofMetric y)) = 0 at h
    rw [φ.apply_eq_zero_iff, nndist_eq_zero] at h; exact ofMetric.injective h

@[simp, grind =] theorem dist_eq (φ : ComparisonFunction) {X : Type*} [MetricSpace X]
    (x y : ComparisonMetric φ X) : dist x y = φ (nndist (ofMetric x) (ofMetric y)) := rfl
@[simp, grind =] theorem coe_nndist (φ : ComparisonFunction) {X : Type*} [MetricSpace X]
    (x y : ComparisonMetric φ X) :
    ((nndist x y : ℝ≥0) : ℝ) = φ (nndist (ofMetric x) (ofMetric y)) := rfl
end ComparisonMetric

/-! ### Extended and real $\varphi$-Lipschitz seminorms -/

section Seminorm
variable {X : Type*} [MetricSpace X] {E : Type*} [NormedAddCommGroup E]

/-- Extended `[0, +∞]`-valued $\varphi$-Lipschitz seminorm
$\sup_{(x, y) \in \tilde{X}} \|f(x) - f(y)\|_E / \varphi(d(x, y))$. -/
noncomputable def eLipSeminorm (φ : ComparisonFunction) (f : X → E) : ℝ≥0∞ :=
  ⨆ p : OffDiag X, ENNReal.ofReal (‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2))
/-- Predicate asserting that `f : X → E` is $\varphi$-Lipschitz (`eLipSeminorm φ f < ⊤`). -/
def IsPhiLipschitz (φ : ComparisonFunction) (f : X → E) : Prop := eLipSeminorm φ f < ⊤
/-- Real-valued $\varphi$-Lipschitz seminorm $|f|_\varphi$. -/
noncomputable def lipSeminorm (φ : ComparisonFunction) (f : X → E) : ℝ :=
  (eLipSeminorm φ f).toReal

theorem eLipSeminorm_def (φ : ComparisonFunction) (f : X → E) :
    eLipSeminorm φ f =
      ⨆ p : OffDiag X, ENNReal.ofReal (‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2)) := rfl
theorem isPhiLipschitz_def (φ : ComparisonFunction) (f : X → E) :
    IsPhiLipschitz φ f ↔ eLipSeminorm φ f < ⊤ := Iff.rfl
theorem lipSeminorm_def (φ : ComparisonFunction) (f : X → E) :
    lipSeminorm φ f = (eLipSeminorm φ f).toReal := rfl
theorem lipSeminorm_nonneg (φ : ComparisonFunction) (f : X → E) : 0 ≤ lipSeminorm φ f :=
  ENNReal.toReal_nonneg
theorem IsPhiLipschitz.ofReal_lipSeminorm {φ : ComparisonFunction} {f : X → E}
    (hf : IsPhiLipschitz φ f) : ENNReal.ofReal (lipSeminorm φ f) = eLipSeminorm φ f :=
  ENNReal.ofReal_toReal hf.ne

/-- Every difference quotient of a $\varphi$-Lipschitz map is bounded by `lipSeminorm φ f`. -/
theorem IsPhiLipschitz.div_le_lipSeminorm {φ : ComparisonFunction} {f : X → E}
    (hf : IsPhiLipschitz φ f) {x y : X} (hxy : x ≠ y) :
    ‖f x - f y‖ / φ (nndist x y) ≤ lipSeminorm φ f := by
  have hle : ENNReal.ofReal (‖f x - f y‖ / φ (nndist x y)) ≤ eLipSeminorm φ f :=
    le_iSup (fun q : OffDiag X ↦
      ENNReal.ofReal (‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2))) ⟨(x, y), hxy⟩
  exact (ENNReal.ofReal_le_ofReal_iff (lipSeminorm_nonneg φ f)).mp
    (hle.trans_eq hf.ofReal_lipSeminorm.symm)

/-- Fundamental $\varphi$-Lipschitz bound: `‖f x - f y‖ ≤ lipSeminorm φ f * φ (nndist x y)`. -/
theorem IsPhiLipschitz.norm_sub_le {φ : ComparisonFunction} {f : X → E}
    (hf : IsPhiLipschitz φ f) (x y : X) :
    ‖f x - f y‖ ≤ lipSeminorm φ f * φ (nndist x y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnnd : 0 < nndist x y := by exact_mod_cast dist_pos.mpr hxy
    exact (div_le_iff₀ (φ.apply_pos hnnd)).mp (hf.div_le_lipSeminorm hxy)

theorem eLipSeminorm_le_of_bound {φ : ComparisonFunction} {f : X → E} {C : ℝ}
    (h : ∀ x y : X, ‖f x - f y‖ ≤ C * φ (nndist x y)) :
    eLipSeminorm φ f ≤ ENNReal.ofReal C :=
  iSup_le fun p ↦ ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ (φ.apply_pos p.nndist_fst_snd_pos)).mpr (h p.1.1 p.1.2))
theorem isPhiLipschitz_of_le {φ : ComparisonFunction} {f : X → E} {C : ℝ}
    (h : ∀ x y : X, ‖f x - f y‖ ≤ C * φ (nndist x y)) : IsPhiLipschitz φ f :=
  (eLipSeminorm_le_of_bound h).trans_lt ENNReal.ofReal_lt_top
theorem isPhiLipschitz_iff_exists_bound {φ : ComparisonFunction} {f : X → E} :
    IsPhiLipschitz φ f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : X, ‖f x - f y‖ ≤ C * φ (nndist x y) :=
  ⟨fun hf ↦ ⟨lipSeminorm φ f, lipSeminorm_nonneg φ f, hf.norm_sub_le⟩,
    fun ⟨_, _, h⟩ ↦ isPhiLipschitz_of_le h⟩

/-- Least-constant characterization of `lipSeminorm φ f ≤ C` for `0 ≤ C`. -/
theorem lipSeminorm_le_iff {φ : ComparisonFunction} {f : X → E}
    (hf : IsPhiLipschitz φ f) {C : ℝ} (hC : 0 ≤ C) :
    lipSeminorm φ f ≤ C ↔ ∀ x y : X, ‖f x - f y‖ ≤ C * φ (nndist x y) := by
  refine ⟨fun hle x y ↦ (hf.norm_sub_le x y).trans
    (mul_le_mul_of_nonneg_right hle (φ.apply_nonneg _)), fun h ↦ ?_⟩
  have hle := eLipSeminorm_le_of_bound h
  rw [← hf.ofReal_lipSeminorm] at hle; exact (ENNReal.ofReal_le_ofReal_iff hC).mp hle

theorem IsPhiLipschitz.bddAbove_quotients {φ : ComparisonFunction} {f : X → E}
    (hf : IsPhiLipschitz φ f) :
    BddAbove {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ‖f x - f y‖ / φ (nndist x y)} :=
  ⟨lipSeminorm φ f, by rintro _ ⟨x, y, hxy, rfl⟩; exact hf.div_le_lipSeminorm hxy⟩

/-- Representation of `lipSeminorm φ f` as the `sSup` of difference quotients for `x ≠ y`. -/
theorem lipSeminorm_eq_sSup {φ : ComparisonFunction} {f : X → E} (hf : IsPhiLipschitz φ f) :
    lipSeminorm φ f = sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ‖f x - f y‖ / φ (nndist x y)} := by
  set S : Set ℝ := {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ‖f x - f y‖ / φ (nndist x y)}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]
    refine le_antisymm ((lipSeminorm_le_iff hf le_rfl).mpr fun x y ↦ ?_) (lipSeminorm_nonneg φ f)
    by_cases hxy : x = y
    · subst hxy; simp
    · exfalso; have hmem : ‖f x - f y‖ / φ (nndist x y) ∈ S := ⟨x, y, hxy, rfl⟩
      rw [hS] at hmem; exact hmem
  · refine le_antisymm ?_ (csSup_le hS fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸ hf.div_le_lipSeminorm hxy)
    have hsSup_nonneg : 0 ≤ sSup S := by
      obtain ⟨_, x, y, hxy, rfl⟩ := hS
      exact (div_nonneg (norm_nonneg _) (φ.apply_nonneg _)).trans
        (le_csSup hf.bddAbove_quotients ⟨x, y, hxy, rfl⟩)
    rw [lipSeminorm_le_iff hf hsSup_nonneg]; intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have hnnd : 0 < nndist x y := by exact_mod_cast dist_pos.mpr hxy
      exact (div_le_iff₀ (φ.apply_pos hnnd)).mp
        (le_csSup hf.bddAbove_quotients ⟨x, y, hxy, rfl⟩)

/-- Every $\varphi$-Lipschitz map is uniformly continuous. -/
theorem IsPhiLipschitz.uniformContinuous {φ : ComparisonFunction} {f : X → E}
    (hf : IsPhiLipschitz φ f) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  let M : ℝ := lipSeminorm φ f + 1
  have hM : 0 < M := by linarith [lipSeminorm_nonneg φ f]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp φ.continuousAt_zero (ε / M) (div_pos hε hM)
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  have hnndist : dist (nndist x y) 0 < δ := by
    simpa [NNReal.dist_eq, abs_of_nonneg (nndist x y).coe_nonneg] using hxy
  have hφ := hball hnndist
  rw [φ.map_zero, Real.dist_0_eq_abs, abs_of_nonneg (φ.apply_nonneg _)] at hφ
  rw [dist_eq_norm]
  calc
    ‖f x - f y‖ ≤ lipSeminorm φ f * φ (nndist x y) := hf.norm_sub_le x y
    _ ≤ M * φ (nndist x y) := mul_le_mul_of_nonneg_right (by linarith) (φ.apply_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hφ hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

theorem IsPhiLipschitz.continuous {φ : ComparisonFunction} {f : X → E}
    (hf : IsPhiLipschitz φ f) : Continuous f := hf.uniformContinuous.continuous
theorem eLipSeminorm_const (φ : ComparisonFunction) (c : E) :
    eLipSeminorm φ (fun _ : X ↦ c) = 0 := by simp [eLipSeminorm]
theorem IsPhiLipschitz.const (φ : ComparisonFunction) (c : E) :
    IsPhiLipschitz φ (fun _ : X ↦ c) := by simp [IsPhiLipschitz, eLipSeminorm_const]
theorem lipSeminorm_const (φ : ComparisonFunction) (c : E) :
    lipSeminorm φ (fun _ : X ↦ c) = 0 := by simp [lipSeminorm, eLipSeminorm_const]
@[simp, grind =] theorem eLipSeminorm_zero (φ : ComparisonFunction) :
    eLipSeminorm φ (0 : X → E) = 0 := eLipSeminorm_const φ 0
theorem IsPhiLipschitz.zero (φ : ComparisonFunction) : IsPhiLipschitz φ (0 : X → E) :=
  IsPhiLipschitz.const φ 0
@[simp, grind =] theorem lipSeminorm_zero (φ : ComparisonFunction) :
    lipSeminorm φ (0 : X → E) = 0 := lipSeminorm_const φ 0

@[simp, grind =] theorem eLipSeminorm_neg (φ : ComparisonFunction) (f : X → E) :
    eLipSeminorm φ (-f) = eLipSeminorm φ f := by
  refine iSup_congr fun p ↦ ?_
  have hnorm : ‖(-f) p.1.1 - (-f) p.1.2‖ = ‖f p.1.1 - f p.1.2‖ := by
    rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub', norm_neg]
  rw [hnorm]
theorem IsPhiLipschitz.neg {φ : ComparisonFunction} {f : X → E} (hf : IsPhiLipschitz φ f) :
    IsPhiLipschitz φ (-f) := by rwa [IsPhiLipschitz, eLipSeminorm_neg]
@[simp, grind =] theorem lipSeminorm_neg (φ : ComparisonFunction) (f : X → E) :
    lipSeminorm φ (-f) = lipSeminorm φ f := by simp [lipSeminorm]

theorem eLipSeminorm_add_le (φ : ComparisonFunction) (f g : X → E) :
    eLipSeminorm φ (f + g) ≤ eLipSeminorm φ f + eLipSeminorm φ g := by
  refine iSup_le fun p ↦ ?_
  have hnorm : ‖(f + g) p.1.1 - (f + g) p.1.2‖ ≤ ‖f p.1.1 - f p.1.2‖ + ‖g p.1.1 - g p.1.2‖ := by
    simpa [Pi.add_apply, add_sub_add_comm] using
      norm_add_le (f p.1.1 - f p.1.2) (g p.1.1 - g p.1.2)
  have hdiv : ‖(f + g) p.1.1 - (f + g) p.1.2‖ / φ (nndist p.1.1 p.1.2) ≤
      ‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) +
        ‖g p.1.1 - g p.1.2‖ / φ (nndist p.1.1 p.1.2) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hnorm (φ.apply_nonneg _)
  calc
    ENNReal.ofReal (‖(f + g) p.1.1 - (f + g) p.1.2‖ / φ (nndist p.1.1 p.1.2))
      ≤ ENNReal.ofReal (‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) +
          ‖g p.1.1 - g p.1.2‖ / φ (nndist p.1.1 p.1.2)) := ENNReal.ofReal_le_ofReal hdiv
    _ = ENNReal.ofReal (‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2)) +
          ENNReal.ofReal (‖g p.1.1 - g p.1.2‖ / φ (nndist p.1.1 p.1.2)) :=
        ENNReal.ofReal_add (div_nonneg (norm_nonneg _) (φ.apply_nonneg _))
          (div_nonneg (norm_nonneg _) (φ.apply_nonneg _))
    _ ≤ eLipSeminorm φ f + eLipSeminorm φ g :=
        add_le_add
          (le_iSup (fun q : OffDiag X ↦
            ENNReal.ofReal (‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2))) p)
          (le_iSup (fun q : OffDiag X ↦
            ENNReal.ofReal (‖g q.1.1 - g q.1.2‖ / φ (nndist q.1.1 q.1.2))) p)

theorem IsPhiLipschitz.add {φ : ComparisonFunction} {f g : X → E}
    (hf : IsPhiLipschitz φ f) (hg : IsPhiLipschitz φ g) : IsPhiLipschitz φ (f + g) :=
  (eLipSeminorm_add_le φ f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
theorem lipSeminorm_add_le {φ : ComparisonFunction} {f g : X → E}
    (hf : IsPhiLipschitz φ f) (hg : IsPhiLipschitz φ g) :
    lipSeminorm φ (f + g) ≤ lipSeminorm φ f + lipSeminorm φ g := by
  rw [lipSeminorm_le_iff (hf.add hg)
    (add_nonneg (lipSeminorm_nonneg φ f) (lipSeminorm_nonneg φ g))]
  intro x y
  calc
    ‖(f + g) x - (f + g) y‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := by
      simpa [Pi.add_apply, add_sub_add_comm] using norm_add_le (f x - f y) (g x - g y)
    _ ≤ lipSeminorm φ f * φ (nndist x y) + lipSeminorm φ g * φ (nndist x y) :=
      add_le_add (hf.norm_sub_le x y) (hg.norm_sub_le x y)
    _ = (lipSeminorm φ f + lipSeminorm φ g) * φ (nndist x y) := by ring
theorem IsPhiLipschitz.sub {φ : ComparisonFunction} {f g : X → E}
    (hf : IsPhiLipschitz φ f) (hg : IsPhiLipschitz φ g) : IsPhiLipschitz φ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
theorem lipSeminorm_sub_le {φ : ComparisonFunction} {f g : X → E}
    (hf : IsPhiLipschitz φ f) (hg : IsPhiLipschitz φ g) :
    lipSeminorm φ (f - g) ≤ lipSeminorm φ f + lipSeminorm φ g := by
  rw [sub_eq_add_neg, ← lipSeminorm_neg φ g]; exact lipSeminorm_add_le hf hg.neg
theorem IsPhiLipschitz.nsmul {φ : ComparisonFunction} {f : X → E} (n : ℕ)
    (hf : IsPhiLipschitz φ f) : IsPhiLipschitz φ (n • f) := by
  induction n with
  | zero => simpa using IsPhiLipschitz.zero φ
  | succ _ ih => rw [succ_nsmul]; exact ih.add hf
theorem IsPhiLipschitz.zsmul {φ : ComparisonFunction} {f : X → E} (z : ℤ)
    (hf : IsPhiLipschitz φ f) : IsPhiLipschitz φ (z • f) := by
  cases z with
  | ofNat n => simpa using hf.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (hf.nsmul (n + 1)).neg

private theorem isPhiLipschitz_of_tendsto_seminorm {φ : ComparisonFunction} {u : ℕ → X → E}
    {g : X → E} (hu : ∀ n, IsPhiLipschitz φ (u n))
    (hpt : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)))
    (hcauchy : ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, lipSeminorm φ (u n - u m) ≤ ε) :
    IsPhiLipschitz φ g ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, lipSeminorm φ (u n - g) ≤ ε := by
  have hdiff : ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ x y : X, ‖(u n x - g x) - (u n y - g y)‖ ≤ ε * φ (nndist x y) := by
    intro ε hε; obtain ⟨N, hN⟩ := hcauchy hε
    refine ⟨N, fun n hn x y ↦ le_of_tendsto (((tendsto_const_nhds.sub (hpt x)).sub
      (tendsto_const_nhds.sub (hpt y))).norm) (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)⟩
    exact ((hu n |>.sub (hu m)).norm_sub_le x y).trans
      (mul_le_mul_of_nonneg_right (hN n hn m hm) (φ.apply_nonneg _))
  obtain ⟨N₀, hN₀⟩ := hdiff zero_lt_one
  have hg_lip : IsPhiLipschitz φ g := by
    have heq : g = u N₀ - (u N₀ - g) := by ext x; simp
    rw [heq]; exact (hu N₀).sub (isPhiLipschitz_of_le (hN₀ N₀ le_rfl))
  refine ⟨hg_lip, fun {ε} hε ↦ ?_⟩; obtain ⟨N, hN⟩ := hdiff hε
  exact ⟨N, fun n hn ↦ (lipSeminorm_le_iff ((hu n).sub hg_lip) hε.le).mpr (hN n hn)⟩

section SMul
variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
theorem eLipSeminorm_smul (φ : ComparisonFunction) (c : 𝕜) (f : X → E) :
    eLipSeminorm φ (c • f) = ENNReal.ofReal ‖c‖ * eLipSeminorm φ f := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [eLipSeminorm, eLipSeminorm, ENNReal.mul_iSup]; refine iSup_congr fun p ↦ ?_
    have hsmul : (c • f) p.1.1 - (c • f) p.1.2 = c • (f p.1.1 - f p.1.2) := by simp [smul_sub]
    rw [hsmul, norm_smul, mul_div_assoc, ENNReal.ofReal_mul (norm_nonneg c)]
theorem IsPhiLipschitz.smul {φ : ComparisonFunction} {f : X → E} (c : 𝕜)
    (hf : IsPhiLipschitz φ f) : IsPhiLipschitz φ (c • f) := by
  rw [IsPhiLipschitz, eLipSeminorm_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
@[simp, grind =] theorem lipSeminorm_smul (φ : ComparisonFunction) (c : 𝕜) (f : X → E) :
    lipSeminorm φ (c • f) = ‖c‖ * lipSeminorm φ f := by
  rw [lipSeminorm, eLipSeminorm_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg c), ← lipSeminorm]
end SMul
end Seminorm

/-! ### Generalized Lipschitz space $\mathrm{Lip}_\varphi(X, E)$ -/

/-- The space $\mathrm{Lip}_\varphi(X, E)$ of $\varphi$-Lipschitz mappings $f \colon X \to E$,
with distinguished basepoint $x_0 \in X$ and norm $\|f\|_\varphi = \|f(x_0)\|_E + |f|_\varphi$. -/
@[ext] structure LipSpace (φ : ComparisonFunction) (X : Type*) [MetricSpace X] (_x₀ : X)
    (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying map `X → E` of an element of `Lip_φ(X, E)`. -/
  toFun : X → E
  /-- Proof that `toFun` has finite `φ`-Lipschitz seminorm. -/
  isPhiLipschitz' : IsPhiLipschitz φ toFun

namespace LipSpace
section MetricNormedGroup
variable {φ : ComparisonFunction} {X : Type*} [MetricSpace X] {x₀ : X}
  {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (LipSpace φ X x₀ E) X E where
  coe := LipSpace.toFun
  coe_injective f g h := by cases f; cases g; congr
instance instContinuousMapClass : ContinuousMapClass (LipSpace φ X x₀ E) X E where
  map_continuous f := by exact f.isPhiLipschitz'.continuous
@[simp, grind =] theorem coe_mk (f : X → E) (hf : IsPhiLipschitz φ f) :
    ⇑(mk (φ := φ) (X := X) (_x₀ := x₀) (E := E) f hf) = f := rfl
theorem isPhiLipschitz (f : LipSpace φ X x₀ E) : IsPhiLipschitz φ f := f.isPhiLipschitz'
/-- Constant mapping in `LipSpace φ X x₀ E`. -/
def const (φ : ComparisonFunction) (x₀ : X) (c : E) : LipSpace φ X x₀ E :=
  ⟨fun _ ↦ c, by exact IsPhiLipschitz.const φ c⟩
@[simp, grind =] theorem const_apply (φ : ComparisonFunction) (x₀ : X) (c : E) (x : X) :
    const φ x₀ c x = c := rfl

instance instZero : Zero (LipSpace φ X x₀ E) := ⟨⟨0, by exact IsPhiLipschitz.zero φ⟩⟩
instance : IsZeroApply (LipSpace φ X x₀ E) where
instance instAdd : Add (LipSpace φ X x₀ E) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, by exact f.isPhiLipschitz.add g.isPhiLipschitz⟩⟩
instance : IsAddApply (LipSpace φ X x₀ E) where
instance instNeg : Neg (LipSpace φ X x₀ E) := ⟨fun f ↦ ⟨-⇑f, by exact f.isPhiLipschitz.neg⟩⟩
instance : IsNegApply (LipSpace φ X x₀ E) where
instance instSub : Sub (LipSpace φ X x₀ E) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, by exact f.isPhiLipschitz.sub g.isPhiLipschitz⟩⟩
instance : IsSubApply (LipSpace φ X x₀ E) where
instance instSMulNat : SMul ℕ (LipSpace φ X x₀ E) :=
  ⟨fun n f ↦ ⟨n • ⇑f, by exact f.isPhiLipschitz.nsmul n⟩⟩
instance : IsSMulApply ℕ (LipSpace φ X x₀ E) where
instance instSMulInt : SMul ℤ (LipSpace φ X x₀ E) :=
  ⟨fun z f ↦ ⟨z • ⇑f, by exact f.isPhiLipschitz.zsmul z⟩⟩
instance : IsSMulApply ℤ (LipSpace φ X x₀ E) where
instance instAddCommGroup : AddCommGroup (LipSpace φ X x₀ E) :=
  fast_instance% FunLike.addCommGroup

/-- Pointwise bound on `‖f x‖` in terms of `‖f x₀‖`, `lipSeminorm φ f`, and `φ (nndist x x₀)`. -/
theorem norm_apply_le (f : LipSpace φ X x₀ E) (x : X) :
    ‖f x‖ ≤ ‖f x₀‖ + lipSeminorm φ f * φ (nndist x x₀) := by
  calc
    ‖f x‖ = ‖f x₀ + (f x - f x₀)‖ := by abel_nf
    _ ≤ ‖f x₀‖ + ‖f x - f x₀‖ := norm_add_le _ _
    _ ≤ ‖f x₀‖ + lipSeminorm φ f * φ (nndist x x₀) :=
      add_le_add le_rfl (f.isPhiLipschitz.norm_sub_le x x₀)

/-- Additive group norm $\|f\|_\varphi = \|f(x_0)\|_E + |f|_\varphi$ on `LipSpace φ X x₀ E`. -/
noncomputable def addGroupNorm : AddGroupNorm (LipSpace φ X x₀ E) where
  toFun f := ‖f x₀‖ + lipSeminorm φ f
  map_zero' := by simp
  add_le' := by
    intro f g; have hpt : ‖(f + g) x₀‖ ≤ ‖f x₀‖ + ‖g x₀‖ := norm_add_le (f x₀) (g x₀)
    have hsem := lipSeminorm_add_le f.isPhiLipschitz g.isPhiLipschitz
    change ‖(f + g) x₀‖ + lipSeminorm φ (⇑f + ⇑g) ≤
      (‖f x₀‖ + lipSeminorm φ f) + (‖g x₀‖ + lipSeminorm φ g); linarith
  neg' := by intro f; simp
  eq_zero_of_map_eq_zero' := by
    intro f h
    have hpt0 : ‖f x₀‖ = 0 := le_antisymm (by linarith [lipSeminorm_nonneg φ f]) (norm_nonneg _)
    have hsem0 : lipSeminorm φ f = 0 :=
      le_antisymm (by linarith [norm_nonneg (f x₀)]) (lipSeminorm_nonneg _ _)
    ext x; have hx := norm_apply_le f x; rw [hpt0, hsem0, zero_mul, add_zero] at hx
    exact norm_le_zero_iff.mp hx

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LipSpace φ X x₀ E) :=
  addGroupNorm.toNormedAddCommGroup
/-- Explicit formula for the norm on `LipSpace φ X x₀ E`: `‖f‖ = ‖f x₀‖ + lipSeminorm φ f`. -/
theorem norm_def (f : LipSpace φ X x₀ E) : ‖f‖ = ‖f x₀‖ + lipSeminorm φ f := rfl
@[simp, grind =] theorem norm_const (φ : ComparisonFunction) (x₀ : X) (c : E) :
    ‖const φ x₀ c‖ = ‖c‖ := by simp [norm_def, const, lipSeminorm_const]
theorem norm_apply_basepoint_le (f : LipSpace φ X x₀ E) : ‖f x₀‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (lipSeminorm_nonneg φ f)
theorem lipSeminorm_le_norm (f : LipSpace φ X x₀ E) : lipSeminorm φ f ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg (f x₀))

/-- Pointwise operator-norm bound `‖f x‖ ≤ (1 + φ (nndist x x₀)) * ‖f‖`. -/
theorem norm_apply_le_mul_norm (f : LipSpace φ X x₀ E) (x : X) :
    ‖f x‖ ≤ (1 + φ (nndist x x₀)) * ‖f‖ := by
  have := φ.apply_nonneg (nndist x x₀); have := norm_nonneg (f x₀); have := lipSeminorm_nonneg φ f
  calc
    ‖f x‖ ≤ ‖f x₀‖ + lipSeminorm φ f * φ (nndist x x₀) := norm_apply_le f x
    _ ≤ (1 + φ (nndist x x₀)) * (‖f x₀‖ + lipSeminorm φ f) := by nlinarith
    _ = (1 + φ (nndist x x₀)) * ‖f‖ := rfl

/-- Completeness of `LipSpace φ X x₀ E` when the target space `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (LipSpace φ X x₀ E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_pt : ∀ x : X, CauchySeq fun n ↦ u n x := fun x ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      let C : ℝ := 1 + φ (nndist x x₀)
      have hC : 0 < C := by linarith [φ.apply_nonneg (nndist x x₀)]
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      exact (norm_apply_le_mul_norm (u m - u n) x).trans_lt
        ((mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hC).trans_eq
          (mul_div_cancel₀ ε hC.ne'))
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy_pt x)
  obtain ⟨hg_lip, hsem_lim⟩ := isPhiLipschitz_of_tendsto_seminorm (fun n ↦ (u n).isPhiLipschitz) hg
    fun {ε} hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun n hn m hm ↦ (lipSeminorm_le_norm (u n - u m)).trans
        (by simpa [dist_eq_norm] using (hN n hn m hm).le)⟩
  refine ⟨⟨g, hg_lip⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg x₀) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hsem_lim (by positivity : 0 < ε / 3)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hpt : ‖u n x₀ - g x₀‖ < ε / 2 := by simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
  have hsem := hN₂ n (le_of_max_le_right hn)
  rw [dist_eq_norm, norm_def, sub_apply]
  change ‖u n x₀ - g x₀‖ + lipSeminorm φ (⇑(u n) - g) < ε; linarith
end MetricNormedGroup

section NormedSpace
variable {𝕜 : Type*} [NormedField 𝕜] {φ : ComparisonFunction} {X : Type*} [MetricSpace X]
  {x₀ : X} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instSMul : SMul 𝕜 (LipSpace φ X x₀ E) :=
  ⟨fun c f ↦ ⟨c • ⇑f, by exact f.isPhiLipschitz.smul c⟩⟩
instance : IsSMulApply 𝕜 (LipSpace φ X x₀ E) where
instance instModule : Module 𝕜 (LipSpace φ X x₀ E) := fast_instance% FunLike.module
instance instNormedSpace : NormedSpace 𝕜 (LipSpace φ X x₀ E) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, smul_apply, FunLike.coe_smul, norm_smul, lipSeminorm_smul, mul_add]

variable (𝕜 φ X x₀ E) in
/-- Point evaluation `f ↦ f x` as a continuous linear map `LipSpace φ X x₀ E →L[𝕜] E`. -/
noncomputable def evalCLM (x : X) : LipSpace φ X x₀ E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x, map_add' := by intro _ _; rfl, map_smul' := by intro _ _; rfl }
    (1 + φ (nndist x x₀)) (by intro f; exact norm_apply_le_mul_norm f x)
@[simp, grind =] theorem evalCLM_apply (x : X) (f : LipSpace φ X x₀ E) :
    evalCLM 𝕜 φ X x₀ E x f = f x := rfl

variable (𝕜 φ X x₀ E) in
/-- Change-of-basepoint continuous linear map from `LipSpace φ X x₀ E` to `LipSpace φ X x₁ E`. -/
noncomputable def changeBasepointCLM (x₁ : X) : LipSpace φ X x₀ E →L[𝕜] LipSpace φ X x₁ E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f, f.isPhiLipschitz⟩
      map_add' := by intro _ _; rfl
      map_smul' := by intro _ _; rfl }
    (1 + φ (nndist x₁ x₀))
    (by
      intro f; change ‖f x₁‖ + lipSeminorm φ f ≤ (1 + φ (nndist x₁ x₀)) * (‖f x₀‖ + lipSeminorm φ f)
      have := norm_apply_le f x₁; have := norm_nonneg (f x₀); have := φ.apply_nonneg (nndist x₁ x₀)
      nlinarith)

variable (𝕜 φ X x₀ E) in
/-- Change-of-basepoint continuous linear equivalence between `LipSpace φ X x₀ E` and
`LipSpace φ X x₁ E`. -/
noncomputable def changeBasepointCLE (x₁ : X) : LipSpace φ X x₀ E ≃L[𝕜] LipSpace φ X x₁ E :=
  ContinuousLinearEquiv.equivOfInverse
    (changeBasepointCLM 𝕜 φ X x₀ E x₁) (changeBasepointCLM 𝕜 φ X x₁ E x₀)
    (by intro _; rfl) (by intro _; rfl)
@[simp, grind =] theorem changeBasepointCLE_apply (x₁ : X) (f : LipSpace φ X x₀ E) (x : X) :
    changeBasepointCLE 𝕜 φ X x₀ E x₁ f x = f x := rfl
@[simp, grind =] theorem changeBasepointCLE_symm_apply (x₁ : X) (f : LipSpace φ X x₁ E) (x : X) :
    (changeBasepointCLE 𝕜 φ X x₀ E x₁).symm f x = f x := rfl

private theorem eLipSeminorm_comp_ofMetric (φ : ComparisonFunction) (g : X → E) :
    eLipSeminorm idComparison (g ∘ ComparisonMetric.ofMetric (φ := φ)) = eLipSeminorm φ g := by
  let e : OffDiag (ComparisonMetric φ X) ≃ OffDiag X :=
    { toFun := fun p ↦ ⟨(ComparisonMetric.ofMetric p.1.1, ComparisonMetric.ofMetric p.1.2),
        fun h ↦ p.2 (ComparisonMetric.ofMetric.injective h)⟩
      invFun := fun p ↦ ⟨(ComparisonMetric.toMetric φ p.1.1, ComparisonMetric.toMetric φ p.1.2),
        fun h ↦ p.2 ((ComparisonMetric.toMetric φ).injective h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eLipSeminorm, eLipSeminorm, ← Equiv.iSup_comp e]; exact iSup_congr fun _ ↦ rfl

variable (𝕜 φ X x₀ E) in
/-- Isometric linear equivalence between $\mathrm{Lip}_\varphi(X, E)$ and
$\mathrm{Lip}((X, d_\varphi), E)$ when both spaces carry the same distinguished basepoint. -/
noncomputable def comparisonMetricLIE :
    LipSpace φ X x₀ E ≃ₗᵢ[𝕜]
      LipSpace idComparison (ComparisonMetric φ X) (ComparisonMetric.toMetric φ x₀) E where
  toFun f := ⟨f ∘ ComparisonMetric.ofMetric, by
    rw [IsPhiLipschitz, eLipSeminorm_comp_ofMetric]; exact f.isPhiLipschitz⟩
  invFun g := ⟨g ∘ ComparisonMetric.toMetric φ, by
    have h := g.isPhiLipschitz; rwa [IsPhiLipschitz, ← eLipSeminorm_comp_ofMetric φ]⟩
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl
  map_add' := by intro _ _; rfl
  map_smul' := by intro _ _; rfl
  norm_map' := by
    intro f
    change ‖f x₀‖ + (eLipSeminorm idComparison (⇑f ∘ ComparisonMetric.ofMetric)).toReal =
      ‖f x₀‖ + (eLipSeminorm φ ⇑f).toReal
    rw [eLipSeminorm_comp_ofMetric]
@[simp, grind =] theorem comparisonMetricLIE_apply (f : LipSpace φ X x₀ E)
    (y : ComparisonMetric φ X) :
    comparisonMetricLIE 𝕜 φ X x₀ E f y = f (ComparisonMetric.ofMetric y) := rfl
@[simp, grind =] theorem comparisonMetricLIE_symm_apply
    (g : LipSpace idComparison (ComparisonMetric φ X) (ComparisonMetric.toMetric φ x₀) E) (x : X) :
    (comparisonMetricLIE 𝕜 φ X x₀ E).symm g x = g (ComparisonMetric.toMetric φ x) := rfl
end NormedSpace
end LipSpace

/-! ### Bounded $\varphi$-Lipschitz space $\mathrm{BLip}_\varphi(X, E)$ -/

/-- The space $\mathrm{BLip}_\varphi(X, E)$ of bounded $\varphi$-Lipschitz mappings
$f \colon X \to E$, equipped with norm $\|f\|_\infty + |f|_\varphi$. -/
@[ext] structure BLipSpace (φ : ComparisonFunction) (X : Type*) [MetricSpace X]
    (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying bounded continuous map `X →ᵇ E` of an element of `BLip_φ(X, E)`. -/
  toBCF : X →ᵇ E
  /-- Proof that the underlying map has finite `φ`-Lipschitz seminorm. -/
  isPhiLipschitz' : IsPhiLipschitz φ toBCF

namespace BLipSpace
section MetricNormedGroup
variable {φ : ComparisonFunction} {X : Type*} [MetricSpace X] {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (BLipSpace φ X E) X E where
  coe f := ⇑f.toBCF
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
instance instContinuousMapClass : ContinuousMapClass (BLipSpace φ X E) X E where
  map_continuous f := by exact f.toBCF.continuous
@[simp, grind =] theorem coe_toBCF (f : BLipSpace φ X E) : ⇑f.toBCF = ⇑f := rfl
@[simp, grind =] theorem toBCF_apply (f : BLipSpace φ X E) (x : X) : f.toBCF x = f x := rfl
@[simp, grind =] theorem coe_mk (f : X →ᵇ E) (hf : IsPhiLipschitz φ f) : ⇑(mk f hf) = ⇑f := rfl
theorem isPhiLipschitz (f : BLipSpace φ X E) : IsPhiLipschitz φ f := f.isPhiLipschitz'

/-- Construct an element of `BLipSpace φ X E` from a $\varphi$-Lipschitz map `f : X → E` and a
uniform norm bound `∀ x, ‖f x‖ ≤ M`. -/
noncomputable def ofNormLe (f : X → E) (hf : IsPhiLipschitz φ f) (M : ℝ)
    (hM : ∀ x : X, ‖f x‖ ≤ M) : BLipSpace φ X E :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup f (by exact hf.continuous) M hM, by exact hf⟩
@[simp, grind =] theorem ofNormLe_apply (f : X → E) (hf : IsPhiLipschitz φ f) (M : ℝ)
    (hM : ∀ x : X, ‖f x‖ ≤ M) (x : X) : ofNormLe f hf M hM x = f x := rfl

noncomputable instance instZero : Zero (BLipSpace φ X E) := ⟨⟨0, by exact IsPhiLipschitz.zero φ⟩⟩
instance : IsZeroApply (BLipSpace φ X E) where
noncomputable instance instAdd : Add (BLipSpace φ X E) :=
  ⟨fun f g ↦ ⟨f.toBCF + g.toBCF, by exact f.isPhiLipschitz.add g.isPhiLipschitz⟩⟩
instance : IsAddApply (BLipSpace φ X E) where
noncomputable instance instNeg : Neg (BLipSpace φ X E) :=
  ⟨fun f ↦ ⟨-f.toBCF, by exact f.isPhiLipschitz.neg⟩⟩
instance : IsNegApply (BLipSpace φ X E) where
noncomputable instance instSub : Sub (BLipSpace φ X E) :=
  ⟨fun f g ↦ ⟨f.toBCF - g.toBCF, by exact f.isPhiLipschitz.sub g.isPhiLipschitz⟩⟩
instance : IsSubApply (BLipSpace φ X E) where
noncomputable instance instSMulNat : SMul ℕ (BLipSpace φ X E) :=
  ⟨fun n f ↦ ⟨n • f.toBCF, by exact f.isPhiLipschitz.nsmul n⟩⟩
instance : IsSMulApply ℕ (BLipSpace φ X E) where
noncomputable instance instSMulInt : SMul ℤ (BLipSpace φ X E) :=
  ⟨fun z f ↦ ⟨z • f.toBCF, by exact f.isPhiLipschitz.zsmul z⟩⟩
instance : IsSMulApply ℤ (BLipSpace φ X E) where
@[simp, grind =] theorem toBCF_zero : (0 : BLipSpace φ X E).toBCF = 0 := rfl
@[simp, grind =] theorem toBCF_add (f g : BLipSpace φ X E) :
    (f + g).toBCF = f.toBCF + g.toBCF := rfl
@[simp, grind =] theorem toBCF_neg (f : BLipSpace φ X E) : (-f).toBCF = -f.toBCF := rfl
@[simp, grind =] theorem toBCF_sub (f g : BLipSpace φ X E) :
    (f - g).toBCF = f.toBCF - g.toBCF := rfl
noncomputable instance instAddCommGroup : AddCommGroup (BLipSpace φ X E) :=
  fast_instance% FunLike.addCommGroup

/-- Additive group norm $\|f\|_\infty + |f|_\varphi$ on `BLipSpace φ X E`. -/
noncomputable def addGroupNorm : AddGroupNorm (BLipSpace φ X E) where
  toFun f := ‖f.toBCF‖ + lipSeminorm φ f
  map_zero' := by simp
  add_le' := by
    intro f g; have hbcf : ‖(f + g).toBCF‖ ≤ ‖f.toBCF‖ + ‖g.toBCF‖ := norm_add_le f.toBCF g.toBCF
    have hsem := lipSeminorm_add_le f.isPhiLipschitz g.isPhiLipschitz
    change ‖(f + g).toBCF‖ + lipSeminorm φ (⇑f + ⇑g) ≤
      (‖f.toBCF‖ + lipSeminorm φ f) + (‖g.toBCF‖ + lipSeminorm φ g); linarith
  neg' := by intro f; simp
  eq_zero_of_map_eq_zero' := by
    intro f h
    have hbcf0 : ‖f.toBCF‖ = 0 :=
      le_antisymm (by linarith [lipSeminorm_nonneg φ f]) (norm_nonneg _)
    exact BLipSpace.ext (norm_eq_zero.mp hbcf0)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BLipSpace φ X E) :=
  addGroupNorm.toNormedAddCommGroup
/-- Explicit formula for the norm on `BLipSpace φ X E`: `‖f‖ = ‖f.toBCF‖ + lipSeminorm φ f`. -/
theorem norm_eq (f : BLipSpace φ X E) : ‖f‖ = ‖f.toBCF‖ + lipSeminorm φ f := rfl
theorem norm_toBCF_le (f : BLipSpace φ X E) : ‖f.toBCF‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (lipSeminorm_nonneg φ f)
theorem lipSeminorm_le_norm (f : BLipSpace φ X E) : lipSeminorm φ f ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg f.toBCF)
theorem norm_apply_le (f : BLipSpace φ X E) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm f.toBCF x).trans (norm_toBCF_le f)

/-- Canonical inclusion of `BLipSpace φ X E` into `LipSpace φ X x₀ E`. -/
def toLipSpace (x₀ : X) (f : BLipSpace φ X E) : LipSpace φ X x₀ E := ⟨f, by exact f.isPhiLipschitz⟩
@[simp, grind =] theorem coe_toLipSpace (x₀ : X) (f : BLipSpace φ X E) :
    ⇑(f.toLipSpace x₀) = ⇑f := rfl
@[simp, grind =] theorem toLipSpace_apply (x₀ : X) (f : BLipSpace φ X E) (x : X) :
    f.toLipSpace x₀ x = f x := rfl
theorem norm_toLipSpace_le (x₀ : X) (f : BLipSpace φ X E) : ‖f.toLipSpace x₀‖ ≤ ‖f‖ :=
  add_le_add (BoundedContinuousFunction.norm_coe_le_norm f.toBCF x₀) le_rfl

/-- Completeness of `BLipSpace φ X E` when the target space `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (BLipSpace φ X E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_bcf : CauchySeq fun n ↦ (u n).toBCF :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        rw [dist_eq_norm]
        exact (norm_toBCF_le (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  obtain ⟨gBCF, hgBCF⟩ := cauchySeq_tendsto_of_complete hcauchy_bcf
  have hg_pt : ∀ x : X, Tendsto (fun n ↦ u n x) atTop (𝓝 (gBCF x)) :=
    fun x ↦ (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hgBCF).tendsto_at x
  obtain ⟨hg_lip, hsem_lim⟩ :=
    isPhiLipschitz_of_tendsto_seminorm (fun n ↦ (u n).isPhiLipschitz) hg_pt fun {ε} hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun n hn m hm ↦ (lipSeminorm_le_norm (u n - u m)).trans
        (by simpa [dist_eq_norm] using (hN n hn m hm).le)⟩
  refine ⟨⟨gBCF, hg_lip⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hgBCF (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hsem_lim (by positivity : 0 < ε / 3)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hbcf : ‖(u n).toBCF - gBCF‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
  have hsem := hN₂ n (le_of_max_le_right hn)
  rw [dist_eq_norm, norm_eq, toBCF_sub]
  change ‖(u n).toBCF - gBCF‖ + lipSeminorm φ (⇑(u n) - ⇑gBCF) < ε; linarith

private theorem bounded_domain_lip_norm_le {x₀ : X} {R : ℝ}
    (hR : (Set.univ : Set X) ⊆ Metric.closedBall x₀ R) (g : LipSpace φ X x₀ E) (x : X) :
    ‖g x‖ ≤ (1 + φ (Real.toNNReal R)) * ‖g‖ := by
  have hx : dist x x₀ ≤ R := Metric.mem_closedBall.mp (hR (Set.mem_univ x))
  have hnnd : nndist x x₀ ≤ Real.toNNReal R :=
    (Real.le_toNNReal_iff_coe_le (dist_nonneg.trans hx)).mpr hx
  have h3 : φ (nndist x x₀) ≤ φ (Real.toNNReal R) := φ.monotone hnnd
  have := norm_nonneg (g x₀); have h1 := lipSeminorm_nonneg φ g; have := φ.apply_nonneg R.toNNReal
  calc
    ‖g x‖ ≤ ‖g x₀‖ + lipSeminorm φ g * φ (nndist x x₀) := LipSpace.norm_apply_le g x
    _ ≤ ‖g x₀‖ + lipSeminorm φ g * φ (Real.toNNReal R) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 h1)
    _ ≤ (1 + φ (Real.toNNReal R)) * (‖g x₀‖ + lipSeminorm φ g) := by nlinarith
    _ = (1 + φ (Real.toNNReal R)) * ‖g‖ := rfl
end MetricNormedGroup

section NormedSpace
variable {𝕜 : Type*} [NormedField 𝕜] {φ : ComparisonFunction} {X : Type*} [MetricSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

noncomputable instance instSMul : SMul 𝕜 (BLipSpace φ X E) :=
  ⟨fun c f ↦ ⟨c • f.toBCF, by exact f.isPhiLipschitz.smul c⟩⟩
instance : IsSMulApply 𝕜 (BLipSpace φ X E) where
@[simp, grind =] theorem toBCF_smul (c : 𝕜) (f : BLipSpace φ X E) :
    (c • f).toBCF = c • f.toBCF := rfl
noncomputable instance instModule : Module 𝕜 (BLipSpace φ X E) := fast_instance% FunLike.module
noncomputable instance instNormedSpace : NormedSpace 𝕜 (BLipSpace φ X E) where
  norm_smul_le c f := by
    rw [norm_eq, norm_eq, toBCF_smul, FunLike.coe_smul, lipSeminorm_smul, mul_add]
    exact add_le_add (norm_smul_le c f.toBCF) le_rfl

variable (𝕜 φ X E) in
/-- Inclusion of `BLipSpace φ X E` into `LipSpace φ X x₀ E` as a continuous linear map. -/
noncomputable def toLipSpaceCLM (x₀ : X) : BLipSpace φ X E →L[𝕜] LipSpace φ X x₀ E :=
  LinearMap.mkContinuous
    { toFun := toLipSpace x₀, map_add' := by intro _ _; rfl, map_smul' := by intro _ _; rfl }
    1 (by intro f; simpa using norm_toLipSpace_le x₀ f)
@[simp, grind =] theorem toLipSpaceCLM_apply (x₀ : X) (f : BLipSpace φ X E) (x : X) :
    toLipSpaceCLM 𝕜 φ X E x₀ f x = f x := rfl

variable (𝕜 φ X E) in
/-- When the metric space `X` has bounded diameter (`Bornology.IsBounded (Set.univ : Set X)`),
`BLipSpace φ X E` and `LipSpace φ X x₀ E` are topologically linearly isomorphic. -/
noncomputable def equivLipSpaceCLE (x₀ : X) (hb : Bornology.IsBounded (Set.univ : Set X)) :
    BLipSpace φ X E ≃L[𝕜] LipSpace φ X x₀ E :=
  let R₀ : ℝ≥0 := Real.toNNReal ((Metric.isBounded_iff_subset_closedBall x₀).mp hb).choose
  ContinuousLinearEquiv.equivOfInverse (toLipSpaceCLM 𝕜 φ X E x₀)
    (LinearMap.mkContinuous
      { toFun := fun g ↦
          ofNormLe g g.isPhiLipschitz ((1 + φ R₀) * ‖g‖)
            (by
              exact bounded_domain_lip_norm_le
                ((Metric.isBounded_iff_subset_closedBall x₀).mp hb).choose_spec g)
        map_add' := by intro _ _; ext x; rfl
        map_smul' := by intro _ _; ext x; rfl }
      (2 + φ R₀)
      (by
        intro g; have hspec := ((Metric.isBounded_iff_subset_closedBall x₀).mp hb).choose_spec
        have hC : 0 ≤ (1 + φ R₀) * ‖g‖ :=
          mul_nonneg (by linarith [φ.apply_nonneg R₀]) (norm_nonneg g)
        have hbcf : ‖(ofNormLe g g.isPhiLipschitz ((1 + φ R₀) * ‖g‖)
            (bounded_domain_lip_norm_le hspec g)).toBCF‖ ≤ (1 + φ R₀) * ‖g‖ :=
          BoundedContinuousFunction.norm_ofNormedAddCommGroup_le g.isPhiLipschitz.continuous hC
            (bounded_domain_lip_norm_le hspec g)
        have hsem := LipSpace.lipSeminorm_le_norm g
        change ‖(ofNormLe g g.isPhiLipschitz ((1 + φ R₀) * ‖g‖)
          (bounded_domain_lip_norm_le hspec g)).toBCF‖ + lipSeminorm φ g ≤ (2 + φ R₀) * ‖g‖
        linarith))
    (by intro f; ext x; rfl) (by intro g; ext x; rfl)
@[simp, grind =] theorem equivLipSpaceCLE_apply (x₀ : X)
    (hb : Bornology.IsBounded (Set.univ : Set X)) (f : BLipSpace φ X E) (x : X) :
    equivLipSpaceCLE 𝕜 φ X E x₀ hb f x = f x := rfl
@[simp, grind =] theorem equivLipSpaceCLE_symm_apply (x₀ : X)
    (hb : Bornology.IsBounded (Set.univ : Set X)) (g : LipSpace φ X x₀ E) (x : X) :
    (equivLipSpaceCLE 𝕜 φ X E x₀ hb).symm g x = g x := rfl

variable (𝕜 φ X E) in
/-- On a compact metric space `X`, `BLipSpace φ X E` and `LipSpace φ X x₀ E` are topologically
linearly isomorphic with equivalent norms. -/
noncomputable def equivLipSpaceOfCompactCLE [CompactSpace X] (x₀ : X) :
    BLipSpace φ X E ≃L[𝕜] LipSpace φ X x₀ E :=
  equivLipSpaceCLE 𝕜 φ X E x₀ (by exact isCompact_univ.isBounded)
@[simp, grind =] theorem equivLipSpaceOfCompactCLE_apply [CompactSpace X] (x₀ : X)
    (f : BLipSpace φ X E) (x : X) : equivLipSpaceOfCompactCLE 𝕜 φ X E x₀ f x = f x := rfl
@[simp, grind =] theorem equivLipSpaceOfCompactCLE_symm_apply [CompactSpace X] (x₀ : X)
    (g : LipSpace φ X x₀ E) (x : X) : (equivLipSpaceOfCompactCLE 𝕜 φ X E x₀).symm g x = g x := rfl
end NormedSpace
end BLipSpace

/-! ### Basepoint-vanishing space $\mathrm{Lip}_0(X, E)$ and quotient isometry -/

/-- The closed submodule $\{f \in \mathrm{Lip}(X, E) \mid f(x_0) = 0\}$ of Lipschitz functions
vanishing at the basepoint $x_0$. -/
noncomputable def lipZeroSubmodule (𝕜 : Type*) [NormedField 𝕜]
    (X : Type*) [MetricSpace X] (x₀ : X) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (LipSpace idComparison X x₀ E) :=
  LinearMap.ker (LipSpace.evalCLM 𝕜 idComparison X x₀ E x₀).toLinearMap
@[simp, grind =] theorem mem_lipZeroSubmodule_iff {𝕜 : Type*} [NormedField 𝕜]
    {X : Type*} [MetricSpace X] {x₀ : X} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : LipSpace idComparison X x₀ E} :
    f ∈ lipZeroSubmodule 𝕜 X x₀ E ↔ f x₀ = 0 := Iff.rfl
theorem isClosed_lipZeroSubmodule (𝕜 : Type*) [NormedField 𝕜]
    (X : Type*) [MetricSpace X] (x₀ : X) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsClosed (lipZeroSubmodule 𝕜 X x₀ E : Set (LipSpace idComparison X x₀ E)) :=
  ContinuousLinearMap.isClosed_ker (LipSpace.evalCLM 𝕜 idComparison X x₀ E x₀)
instance instIsClosedLipZeroSubmodule (𝕜 : Type*) [NormedField 𝕜]
    (X : Type*) [MetricSpace X] (x₀ : X) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsClosed (lipZeroSubmodule 𝕜 X x₀ E : Set (LipSpace idComparison X x₀ E)) := by
  exact isClosed_lipZeroSubmodule 𝕜 X x₀ E

/-- The space $\mathrm{Lip}_0(X, E)$ of Lipschitz mappings $f \colon X \to E$ vanishing at the
distinguished basepoint $x_0 \in X$, endowed with the Lipschitz norm $\|f\| = |f|_1$. -/
@[ext] structure LipZeroSpace (X : Type*) [MetricSpace X] (x₀ : X)
    (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying map `X → E` of an element of `Lip_0(X, E)`. -/
  toFun : X → E
  /-- Proof that `toFun` is Lipschitz (`idComparison`-Lipschitz). -/
  isPhiLipschitz' : IsPhiLipschitz idComparison toFun
  /-- Vanishing at the distinguished basepoint `x₀`. -/
  map_basepoint' : toFun x₀ = 0

namespace LipZeroSpace
section MetricNormedGroup
variable {X : Type*} [MetricSpace X] {x₀ : X} {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (LipZeroSpace X x₀ E) X E where
  coe := LipZeroSpace.toFun
  coe_injective f g h := by cases f; cases g; congr
instance instContinuousMapClass : ContinuousMapClass (LipZeroSpace X x₀ E) X E where
  map_continuous f := by exact f.isPhiLipschitz'.continuous
@[simp, grind =] theorem coe_mk (f : X → E) (hf : IsPhiLipschitz idComparison f) (h₀ : f x₀ = 0) :
    ⇑(mk f hf h₀) = f := rfl
@[simp, grind =] theorem map_basepoint (f : LipZeroSpace X x₀ E) : f x₀ = 0 := f.map_basepoint'
theorem isPhiLipschitz (f : LipZeroSpace X x₀ E) : IsPhiLipschitz idComparison f :=
  f.isPhiLipschitz'
/-- Canonical inclusion of `LipZeroSpace X x₀ E` into `LipSpace idComparison X x₀ E`. -/
def toLipSpace (f : LipZeroSpace X x₀ E) : LipSpace idComparison X x₀ E :=
  ⟨f, by exact f.isPhiLipschitz⟩
@[simp, grind =] theorem coe_toLipSpace (f : LipZeroSpace X x₀ E) : ⇑f.toLipSpace = ⇑f := rfl
@[simp, grind =] theorem toLipSpace_apply (f : LipZeroSpace X x₀ E) (x : X) :
    f.toLipSpace x = f x := rfl

instance instZero : Zero (LipZeroSpace X x₀ E) :=
  ⟨⟨0, by exact IsPhiLipschitz.zero idComparison, by rfl⟩⟩
instance : IsZeroApply (LipZeroSpace X x₀ E) where
instance instAdd : Add (LipZeroSpace X x₀ E) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, by exact f.isPhiLipschitz.add g.isPhiLipschitz, by simp⟩⟩
instance : IsAddApply (LipZeroSpace X x₀ E) where
instance instNeg : Neg (LipZeroSpace X x₀ E) :=
  ⟨fun f ↦ ⟨-⇑f, by exact f.isPhiLipschitz.neg, by simp⟩⟩
instance : IsNegApply (LipZeroSpace X x₀ E) where
instance instSub : Sub (LipZeroSpace X x₀ E) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, by exact f.isPhiLipschitz.sub g.isPhiLipschitz, by simp⟩⟩
instance : IsSubApply (LipZeroSpace X x₀ E) where
instance instSMulNat : SMul ℕ (LipZeroSpace X x₀ E) :=
  ⟨fun n f ↦ ⟨n • ⇑f, by exact f.isPhiLipschitz.nsmul n, by simp⟩⟩
instance : IsSMulApply ℕ (LipZeroSpace X x₀ E) where
instance instSMulInt : SMul ℤ (LipZeroSpace X x₀ E) :=
  ⟨fun z f ↦ ⟨z • ⇑f, by exact f.isPhiLipschitz.zsmul z, by simp⟩⟩
instance : IsSMulApply ℤ (LipZeroSpace X x₀ E) where
instance instAddCommGroup : AddCommGroup (LipZeroSpace X x₀ E) :=
  fast_instance% FunLike.addCommGroup

/-- Additive group norm $\|f\| = |f|_1$ on `LipZeroSpace X x₀ E`. -/
noncomputable def addGroupNorm : AddGroupNorm (LipZeroSpace X x₀ E) where
  toFun f := lipSeminorm idComparison f
  map_zero' := by simp
  add_le' := by intro f g; exact lipSeminorm_add_le f.isPhiLipschitz g.isPhiLipschitz
  neg' := by intro f; simp
  eq_zero_of_map_eq_zero' := by
    intro f h; have hnorm : ‖f.toLipSpace‖ = 0 := by simp [LipSpace.norm_def, h]
    have heq : f.toLipSpace = 0 := norm_eq_zero.mp hnorm; ext x; exact DFunLike.congr_fun heq x

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LipZeroSpace X x₀ E) :=
  addGroupNorm.toNormedAddCommGroup
/-- Explicit formula for the norm on `LipZeroSpace X x₀ E`: `‖f‖ = lipSeminorm idComparison f`. -/
theorem norm_def (f : LipZeroSpace X x₀ E) : ‖f‖ = lipSeminorm idComparison f := rfl
@[simp, grind =] theorem norm_toLipSpace (f : LipZeroSpace X x₀ E) : ‖f.toLipSpace‖ = ‖f‖ := by
  simp [LipSpace.norm_def, norm_def]

theorem isometry_toLipSpace : Isometry (toLipSpace (X := X) (x₀ := x₀) (E := E)) :=
  Isometry.of_dist_eq fun f g ↦ by
    have hsub : f.toLipSpace - g.toLipSpace = (f - g).toLipSpace := by ext x; rfl
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_toLipSpace]
theorem range_toLipSpace :
    Set.range (toLipSpace (X := X) (x₀ := x₀) (E := E)) =
      {f : LipSpace idComparison X x₀ E | f x₀ = 0} := by
  ext f; exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.map_basepoint, fun hf ↦ ⟨⟨f, f.isPhiLipschitz, hf⟩, rfl⟩⟩
theorem isClosed_range_toLipSpace :
    IsClosed (Set.range (toLipSpace (X := X) (x₀ := x₀) (E := E))) := by
  rw [range_toLipSpace]
  refine isClosed_singleton.preimage (Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun {g} hgf ↦
    ?_⟩)
  rw [dist_eq_norm] at hgf ⊢; exact (LipSpace.norm_apply_basepoint_le (g - f)).trans_lt hgf

/-- Completeness of `LipZeroSpace X x₀ E` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (LipZeroSpace X x₀ E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq fun n ↦ (u n).toLipSpace :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [isometry_toLipSpace.dist_eq]; exact hN m hm n hn⟩
  obtain ⟨f, ⟨g, rfl⟩, hf_lim⟩ := cauchySeq_tendsto_of_isComplete
    isClosed_range_toLipSpace.isComplete (fun n ↦ ⟨u n, rfl⟩) hu'
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf_lim ε hε
  exact ⟨N, fun n hn ↦ by simpa [isometry_toLipSpace.dist_eq] using hN n hn⟩
end MetricNormedGroup

section NormedSpace
variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [MetricSpace X] {x₀ : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instSMul : SMul 𝕜 (LipZeroSpace X x₀ E) :=
  ⟨fun c f ↦ ⟨c • ⇑f, by exact f.isPhiLipschitz.smul c, by simp⟩⟩
instance : IsSMulApply 𝕜 (LipZeroSpace X x₀ E) where
instance instModule : Module 𝕜 (LipZeroSpace X x₀ E) := fast_instance% FunLike.module
instance instNormedSpace : NormedSpace 𝕜 (LipZeroSpace X x₀ E) where
  norm_smul_le c f := by rw [norm_def, norm_def, FunLike.coe_smul, lipSeminorm_smul]

variable (𝕜 X x₀ E) in
/-- Linear isometric embedding of `LipZeroSpace X x₀ E` into `LipSpace idComparison X x₀ E`. -/
noncomputable def toLipSpaceLIE : LipZeroSpace X x₀ E →ₗᵢ[𝕜] LipSpace idComparison X x₀ E where
  toFun := toLipSpace
  map_add' := by intro _ _; rfl
  map_smul' := by intro _ _; rfl
  norm_map' := by exact norm_toLipSpace
@[simp, grind =] theorem toLipSpaceLIE_apply (f : LipZeroSpace X x₀ E) (x : X) :
    toLipSpaceLIE 𝕜 X x₀ E f x = f x := rfl
theorem range_toLipSpaceLIE :
    Set.range (toLipSpaceLIE 𝕜 X x₀ E) =
      (lipZeroSubmodule 𝕜 X x₀ E : Set (LipSpace idComparison X x₀ E)) :=
  range_toLipSpace (X := X) (x₀ := x₀) (E := E)

variable (𝕜 X x₀ E) in
/-- Linear isometric equivalence between `LipZeroSpace X x₀ E` and `lipZeroSubmodule 𝕜 X x₀ E`. -/
noncomputable def equivSubmoduleLIE : LipZeroSpace X x₀ E ≃ₗᵢ[𝕜] lipZeroSubmodule 𝕜 X x₀ E where
  toFun f := ⟨f.toLipSpace, by exact f.map_basepoint⟩
  invFun g := ⟨g.1, by exact g.1.isPhiLipschitz, by exact g.2⟩
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl
  map_add' := by intro _ _; rfl
  map_smul' := by intro _ _; rfl
  norm_map' := by intro f; exact norm_toLipSpace f
end NormedSpace
end LipZeroSpace

/-- Linear inclusion of constant maps `E →ₗ[𝕜] LipSpace idComparison X x₀ E`. -/
noncomputable def constLipLinearMap (𝕜 : Type*) [NormedField 𝕜]
    (X : Type*) [MetricSpace X] (x₀ : X) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    E →ₗ[𝕜] LipSpace idComparison X x₀ E where
  toFun := LipSpace.const idComparison x₀
  map_add' := by intro _ _; ext x; rfl
  map_smul' := by intro _ _; ext x; rfl

/-- Isometric linear isomorphism $\mathrm{Lip}(X, E) / \mathrm{Lip}_0(X, E) \cong E$ induced by
evaluation at the distinguished basepoint $x_0 \in X$. -/
noncomputable def lipQuotientLipZeroLIE (𝕜 : Type*) [NormedField 𝕜]
    (X : Type*) [MetricSpace X] (x₀ : X) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (LipSpace idComparison X x₀ E ⧸ lipZeroSubmodule 𝕜 X x₀ E) ≃ₗᵢ[𝕜] E where
  toLinearEquiv := LinearEquiv.ofLinearMap
    ((lipZeroSubmodule 𝕜 X x₀ E).liftQ
      (LipSpace.evalCLM 𝕜 idComparison X x₀ E x₀).toLinearMap (by exact le_rfl))
    ((lipZeroSubmodule 𝕜 X x₀ E).mkQ.comp (constLipLinearMap 𝕜 X x₀ E))
    (by ext e; rfl)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ by
      change Submodule.Quotient.mk (LipSpace.const idComparison x₀ (f x₀)) =
        (Submodule.Quotient.mk f : LipSpace idComparison X x₀ E ⧸ lipZeroSubmodule 𝕜 X x₀ E)
      rw [Submodule.Quotient.eq]
      change (LipSpace.const idComparison x₀ (f x₀) - f) x₀ = 0; simp)
  norm_map' := by
    let S := lipZeroSubmodule 𝕜 X x₀ E
    intro q; induction q using Submodule.Quotient.induction_on with | _ f =>
      change ‖f x₀‖ = ‖(Submodule.Quotient.mk f : LipSpace idComparison X x₀ E ⧸ S)‖
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) ?_
      · obtain ⟨m, hm_eq, hm_norm⟩ :=
          Submodule.Quotient.norm_mk_lt (S := S) (Submodule.Quotient.mk f) hε
        have hfx₀ : f x₀ = m x₀ := (sub_eq_zero.mp ((Submodule.Quotient.eq S).mp hm_eq)).symm
        rw [hfx₀]; exact (LipSpace.norm_apply_basepoint_le m).trans_lt hm_norm
      · have hmk : (Submodule.Quotient.mk f : LipSpace idComparison X x₀ E ⧸ S) =
            Submodule.Quotient.mk (LipSpace.const idComparison x₀ (f x₀)) := by
          rw [Submodule.Quotient.eq]
          change (f - LipSpace.const idComparison x₀ (f x₀)) x₀ = 0; simp
        rw [hmk]; exact (Submodule.Quotient.norm_mk_le S _).trans_eq (LipSpace.norm_const _ _ _)

@[simp, grind =] theorem lipQuotientLipZeroLIE_mk {𝕜 : Type*} [NormedField 𝕜]
    {X : Type*} [MetricSpace X] {x₀ : X} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : LipSpace idComparison X x₀ E) :
    lipQuotientLipZeroLIE 𝕜 X x₀ E (Submodule.Quotient.mk f) = f x₀ := rfl
@[simp, grind =] theorem lipQuotientLipZeroLIE_symm_apply {𝕜 : Type*} [NormedField 𝕜]
    {X : Type*} [MetricSpace X] {x₀ : X} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (e : E) : (lipQuotientLipZeroLIE 𝕜 X x₀ E).symm e =
      Submodule.Quotient.mk (LipSpace.const idComparison x₀ e) := rfl

/-! ### De Leeuw's map $\Phi$ and isometric $\ell^1$-product embeddings -/

section DeLeeuw
variable {φ : ComparisonFunction} {X : Type*} [MetricSpace X] {x₀ : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- De Leeuw's difference-quotient function $\Phi(f)(x, y) = \frac{f(x) - f(y)}{\varphi(d(x, y))}$
on the off-diagonal space `OffDiag X`. -/
noncomputable def deLeeuwFun (φ : ComparisonFunction) (f : X → E) (p : OffDiag X) : E :=
  (φ (nndist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2)
@[simp, grind =] theorem deLeeuwFun_apply (φ : ComparisonFunction) (f : X → E) (p : OffDiag X) :
    deLeeuwFun φ f p = (φ (nndist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2) := rfl
@[grind =] theorem norm_deLeeuwFun (φ : ComparisonFunction) (f : X → E) (p : OffDiag X) :
    ‖deLeeuwFun φ f p‖ = ‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) := by
  rw [deLeeuwFun, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (φ.apply_pos p.nndist_fst_snd_pos), inv_mul_eq_div]
@[simp, grind =] theorem deLeeuwFun_zero (φ : ComparisonFunction) :
    deLeeuwFun φ (0 : X → E) = 0 := by ext p; simp [deLeeuwFun]
theorem deLeeuwFun_add (φ : ComparisonFunction) (f g : X → E) :
    deLeeuwFun φ (f + g) = deLeeuwFun φ f + deLeeuwFun φ g := by
  ext p; simp [deLeeuwFun, add_sub_add_comm, smul_add]
theorem deLeeuwFun_sub (φ : ComparisonFunction) (f g : X → E) :
    deLeeuwFun φ (f - g) = deLeeuwFun φ f - deLeeuwFun φ g := by
  ext p; simp [deLeeuwFun, sub_sub_sub_comm, smul_sub]

/-- For a $\varphi$-Lipschitz map `f : X → E`, `deLeeuwFun φ f` is continuous on `OffDiag X`. -/
theorem IsPhiLipschitz.continuous_deLeeuwFun {f : X → E} (hf : IsPhiLipschitz φ f) :
    Continuous (deLeeuwFun φ f) := by
  have hfst : Continuous (fun p : OffDiag X ↦ p.1.1) := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (fun p : OffDiag X ↦ p.1.2) := continuous_snd.comp continuous_subtype_val
  have hφ : Continuous (fun p : OffDiag X ↦ φ (nndist p.1.1 p.1.2)) :=
    φ.continuous.comp (continuous_nndist.comp (hfst.prodMk hsnd))
  exact (hφ.inv₀ fun p ↦ (φ.apply_pos p.nndist_fst_snd_pos).ne').smul
    ((hf.continuous.comp hfst).sub (hf.continuous.comp hsnd))

/-- De Leeuw's map on a $\varphi$-Lipschitz function `f : X → E` bundled as `OffDiag X →ᵇ E`. -/
noncomputable def deLeeuwBCF (φ : ComparisonFunction) (f : X → E) (hf : IsPhiLipschitz φ f) :
    OffDiag X →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (deLeeuwFun φ f)
    (by exact hf.continuous_deLeeuwFun) (lipSeminorm φ f)
    (by intro p; rw [norm_deLeeuwFun]; exact hf.div_le_lipSeminorm p.2)
@[simp, grind =] theorem coe_deLeeuwBCF (φ : ComparisonFunction) (f : X → E)
    (hf : IsPhiLipschitz φ f) : ⇑(deLeeuwBCF φ f hf) = deLeeuwFun φ f := rfl
@[simp, grind =] theorem deLeeuwBCF_apply (φ : ComparisonFunction) (f : X → E)
    (hf : IsPhiLipschitz φ f) (p : OffDiag X) :
    deLeeuwBCF φ f hf p = (φ (nndist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2) := rfl

/-- Isometric seminorm identity: `‖deLeeuwBCF φ f hf‖ = lipSeminorm φ f`. -/
@[simp, grind =] theorem norm_deLeeuwBCF (φ : ComparisonFunction) (f : X → E)
    (hf : IsPhiLipschitz φ f) : ‖deLeeuwBCF φ f hf‖ = lipSeminorm φ f := by
  refine le_antisymm
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (lipSeminorm_nonneg φ f) _) ?_
  rw [lipSeminorm_le_iff hf (norm_nonneg _)]; intro x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnnd : 0 < nndist x y := by exact_mod_cast dist_pos.mpr hxy
    have h := BoundedContinuousFunction.norm_coe_le_norm (deLeeuwBCF φ f hf) ⟨(x, y), hxy⟩
    rw [deLeeuwBCF_apply, ← deLeeuwFun_apply, norm_deLeeuwFun] at h
    exact (div_le_iff₀ (φ.apply_pos hnnd)).mp h

@[simp, grind =] theorem deLeeuwBCF_add (φ : ComparisonFunction) {f g : X → E}
    (hf : IsPhiLipschitz φ f) (hg : IsPhiLipschitz φ g) :
    deLeeuwBCF φ (f + g) (hf.add hg) = deLeeuwBCF φ f hf + deLeeuwBCF φ g hg := by
  ext p; simp only [add_apply, deLeeuwBCF_apply, Pi.add_apply, add_sub_add_comm, smul_add]
@[simp, grind =] theorem deLeeuwBCF_sub (φ : ComparisonFunction) {f g : X → E}
    (hf : IsPhiLipschitz φ f) (hg : IsPhiLipschitz φ g) :
    deLeeuwBCF φ (f - g) (hf.sub hg) = deLeeuwBCF φ f hf - deLeeuwBCF φ g hg := by
  ext p; simp only [sub_apply, deLeeuwBCF_apply, Pi.sub_apply, sub_sub_sub_comm, smul_sub]

/-- De Leeuw's map $\Phi \colon \mathrm{Lip}_\varphi(X, E) \to C_b(\tilde{X}, E)$ as a continuous
`ℝ`-linear operator. -/
noncomputable def deLeeuwMap : LipSpace φ X x₀ E →L[ℝ] (OffDiag X →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ deLeeuwBCF φ f f.isPhiLipschitz
      map_add' := by
        intro f g; ext p; simp only [add_apply, deLeeuwBCF_apply, add_sub_add_comm, smul_add]
      map_smul' := by
        intro c f; ext p; simp only [RingHom.id_apply, smul_apply, deLeeuwBCF_apply]
        rw [← smul_sub, smul_comm] }
    1
    (by
      intro f; rw [one_mul]
      exact (norm_deLeeuwBCF φ f f.isPhiLipschitz).trans_le (LipSpace.lipSeminorm_le_norm f))

@[simp, grind =] theorem deLeeuwMap_apply (f : LipSpace φ X x₀ E) (p : OffDiag X) :
    deLeeuwMap f p = (φ (nndist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2) := rfl
theorem deLeeuwMap_eq_deLeeuwBCF (f : LipSpace φ X x₀ E) :
    deLeeuwMap f = deLeeuwBCF φ f f.isPhiLipschitz := rfl
@[simp, grind =] theorem norm_deLeeuwMap (f : LipSpace φ X x₀ E) :
    ‖deLeeuwMap f‖ = lipSeminorm φ f := norm_deLeeuwBCF φ f f.isPhiLipschitz

/-- De Leeuw's map as a continuous `𝕜`-linear operator over any `RCLike` scalar field `𝕜`. -/
noncomputable def deLeeuwMapK (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] :
    LipSpace φ X x₀ E →L[𝕜] (OffDiag X →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ deLeeuwBCF φ f f.isPhiLipschitz
      map_add' := by
        intro f g; ext p; simp only [add_apply, deLeeuwBCF_apply, add_sub_add_comm, smul_add]
      map_smul' := by
        intro c f; ext p; simp only [RingHom.id_apply, smul_apply, deLeeuwBCF_apply]
        rw [← smul_sub, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm] }
    1
    (by
      intro f; rw [one_mul]
      exact (norm_deLeeuwBCF φ f f.isPhiLipschitz).trans_le (LipSpace.lipSeminorm_le_norm f))

/-- Characterization of equality under de Leeuw's map: $\Phi(f) = \Phi(g)$ if and only if $f - g$
is constant on $X$. -/
theorem deLeeuwMap_eq_iff (f g : LipSpace φ X x₀ E) :
    deLeeuwMap f = deLeeuwMap g ↔ ∃ c : E, ∀ x : X, f x - g x = c := by
  refine ⟨fun h ↦ ⟨f x₀ - g x₀, fun x ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · by_cases hx : x = x₀
    · subst hx; rfl
    · have hp : deLeeuwMap f ⟨(x, x₀), hx⟩ = deLeeuwMap g ⟨(x, x₀), hx⟩ := DFunLike.congr_fun h _
      change (φ (nndist x x₀))⁻¹ • (f x - f x₀) = (φ (nndist x x₀))⁻¹ • (g x - g x₀) at hp
      have hne : φ (nndist x x₀) ≠ 0 := (φ.apply_pos (by exact_mod_cast dist_pos.mpr hx)).ne'
      have hsub : f x - f x₀ = g x - g x₀ := by
        simpa [smul_smul, mul_inv_cancel₀ hne] using congrArg (fun v : E ↦ φ (nndist x x₀) • v) hp
      calc
        f x - g x = (f x - f x₀) - (g x - g x₀) + (f x₀ - g x₀) := by abel
        _ = f x₀ - g x₀ := by rw [hsub, sub_self, zero_add]
  · ext p
    have hdiff : f p.1.1 - f p.1.2 = g p.1.1 - g p.1.2 := by
      calc
        f p.1.1 - f p.1.2 = (f p.1.1 - g p.1.1) - (f p.1.2 - g p.1.2) + (g p.1.1 - g p.1.2) := by
          abel
        _ = g p.1.1 - g p.1.2 := by rw [hc p.1.1, hc p.1.2, sub_self, zero_add]
    simp [hdiff]

/-- Isometric embedding of $\mathrm{Lip}_\varphi(X, E)$ into
$E \times_{\ell^1} C_b(\tilde{X}, E)$ given by $T(f) = (f(x_0), \Phi(f))$. -/
noncomputable def lipToProd (f : LipSpace φ X x₀ E) : WithLp 1 (E × (OffDiag X →ᵇ E)) :=
  WithLp.toLp 1 (f x₀, deLeeuwMap f)
@[simp, grind =] theorem lipToProd_fst (f : LipSpace φ X x₀ E) : (lipToProd f).fst = f x₀ := rfl
@[simp, grind =] theorem lipToProd_snd (f : LipSpace φ X x₀ E) :
    (lipToProd f).snd = deLeeuwMap f := rfl
@[simp, grind =] theorem norm_lipToProd (f : LipSpace φ X x₀ E) : ‖lipToProd f‖ = ‖f‖ := by
  rw [WithLp.prod_norm_eq_of_L1, lipToProd_fst, lipToProd_snd, norm_deLeeuwMap, LipSpace.norm_def]

/-- Linear isometric embedding version of `lipToProd`. -/
noncomputable def lipToProdLI : LipSpace φ X x₀ E →ₗᵢ[ℝ] WithLp 1 (E × (OffDiag X →ᵇ E)) where
  toFun := lipToProd
  map_add' := by
    intro f g; rw [lipToProd, lipToProd, lipToProd, ← WithLp.toLp_add]
    congr 1; exact Prod.ext rfl (map_add deLeeuwMap f g)
  map_smul' := by
    intro c f; rw [lipToProd, lipToProd, RingHom.id_apply, ← WithLp.toLp_smul]
    congr 1; exact Prod.ext rfl (map_smul deLeeuwMap c f)
  norm_map' := by exact norm_lipToProd

/-- `lipToProd` is an isometric embedding of `LipSpace φ X x₀ E` into the $\ell^1$ product. -/
theorem isometry_lipToProd : Isometry (lipToProd (φ := φ) (X := X) (x₀ := x₀) (E := E)) :=
  lipToProdLI.isometry

/-- Isometric embedding of $\mathrm{BLip}_\varphi(X, E)$ into
$C_b(X, E) \times_{\ell^1} C_b(\tilde{X}, E)$ given by $T(f) = (f, \Phi(f))$. -/
noncomputable def blipToProd (f : BLipSpace φ X E) : WithLp 1 ((X →ᵇ E) × (OffDiag X →ᵇ E)) :=
  WithLp.toLp 1 (f.toBCF, deLeeuwBCF φ f f.isPhiLipschitz)
@[simp, grind =] theorem blipToProd_fst (f : BLipSpace φ X E) : (blipToProd f).fst = f.toBCF := rfl
@[simp, grind =] theorem blipToProd_snd (f : BLipSpace φ X E) :
    (blipToProd f).snd = deLeeuwBCF φ f f.isPhiLipschitz := rfl
@[simp, grind =] theorem norm_blipToProd (f : BLipSpace φ X E) : ‖blipToProd f‖ = ‖f‖ := by
  rw [WithLp.prod_norm_eq_of_L1, blipToProd_fst, blipToProd_snd, norm_deLeeuwBCF,
    BLipSpace.norm_eq]

/-- Linear isometric embedding version of `blipToProd`. -/
noncomputable def blipToProdLI :
    BLipSpace φ X E →ₗᵢ[ℝ] WithLp 1 ((X →ᵇ E) × (OffDiag X →ᵇ E)) where
  toFun := blipToProd
  map_add' := by
    intro f g; rw [blipToProd, blipToProd, blipToProd, ← WithLp.toLp_add]
    congr 1; refine Prod.ext (BLipSpace.toBCF_add f g) ?_
    ext p; simp only [Prod.snd_add, add_apply, deLeeuwBCF_apply]; rw [add_sub_add_comm, smul_add]
  map_smul' := by
    intro c f; rw [blipToProd, blipToProd, RingHom.id_apply, ← WithLp.toLp_smul]
    congr 1; refine Prod.ext (BLipSpace.toBCF_smul c f) ?_
    ext p; dsimp only [Prod.smul_snd]; simp only [smul_apply, deLeeuwBCF_apply]
    rw [← smul_sub, smul_comm]
  norm_map' := by exact norm_blipToProd

/-- `blipToProd` is an isometric embedding of `BLipSpace φ X E` into the $\ell^1$ product. -/
theorem isometry_blipToProd : Isometry (blipToProd (φ := φ) (X := X) (E := E)) :=
  blipToProdLI.isometry
end DeLeeuw

end Papers.arxiv_2205_04543
