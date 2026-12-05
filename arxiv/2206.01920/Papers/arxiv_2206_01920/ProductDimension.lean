module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Prasad, S. Verma, "Fractal
   Interpolation Function On Products of the Sierpi\'nski Gaskets", arXiv:2206.01920,
   https://arxiv.org/abs/2206.01920, DOI: https://doi.org/10.1016/j.chaos.2022.112988. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2206_01920.SierpinskiGasket

import PaperLib.MeasureTheory.Geometric.PackingMeasure
import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering
import Papers.arxiv_2206_01920.GasketBarycentric

/-!
# Fractal Dimension of Product Sierpiński Gaskets and Hölder Graphs

This module establishes exact Hausdorff and upper box-counting dimensions for the Sierpiński
gasket $SG(p) \subseteq \mathbb{R}^2$ and the product Sierpiński gasket
$SG(p) \times SG(q) \subseteq \mathbb{R}^2 \times \mathbb{R}^2$, together with maximum oscillation
estimates and fractal dimension bounds for the graphs of Hölder continuous functions on
$SG(p) \times SG(q)$:

1. **Product cell geometry and box-counting upper bounds**: exact Euclidean diameter of symbolic
   product cells `Papers.arxiv_2206_01920.diam_prodCell_eq`, power-law internal covering bounds
   `Papers.arxiv_2206_01920.hasBoxScaling_sierpinskiGasket` and
   `Papers.arxiv_2206_01920.hasBoxScaling_sierpinskiProd`, and upper box-counting bounds
   `Papers.arxiv_2206_01920.upperBoxDim_sierpinskiGasket_le` and
   `Papers.arxiv_2206_01920.upperBoxDim_sierpinskiProd_le`.
2. **Self-similar Hausdorff dimension lower bounds and exact evaluations**: weighted and unweighted
   strictly nested self-similar covering lower bounds
   `Papers.arxiv_2206_01920.le_dimH_sierpinskiGasket` and
   `Papers.arxiv_2206_01920.le_dimH_sierpinskiProd`, yielding the exact evaluations
   $\dim_{\mathrm{H}}(SG(p)) = \overline{\dim}_{\mathrm{B}}(SG(p)) = \frac{\log 3}{\log 2}$ and
   $\dim_{\mathrm{H}}(SG(p) \times SG(q)) = \overline{\dim}_{\mathrm{B}}(SG(p) \times SG(q)) =
   2 \frac{\log 3}{\log 2}$.
3. **Maximum oscillation and Hölder graph dimension bounds**: maximum oscillation
   `Papers.arxiv_2206_01920.maxOscillation` ($R_f[S]$), symbolic cell oscillation decay
   `Papers.arxiv_2206_01920.maxOscillation_prodCell_le_of_holderOnWith`, power-law box scaling of
   Hölder graphs
   `Papers.arxiv_2206_01920.hasBoxScaling_graph_sierpinskiProd_of_holderOnWith`, and the
   fractal dimension sandwich
   `Papers.arxiv_2206_01920.dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith` and
   `Papers.arxiv_2206_01920.toReal_dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith`.

## Main declarations

- `Papers.arxiv_2206_01920.dist_le_of_mem_prodCell`, `Papers.arxiv_2206_01920.diam_prodCell_eq`
- `Papers.arxiv_2206_01920.hasBoxScaling_sierpinskiGasket`,
  `Papers.arxiv_2206_01920.upperBoxDim_sierpinskiGasket_le`,
  `Papers.arxiv_2206_01920.hasBoxScaling_sierpinskiProd`,
  `Papers.arxiv_2206_01920.upperBoxDim_sierpinskiProd_le`
- `Papers.arxiv_2206_01920.le_dimH_sierpinskiGasket`,
  `Papers.arxiv_2206_01920.dimH_sierpinskiGasket_eq`,
  `Papers.arxiv_2206_01920.upperBoxDim_sierpinskiGasket_eq`,
  `Papers.arxiv_2206_01920.le_dimH_sierpinskiProd`,
  `Papers.arxiv_2206_01920.dimH_sierpinskiProd_eq`,
  `Papers.arxiv_2206_01920.upperBoxDim_sierpinskiProd_eq`
- `Papers.arxiv_2206_01920.maxOscillation`, `Papers.arxiv_2206_01920.abs_sub_le_maxOscillation`,
  `Papers.arxiv_2206_01920.maxOscillation_nonneg`, `Papers.arxiv_2206_01920.maxOscillation_le`,
  `Papers.arxiv_2206_01920.maxOscillation_le_iff`,
  `Papers.arxiv_2206_01920.bddAbove_oscillation_of_holderOnWith`,
  `Papers.arxiv_2206_01920.maxOscillation_prodCell_le_of_holderOnWith`
- `Papers.arxiv_2206_01920.isCompact_graph_sierpinskiProd_of_holderOnWith`,
  `Papers.arxiv_2206_01920.le_dimH_graph_sierpinskiProd`,
  `Papers.arxiv_2206_01920.hasBoxScaling_graph_sierpinskiProd_of_holderOnWith`,
  `Papers.arxiv_2206_01920.dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith`,
  `Papers.arxiv_2206_01920.toReal_dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith`,
  `Papers.arxiv_2206_01920.dimH_and_upperBoxDim_graph_sierpinskiProd_of_lipschitzOnWith`

## Source correspondence

Formalizes the product gasket dimension and Hölder graph dimension estimates from
`arXiv:2206.01920` (`main.tex`):
- Section `sec:fd` (lines 346–365): maximum range $R_f[X]$ (`maxOscillation`), symbolic cell
  oscillation estimate (`maxOscillation_prodCell_le_of_holderOnWith`), exact Hausdorff and box
  dimensions of $SG' \times SG''$ (`dimH_sierpinskiProd_eq`, `upperBoxDim_sierpinskiProd_eq`),
  projection lower bound (`le_dimH_graph_sierpinskiProd`), and the Hölder graph dimension bounds
  (`dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith`,
  `toReal_dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section DyadicHelpers

open scoped ENNReal NNReal

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma one_lt_log_three_div_log_two : 1 < Real.log 3 / Real.log 2 :=
  (one_lt_div log_two_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
private lemma log_three_div_log_two_pos : 0 < Real.log 3 / Real.log 2 :=
  zero_lt_one.trans one_lt_log_three_div_log_two

private lemma two_rpow_log_three_div_log_two : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ log_two_pos.ne', Real.exp_log (by norm_num : (0 : ℝ) < 3)]

private lemma three_pow_eq_two_pow_rpow (n : ℕ) :
    (3 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ (Real.log 3 / Real.log 2) := by
  nth_rw 1 [← two_rpow_log_three_div_log_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma nine_pow_eq_two_pow_rpow (n : ℕ) :
    (9 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ (2 * (Real.log 3 / Real.log 2)) := by
  have h9 : (9 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ (2 : ℝ) := by
    rw [Real.rpow_ofNat, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h9, three_pow_eq_two_pow_rpow, ← Real.rpow_mul (by positivity), mul_comm]

private lemma nat_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2)]

private lemma exists_dyadic_scale {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n : ℕ, (1 / 2 : ℝ) ^ n * L ≤ δ ∧ (2 : ℝ) ^ n ≤ max 1 (2 * L) * δ⁻¹ := by
  classical
  have hex : ∃ n : ℕ, L ≤ (2 : ℝ) ^ n * δ := by
    refine ⟨⌊L / δ⌋₊ + 1, ?_⟩
    have hlt : L / δ < ((⌊L / δ⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (L / δ)
    exact ((div_lt_iff₀ hδ0).mp (hlt.trans_le (nat_le_two_pow_real _))).le
  let n := Nat.find hex
  have hn_le : L ≤ (2 : ℝ) ^ n * δ := Nat.find_spec hex
  have hhalf : (1 / 2 : ℝ) ^ n * L ≤ δ :=
    (mul_le_mul_of_nonneg_left hn_le (by positivity)).trans_eq
      (by rw [← mul_assoc, ← mul_pow]; norm_num)
  refine ⟨n, hhalf, ?_⟩
  have h1_le_inv : 1 ≤ δ⁻¹ := by rw [← inv_one]; exact inv_anti₀ hδ0 hδ1
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, pow_zero]
    exact (mul_one (1 : ℝ)).symm.trans_le
      (mul_le_mul (le_max_left 1 (2 * L)) h1_le_inv zero_le_one (by positivity [hL]))
  · obtain ⟨k, hnk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hk_gt : (2 : ℝ) ^ k * δ < L := lt_of_not_ge (Nat.find_min hex (by omega))
    have hn_div : (2 : ℝ) ^ n ≤ (2 * L) * δ⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hδ0, hnk, pow_succ']; linarith
    exact hn_div.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * L))
      (inv_nonneg.mpr hδ0.le))

private lemma one_add_mul_le_pow {d : ℝ} (hd : 0 ≤ d) (m : ℕ) :
    1 + (m : ℝ) * d ≤ (1 + d) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + d),
      show 0 ≤ (k : ℝ) * d ^ 2 by positivity]

end DyadicHelpers

section BoxDimensionBounds

open Set
open scoped ENNReal NNReal

/-- Pairwise Euclidean distance bound on a level-$n$ product cell
$L_{\boldsymbol{\omega}}(SG(p)) \times K_{\boldsymbol{\eta}}(SG(q))$: every pair of points lies
within distance $2^{-n} \sqrt{\ell_1^2 + \ell_2^2}$. -/
theorem dist_le_of_mem_prodCell {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {n : ℕ}
    {ω η : Dynamics.Word (Fin 3)} (hω : ω.length = n) (hη : η.length = n)
    {u v : PlaneProd} (hu : u ∈ prodCell p q ω η) (hv : v ∈ prodCell p q ω η) :
    dist u v ≤ (1 / 2 : ℝ) ^ n * Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2) := by
  have hd1 : dist u.fst v.fst ≤ (1 / 2 : ℝ) ^ n * ℓ₁ :=
    (Metric.dist_le_diam_of_mem (isCompact_gasketCell p ω).isBounded hu.1 hv.1).trans_eq
      (by rw [diam_gasketCell_eq hp ω, hω])
  have hd2 : dist u.snd v.snd ≤ (1 / 2 : ℝ) ^ n * ℓ₂ :=
    (Metric.dist_le_diam_of_mem (isCompact_gasketCell q η).isBounded hu.2 hv.2).trans_eq
      (by rw [diam_gasketCell_eq hq η, hη])
  have hsq : dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 ≤
      ((1 / 2 : ℝ) ^ n) ^ 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) := by
    nlinarith [pow_le_pow_left₀ dist_nonneg hd1 2, pow_le_pow_left₀ dist_nonneg hd2 2]
  rw [dist_planeProd_eq_sqrt]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])

/-- Exact Euclidean diameter of a level-$n$ symbolic product cell:
$\mathrm{diam}(L_{\boldsymbol{\omega}}(SG(p)) \times K_{\boldsymbol{\eta}}(SG(q))) =
2^{-n} \sqrt{\ell_1^2 + \ell_2^2}$. -/
theorem diam_prodCell_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {n : ℕ}
    {ω η : Dynamics.Word (Fin 3)} (hω : ω.length = n) (hη : η.length = n) :
    Metric.diam (prodCell p q ω η) = (1 / 2 : ℝ) ^ n * Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2) := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦
      dist_le_of_mem_prodCell hp hq hω hη hu hv) ?_
  let u₀ : PlaneProd := mkPlaneProd (wordGasketMap p ω (p 0)) (wordGasketMap q η (q 0))
  let u₁ : PlaneProd := mkPlaneProd (wordGasketMap p ω (p 1)) (wordGasketMap q η (q 1))
  have hu₀ : u₀ ∈ prodCell p q ω η :=
    ⟨⟨p 0, vertex_mem_sierpinskiGasket p 0, rfl⟩, ⟨q 0, vertex_mem_sierpinskiGasket q 0, rfl⟩⟩
  have hu₁ : u₁ ∈ prodCell p q ω η :=
    ⟨⟨p 1, vertex_mem_sierpinskiGasket p 1, rfl⟩, ⟨q 1, vertex_mem_sierpinskiGasket q 1, rfl⟩⟩
  calc (1 / 2 : ℝ) ^ n * Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2)
      = dist u₀ u₁ := by
        rw [dist_planeProd_eq_sqrt, mkPlaneProd_fst, mkPlaneProd_fst, mkPlaneProd_snd,
          mkPlaneProd_snd, dist_wordGasketMap, dist_wordGasketMap, hω, hη,
          hp.dist_eq (by decide), hq.dist_eq (by decide)]
        have hmul : ((1 / 2 : ℝ) ^ n * ℓ₁) ^ 2 + ((1 / 2 : ℝ) ^ n * ℓ₂) ^ 2 =
            ((1 / 2 : ℝ) ^ n) ^ 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) := by ring
        rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ Metric.diam (prodCell p q ω η) :=
        Metric.dist_le_diam_of_mem (isCompact_prodCell p q ω η).isBounded hu₀ hu₁

/-- The Sierpiński gasket $SG(p)$ of an equilateral triangle satisfies power-law internal box
scaling with exponent $\frac{\log 3}{\log 2}$. -/
theorem hasBoxScaling_sierpinskiGasket {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) :
    ∃ C : ℝ≥0,
      Metric.HasBoxScaling C (Real.toNNReal (Real.log 3 / Real.log 2)) (sierpinskiGasket p) := by
  classical
  let γ : ℝ := Real.log 3 / Real.log 2
  have hγ_pos : 0 < γ := log_three_div_log_two_pos
  let A : ℝ := max 1 (2 * ℓ)
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_left 1 (2 * ℓ))
  let C₀ : ℝ≥0 := Real.toNNReal (A ^ γ)
  refine ⟨C₀, Metric.hasBoxScaling_iff.mpr ⟨(isCompact_sierpinskiGasket p).isBounded, ?_⟩⟩
  intro ε hε0 hε1
  obtain ⟨n, hn_diam, hn_pow⟩ := exists_dyadic_scale hp.pos hε0 hε1
  let center : WordN n → Plane := fun ω ↦ wordGasketMap p ω.1 (p 0)
  let F : Finset Plane := Finset.univ.image center
  have hF_sub : (F : Set Plane) ⊆ sierpinskiGasket p := fun x hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨ω, _, rfl⟩
    exact wordGasketMap_mem_sierpinskiGasket p ω.1 (vertex_mem_sierpinskiGasket p 0)
  have hF_cov : Metric.IsCover ε (sierpinskiGasket p) (F : Set Plane) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro x hx
    rw [sierpinskiGasket_eq_iUnion_wordN p n] at hx; rcases mem_iUnion.mp hx with ⟨ω, hxω⟩
    refine mem_iUnion₂.mpr ⟨center ω,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ ω)), ?_⟩
    rw [Metric.mem_closedBall]
    have hcω : center ω ∈ gasketCell p ω.1 := ⟨p 0, vertex_mem_sierpinskiGasket p 0, rfl⟩
    exact ((Metric.dist_le_diam_of_mem (isCompact_gasketCell p ω.1).isBounded hxω hcω).trans_eq
      (by rw [diam_gasketCell_eq hp ω.1, ω.2])).trans hn_diam
  have hcard_le : F.card ≤ 3 ^ n :=
    Finset.card_image_le.trans_eq ((Finset.card_univ).trans (card_wordN n))
  have hcov_le : Metric.coveringNumber ε (sierpinskiGasket p) ≤ (3 ^ n : ℕ) :=
    (hF_cov.coveringNumber_le_encard hF_sub).trans
      ((Set.encard_coe_eq_coe_finsetCard F).trans_le (Nat.cast_le.mpr hcard_le))
  have hreal_le : ((3 ^ n : ℕ) : ℝ≥0) ≤ C₀ * ε⁻¹ ^ (Real.toNNReal γ : ℝ) := by
    rw [← NNReal.coe_le_coe]; push_cast
    change (3 : ℝ) ^ n ≤ ↑(Real.toNNReal (A ^ γ)) * (ε : ℝ)⁻¹ ^ (Real.toNNReal γ : ℝ)
    rw [Real.coe_toNNReal γ hγ_pos.le, Real.coe_toNNReal _ (Real.rpow_nonneg hA_pos.le γ),
      three_pow_eq_two_pow_rpow n]
    exact (Real.rpow_le_rpow (by positivity) hn_pow hγ_pos.le).trans_eq
      (Real.mul_rpow hA_pos.le (inv_nonneg.mpr ε.coe_nonneg))
  exact (ENat.toENNReal_mono hcov_le).trans ((by simp : ((3 ^ n : ℕ) : ℝ≥0∞) =
    ↑((3 ^ n : ℕ) : ℝ≥0)).trans_le (ENNReal.coe_le_coe.mpr hreal_le))

/-- Upper bound $\overline{\dim}_{\mathrm{B}}(SG(p)) \le \frac{\log 3}{\log 2}$ on the upper
box-counting dimension of the Sierpiński gasket. -/
theorem upperBoxDim_sierpinskiGasket_le {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) :
    Metric.upperBoxDim (sierpinskiGasket p) ≤ ENNReal.ofReal (Real.log 3 / Real.log 2) := by
  obtain ⟨C, hC⟩ := hasBoxScaling_sierpinskiGasket hp
  exact Metric.upperBoxDim_le_of_hasBoxScaling hC

/-- The product Sierpiński gasket $SG(p) \times SG(q)$ satisfies power-law internal box scaling
with exponent $2 \frac{\log 3}{\log 2}$. -/
theorem hasBoxScaling_sierpinskiProd {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) :
    ∃ C : ℝ≥0,
      Metric.HasBoxScaling C (Real.toNNReal (2 * (Real.log 3 / Real.log 2)))
        (sierpinskiProd p q) := by
  classical
  let γ₂ : ℝ := 2 * (Real.log 3 / Real.log 2)
  have hγ₂_pos : 0 < γ₂ := mul_pos two_pos log_three_div_log_two_pos
  let D : ℝ := Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity [hp.pos, hq.pos])
  let A : ℝ := max 1 (2 * D)
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_left 1 (2 * D))
  let C₀ : ℝ≥0 := Real.toNNReal (A ^ γ₂)
  refine ⟨C₀, Metric.hasBoxScaling_iff.mpr ⟨(isCompact_sierpinskiProd p q).isBounded, ?_⟩⟩
  intro ε hε0 hε1
  obtain ⟨n, hn_diam, hn_pow⟩ := exists_dyadic_scale hD_pos hε0 hε1
  let center : WordN n × WordN n → PlaneProd := fun pair ↦
    mkPlaneProd (wordGasketMap p pair.1.1 (p 0)) (wordGasketMap q pair.2.1 (q 0))
  let F : Finset PlaneProd := Finset.univ.image center
  have hF_sub : (F : Set PlaneProd) ⊆ sierpinskiProd p q := fun u hu ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨pair, _, rfl⟩
    exact ⟨wordGasketMap_mem_sierpinskiGasket p pair.1.1 (vertex_mem_sierpinskiGasket p 0),
      wordGasketMap_mem_sierpinskiGasket q pair.2.1 (vertex_mem_sierpinskiGasket q 0)⟩
  have hF_cov : Metric.IsCover ε (sierpinskiProd p q) (F : Set PlaneProd) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro u hu
    rw [sierpinskiProd_eq_iUnion_prodCell p q n] at hu
    rcases mem_iUnion.mp hu with ⟨ω, hu'⟩; rcases mem_iUnion.mp hu' with ⟨η, huωη⟩
    refine mem_iUnion₂.mpr ⟨center (ω, η),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (ω, η))), ?_⟩
    rw [Metric.mem_closedBall]
    have hcωη : center (ω, η) ∈ prodCell p q ω.1 η.1 :=
      ⟨⟨p 0, vertex_mem_sierpinskiGasket p 0, rfl⟩,
        ⟨q 0, vertex_mem_sierpinskiGasket q 0, rfl⟩⟩
    exact (dist_le_of_mem_prodCell hp hq ω.2 η.2 huωη hcωη).trans hn_diam
  have hcard_le : F.card ≤ 9 ^ n := by
    calc F.card ≤ (Finset.univ : Finset (WordN n × WordN n)).card := Finset.card_image_le
      _ = Fintype.card (WordN n) * Fintype.card (WordN n) := by
          rw [Finset.card_univ, Fintype.card_prod]
      _ = 9 ^ n := by rw [card_wordN, ← mul_pow]; norm_num
  have hcov_le : Metric.coveringNumber ε (sierpinskiProd p q) ≤ (9 ^ n : ℕ) :=
    (hF_cov.coveringNumber_le_encard hF_sub).trans
      ((Set.encard_coe_eq_coe_finsetCard F).trans_le (Nat.cast_le.mpr hcard_le))
  have hreal_le : ((9 ^ n : ℕ) : ℝ≥0) ≤ C₀ * ε⁻¹ ^ (Real.toNNReal γ₂ : ℝ) := by
    rw [← NNReal.coe_le_coe]; push_cast
    change (9 : ℝ) ^ n ≤ ↑(Real.toNNReal (A ^ γ₂)) * (ε : ℝ)⁻¹ ^ (Real.toNNReal γ₂ : ℝ)
    rw [Real.coe_toNNReal γ₂ hγ₂_pos.le, Real.coe_toNNReal _ (Real.rpow_nonneg hA_pos.le γ₂),
      nine_pow_eq_two_pow_rpow n]
    exact (Real.rpow_le_rpow (by positivity) hn_pow hγ₂_pos.le).trans_eq
      (Real.mul_rpow hA_pos.le (inv_nonneg.mpr ε.coe_nonneg))
  exact (ENat.toENNReal_mono hcov_le).trans ((by simp : ((9 ^ n : ℕ) : ℝ≥0∞) =
    ↑((9 ^ n : ℕ) : ℝ≥0)).trans_le (ENNReal.coe_le_coe.mpr hreal_le))

/-- Upper bound $\overline{\dim}_{\mathrm{B}}(SG(p) \times SG(q)) \le 2 \frac{\log 3}{\log 2}$ on
the upper box-counting dimension of the product Sierpiński gasket. -/
theorem upperBoxDim_sierpinskiProd_le {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) :
    Metric.upperBoxDim (sierpinskiProd p q) ≤
      ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) := by
  obtain ⟨C, hC⟩ := hasBoxScaling_sierpinskiProd hp hq
  exact Metric.upperBoxDim_le_of_hasBoxScaling hC

end BoxDimensionBounds

section HausdorffDimensionEvaluations

open Set
open scoped ENNReal NNReal

private def wordChild (m : ℕ) (w : Dynamics.Word (Fin 3)) (u : WordN m) :
    Dynamics.Word (Fin 3) := w ++ u.1

private def wordChildren (m : ℕ) (w : Dynamics.Word (Fin 3)) : Set (Dynamics.Word (Fin 3)) :=
  Set.range (wordChild m w)

private lemma wordChild_injective (m : ℕ) (w : Dynamics.Word (Fin 3)) :
    Function.Injective (wordChild m w) := fun _ _ h ↦ Subtype.ext (List.append_cancel_left h)

private lemma gasketCell_append_subset (p : Fin 3 → Plane) (w v : Dynamics.Word (Fin 3)) :
    gasketCell p (w ++ v) ⊆ gasketCell p w := fun _ hx ↦ by
  rcases mem_gasketCell_iff.mp hx with ⟨z, hz, rfl⟩
  rw [wordGasketMap_append, Function.comp_apply]
  exact mem_gasketCell_iff.mpr ⟨wordGasketMap p v z, wordGasketMap_mem_sierpinskiGasket p v hz, rfl⟩

private lemma isStrictlyNestedSelfSimilar_gasketCell {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.IsStrictlyNestedSelfSimilar (wordChildren m) (gasketCell p) := by
  rw [MeasureTheory.isStrictlyNestedSelfSimilar_iff]
  refine ⟨fun w ↦ ⟨Set.finite_range _, Set.range_nonempty _⟩,
    fun w ↦ ⟨gasketCell_nonempty p w, isCompact_gasketCell p w⟩, ?_, ?_⟩
  · rintro w _ ⟨u, rfl⟩; refine ⟨gasketCell_append_subset p w u.1, ?_⟩
    rw [diam_gasketCell_eq hp (wordChild m w u), diam_gasketCell_eq hp w]
    have hlen : (wordChild m w u).length = w.length + m := by
      dsimp [wordChild]; rw [List.length_append, u.2]
    rw [hlen, pow_add, mul_assoc]
    have hlt1 : (1 / 2 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hdiam_pos : 0 < (1 / 2 : ℝ) ^ w.length * ℓ := by positivity [hp.pos]
    exact (by ring : (1 / 2 : ℝ) ^ w.length * ((1 / 2 : ℝ) ^ m * ℓ) =
      (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ w.length * ℓ)).trans_lt
      ((mul_lt_mul_of_pos_right hlt1 hdiam_pos).trans_eq (one_mul _))
  · intro α hα; rw [MeasureTheory.isAdmissibleSeq_iff] at hα
    have hlen : ∀ k, (α k).length = (α 0).length + k * m := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rcases hα k with ⟨u, hu⟩; rw [← hu]; dsimp [wordChild]
        rw [List.length_append, ih, u.2]; ring
    have hlt1 : (1 / 2 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hfun : (fun k ↦ Metric.diam (gasketCell p (α k))) =
        fun k ↦ ((1 / 2 : ℝ) ^ (α 0).length * ℓ) * ((1 / 2 : ℝ) ^ m) ^ k := by
      ext k; rw [diam_gasketCell_eq hp (α k), hlen k, pow_add, mul_comm k m, pow_mul]; ring
    rw [hfun, ← mul_zero ((1 / 2 : ℝ) ^ (α 0).length * ℓ)]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1)

private lemma nestedLimitSet_gasketCell_subset (p : Fin 3 → Plane) (m : ℕ) :
    MeasureTheory.nestedLimitSet (wordChildren m) (gasketCell p) ⊆ sierpinskiGasket p := by
  intro θ hθ; rcases MeasureTheory.mem_nestedLimitSet_iff.mp hθ with ⟨α, _, hI⟩
  exact gasketCell_subset_sierpinskiGasket p (α 0)
    (Set.mem_iInter.mp (hI.symm ▸ Set.mem_singleton θ) 0)

private lemma sep_gasketCell_wordChildren {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) (m : ℕ) (w : Dynamics.Word (Fin 3))
    {β : Dynamics.Word (Fin 3)} (hβ : β ∈ wordChildren m w) :
    ({γ ∈ wordChildren m w | γ ≠ β ∧ ∃ x ∈ gasketCell p β, ∃ y ∈ gasketCell p γ,
        dist x y ≤ ((Real.sqrt 3 / 4) * (1 / 2 : ℝ) ^ m) *
          Metric.diam (gasketCell p w)}.ncard : ℝ) ≤ 9 := by
  rcases hβ with ⟨u, rfl⟩
  let T : Set (Dynamics.Word (Fin 3)) :=
    {v ∈ Dynamics.wordsOfLength (Fin 3) m | v ≠ u.1 ∧ ∃ x' ∈ gasketCell p u.1,
      ∃ y' ∈ gasketCell p v, dist x' y' ≤ (Real.sqrt 3 / 4) * ℓ * (1 / 2 : ℝ) ^ m}
  let S : Set (Dynamics.Word (Fin 3)) :=
    {γ ∈ wordChildren m w | γ ≠ wordChild m w u ∧
      ∃ x ∈ gasketCell p (wordChild m w u), ∃ y ∈ gasketCell p γ,
        dist x y ≤ ((Real.sqrt 3 / 4) * (1 / 2 : ℝ) ^ m) * Metric.diam (gasketCell p w)}
  have hS_sub : S ⊆ (fun v ↦ w ++ v) '' T := by
    rintro γ ⟨⟨v, rfl⟩, hne, x, hx, y, hy, hdist⟩
    refine ⟨v.1, ⟨Dynamics.mem_wordsOfLength_iff.mpr v.2,
      fun hv_eq ↦ hne (congrArg (wordChild m w) (Subtype.ext hv_eq)), ?_⟩, rfl⟩
    rcases mem_gasketCell_iff.mp hx with ⟨z₁, hz₁, rfl⟩
    rcases mem_gasketCell_iff.mp hy with ⟨z₂, hz₂, rfl⟩
    dsimp [wordChild] at hdist ⊢
    rw [wordGasketMap_append, Function.comp_apply, wordGasketMap_append, Function.comp_apply,
      dist_wordGasketMap, diam_gasketCell_eq hp w] at hdist
    have hrhs : (Real.sqrt 3 / 4 * (1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ w.length * ℓ) =
        (1 / 2 : ℝ) ^ w.length * ((Real.sqrt 3 / 4) * ℓ * (1 / 2 : ℝ) ^ m) := by ring
    rw [hrhs] at hdist
    exact ⟨wordGasketMap p u.1 z₁, ⟨z₁, hz₁, rfl⟩, wordGasketMap p v.1 z₂, ⟨z₂, hz₂, rfl⟩,
      le_of_mul_le_mul_left hdist (by positivity)⟩
  have hT_fin : T.Finite :=
    (Dynamics.wordsOfLengthFinset (Fin 3) m).finite_toSet.subset fun v hv ↦ by
      rw [Dynamics.coe_wordsOfLengthFinset]; exact hv.1
  have hncard_le : S.ncard ≤ T.ncard :=
    (Set.ncard_le_ncard hS_sub (hT_fin.image _)).trans (Set.ncard_image_le hT_fin)
  exact (Nat.cast_le.mpr hncard_le).trans
    (ncard_close_gasketCells_le hp m (Dynamics.mem_wordsOfLength_iff.mpr u.2))

private lemma branch_gasketCell_wordChildren {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {m : ℕ} (hm : 1 ≤ m) {t : ℝ≥0}
    (ht : (10 : ℝ) ≤ (3 * (1 / 2 : ℝ) ^ (t : ℝ)) ^ m) (w : Dynamics.Word (Fin 3)) :
    (9 + 1 : ℝ) * Metric.diam (gasketCell p w) ^ (t : ℝ) ≤
      ∑ β ∈ ((isStrictlyNestedSelfSimilar_gasketCell hp hm).1 w).1.toFinset,
        Metric.diam (gasketCell p β) ^ (t : ℝ) := by
  let hsn := isStrictlyNestedSelfSimilar_gasketCell hp hm
  have hfin_eq : (hsn.1 w).1.toFinset = Finset.univ.image (wordChild m w) := by
    ext β; simp [wordChildren]
  rw [hfin_eq, Finset.sum_image fun _ _ _ _ h ↦ wordChild_injective m w h]
  have hterm : ∀ u : WordN m,
      Metric.diam (gasketCell p (wordChild m w u)) ^ (t : ℝ) =
        ((1 / 2 : ℝ) ^ (t : ℝ)) ^ m * Metric.diam (gasketCell p w) ^ (t : ℝ) := fun u ↦ by
    have hd : Metric.diam (gasketCell p (wordChild m w u)) =
        (1 / 2 : ℝ) ^ m * Metric.diam (gasketCell p w) := by
      rw [diam_gasketCell_eq hp (wordChild m w u), diam_gasketCell_eq hp w]
      dsimp [wordChild]; rw [List.length_append, u.2, pow_add]; ring
    rw [hd, Real.mul_rpow (by positivity) Metric.diam_nonneg]; congr 1
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ _), ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_wordN, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg Metric.diam_nonneg _)

private lemma mul_rpow_branch_le {B : Dynamics.Word (Fin 3) → Set Plane}
    {F : Finset (Dynamics.Word (Fin 3))} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {t : ℝ≥0}
    {w : Dynamics.Word (Fin 3)}
    (h : (9 + 1 : ℝ) * Metric.diam (B w) ^ (t : ℝ) ≤ ∑ β ∈ F, Metric.diam (B β) ^ (t : ℝ)) :
    (9 + 1 : ℝ) * (ρ₀ * Metric.diam (B w)) ^ (t : ℝ) ≤
      ∑ β ∈ F, (ρ₀ * Metric.diam (B β)) ^ (t : ℝ) := by
  simp_rw [Real.mul_rpow hρ₀ Metric.diam_nonneg, ← Finset.mul_sum]; rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hρ₀ _)

private lemma exists_step_ten_le_branch {t : ℝ≥0} (ht : (t : ℝ) < Real.log 3 / Real.log 2) :
    ∃ m : ℕ, 1 ≤ m ∧ (10 : ℝ) ≤ (3 * (1 / 2 : ℝ) ^ (t : ℝ)) ^ m := by
  let γ : ℝ := Real.log 3 / Real.log 2
  have hr_eq : 3 * (1 / 2 : ℝ) ^ (t : ℝ) = (2 : ℝ) ^ (γ - (t : ℝ)) := by
    rw [← two_rpow_log_three_div_log_two, one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos, sub_eq_add_neg]
  have hr_gt1 : 1 < 3 * (1 / 2 : ℝ) ^ (t : ℝ) :=
    hr_eq ▸ Real.one_lt_rpow (by norm_num) (sub_pos.mpr ht)
  let d : ℝ := 3 * (1 / 2 : ℝ) ^ (t : ℝ) - 1
  have hd_pos : 0 < d := sub_pos.mpr hr_gt1
  let m : ℕ := max 1 (⌊9 / d⌋₊ + 1)
  refine ⟨m, le_max_left _ _, ?_⟩
  have hm_gt : 9 / d < (m : ℝ) := by
    have hfl : 9 / d < ((⌊9 / d⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (9 / d)
    exact hfl.trans_le (Nat.cast_le.mpr (le_max_right 1 _))
  have hpow := one_add_mul_le_pow hd_pos.le m
  rw [add_sub_cancel 1 _] at hpow; linarith [(div_lt_iff₀ hd_pos).mp hm_gt]

private lemma rho_bounds (m : ℕ) :
    0 < (Real.sqrt 3 / 4) * (1 / 2 : ℝ) ^ m ∧ (Real.sqrt 3 / 4) * (1 / 2 : ℝ) ^ m < 1 := by
  refine ⟨by positivity, ?_⟩
  have hsqrt3 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  nlinarith [pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
    pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]

private lemma ofReal_le_of_forall_lt {x : ℝ} (hx : 0 < x) {y : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ) < x → (t : ℝ≥0∞) ≤ y) : ENNReal.ofReal x ≤ y := by
  by_contra! hlt
  have hne_top : y ≠ ⊤ := ne_top_of_lt hlt
  let d : ℝ≥0 := y.toNNReal
  have hd_coe : (d : ℝ≥0∞) = y := ENNReal.coe_toNNReal hne_top
  have hd_lt : (d : ℝ) < x := by
    have hlt' : (d : ℝ≥0) < Real.toNNReal x := ENNReal.coe_lt_coe.mp (hd_coe.symm ▸ hlt)
    simpa [Real.coe_toNNReal x hx.le] using NNReal.coe_lt_coe.mpr hlt'
  let t : ℝ≥0 := (d + Real.toNNReal x) / 2
  have ht_coe : (t : ℝ) = ((d : ℝ) + x) / 2 := by
    change (((d + Real.toNNReal x) / 2 : ℝ≥0) : ℝ) = _; push_cast; rw [Real.coe_toNNReal x hx.le]
  have hle := h t (by linarith [ht_coe])
  rw [← hd_coe, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hle; linarith [ht_coe]

/-- Hausdorff dimension lower bound $\frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(SG(p))$ for the
Sierpiński gasket of an equilateral triangle. -/
theorem le_dimH_sierpinskiGasket {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) :
    ENNReal.ofReal (Real.log 3 / Real.log 2) ≤ dimH (sierpinskiGasket p) := by
  refine ofReal_le_of_forall_lt log_three_div_log_two_pos fun t ht ↦ ?_
  obtain ⟨m, hm, hbranch_m⟩ := exists_step_ten_le_branch ht
  exact MeasureTheory.le_dimH_of_isStrictlyNestedSelfSimilar
    (isStrictlyNestedSelfSimilar_gasketCell hp hm) (nestedLimitSet_gasketCell_subset p m)
    (rho_bounds m) (sep_gasketCell_wordChildren hp m)
    (branch_gasketCell_wordChildren hp hm hbranch_m)

/-- Exact Hausdorff dimension of the Sierpiński gasket:
$\dim_{\mathrm{H}}(SG(p)) = \frac{\log 3}{\log 2}$. -/
theorem dimH_sierpinskiGasket_eq {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) :
    dimH (sierpinskiGasket p) = ENNReal.ofReal (Real.log 3 / Real.log 2) :=
  le_antisymm
    ((Metric.dimH_le_upperBoxDim (sierpinskiGasket p)).trans (upperBoxDim_sierpinskiGasket_le hp))
    (le_dimH_sierpinskiGasket hp)

/-- Exact upper box-counting dimension of the Sierpiński gasket:
$\overline{\dim}_{\mathrm{B}}(SG(p)) = \frac{\log 3}{\log 2}$. -/
theorem upperBoxDim_sierpinskiGasket_eq {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) :
    Metric.upperBoxDim (sierpinskiGasket p) = ENNReal.ofReal (Real.log 3 / Real.log 2) :=
  le_antisymm (upperBoxDim_sierpinskiGasket_le hp)
    ((le_dimH_sierpinskiGasket hp).trans (Metric.dimH_le_upperBoxDim (sierpinskiGasket p)))

/-- Hausdorff dimension lower bound
$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(SG(p) \times SG(q))$ for the product of two
Sierpiński gaskets. -/
theorem le_dimH_sierpinskiProd {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) :
    ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ≤ dimH (sierpinskiProd p q) := by
  have himg_ofLp : (WithLp.ofLp : PlaneProd → Plane × Plane) '' sierpinskiProd p q =
      sierpinskiGasket p ×ˢ sierpinskiGasket q := by
    ext ⟨a, b⟩
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨congrArg Prod.fst h ▸ hu.1, congrArg Prod.snd h ▸ hu.2⟩,
      fun ⟨ha, hb⟩ ↦ ⟨mkPlaneProd a b, ⟨ha, hb⟩, rfl⟩⟩
  have hprod_le : dimH (sierpinskiGasket p ×ˢ sierpinskiGasket q) ≤ dimH (sierpinskiProd p q) := by
    rw [← himg_ofLp]; exact lipschitzWith_ofLp_planeProd.dimH_image_le (sierpinskiProd p q)
  refine ofReal_le_of_forall_lt (mul_pos two_pos log_three_div_log_two_pos) fun s hs ↦ ?_
  let t : ℝ≥0 := s / 2
  have ht : (t : ℝ) < Real.log 3 / Real.log 2 := by
    linarith [show (t : ℝ) = (s : ℝ) / 2 from NNReal.coe_div s 2]
  obtain ⟨m, hm, hbranch_m⟩ := exists_step_ten_le_branch ht
  have hρ₀ := rho_bounds m
  have hdim_prod := MeasureTheory.le_dimH_prod_of_isStrictlyNestedSelfSimilar_weighted
    (J₁₀ := Set.univ) (J₂₀ := Set.univ)
    (isStrictlyNestedSelfSimilar_gasketCell hp hm) (nestedLimitSet_gasketCell_subset p m)
    (fun _ _ ↦ ⟨0, fun _ _ ↦ Set.mem_univ _⟩) (fun _ ↦ hρ₀)
    (fun w _ β hβ ↦ sep_gasketCell_wordChildren hp m w hβ)
    (fun w _ ↦ mul_rpow_branch_le hρ₀.1.le (branch_gasketCell_wordChildren hp hm hbranch_m w))
    (isStrictlyNestedSelfSimilar_gasketCell hq hm) (nestedLimitSet_gasketCell_subset q m)
    (fun _ _ ↦ ⟨0, fun _ _ ↦ Set.mem_univ _⟩) (fun _ ↦ hρ₀)
    (fun w _ β hβ ↦ sep_gasketCell_wordChildren hq m w hβ)
    (fun w _ ↦ mul_rpow_branch_le hρ₀.1.le (branch_gasketCell_wordChildren hq hm hbranch_m w))
  have hs_eq : (s : ℝ≥0∞) = (t + t : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ENNReal.coe_inj, ← two_mul]; exact (mul_div_cancel₀ s two_ne_zero).symm
  exact (hs_eq ▸ hdim_prod).trans hprod_le

/-- Exact Hausdorff dimension of the product Sierpiński gasket:
$\dim_{\mathrm{H}}(SG(p) \times SG(q)) = 2 \frac{\log 3}{\log 2}$. -/
theorem dimH_sierpinskiProd_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) :
    dimH (sierpinskiProd p q) = ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) :=
  le_antisymm
    ((Metric.dimH_le_upperBoxDim (sierpinskiProd p q)).trans (upperBoxDim_sierpinskiProd_le hp hq))
    (le_dimH_sierpinskiProd hp hq)

/-- Exact upper box-counting dimension of the product Sierpiński gasket:
$\overline{\dim}_{\mathrm{B}}(SG(p) \times SG(q)) = 2 \frac{\log 3}{\log 2}$. -/
theorem upperBoxDim_sierpinskiProd_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) :
    Metric.upperBoxDim (sierpinskiProd p q) = ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) :=
  le_antisymm (upperBoxDim_sierpinskiProd_le hp hq)
    ((le_dimH_sierpinskiProd hp hq).trans (Metric.dimH_le_upperBoxDim (sierpinskiProd p q)))

end HausdorffDimensionEvaluations

section MaxOscillation

open Set
open scoped NNReal

/-- Maximum oscillation (range) $R_f[S] = \sup_{(u, v) \in S \times S} |f(u) - f(v)|$ of a
real-valued function $f$ over a subset $S \subseteq \mathrm{PlaneProd}$. -/
noncomputable def maxOscillation (f : PlaneProd → ℝ) (S : Set PlaneProd) : ℝ :=
  sSup ((fun uv : PlaneProd × PlaneProd ↦ |f uv.1 - f uv.2|) '' (S ×ˢ S))

lemma maxOscillation_def (f : PlaneProd → ℝ) (S : Set PlaneProd) :
    maxOscillation f S =
      sSup ((fun uv : PlaneProd × PlaneProd ↦ |f uv.1 - f uv.2|) '' (S ×ˢ S)) := rfl

@[simp, grind =] lemma maxOscillation_empty (f : PlaneProd → ℝ) : maxOscillation f ∅ = 0 := by
  simp [maxOscillation_def]

@[simp, grind =] lemma maxOscillation_singleton (f : PlaneProd → ℝ) (u : PlaneProd) :
    maxOscillation f {u} = 0 := by simp [maxOscillation_def]

/-- Every pairwise difference $|f(u) - f(v)|$ on $S$ is bounded above by `maxOscillation f S`
whenever the oscillation image is bounded above. -/
theorem abs_sub_le_maxOscillation {f : PlaneProd → ℝ} {S : Set PlaneProd}
    (hbdd : BddAbove ((fun uv : PlaneProd × PlaneProd ↦ |f uv.1 - f uv.2|) '' (S ×ˢ S)))
    {u v : PlaneProd} (hu : u ∈ S) (hv : v ∈ S) : |f u - f v| ≤ maxOscillation f S := by
  rw [maxOscillation_def]; exact le_csSup hbdd ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- Nonnegativity of `Papers.arxiv_2206_01920.maxOscillation` on nonempty sets with bounded
oscillation. -/
theorem maxOscillation_nonneg {f : PlaneProd → ℝ} {S : Set PlaneProd} (hS : S.Nonempty)
    (hbdd : BddAbove ((fun uv : PlaneProd × PlaneProd ↦ |f uv.1 - f uv.2|) '' (S ×ˢ S))) :
    0 ≤ maxOscillation f S := by
  obtain ⟨u, hu⟩ := hS; exact (abs_nonneg _).trans (abs_sub_le_maxOscillation hbdd hu hu)

/-- Upper bound criterion for `Papers.arxiv_2206_01920.maxOscillation` on a nonempty set $S$. -/
theorem maxOscillation_le {f : PlaneProd → ℝ} {S : Set PlaneProd} (hS : S.Nonempty) {M : ℝ}
    (hM : ∀ u ∈ S, ∀ v ∈ S, |f u - f v| ≤ M) : maxOscillation f S ≤ M := by
  rw [maxOscillation_def]; refine csSup_le ((hS.prod hS).image _) ?_
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hM u hu v hv

/-- Characterization of upper bounds on `Papers.arxiv_2206_01920.maxOscillation` for nonempty sets
with bounded oscillation. -/
theorem maxOscillation_le_iff {f : PlaneProd → ℝ} {S : Set PlaneProd} (hS : S.Nonempty)
    (hbdd : BddAbove ((fun uv : PlaneProd × PlaneProd ↦ |f uv.1 - f uv.2|) '' (S ×ˢ S))) {M : ℝ} :
    maxOscillation f S ≤ M ↔ ∀ u ∈ S, ∀ v ∈ S, |f u - f v| ≤ M := by
  rw [maxOscillation_def, csSup_le_iff hbdd ((hS.prod hS).image _)]
  constructor
  · intro h u hu v hv; exact h |f u - f v| ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  · rintro h _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact h u hu v hv

/-- Any function $(C, s)$-Hölder on `sierpinskiProd p q` has bounded pairwise oscillation on every
subset $S \subseteq \mathrm{sierpinskiProd}\, p\, q$. -/
theorem bddAbove_oscillation_of_holderOnWith {p q : Fin 3 → Plane} {C s : ℝ≥0}
    {f : PlaneProd → ℝ} (hf : HolderOnWith C s f (sierpinskiProd p q)) {S : Set PlaneProd}
    (hS : S ⊆ sierpinskiProd p q) :
    BddAbove ((fun uv : PlaneProd × PlaneProd ↦ |f uv.1 - f uv.2|) '' (S ×ˢ S)) := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp (isCompact_sierpinskiProd p q).isBounded
  refine ⟨(C : ℝ) * max D 0 ^ (s : ℝ), ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; dsimp only; rw [← Real.dist_eq]
  exact hf.dist_le_of_le (hS hu) (hS hv) ((hD (hS hu) (hS hv)).trans (le_max_left D 0))

/-- Symbolic cell oscillation decay: if $f$ is $(C, s)$-Hölder on $SG(p) \times SG(q)$, then on
every level-$n$ product cell $L_{\boldsymbol{\omega}}(SG(p)) \times K_{\boldsymbol{\eta}}(SG(q))$
its maximum oscillation satisfies
$R_f[L_{\boldsymbol{\omega}}(SG(p)) \times K_{\boldsymbol{\eta}}(SG(q))] \le
C (\sqrt{\ell_1^2 + \ell_2^2})^s \cdot 2^{-n s}$. -/
theorem maxOscillation_prodCell_le_of_holderOnWith {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {C s : ℝ≥0}
    {f : PlaneProd → ℝ} (hf : HolderOnWith C s f (sierpinskiProd p q)) {n : ℕ}
    {ω η : Dynamics.Word (Fin 3)} (hω : ω.length = n) (hη : η.length = n) :
    maxOscillation f (prodCell p q ω η) ≤
      (C : ℝ) * Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2) ^ (s : ℝ) * ((1 / 2 : ℝ) ^ n) ^ (s : ℝ) := by
  refine maxOscillation_le (prodCell_nonempty p q ω η) fun u hu v hv ↦ ?_
  have hsub := prodCell_subset_sierpinskiProd p q ω η
  rw [← Real.dist_eq]
  exact (hf.dist_le_of_le (hsub hu) (hsub hv)
    (dist_le_of_mem_prodCell hp hq hω hη hu hv)).trans_eq
    (by rw [Real.mul_rpow (by positivity) (by positivity)]; ring)

end MaxOscillation

section HolderGraphDimension

open Set
open scoped ENNReal NNReal

/-- Compactness of the graph of a $(C, s)$-Hölder function ($s > 0$) over the product Sierpiński
gasket. -/
theorem isCompact_graph_sierpinskiProd_of_holderOnWith {p q : Fin 3 → Plane} {C s : ℝ≥0}
    (hs_pos : 0 < s) {f : PlaneProd → ℝ} (hf : HolderOnWith C s f (sierpinskiProd p q)) :
    IsCompact ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) := by
  have hcont : ContinuousOn (fun u ↦ mkAmbient u (f u)) (sierpinskiProd p q) := by
    have hfun : (fun u ↦ mkAmbient u (f u)) =
        (WithLp.toLp 2 : PlaneProd × ℝ → AmbientSpace) ∘ fun u ↦ (u, f u) := by
      ext u; rw [Function.comp_apply, mkAmbient_def]
    rw [hfun]
    exact (WithLp.prod_continuous_toLp 2 PlaneProd ℝ).comp_continuousOn
      (continuousOn_id.prodMk (hf.continuousOn hs_pos))
  exact (isCompact_sierpinskiProd p q).image_of_continuousOn hcont

/-- Projection Hausdorff dimension lower bound
$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f))$ for the graph of any function
$f : \mathrm{PlaneProd} \to \mathbb{R}$ over $SG(p) \times SG(q)$. -/
theorem le_dimH_graph_sierpinskiProd {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) (f : PlaneProd → ℝ) :
    ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ≤
      dimH ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) := by
  have hproj : (fun w : AmbientSpace ↦ w.fst) ''
      ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) = sierpinskiProd p q := by
    ext u; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa using hv
    · intro hu; exact ⟨mkAmbient u (f u), ⟨u, hu, rfl⟩, rfl⟩
  calc ENNReal.ofReal (2 * (Real.log 3 / Real.log 2))
      = dimH (sierpinskiProd p q) := (dimH_sierpinskiProd_eq hp hq).symm
    _ = dimH ((fun w : AmbientSpace ↦ w.fst) ''
          ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q)) := congrArg dimH hproj.symm
    _ ≤ dimH ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) :=
          lipschitzWith_ambientFst.dimH_image_le _

private lemma graph_cover_card_le {C s ε : ℝ≥0} {D A : ℝ} (hD_pos : 0 < D) (hA_pos : 0 < A)
    (hs_le : (s : ℝ) ≤ 1) (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) ≤ 1) {n : ℕ}
    (hn_pow : (2 : ℝ) ^ n ≤ A * (ε : ℝ)⁻¹) :
    ((9 ^ n * (⌊2 * ((C : ℝ) * D ^ (s : ℝ) * ((1 / 2 : ℝ) ^ n) ^ (s : ℝ)) /
        ((ε : ℝ) / 2)⌋₊ + 1) : ℕ) : ℝ≥0) ≤
      Real.toNNReal (A ^ (2 * (Real.log 3 / Real.log 2)) +
        4 * (C : ℝ) * D ^ (s : ℝ) * A ^ (2 * (Real.log 3 / Real.log 2) - (s : ℝ))) *
      ε⁻¹ ^ (Real.toNNReal (1 - (s : ℝ) + 2 * (Real.log 3 / Real.log 2)) : ℝ) := by
  set γ : ℝ := Real.log 3 / Real.log 2
  set β_exp : ℝ := 1 - (s : ℝ) + 2 * γ
  set R : ℝ := (C : ℝ) * D ^ (s : ℝ) * ((1 / 2 : ℝ) ^ n) ^ (s : ℝ)
  set M : ℕ := ⌊2 * R / ((ε : ℝ) / 2)⌋₊
  set c_raw : ℝ := A ^ (2 * γ) + 4 * (C : ℝ) * D ^ (s : ℝ) * A ^ (2 * γ - (s : ℝ))
  have hγ_gt1 : 1 < γ := one_lt_log_three_div_log_two
  have hβ_pos : 0 < β_exp := by linarith
  have hc_nonneg : 0 ≤ c_raw := by positivity
  rw [← NNReal.coe_le_coe]; push_cast
  rw [Real.coe_toNNReal β_exp hβ_pos.le, Real.coe_toNNReal c_raw hc_nonneg]
  have h1_le_inv : 1 ≤ (ε : ℝ)⁻¹ := by rw [← inv_one]; exact inv_anti₀ hε0 hε1
  have hM_le : (M : ℝ) ≤ 4 * R * (ε : ℝ)⁻¹ :=
    (Nat.floor_le (by positivity)).trans_eq (by ring)
  let b : ℝ := (2 : ℝ) ^ n
  have hb_pos : 0 < b := by positivity
  have hterm1 : (9 : ℝ) ^ n ≤ A ^ (2 * γ) * ((ε : ℝ)⁻¹) ^ β_exp := by
    rw [nine_pow_eq_two_pow_rpow n]
    exact ((Real.rpow_le_rpow hb_pos.le hn_pow (by linarith)).trans_eq
      (Real.mul_rpow hA_pos.le (by positivity))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1_le_inv (by linarith))
        (Real.rpow_nonneg hA_pos.le _))
  have hb_mix : (9 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ (s : ℝ) = b ^ (2 * γ - (s : ℝ)) := by
    rw [nine_pow_eq_two_pow_rpow n]
    have hhalf_s : ((1 / 2 : ℝ) ^ n) ^ (s : ℝ) = b ^ (-(s : ℝ)) := by
      dsimp [b]
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    rw [hhalf_s, ← Real.rpow_add hb_pos, sub_eq_add_neg]
  have hterm2 : (9 : ℝ) ^ n * (4 * R * (ε : ℝ)⁻¹) ≤
      (4 * (C : ℝ) * D ^ (s : ℝ) * A ^ (2 * γ - (s : ℝ))) * ((ε : ℝ)⁻¹) ^ β_exp := by
    have hrew : (9 : ℝ) ^ n * (4 * R * (ε : ℝ)⁻¹) =
        4 * (C : ℝ) * D ^ (s : ℝ) * ((ε : ℝ)⁻¹ * b ^ (2 * γ - (s : ℝ))) := by
      rw [← hb_mix]; dsimp [R]; ring
    rw [hrew]
    have hb_le : b ^ (2 * γ - (s : ℝ)) ≤
        A ^ (2 * γ - (s : ℝ)) * ((ε : ℝ)⁻¹) ^ (2 * γ - (s : ℝ)) :=
      (Real.rpow_le_rpow hb_pos.le hn_pow (by linarith)).trans_eq
        (Real.mul_rpow hA_pos.le (by positivity))
    have hexp_inv : (ε : ℝ)⁻¹ * ((ε : ℝ)⁻¹) ^ (2 * γ - (s : ℝ)) = ((ε : ℝ)⁻¹) ^ β_exp := by
      nth_rw 1 [← Real.rpow_one (ε : ℝ)⁻¹]
      rw [← Real.rpow_add (inv_pos.mpr hε0)]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le (by positivity))
      (by positivity)).trans_eq (by rw [← hexp_inv]; ring)
  calc (9 : ℝ) ^ n * ((M : ℝ) + 1)
      ≤ (9 : ℝ) ^ n * (4 * R * (ε : ℝ)⁻¹ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (9 : ℝ) ^ n + (9 : ℝ) ^ n * (4 * R * (ε : ℝ)⁻¹) := by ring
    _ ≤ c_raw * ((ε : ℝ)⁻¹) ^ β_exp :=
        (add_le_add hterm1 hterm2).trans_eq (by dsimp [c_raw]; ring)

/-- Power-law box scaling of the graph of a $(C, s)$-Hölder function ($0 < s \le 1$) on
$SG(p) \times SG(q)$ with exponent $1 - s + 2 \frac{\log 3}{\log 2}$. -/
theorem hasBoxScaling_graph_sierpinskiProd_of_holderOnWith {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {C s : ℝ≥0}
    (hs_pos : 0 < s) (hs_le : (s : ℝ) ≤ 1) {f : PlaneProd → ℝ}
    (hf : HolderOnWith C s f (sierpinskiProd p q)) :
    ∃ C_box : ℝ≥0,
      Metric.HasBoxScaling C_box
        (Real.toNNReal (1 - (s : ℝ) + 2 * (Real.log 3 / Real.log 2)))
        ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) := by
  classical
  set G : Set AmbientSpace := (fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q
  let γ : ℝ := Real.log 3 / Real.log 2
  let D : ℝ := Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity [hp.pos, hq.pos])
  let A : ℝ := 4 * max 1 (2 * D)
  have hA_pos : 0 < A := by linarith [le_max_left (1 : ℝ) (2 * D)]
  let C_box : ℝ≥0 :=
    Real.toNNReal (A ^ (2 * γ) + 4 * (C : ℝ) * D ^ (s : ℝ) * A ^ (2 * γ - (s : ℝ)))
  refine ⟨C_box, Metric.hasBoxScaling_iff.mpr
    ⟨(isCompact_graph_sierpinskiProd_of_holderOnWith hs_pos hf).isBounded, ?_⟩⟩
  intro ε hε0 hε1
  have hε0_real : (0 : ℝ) < ε := hε0
  let δ : ℝ := (ε : ℝ) / 2
  have hδ_pos : 0 < δ := half_pos hε0_real
  obtain ⟨n, hn_diam, hn_pow0⟩ := exists_dyadic_scale hD_pos (half_pos hδ_pos)
    (by dsimp [δ]; linarith [show (ε : ℝ) ≤ 1 from hε1])
  have hn_pow : (2 : ℝ) ^ n ≤ A * (ε : ℝ)⁻¹ := hn_pow0.trans_eq (by dsimp [A, δ]; ring)
  let R : ℝ := (C : ℝ) * D ^ (s : ℝ) * ((1 / 2 : ℝ) ^ n) ^ (s : ℝ)
  let M : ℕ := ⌊2 * R / δ⌋₊
  let base : WordN n → WordN n → PlaneProd := fun ω η ↦
    mkPlaneProd (wordGasketMap p ω.1 (p 0)) (wordGasketMap q η.1 (q 0))
  let center : (WordN n × WordN n) × ℕ → AmbientSpace := fun x ↦
    mkAmbient (base x.1.1 x.1.2) (f (base x.1.1 x.1.2) - R + (2 * (x.2 : ℝ) + 1) * (δ / 2))
  let F : Finset AmbientSpace := (Finset.univ ×ˢ Finset.range (M + 1)).image center
  have hF_cov : Metric.IsCover (ε / 2) G (F : Set AmbientSpace) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; rintro _ ⟨u, hu, rfl⟩
    rw [sierpinskiProd_eq_iUnion_prodCell p q n] at hu
    rcases mem_iUnion.mp hu with ⟨ω, hu'⟩; rcases mem_iUnion.mp hu' with ⟨η, huωη⟩
    have hu₀ : base ω η ∈ prodCell p q ω.1 η.1 :=
      ⟨⟨p 0, vertex_mem_sierpinskiGasket p 0, rfl⟩,
        ⟨q 0, vertex_mem_sierpinskiGasket q 0, rfl⟩⟩
    have hhoriz : dist u (base ω η) ≤ δ / 2 :=
      (dist_le_of_mem_prodCell hp hq ω.2 η.2 huωη hu₀).trans hn_diam
    have hosc := abs_le.mp <|
      (abs_sub_le_maxOscillation
        (bddAbove_oscillation_of_holderOnWith hf (prodCell_subset_sierpinskiProd p q ω.1 η.1))
        huωη hu₀).trans (maxOscillation_prodCell_le_of_holderOnWith hp hq hf ω.2 η.2)
    let y : ℝ := f u - (f (base ω η) - R)
    have hy0 : 0 ≤ y := by dsimp [y]; linarith [hosc.1]
    have hy_le : y ≤ 2 * R := by dsimp [y]; linarith [hosc.2]
    let k : ℕ := ⌊y / δ⌋₊
    have hk_mem : ((ω, η), k) ∈ (Finset.univ : Finset (WordN n × WordN n)) ×ˢ
        Finset.range (M + 1) := Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right hy_le hδ_pos.le)))⟩
    refine mem_iUnion₂.mpr ⟨center ((ω, η), k),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk_mem), ?_⟩
    rw [Metric.mem_closedBall]
    have hk_lo : (k : ℝ) * δ ≤ y :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hy0 hδ_pos.le))
    have hk_hi : y < ((k : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (y / δ))
    have hvert : dist (f u) (center ((ω, η), k)).snd ≤ δ / 2 := by
      rw [Real.dist_eq]; dsimp [center]
      exact abs_le.mpr ⟨by dsimp [y] at hk_lo; linarith, by dsimp [y] at hk_hi; linarith⟩
    have hdist_sq : dist (mkAmbient u (f u)) (center ((ω, η), k)) ^ 2 ≤ δ ^ 2 := by
      rw [dist_ambientSpace_sq, mkAmbient_fst, mkAmbient_snd]
      change dist u (base ω η) ^ 2 + dist (f u) (center ((ω, η), k)).snd ^ 2 ≤ δ ^ 2
      nlinarith [pow_le_pow_left₀ dist_nonneg hhoriz 2,
        pow_le_pow_left₀ dist_nonneg hvert 2, sq_nonneg δ]
    have hδ_eq : ((ε / 2 : ℝ≥0) : ℝ) = δ := by push_cast; rfl
    rw [hδ_eq]; exact (sq_le_sq₀ dist_nonneg hδ_pos.le).mp hdist_sq
  have hcard_le : F.card ≤ 9 ^ n * (M + 1) := by
    calc F.card ≤ ((Finset.univ : Finset (WordN n × WordN n)) ×ˢ Finset.range (M + 1)).card :=
          Finset.card_image_le
      _ = (Fintype.card (WordN n) * Fintype.card (WordN n)) * (M + 1) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Finset.card_range]
      _ = 9 ^ n * (M + 1) := by rw [card_wordN, ← mul_pow]; norm_num
  have hcov_le : Metric.coveringNumber ε G ≤ (9 ^ n * (M + 1) : ℕ) := by
    calc Metric.coveringNumber ε G
        = Metric.coveringNumber (2 * (ε / 2)) G := by rw [mul_div_cancel₀ ε two_ne_zero]
      _ ≤ Metric.externalCoveringNumber (ε / 2) G :=
          Metric.coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) G
      _ ≤ (F : Set AmbientSpace).encard := hF_cov.externalCoveringNumber_le_encard
      _ ≤ (9 ^ n * (M + 1) : ℕ) :=
          (Set.encard_coe_eq_coe_finsetCard F).trans_le (Nat.cast_le.mpr hcard_le)
  exact (ENat.toENNReal_mono hcov_le).trans ((by simp : ((9 ^ n * (M + 1) : ℕ) : ℝ≥0∞) =
    ↑((9 ^ n * (M + 1) : ℕ) : ℝ≥0)).trans_le
      (ENNReal.coe_le_coe.mpr (graph_cover_card_le hD_pos hA_pos hs_le hε0_real hε1 hn_pow)))

/-- Fractal dimension bounds for the graph of a $(C, s)$-Hölder function ($0 < s \le 1$) over the
product Sierpiński gasket $SG(p) \times SG(q)$ in $[0, \infty]$:
$$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f)) \le
\overline{\dim}_{\mathrm{B}}(\mathrm{Gr}(f)) \le 1 - s + 2 \frac{\log 3}{\log 2}.$$ -/
theorem dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith {p q : Fin 3 → Plane}
    {ℓ₁ ℓ₂ : ℝ} (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {C s : ℝ≥0}
    (hs_pos : 0 < s) (hs_le : (s : ℝ) ≤ 1) {f : PlaneProd → ℝ}
    (hf : HolderOnWith C s f (sierpinskiProd p q)) :
    ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ≤
        dimH ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) ∧
      dimH ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) ≤
        Metric.upperBoxDim ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) ∧
      Metric.upperBoxDim ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) ≤
        ENNReal.ofReal (1 - (s : ℝ) + 2 * (Real.log 3 / Real.log 2)) := by
  obtain ⟨C_box, hC_box⟩ := hasBoxScaling_graph_sierpinskiProd_of_holderOnWith hp hq hs_pos hs_le hf
  exact ⟨le_dimH_graph_sierpinskiProd hp hq f, Metric.dimH_le_upperBoxDim _,
    Metric.upperBoxDim_le_of_hasBoxScaling hC_box⟩

/-- Real-valued fractal dimension bounds for the graph of a $(C, s)$-Hölder function
($0 < s \le 1$) over $SG(p) \times SG(q)$:
$$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f)).\mathrm{toReal} \le
\overline{\dim}_{\mathrm{B}}(\mathrm{Gr}(f)).\mathrm{toReal} \le
1 - s + 2 \frac{\log 3}{\log 2}.$$ -/
theorem toReal_dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith {p q : Fin 3 → Plane}
    {ℓ₁ ℓ₂ : ℝ} (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {C s : ℝ≥0}
    (hs_pos : 0 < s) (hs_le : (s : ℝ) ≤ 1) {f : PlaneProd → ℝ}
    (hf : HolderOnWith C s f (sierpinskiProd p q)) :
    2 * (Real.log 3 / Real.log 2) ≤
        (dimH ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q)).toReal ∧
      (dimH ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q)).toReal ≤
        (Metric.upperBoxDim ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q)).toReal ∧
      (Metric.upperBoxDim ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q)).toReal ≤
        1 - (s : ℝ) + 2 * (Real.log 3 / Real.log 2) := by
  obtain ⟨h1, h2, h3⟩ :=
    dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith hp hq hs_pos hs_le hf
  have hγ_pos : 0 < Real.log 3 / Real.log 2 := log_three_div_log_two_pos
  have hbox_ne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
  have hdim_ne_top := ne_top_of_le_ne_top hbox_ne_top h2
  refine ⟨?_, ENNReal.toReal_mono hbox_ne_top h2, ?_⟩
  · have h := ENNReal.toReal_mono hdim_ne_top h1; rwa [ENNReal.toReal_ofReal (by positivity)] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_ofReal (by linarith)] at h

/-- Exact Hausdorff and upper box-counting dimensions for the graph of a Lipschitz function over
$SG(p) \times SG(q)$: both equal $2 \frac{\log 3}{\log 2}$. -/
theorem dimH_and_upperBoxDim_graph_sierpinskiProd_of_lipschitzOnWith {p q : Fin 3 → Plane}
    {ℓ₁ ℓ₂ : ℝ} (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {C : ℝ≥0}
    {f : PlaneProd → ℝ} (hf : LipschitzOnWith C f (sierpinskiProd p q)) :
    dimH ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) =
        ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ∧
      Metric.upperBoxDim ((fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q) =
        ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) := by
  obtain ⟨h1, h2, h3⟩ := dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith hp hq
    zero_lt_one (by simp) hf.holderOnWith
  simp only [NNReal.coe_one, sub_self, zero_add] at h3
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩

end HolderGraphDimension

end Papers.arxiv_2206_01920
