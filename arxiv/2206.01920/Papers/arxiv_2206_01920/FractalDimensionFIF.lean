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

public import Papers.arxiv_2206_01920.GraphAttractor
public import Papers.arxiv_2206_01920.ProductDimension
public import Papers.arxiv_2206_01920.Smoothness

/-!
# Fractal Dimension and Variable-Scaling Inhabitation for Product Gasket FIFs

This module combines the Hölder regularity theory of `Smoothness` with the product gasket graph
dimension theory of `ProductDimension` and the compact graph attractor theorem of `GraphAttractor`
to establish Hausdorff and upper box-counting dimension bounds for fractal interpolation functions
on $SG(p) \times SG(q) \subseteq \mathbb{R}^2 \times \mathbb{R}^2$, together with a joint
non-degenerate variable-scaling inhabitation theorem:

1. **Subcritical fractal dimension bounds**: in $[0, \infty]$
   (`Papers.arxiv_2206_01920.dimH_and_upperBoxDim_prodGraph_prodFIF`) and in $\mathbb{R}$
   (`Papers.arxiv_2206_01920.toReal_dimH_and_upperBoxDim_prodGraph_prodFIF`), when
   $\|\alpha\|_\infty < 2^{-N}$,
   $$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f)) \le
   \overline{\dim}_{\mathrm{B}}(\mathrm{Gr}(f)) \le 1 - s + 2 \frac{\log 3}{\log 2}.$$
2. **Critical and supercritical dimension corollaries**: dimension sandwiches when
   $\|\alpha\|_\infty = 2^{-N}$
   (`Papers.arxiv_2206_01920.dimH_and_upperBoxDim_prodGraph_prodFIF_of_eq`) and when
   $\|\alpha\|_\infty > 2^{-N}$
   (`Papers.arxiv_2206_01920.dimH_and_upperBoxDim_prodGraph_prodFIF_of_gt_lt_min` and
   `Papers.arxiv_2206_01920.dimH_and_upperBoxDim_prodGraph_prodFIF_critical_of_lt`).
3. **Joint variable-scaling intended-domain inhabitation**: explicit construction
   `Papers.arxiv_2206_01920.exists_nontrivial_variable_scale_prodFIF` on
   `stdEquilateral (1 / 2)` at level $N = 1$ with genuinely non-constant spatial scaling $\alpha$
   and non-constant nonzero fractal interpolant $f$ simultaneously witnessing admissibility,
   Hölder regularity, Hutchinson graph invariance, and the Hausdorff/box-counting dimension
   sandwich.

## Main declarations

- `Papers.arxiv_2206_01920.dimH_and_upperBoxDim_prodGraph_prodFIF`,
  `Papers.arxiv_2206_01920.toReal_dimH_and_upperBoxDim_prodGraph_prodFIF`
- `Papers.arxiv_2206_01920.dimH_and_upperBoxDim_prodGraph_prodFIF_of_eq`,
  `Papers.arxiv_2206_01920.dimH_and_upperBoxDim_prodGraph_prodFIF_of_gt_lt_min`,
  `Papers.arxiv_2206_01920.dimH_and_upperBoxDim_prodGraph_prodFIF_critical_of_lt`
- `Papers.arxiv_2206_01920.exists_nontrivial_variable_scale_prodFIF`

## Source correspondence

Formalizes Section `sec:fd` (`\label{sec:fd}`, lines 346–365) of `arXiv:2206.01920v1`
(`main.tex`), together with the critical and supercritical dimension
corollaries induced by Section `sec:sm` and joint non-vacuity of the variable
vertical scaling construction of Section `sec:constr`:
- Main dimension theorem (lines 348–365): `dimH_and_upperBoxDim_prodGraph_prodFIF` and
  `toReal_dimH_and_upperBoxDim_prodGraph_prodFIF`.
- Critical and supercritical dimension bounds:
  `dimH_and_upperBoxDim_prodGraph_prodFIF_of_eq`,
  `dimH_and_upperBoxDim_prodGraph_prodFIF_of_gt_lt_min`, and
  `dimH_and_upperBoxDim_prodGraph_prodFIF_critical_of_lt`.
- Joint intended-domain witness: `exists_nontrivial_variable_scale_prodFIF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section DimensionOfFIF

open scoped ENNReal NNReal

/-- Hausdorff and upper box-counting dimension bounds in $[0, \infty]$ for the graph of
`Papers.arxiv_2206_01920.prodFIF` over $SG(p) \times SG(q)$ in the subcritical scaling regime
$\|\alpha\|_\infty < 2^{-N}$:
$$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f)) \le
\overline{\dim}_{\mathrm{B}}(\mathrm{Gr}(f)) \le 1 - s + 2 \frac{\log 3}{\log 2},$$
where $s = \min\{s_h, s_\alpha\}$. -/
theorem dimH_and_upperBoxDim_prodGraph_prodFIF {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} (hN : 1 ≤ N)
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {K_h s_h : ℝ≥0}
    (hs_h_pos : 0 < s_h) (hs_h_le : (s_h : ℝ) ≤ 1)
    (hh : ∀ ω η : WordN N, HolderOnWith K_h s_h (h ω η) (sierpinskiProd p q))
    {K_α s_α : WordN N → WordN N → ℝ≥0}
    (hs_α_pos : ∀ ω η : WordN N, 0 < s_α ω η)
    (hs_α_le : ∀ ω η : WordN N, (s_α ω η : ℝ) ≤ 1)
    (hα : ∀ ω η : WordN N, HolderOnWith (K_α ω η) (s_α ω η) (α ω η) (sierpinskiProd p q))
    (hscale : fifMaxScale p q N α < (1 / 2 : ℝ) ^ N) :
    ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ≤
        dimH (prodGraph p q (prodFIF hp hq hadm)) ∧
      dimH (prodGraph p q (prodFIF hp hq hadm)) ≤
        Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ∧
      Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ≤
        ENNReal.ofReal (1 - (fifHolderExp N s_h s_α : ℝ) + 2 * (Real.log 3 / Real.log 2)) := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_of_lt hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα hscale
  rw [prodGraph_def]
  exact dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith hp hq
    (fifHolderExp_pos hs_h_pos hs_α_pos) (fifHolderExp_le_one hs_h_le) hC

/-- Real-valued Hausdorff and upper box-counting dimension bounds for the graph of
`Papers.arxiv_2206_01920.prodFIF` over $SG(p) \times SG(q)$ when $\|\alpha\|_\infty < 2^{-N}$:
$$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f)).\mathrm{toReal} \le
\overline{\dim}_{\mathrm{B}}(\mathrm{Gr}(f)).\mathrm{toReal} \le
1 - s + 2 \frac{\log 3}{\log 2}.$$ -/
theorem toReal_dimH_and_upperBoxDim_prodGraph_prodFIF {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} (hN : 1 ≤ N)
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {K_h s_h : ℝ≥0}
    (hs_h_pos : 0 < s_h) (hs_h_le : (s_h : ℝ) ≤ 1)
    (hh : ∀ ω η : WordN N, HolderOnWith K_h s_h (h ω η) (sierpinskiProd p q))
    {K_α s_α : WordN N → WordN N → ℝ≥0}
    (hs_α_pos : ∀ ω η : WordN N, 0 < s_α ω η)
    (hs_α_le : ∀ ω η : WordN N, (s_α ω η : ℝ) ≤ 1)
    (hα : ∀ ω η : WordN N, HolderOnWith (K_α ω η) (s_α ω η) (α ω η) (sierpinskiProd p q))
    (hscale : fifMaxScale p q N α < (1 / 2 : ℝ) ^ N) :
    2 * (Real.log 3 / Real.log 2) ≤
        (dimH (prodGraph p q (prodFIF hp hq hadm))).toReal ∧
      (dimH (prodGraph p q (prodFIF hp hq hadm))).toReal ≤
        (Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm))).toReal ∧
      (Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm))).toReal ≤
        1 - (fifHolderExp N s_h s_α : ℝ) + 2 * (Real.log 3 / Real.log 2) := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_of_lt hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα hscale
  rw [prodGraph_def]
  exact toReal_dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith hp hq
    (fifHolderExp_pos hs_h_pos hs_α_pos) (fifHolderExp_le_one hs_h_le) hC

/-- Critical-regime fractal dimension bounds for `Papers.arxiv_2206_01920.prodFIF`: when
$\|\alpha\|_\infty = 2^{-N}$, for every $\mu \in (0, s)$,
$$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f)) \le
\overline{\dim}_{\mathrm{B}}(\mathrm{Gr}(f)) \le 1 - (s - \mu) + 2 \frac{\log 3}{\log 2}.$$ -/
theorem dimH_and_upperBoxDim_prodGraph_prodFIF_of_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} (hN : 1 ≤ N)
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {K_h s_h : ℝ≥0}
    (hs_h_pos : 0 < s_h) (hs_h_le : (s_h : ℝ) ≤ 1)
    (hh : ∀ ω η : WordN N, HolderOnWith K_h s_h (h ω η) (sierpinskiProd p q))
    {K_α s_α : WordN N → WordN N → ℝ≥0}
    (hs_α_pos : ∀ ω η : WordN N, 0 < s_α ω η)
    (hs_α_le : ∀ ω η : WordN N, (s_α ω η : ℝ) ≤ 1)
    (hα : ∀ ω η : WordN N, HolderOnWith (K_α ω η) (s_α ω η) (α ω η) (sierpinskiProd p q))
    (hscale : fifMaxScale p q N α = (1 / 2 : ℝ) ^ N)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < (fifHolderExp N s_h s_α : ℝ)) :
    ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ≤
        dimH (prodGraph p q (prodFIF hp hq hadm)) ∧
      dimH (prodGraph p q (prodFIF hp hq hadm)) ≤
        Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ∧
      Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ≤
        ENNReal.ofReal
          (1 - ((fifHolderExp N s_h s_α : ℝ) - μ) + 2 * (Real.log 3 / Real.log 2)) := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_of_eq hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα hscale hμ_pos hμ_lt
  have hsub_pos : 0 < (fifHolderExp N s_h s_α : ℝ) - μ := sub_pos.mpr hμ_lt
  have hcoe : (Real.toNNReal ((fifHolderExp N s_h s_α : ℝ) - μ) : ℝ) =
      (fifHolderExp N s_h s_α : ℝ) - μ := Real.coe_toNNReal _ hsub_pos.le
  have hs_le1 : (fifHolderExp N s_h s_α : ℝ) ≤ 1 := fifHolderExp_le_one hs_h_le
  rw [prodGraph_def, ← hcoe]
  exact dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith hp hq
    (Real.toNNReal_pos.mpr hsub_pos) (hcoe.trans_le (by linarith)) hC

/-- Supercritical-regime fractal dimension bounds for `Papers.arxiv_2206_01920.prodFIF`: when
$\|\alpha\|_\infty > 2^{-N}$, for every $\beta$ satisfying
$0 < \beta < \min\{s, \frac{\log \|\alpha\|_\infty}{\log(2^{-N})}\}$,
$$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f)) \le
\overline{\dim}_{\mathrm{B}}(\mathrm{Gr}(f)) \le 1 - \beta + 2 \frac{\log 3}{\log 2}.$$ -/
theorem dimH_and_upperBoxDim_prodGraph_prodFIF_of_gt_lt_min {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} (hN : 1 ≤ N)
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {K_h s_h : ℝ≥0}
    (hs_h_pos : 0 < s_h) (hs_h_le : (s_h : ℝ) ≤ 1)
    (hh : ∀ ω η : WordN N, HolderOnWith K_h s_h (h ω η) (sierpinskiProd p q))
    {K_α s_α : WordN N → WordN N → ℝ≥0}
    (hs_α_pos : ∀ ω η : WordN N, 0 < s_α ω η)
    (hs_α_le : ∀ ω η : WordN N, (s_α ω η : ℝ) ≤ 1)
    (hα : ∀ ω η : WordN N, HolderOnWith (K_α ω η) (s_α ω η) (α ω η) (sierpinskiProd p q))
    (hscale : (1 / 2 : ℝ) ^ N < fifMaxScale p q N α)
    {β : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < min (fifHolderExp N s_h s_α : ℝ) (fifCriticalExp p q N α)) :
    ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ≤
        dimH (prodGraph p q (prodFIF hp hq hadm)) ∧
      dimH (prodGraph p q (prodFIF hp hq hadm)) ≤
        Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ∧
      Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ≤
        ENNReal.ofReal (1 - β + 2 * (Real.log 3 / Real.log 2)) := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_of_gt_lt_min hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα hscale hβ_pos hβ_lt
  have hcoe : (Real.toNNReal β : ℝ) = β := Real.coe_toNNReal _ hβ_pos.le
  have hβ_le1 : β ≤ 1 :=
    (hβ_lt.trans_le (min_le_left _ _)).le.trans (fifHolderExp_le_one hs_h_le)
  rw [prodGraph_def, ← hcoe]
  exact dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith hp hq
    (Real.toNNReal_pos.mpr hβ_pos) (hcoe.trans_le hβ_le1) hC

/-- Exact critical-exponent fractal dimension bounds for `Papers.arxiv_2206_01920.prodFIF`:
when $\|\alpha\|_\infty > 2^{-N}$ and
$\gamma_\alpha = \frac{\log \|\alpha\|_\infty}{\log(2^{-N})} < s$,
$$2 \frac{\log 3}{\log 2} \le \dim_{\mathrm{H}}(\mathrm{Gr}(f)) \le
\overline{\dim}_{\mathrm{B}}(\mathrm{Gr}(f)) \le
1 - \frac{\log \|\alpha\|_\infty}{\log(2^{-N})} + 2 \frac{\log 3}{\log 2}.$$ -/
theorem dimH_and_upperBoxDim_prodGraph_prodFIF_critical_of_lt {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} (hN : 1 ≤ N)
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {K_h s_h : ℝ≥0}
    (hs_h_pos : 0 < s_h) (hs_h_le : (s_h : ℝ) ≤ 1)
    (hh : ∀ ω η : WordN N, HolderOnWith K_h s_h (h ω η) (sierpinskiProd p q))
    {K_α s_α : WordN N → WordN N → ℝ≥0}
    (hs_α_pos : ∀ ω η : WordN N, 0 < s_α ω η)
    (hs_α_le : ∀ ω η : WordN N, (s_α ω η : ℝ) ≤ 1)
    (hα : ∀ ω η : WordN N, HolderOnWith (K_α ω η) (s_α ω η) (α ω η) (sierpinskiProd p q))
    (hscale : (1 / 2 : ℝ) ^ N < fifMaxScale p q N α)
    (hcrit : fifCriticalExp p q N α < (fifHolderExp N s_h s_α : ℝ)) :
    ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ≤
        dimH (prodGraph p q (prodFIF hp hq hadm)) ∧
      dimH (prodGraph p q (prodFIF hp hq hadm)) ≤
        Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ∧
      Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ≤
        ENNReal.ofReal (1 - fifCriticalExp p q N α + 2 * (Real.log 3 / Real.log 2)) := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_critical_of_lt hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα hscale hcrit
  have ha_pos : 0 < (1 / 2 : ℝ) ^ N := by positivity
  have hγ_pos : 0 < fifCriticalExp p q N α :=
    fifCriticalExp_pos hN (ha_pos.trans hscale) hadm.fifMaxScale_lt_one
  have hγ_lt1 : fifCriticalExp p q N α < 1 := fifCriticalExp_lt_one hN hscale
  have hcoe : (Real.toNNReal (fifCriticalExp p q N α) : ℝ) = fifCriticalExp p q N α :=
    Real.coe_toNNReal _ hγ_pos.le
  rw [prodGraph_def, ← hcoe]
  exact dimH_and_upperBoxDim_graph_sierpinskiProd_of_holderOnWith hp hq
    (Real.toNNReal_pos.mpr hγ_pos) (hcoe.trans_le hγ_lt1.le) hC

end DimensionOfFIF

section VariableScalingInhabitation

open Set
open scoped ENNReal NNReal

private lemma abs_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℝ) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by
  calc |a₁ * b₁ - a₂ * b₂|
      = |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂| := by ring_nf
    _ ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]

private lemma lipschitzOnWith_of_abs_sub_le {C : ℝ≥0} {f : PlaneProd → ℝ} {s : Set PlaneProd}
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ (C : ℝ) * dist x y) :
    LipschitzOnWith C f s := by
  rw [← holderOnWith_one]
  intro x hx y hy
  rw [NNReal.coe_one, ENNReal.rpow_one, edist_nndist, edist_nndist, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [Real.dist_eq]
  exact h x hx y hy

/-- Joint non-degenerate variable-scaling inhabitation on `stdEquilateral (1 / 2)` at level
$N = 1$: there exist equilateral triangles $p, q$ of side length $1/2$ (with unit product diameter),
admissible $\alpha$-fractal parameters $(z, \alpha, h)$ with genuinely non-constant variable
vertical scaling $0 < \|\alpha\|_\infty < 2^{-1}$, Lipschitz and Hölder regularity constants, and an
interior stage-$1$ vertex $y_0 \in V_1$ where $f(y_0) = 1/16$ while $f$ vanishes on
$\partial(SG(p) \times SG(q))$, such that $\mathcal{W}(\mathrm{Gr}(f)) = \mathrm{Gr}(f)$ and both
Hausdorff and upper box-counting dimension bounds hold on $\mathrm{Gr}(f)$. -/
theorem exists_nontrivial_variable_scale_prodFIF :
    ∃ (p q : Fin 3 → Plane) (hp : IsEquilateralTriangle p (1 / 2))
      (hq : IsEquilateralTriangle q (1 / 2))
      (z : PlaneProd → ℝ) (α h : WordN 1 → WordN 1 → PlaneProd → ℝ)
      (hadm : IsAdmissibleFIFParams p q 1 z α h)
      (K_h s_h : ℝ≥0) (K_α s_α : WordN 1 → WordN 1 → ℝ≥0) (y₀ : PlaneProd),
      (∀ u ∈ sierpinskiProd p q, ∀ v ∈ sierpinskiProd p q, dist u v ≤ 1) ∧
      (∃ (ω η : WordN 1) (u v : PlaneProd),
        u ∈ sierpinskiProd p q ∧ v ∈ sierpinskiProd p q ∧ α ω η u ≠ α ω η v) ∧
      0 < fifMaxScale p q 1 α ∧
      fifMaxScale p q 1 α < (1 / 2 : ℝ) ^ 1 ∧
      0 < s_h ∧ (s_h : ℝ) ≤ 1 ∧
      (∀ ω η : WordN 1, LipschitzOnWith K_h (h ω η) (sierpinskiProd p q)) ∧
      (∀ ω η : WordN 1, HolderOnWith K_h s_h (h ω η) (sierpinskiProd p q)) ∧
      (∀ ω η : WordN 1, 0 < s_α ω η) ∧
      (∀ ω η : WordN 1, (s_α ω η : ℝ) ≤ 1) ∧
      (∀ ω η : WordN 1, LipschitzOnWith (K_α ω η) (α ω η) (sierpinskiProd p q)) ∧
      (∀ ω η : WordN 1, HolderOnWith (K_α ω η) (s_α ω η) (α ω η) (sierpinskiProd p q)) ∧
      y₀ ∈ stageVertices p q 1 ∧
      prodFIF hp hq hadm y₀ = 1 / 16 ∧
      (∀ u ∈ prodBoundary p q, prodFIF hp hq hadm u = 0) ∧
      fifHutchinsonOp p q 1 α h (prodGraph p q (prodFIF hp hq hadm)) =
        prodGraph p q (prodFIF hp hq hadm) ∧
      ENNReal.ofReal (2 * (Real.log 3 / Real.log 2)) ≤
        dimH (prodGraph p q (prodFIF hp hq hadm)) ∧
      dimH (prodGraph p q (prodFIF hp hq hadm)) ≤
        Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ∧
      Metric.upperBoxDim (prodGraph p q (prodFIF hp hq hadm)) ≤
        ENNReal.ofReal (1 - (fifHolderExp 1 s_h s_α : ℝ) + 2 * (Real.log 3 / Real.log 2)) := by
  let p := stdEquilateral (1 / 2)
  have hp : IsEquilateralTriangle p (1 / 2) :=
    isEquilateralTriangle_stdEquilateral (ℓ := 1 / 2) (by norm_num)
  have hb_abs : ∀ {t : Plane}, t ∈ sierpinskiGasket p → ∀ i : Fin 3,
      0 ≤ baryCoord p (1 / 2) t i ∧ baryCoord p (1 / 2) t i ≤ 1 ∧
        |baryCoord p (1 / 2) t i| ≤ 1 := fun {t} ht i ↦ by
    obtain ⟨h0, h1⟩ := (sierpinskiGasket_subset_barySimplex hp t ht).2 i
    exact ⟨h0, h1, (abs_of_nonneg h0).trans_le h1⟩
  have hb_lip : ∀ {t₁ t₂ : Plane}, t₁ ∈ sierpinskiGasket p → t₂ ∈ sierpinskiGasket p →
      ∀ i : Fin 3, |baryCoord p (1 / 2) t₁ i - baryCoord p (1 / 2) t₂ i| ≤ 4 * dist t₁ t₂ :=
    fun {t₁ t₂} ht₁ ht₂ i ↦ by
      have hbd := baryCoord_sub_le_dist hp ht₁ ht₂ i
      have h1_le_sqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hquarter : (1 / 4 : ℝ) * |baryCoord p (1 / 2) t₁ i - baryCoord p (1 / 2) t₂ i| ≤
          (Real.sqrt 3 / 2) * (1 / 2) * |baryCoord p (1 / 2) t₁ i - baryCoord p (1 / 2) t₂ i| := by
        nlinarith [abs_nonneg (baryCoord p (1 / 2) t₁ i - baryCoord p (1 / 2) t₂ i)]
      linarith
  let ϕ : Plane → ℝ := fun t ↦
    baryCoord p (1 / 2) t 0 * baryCoord p (1 / 2) t 1 +
      baryCoord p (1 / 2) t 1 * baryCoord p (1 / 2) t 2 +
      baryCoord p (1 / 2) t 2 * baryCoord p (1 / 2) t 0
  have hϕ_vert : ∀ i : Fin 3, ϕ (p i) = 0 := fun i ↦ by
    dsimp only [ϕ]
    rw [baryCoord_vertex hp i 0, baryCoord_vertex hp i 1, baryCoord_vertex hp i 2]
    fin_cases i <;> norm_num
  have hϕ_abs : ∀ {t : Plane}, t ∈ sierpinskiGasket p → |ϕ t| ≤ 3 := fun {t} ht ↦ by
    obtain ⟨h00, h01, _⟩ := hb_abs ht 0
    obtain ⟨h10, h11, _⟩ := hb_abs ht 1
    obtain ⟨h20, h21, _⟩ := hb_abs ht 2
    have hnonneg : 0 ≤ ϕ t := by dsimp only [ϕ]; positivity
    rw [abs_of_nonneg hnonneg]
    dsimp only [ϕ]
    nlinarith
  have hϕ_lip : ∀ {t₁ t₂ : Plane}, t₁ ∈ sierpinskiGasket p → t₂ ∈ sierpinskiGasket p →
      |ϕ t₁ - ϕ t₂| ≤ 24 * dist t₁ t₂ := fun {t₁ t₂} ht₁ ht₂ ↦ by
    have hpair : ∀ i j : Fin 3,
        |baryCoord p (1 / 2) t₁ i * baryCoord p (1 / 2) t₁ j -
          baryCoord p (1 / 2) t₂ i * baryCoord p (1 / 2) t₂ j| ≤ 8 * dist t₁ t₂ := fun i j ↦ by
      have hm := abs_mul_sub_mul_le (baryCoord p (1 / 2) t₁ i) (baryCoord p (1 / 2) t₁ j)
        (baryCoord p (1 / 2) t₂ i) (baryCoord p (1 / 2) t₂ j)
      have ha1 := (hb_abs ht₁ i).2.2
      have hb2 := (hb_abs ht₂ j).2.2
      have hd1 := hb_lip ht₁ ht₂ j
      have hd2 := hb_lip ht₁ ht₂ i
      nlinarith [abs_nonneg (baryCoord p (1 / 2) t₁ j - baryCoord p (1 / 2) t₂ j),
        abs_nonneg (baryCoord p (1 / 2) t₁ i - baryCoord p (1 / 2) t₂ i)]
    have h01 := hpair 0 1
    have h12 := hpair 1 2
    have h20 := hpair 2 0
    calc |ϕ t₁ - ϕ t₂|
        = |(baryCoord p (1 / 2) t₁ 0 * baryCoord p (1 / 2) t₁ 1 -
              baryCoord p (1 / 2) t₂ 0 * baryCoord p (1 / 2) t₂ 1) +
            (baryCoord p (1 / 2) t₁ 1 * baryCoord p (1 / 2) t₁ 2 -
              baryCoord p (1 / 2) t₂ 1 * baryCoord p (1 / 2) t₂ 2) +
            (baryCoord p (1 / 2) t₁ 2 * baryCoord p (1 / 2) t₁ 0 -
              baryCoord p (1 / 2) t₂ 2 * baryCoord p (1 / 2) t₂ 0)| := by dsimp only [ϕ]; ring_nf
      _ ≤ |baryCoord p (1 / 2) t₁ 0 * baryCoord p (1 / 2) t₁ 1 -
              baryCoord p (1 / 2) t₂ 0 * baryCoord p (1 / 2) t₂ 1| +
            |baryCoord p (1 / 2) t₁ 1 * baryCoord p (1 / 2) t₁ 2 -
              baryCoord p (1 / 2) t₂ 1 * baryCoord p (1 / 2) t₂ 2| +
            |baryCoord p (1 / 2) t₁ 2 * baryCoord p (1 / 2) t₁ 0 -
              baryCoord p (1 / 2) t₂ 2 * baryCoord p (1 / 2) t₂ 0| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 24 * dist t₁ t₂ := by linarith
  let g₀ : PlaneProd → ℝ := fun u ↦ ϕ u.fst * ϕ u.snd
  have hg₀_bd : ∀ u ∈ prodBoundary p p, g₀ u = 0 := fun u hu ↦ by
    rcases (mem_prodBoundary_iff.mp hu).2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · dsimp only [g₀]; rw [hi, hϕ_vert i, zero_mul]
    · dsimp only [g₀]; rw [hj, hϕ_vert j, mul_zero]
  have hg₀_abs : ∀ {u : PlaneProd}, u ∈ sierpinskiProd p p → |g₀ u| ≤ 9 := fun {u} hu ↦ by
    rw [mem_sierpinskiProd_iff] at hu
    dsimp only [g₀]
    rw [abs_mul]
    calc |ϕ u.fst| * |ϕ u.snd| ≤ 3 * 3 :=
          mul_le_mul (hϕ_abs hu.1) (hϕ_abs hu.2) (abs_nonneg _) (by norm_num)
      _ = 9 := by norm_num
  have hg₀_diff : ∀ {u v : PlaneProd}, u ∈ sierpinskiProd p p → v ∈ sierpinskiProd p p →
      |g₀ u - g₀ v| ≤ 144 * dist u v := fun {u v} hu hv ↦ by
    rw [mem_sierpinskiProd_iff] at hu hv
    have hm := abs_mul_sub_mul_le (ϕ u.fst) (ϕ u.snd) (ϕ v.fst) (ϕ v.snd)
    have h1 : |ϕ u.snd - ϕ v.snd| ≤ 24 * dist u v :=
      (hϕ_lip hu.2 hv.2).trans (mul_le_mul_of_nonneg_left (dist_snd_le_dist_planeProd u v)
        (by norm_num))
    have h2 : |ϕ u.fst - ϕ v.fst| ≤ 24 * dist u v :=
      (hϕ_lip hu.1 hv.1).trans (mul_le_mul_of_nonneg_left (dist_fst_le_dist_planeProd u v)
        (by norm_num))
    have ha1 := hϕ_abs hu.1
    have hb2 := hϕ_abs hv.2
    dsimp only [g₀]
    nlinarith [abs_nonneg (ϕ u.snd - ϕ v.snd), abs_nonneg (ϕ u.fst - ϕ v.fst)]
  have hg₀_cont : ContinuousOn g₀ (sierpinskiProd p p) :=
    (lipschitzOnWith_of_abs_sub_le (C := 144) fun _ hu _ hv ↦ by
      simpa using hg₀_diff hu hv).continuousOn
  let α : WordN 1 → WordN 1 → PlaneProd → ℝ := fun _ _ u ↦
    (1 / 8 : ℝ) * (1 + baryCoord p (1 / 2) u.fst 0)
  let h : WordN 1 → WordN 1 → PlaneProd → ℝ := alphaFractalH p p g₀ α
  have hα_bounds : ∀ (ω η : WordN 1) {u : PlaneProd}, u ∈ sierpinskiProd p p →
      1 / 8 ≤ α ω η u ∧ α ω η u ≤ 1 / 4 ∧ |α ω η u| ≤ 1 / 4 := fun ω η {u} hu ↦ by
    obtain ⟨h0, h1, _⟩ := hb_abs (mem_sierpinskiProd_iff.mp hu).1 0
    have hlo : (1 / 8 : ℝ) ≤ α ω η u := by dsimp only [α]; linarith
    have hhi : α ω η u ≤ 1 / 4 := by dsimp only [α]; linarith
    exact ⟨hlo, hhi, (abs_of_nonneg (by linarith)).trans_le hhi⟩
  have hα_lip : ∀ ω η : WordN 1, LipschitzOnWith (1 / 2) (α ω η) (sierpinskiProd p p) :=
    fun ω η ↦ lipschitzOnWith_of_abs_sub_le fun u hu v hv ↦ by
      push_cast
      have hd := (hb_lip (mem_sierpinskiProd_iff.mp hu).1 (mem_sierpinskiProd_iff.mp hv).1 0).trans
        (mul_le_mul_of_nonneg_left (dist_fst_le_dist_planeProd u v) (by norm_num))
      have heq : α ω η u - α ω η v =
          (1 / 8 : ℝ) * (baryCoord p (1 / 2) u.fst 0 - baryCoord p (1 / 2) v.fst 0) := by
        dsimp only [α]; ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
      linarith
  have hadm : IsAdmissibleFIFParams p p 1 g₀ α h :=
    isAdmissibleFIFParams_alphaFractalH hg₀_cont hg₀_bd (fun _ _ ↦ rfl)
      (fun ω η ↦ (hα_lip ω η).continuousOn)
      (fun ω η _ hu ↦ (hα_bounds ω η hu).2.2.trans_lt (by norm_num))
  have hh_lip : ∀ ω η : WordN 1, LipschitzOnWith 113 (h ω η) (sierpinskiProd p p) :=
    fun ω η ↦ lipschitzOnWith_of_abs_sub_le fun u hu v hv ↦ by
      push_cast
      have hmap_u : prodWordMap p p ω.1 η.1 u ∈ sierpinskiProd p p :=
        prodCell_subset_sierpinskiProd p p ω.1 η.1
          (by rw [prodCell_eq_image_prodWordMap]; exact ⟨u, hu, rfl⟩)
      have hmap_v : prodWordMap p p ω.1 η.1 v ∈ sierpinskiProd p p :=
        prodCell_subset_sierpinskiProd p p ω.1 η.1
          (by rw [prodCell_eq_image_prodWordMap]; exact ⟨v, hv, rfl⟩)
      have hg_map : |g₀ (prodWordMap p p ω.1 η.1 u) - g₀ (prodWordMap p p ω.1 η.1 v)| ≤
          72 * dist u v := by
        calc |g₀ (prodWordMap p p ω.1 η.1 u) - g₀ (prodWordMap p p ω.1 η.1 v)|
            ≤ 144 * dist (prodWordMap p p ω.1 η.1 u) (prodWordMap p p ω.1 η.1 v) :=
              hg₀_diff hmap_u hmap_v
          _ = 72 * dist u v := by
              rw [dist_prodWordMap_same_length ω.2 η.2 u v, pow_one]; ring
      have hα_d : |α ω η u - α ω η v| ≤ (1 / 2 : ℝ) * dist u v := by
        rw [← Real.dist_eq]
        simpa using (hα_lip ω η).holderOnWith.dist_le hu hv
      have hprod := abs_mul_sub_mul_le (α ω η u) (g₀ u) (α ω η v) (g₀ v)
      have hprod_le : |α ω η u * g₀ u - α ω η v * g₀ v| ≤ 41 * dist u v := by
        have ha_u := (hα_bounds ω η hu).2.2
        have hg_v := hg₀_abs hv
        have hg_d := hg₀_diff hu hv
        nlinarith [abs_nonneg (g₀ u - g₀ v), abs_nonneg (α ω η u - α ω η v), dist_nonneg (x := u)
          (y := v)]
      dsimp only [h]
      rw [alphaFractalH_apply, alphaFractalH_apply]
      calc |(g₀ (prodWordMap p p ω.1 η.1 u) - α ω η u * g₀ u) -
              (g₀ (prodWordMap p p ω.1 η.1 v) - α ω η v * g₀ v)|
          = |(g₀ (prodWordMap p p ω.1 η.1 u) - g₀ (prodWordMap p p ω.1 η.1 v)) -
              (α ω η u * g₀ u - α ω η v * g₀ v)| := by ring_nf
        _ ≤ |g₀ (prodWordMap p p ω.1 η.1 u) - g₀ (prodWordMap p p ω.1 η.1 v)| +
              |α ω η u * g₀ u - α ω η v * g₀ v| := abs_sub _ _
        _ ≤ 113 * dist u v := by linarith
  let ω₀ : WordN 1 := ⟨[0], rfl⟩
  let u₁ : PlaneProd := mkPlaneProd (p 0) (p 0)
  let u₂ : PlaneProd := mkPlaneProd (p 1) (p 0)
  have hu₁ : u₁ ∈ sierpinskiProd p p :=
    mem_sierpinskiProd_iff.mpr ⟨vertex_mem_sierpinskiGasket p 0, vertex_mem_sierpinskiGasket p 0⟩
  have hu₂ : u₂ ∈ sierpinskiProd p p :=
    mem_sierpinskiProd_iff.mpr ⟨vertex_mem_sierpinskiGasket p 1, vertex_mem_sierpinskiGasket p 0⟩
  have hα_u₁ : α ω₀ ω₀ u₁ = 1 / 4 := by
    dsimp only [α, u₁]
    rw [mkPlaneProd_fst, baryCoord_vertex hp 0 0]
    norm_num
  have hα_u₂ : α ω₀ ω₀ u₂ = 1 / 8 := by
    dsimp only [α, u₂]
    rw [mkPlaneProd_fst, baryCoord_vertex hp 1 0]
    norm_num
  have hmax_eq : fifMaxScale p p 1 α = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · rw [fifMaxScale_def]
      refine Finset.sup'_le _ _ fun pair _ ↦ ?_
      rw [fifBranchScale_def]
      refine csSup_le ((sierpinskiProd_nonempty p p).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (hα_bounds pair.1 pair.2 hu).2.2
    · calc (1 / 4 : ℝ) = |α ω₀ ω₀ u₁| := by rw [hα_u₁]; norm_num
        _ ≤ fifMaxScale p p 1 α := abs_le_fifMaxScale (hadm.continuousOn_alpha ω₀ ω₀) hu₁
  have heq_f : EqOn g₀ (prodFIF hp hp hadm) (sierpinskiProd p p) := by
    rw [eqOn_prodFIF_iff hp hp hadm hg₀_cont hg₀_bd]
    intro u hu
    rw [sierpinskiProd_eq_iUnion_prodCell p p 1] at hu
    rcases mem_iUnion.mp hu with ⟨ω, hu'⟩
    rcases mem_iUnion.mp hu' with ⟨η, hu_cell⟩
    rw [rbProdOp_eq_branch hp hp hadm.isOverlapJoined hg₀_bd hu_cell, fifVerticalMap_apply]
    dsimp only [h]
    rw [alphaFractalH_apply, prodWordMap_prodWordInv]
    ring
  let y₀ : PlaneProd := mkPlaneProd (gasketMap p 0 (p 1)) (gasketMap p 0 (p 1))
  have hy₀_stage : y₀ ∈ stageVertices p p 1 :=
    mem_stageVertices_iff.mpr ⟨ω₀, ω₀, 1, 1, by
      dsimp only [y₀, ω₀]
      rw [wordGasketMap_cons, wordGasketMap_nil, Function.comp_apply, id_eq]⟩
  have hy₀_val : prodFIF hp hp hadm y₀ = 1 / 16 := by
    rw [← heq_f (stageVertices_subset_sierpinskiProd p p 1 hy₀_stage)]
    have hϕ_mid : ϕ (gasketMap p 0 (p 1)) = 1 / 4 := by
      dsimp only [ϕ]
      rw [baryCoord_gasketMap hp 0 (p 1) 0, baryCoord_gasketMap hp 0 (p 1) 1,
        baryCoord_gasketMap hp 0 (p 1) 2, baryCoord_vertex hp 1 0,
        baryCoord_vertex hp 1 1, baryCoord_vertex hp 1 2]
      norm_num
    dsimp only [g₀, y₀]
    rw [mkPlaneProd_fst, mkPlaneProd_snd, hϕ_mid]
    norm_num
  have hdim := dimH_and_upperBoxDim_prodGraph_prodFIF hp hp le_rfl hadm
    (s_h := 1) zero_lt_one (by simp) (fun ω η ↦ (hh_lip ω η).holderOnWith)
    (s_α := fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ by simp)
    (fun ω η ↦ (hα_lip ω η).holderOnWith) (by rw [hmax_eq]; norm_num)
  refine ⟨p, p, hp, hp, g₀, α, h, hadm, 113, 1, fun _ _ ↦ 1 / 2, fun _ _ ↦ 1, y₀,
    fun _ hu _ hv ↦ dist_le_one_sierpinskiProd_stdEquilateral_half hu hv,
    ⟨ω₀, ω₀, u₁, u₂, hu₁, hu₂, by rw [hα_u₁, hα_u₂]; norm_num⟩,
    by rw [hmax_eq]; norm_num, by rw [hmax_eq]; norm_num,
    zero_lt_one, by simp, hh_lip, fun ω η ↦ (hh_lip ω η).holderOnWith,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ by simp,
    hα_lip, fun ω η ↦ (hα_lip ω η).holderOnWith,
    hy₀_stage, hy₀_val, fun _ hu ↦ prodFIF_prodBoundary hp hp hadm hu,
    fifHutchinsonOp_prodGraph_prodFIF hp hp hadm, hdim.1, hdim.2.1, hdim.2.2⟩

end VariableScalingInhabitation

end Papers.arxiv_2206_01920
