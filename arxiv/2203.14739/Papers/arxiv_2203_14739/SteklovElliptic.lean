module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.BoxSteklov
public import PaperLib.Analysis.PDE.DirichletEigenbasis

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Multi-Dimensional Steklov–Navier Chains, Elliptic Estimates, and Thin-Domain Admissibility

This module formalizes Lemmas 3.1–3.2, Remarks 3.1–3.2, and the domain/Navier Sobolev bounds of
Section 3 of N. A. Larkin, *Global Regular Solutions for the Multi-dimensional
Kuramoto-Sivashinsky Equation posed on Smooth Domains* (`arXiv:2203.14739v1`), together with a
large-ball counterexample clarifying the role of $a \ge 1$ in Lemma 3.2:

1. **Multi-dimensional Steklov–Navier chain** (Lemma 3.1 & Remark 3.1,
   `steklov_navier_chain`, `steklov_navier_vector_sum`): for any domain $\Omega \subseteq
   \prod_{i=1}^n (l_{0,i}, l_{1,i})$ ($n \ge 1$, $L_i = l_{1,i} - l_{0,i} > 0$) with box Steklov
   constant $a = \sum_{i=1}^n \pi^2 / L_i^2 = \mathrm{PDE.boxSteklovConst}\ l_0\ l_1$, every
   $f \in W^{4,2}(\Omega)$ satisfying Navier boundary conditions $f, \Delta_w f \in H^1_0(\Omega)$
   obeys
   $$a \|f\|_{L^2}^2 \le \|\nabla f\|_{L^2}^2, \quad a^2 \|f\|_{L^2}^2 \le \|\Delta_w f\|_{L^2}^2,
   \quad a \|\nabla f\|_{L^2}^2 \le \|\Delta_w f\|_{L^2}^2,$$
   $$a^2 \|\Delta_w f\|_{L^2}^2 \le \|\Delta_w^2 f\|_{L^2}^2, \quad
   \|\nabla \Delta_w f\|_{L^2}^2 \le \|\Delta_w^2 f\|_{L^2} \|\Delta_w f\|_{L^2}
   \le \frac{1}{a} \|\Delta_w^2 f\|_{L^2}^2,$$
   and the same inequalities hold summed over components $u_j$ ($j = 1, \dots, n$).
2. **Navier elliptic & $H^4 \hookrightarrow L^\infty$ supremum bounds** (Lemma 3.2,
   `laplacian_sum_three_le_of_one_le`, `bilaplacian_sum_five_le_of_one_le`,
   `navierSupConst`, `navierSupConst_nonneg`,
   `ae_abs_value_le_navierSupConst_mul_bilaplacian`, `exists_continuous_navier_sup_bound`,
   `lemma3_2_largeBall_counterexample`):
   establishes the universal Laplacian-sum constants $3$ and $5$ under $a \ge 1$, defines the
   canonical domain-intrinsic supremum constant `navierSupConst` for $2 \le n \le 7$ backed by
   `PDE.exists_norm_wkp_two_le_norm_weakLaplacian`,
   `PDE.exists_norm_wkp_four_le_norm_bilaplacian`, and
   `PDE.exists_zeroAtInfty_sup_bound_bilaplacian`, proves its a.e. and continuous
   $C_0(\mathbb{R}^n)$ supremum bounds `(3.8)`, and exhibits an explicit counterexample on large
   balls $B(0, R)$ showing that `(3.6)`–`(3.7)` fail when $a < 1$.
3. **Thin-domain admissibility** (Remark 3.2, `tendsto_boxSteklovConst_zero_atTop`,
   `exists_thinBox_admissible`): proves $\lim_{L_0 \to 0^+} \sum_{i=1}^n \pi^2 / L_i^2 = +\infty$
   for any fixed transverse dimensions $L_1, \dots, L_{n-1} > 0$, producing thin admissible
   domains with $\theta = 1 - 1/a > 0$ regardless of how large the remaining sides are.

## Main declarations

* `Papers.arxiv_2203_14739.steklov_navier_chain`
* `Papers.arxiv_2203_14739.steklov_navier_vector_sum`
* `Papers.arxiv_2203_14739.laplacian_sum_three_le_of_one_le`
* `Papers.arxiv_2203_14739.bilaplacian_sum_five_le_of_one_le`
* `Papers.arxiv_2203_14739.navierSupConst`,
  `Papers.arxiv_2203_14739.navierSupConst_nonneg`,
  `Papers.arxiv_2203_14739.ae_abs_value_le_navierSupConst_mul_bilaplacian`,
  `Papers.arxiv_2203_14739.exists_continuous_navier_sup_bound`
* `Papers.arxiv_2203_14739.lemma3_2_largeBall_counterexample`
* `Papers.arxiv_2203_14739.tendsto_boxSteklovConst_zero_atTop`,
  `Papers.arxiv_2203_14739.exists_thinBox_admissible`

## Source correspondence

* Source file: `main.tex` (Section 3, `arXiv:2203.14739v1`).
* Lemma 3.1 & Remark 3.1: `steklov_navier_chain`, `steklov_navier_vector_sum`.
* Lemma 3.2 (`(3.6)`–`(3.8)`): `laplacian_sum_three_le_of_one_le`,
  `bilaplacian_sum_five_le_of_one_le`, `navierSupConst`,
  `ae_abs_value_le_navierSupConst_mul_bilaplacian`, `exists_continuous_navier_sup_bound`,
  `lemma3_2_largeBall_counterexample`.
* Remark 3.2: `tendsto_boxSteklovConst_zero_atTop`, `exists_thinBox_admissible`.

## Formalization notes

* In Lemma 3.2 (`(3.6)`–`(3.7)`), the proof invokes $a > 1$ (`(3.9)`) to bound
  $\|f\|_{L^2}^2 + \|\nabla f\|_{L^2}^2 + \|\Delta f\|_{L^2}^2 \le 3\|\Delta f\|_{L^2}^2$ and
  $\|f\|_{L^2}^2 + \|\nabla f\|_{L^2}^2 + \|\Delta f\|_{L^2}^2 + \|\nabla\Delta f\|_{L^2}^2
  + \|\Delta^2 f\|_{L^2}^2 \le 5\|\Delta^2 f\|_{L^2}^2$, but omits the $a \ge 1$ assumption in the
  statement of Lemma 3.2 (and writes $\|f\|_{H^2}^2$ / $\|f\|_{H^4}^2$ for the Laplacian sums,
  whereas full $W^{2,2}$ / $W^{4,2}$ norms carry domain-dependent constants as in
  `PDE.exists_norm_wkp_two_le_norm_weakLaplacian` and
  `PDE.exists_norm_wkp_four_le_norm_bilaplacian`). Without $a \ge 1$, both `(3.6)` and `(3.7)` fail
  on large balls $B(0, R)$ (`lemma3_2_largeBall_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_14739

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Real Topology ZeroAtInfty

/-! ### 1. Lemma 3.1 & Remark 3.1: Multi-Dimensional Steklov–Navier Chain -/

section Lemma3_1

/-- **Lemma 3.1** (`arXiv:2203.14739v1`, Section 3): for `Ω ⊆ ∏ i, (l₀ i, l₁ i)` (`n ≥ 1`,
`l₀ i < l₁ i`) with box Steklov constant `a = PDE.boxSteklovConst l₀ l₁ = ∑ i, π² / (l₁ i - l₀ i)²`,
any `f ∈ W^{4,2}(Ω)` satisfying Navier boundary conditions `f, Δ_w f ∈ H¹₀(Ω)` obeys the five
Steklov–Navier inequalities `(3.5)`. -/
theorem steklov_navier_chain {n : ℕ} (hn : 0 < n) {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (f : TauCeti.Wkp volume Ω 2 4)
    (hf1 : TauCeti.Wkp.firstOrder 3 f ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hf2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f) ∈
      TauCeti.w1p0Submodule volume Ω 2) :
    let a : ℝ := PDE.boxSteklovConst l₀ l₁
    let f₁ : TauCeti.W1p volume Ω 2 := TauCeti.Wkp.firstOrder 3 f
    let Δf : TauCeti.Wkp volume Ω 2 2 := PDE.weakLaplacianWkpL 2 f
    let Δf₁ : TauCeti.W1p volume Ω 2 := TauCeti.Wkp.lowerOrder 1 Δf
    let Δ2f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      TauCeti.Wkp.weakLaplacianL Δf
    a * ‖TauCeti.Wkp.value 4 f‖ ^ 2 ≤ ‖TauCeti.W1p.gradient f₁‖ ^ 2 ∧
    a ^ 2 * ‖TauCeti.Wkp.value 4 f‖ ^ 2 ≤ ‖TauCeti.Wkp.value 2 Δf‖ ^ 2 ∧
    a * ‖TauCeti.W1p.gradient f₁‖ ^ 2 ≤ ‖TauCeti.Wkp.value 2 Δf‖ ^ 2 ∧
    a ^ 2 * ‖TauCeti.Wkp.value 2 Δf‖ ^ 2 ≤ ‖Δ2f‖ ^ 2 ∧
    ‖TauCeti.W1p.gradient Δf₁‖ ^ 2 ≤ ‖Δ2f‖ * ‖TauCeti.Wkp.value 2 Δf‖ ∧
    ‖TauCeti.W1p.gradient Δf₁‖ ^ 2 ≤ (1 / a) * ‖Δ2f‖ ^ 2 := by
  dsimp only
  let f₂ : TauCeti.Wkp volume Ω 2 2 := TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) f
  have hf₂_dir : TauCeti.Wkp.lowerOrder 1 f₂ ∈ TauCeti.w1p0Submodule volume Ω 2 := by
    have heq : TauCeti.Wkp.lowerOrder 1 f₂ = TauCeti.Wkp.firstOrder 3 f := by
      apply TauCeti.W1p.ext_value
      rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_lowerOrderIter,
        TauCeti.Wkp.value_firstOrder]
    rwa [heq]
  have h1 : PDE.boxSteklovConst l₀ l₁ * ‖TauCeti.Wkp.value 4 f‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 := by
    have h := PDE.boxSteklovConst_mul_norm_value_sq_le hn hl hsub
      ⟨TauCeti.Wkp.firstOrder 3 f, hf1⟩
    change PDE.boxSteklovConst l₀ l₁ *
        ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 at h
    rwa [TauCeti.Wkp.value_firstOrder] at h
  have h2 : PDE.boxSteklovConst l₀ l₁ ^ 2 * ‖TauCeti.Wkp.value 4 f‖ ^ 2 ≤
      ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
    have h := PDE.boxSteklovConst_sq_mul_norm_value_sq_le_norm_weakLaplacianL_sq
      hn hl hsub f₂ hf₂_dir
    rwa [TauCeti.Wkp.value_lowerOrderIter, ← PDE.value_weakLaplacianWkpL 2 f] at h
  have h3 : PDE.boxSteklovConst l₀ l₁ *
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 ≤
      ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
    have h := PDE.boxSteklovConst_mul_norm_gradient_sq_le_norm_weakLaplacianL_sq
      hn hl hsub f₂ hf₂_dir
    have heq : TauCeti.Wkp.lowerOrder 1 f₂ = TauCeti.Wkp.firstOrder 3 f := by
      apply TauCeti.W1p.ext_value
      rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_lowerOrderIter,
        TauCeti.Wkp.value_firstOrder]
    rwa [heq, ← PDE.value_weakLaplacianWkpL 2 f] at h
  have h4 := PDE.boxSteklovConst_sq_mul_norm_value_weakLaplacianWkpL_sq_le
    hn hl hsub f hf2
  have h5a := PDE.norm_gradient_lowerOrder_weakLaplacianWkpL_sq_le f hf2
  have h5b := PDE.norm_gradient_weakLaplacianWkpL_sq_le_inv_boxSteklovConst
    hn hl hsub f hf2
  exact ⟨h1, h2, h3, h4, h5a, h5b⟩

/-- **Remark 3.1** (`arXiv:2203.14739v1`, Section 3): componentwise summed Steklov–Navier
inequalities for a vector field `u : Fin n → W^{4,2}(Ω)` whose components `u j` and `Δ_w (u j)`
all lie in `H¹₀(Ω)`. -/
theorem steklov_navier_vector_sum {n : ℕ} (hn : 0 < n) {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (u : Fin n → TauCeti.Wkp volume Ω 2 4)
    (hu1 : ∀ j, TauCeti.Wkp.firstOrder 3 (u j) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hu2 : ∀ j, TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u j)) ∈
      TauCeti.w1p0Submodule volume Ω 2) :
    let a : ℝ := PDE.boxSteklovConst l₀ l₁
    a * (∑ j : Fin n, ‖TauCeti.Wkp.value 4 (u j)‖ ^ 2) ≤
      ∑ j : Fin n, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u j))‖ ^ 2 ∧
    a ^ 2 * (∑ j : Fin n, ‖TauCeti.Wkp.value 4 (u j)‖ ^ 2) ≤
      ∑ j : Fin n, ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u j))‖ ^ 2 ∧
    a * (∑ j : Fin n, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u j))‖ ^ 2) ≤
      ∑ j : Fin n, ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u j))‖ ^ 2 ∧
    a ^ 2 * (∑ j : Fin n, ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u j))‖ ^ 2) ≤
      ∑ j : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u j))‖ ^ 2 ∧
    a ^ 4 * (∑ j : Fin n, ‖TauCeti.Wkp.value 4 (u j)‖ ^ 2) ≤
      ∑ j : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u j))‖ ^ 2 ∧
    a ^ 3 * (∑ j : Fin n, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u j))‖ ^ 2) ≤
      ∑ j : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u j))‖ ^ 2 := by
  dsimp only
  have hc := fun j ↦ steklov_navier_chain hn hl hsub (u j) (hu1 j) (hu2 j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hc j).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hc j).2.1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hc j).2.2.1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hc j).2.2.2.1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      PDE.boxSteklovConst_pow_four_mul_norm_value_four_sq_le_norm_bilaplacian_sq
        hn hl hsub (u j) (hu1 j) (hu2 j)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      PDE.boxSteklovConst_pow_three_mul_norm_gradient_firstOrder_sq_le_norm_bilaplacian_sq
        hn hl hsub (u j) (hu1 j) (hu2 j)

end Lemma3_1

/-! ### 2. Lemma 3.2: Navier Elliptic Bounds, `navierSupConst`, and Large-Ball Counterexample -/

section Lemma3_2

/-- **Lemma 3.2 (Laplacian-sum form `(3.6)` under `a ≥ 1`)**: when the enclosing box Steklov
constant satisfies `a = PDE.boxSteklovConst l₀ l₁ ≥ 1`, any `f ∈ W^{4,2}(Ω)` with `f ∈ H¹₀(Ω)`
obeys `‖f‖_{L²}² + ‖∇f‖_{L²}² + ‖Δ_w f‖_{L²}² ≤ 3 ‖Δ_w f‖_{L²}²`. -/
theorem laplacian_sum_three_le_of_one_le {n : ℕ} (hn : 0 < n) {l₀ l₁ : Fin n → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (ha1 : 1 ≤ PDE.boxSteklovConst l₀ l₁)
    (f : TauCeti.Wkp volume Ω 2 4)
    (hf1 : TauCeti.Wkp.firstOrder 3 f ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hf2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f) ∈
      TauCeti.w1p0Submodule volume Ω 2) :
    ‖TauCeti.Wkp.value 4 f‖ ^ 2 +
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 +
      ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 ≤
    3 * ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
  have hc := steklov_navier_chain hn hl hsub f hf1 hf2
  have ha2 : 1 ≤ PDE.boxSteklovConst l₀ l₁ ^ 2 := one_le_pow₀ ha1
  have h0 : ‖TauCeti.Wkp.value 4 f‖ ^ 2 ≤
      ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
    calc ‖TauCeti.Wkp.value 4 f‖ ^ 2
        = 1 * ‖TauCeti.Wkp.value 4 f‖ ^ 2 := (one_mul _).symm
      _ ≤ PDE.boxSteklovConst l₀ l₁ ^ 2 * ‖TauCeti.Wkp.value 4 f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
      _ ≤ ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := hc.2.1
  have h1 : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 ≤
      ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
    calc ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2
        = 1 * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 := (one_mul _).symm
      _ ≤ PDE.boxSteklovConst l₀ l₁ *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ha1 (sq_nonneg _)
      _ ≤ ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := hc.2.2.1
  linarith

/-- **Lemma 3.2 (Bilaplacian-sum form `(3.7)` under `a ≥ 1`)**: when
`a = PDE.boxSteklovConst l₀ l₁ ≥ 1`, any `f ∈ W^{4,2}(Ω)` with `f, Δ_w f ∈ H¹₀(Ω)` obeys
`‖f‖_{L²}² + ‖∇f‖_{L²}² + ‖Δ_w f‖_{L²}² + ‖∇Δ_w f‖_{L²}² + ‖Δ_w² f‖_{L²}² ≤ 5 ‖Δ_w² f‖_{L²}²`. -/
theorem bilaplacian_sum_five_le_of_one_le {n : ℕ} (hn : 0 < n) {l₀ l₁ : Fin n → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (ha1 : 1 ≤ PDE.boxSteklovConst l₀ l₁)
    (f : TauCeti.Wkp volume Ω 2 4)
    (hf1 : TauCeti.Wkp.firstOrder 3 f ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hf2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f) ∈
      TauCeti.w1p0Submodule volume Ω 2) :
    ‖TauCeti.Wkp.value 4 f‖ ^ 2 +
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 +
      ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 +
      ‖TauCeti.W1p.gradient
        (TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f))‖ ^ 2 +
      ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 ≤
    5 * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
  have hc := steklov_navier_chain hn hl hsub f hf1 hf2
  have ha2 : 1 ≤ PDE.boxSteklovConst l₀ l₁ ^ 2 := one_le_pow₀ ha1
  have hΔ : ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 ≤
      ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
    calc ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2
        = 1 * ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := (one_mul _).symm
      _ ≤ PDE.boxSteklovConst l₀ l₁ ^ 2 *
            ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
      _ ≤ ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := hc.2.2.2.1
  have h3sum := laplacian_sum_three_le_of_one_le hn hl hsub ha1 f hf1 hf2
  have hinv : 1 / PDE.boxSteklovConst l₀ l₁ ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ ha1
  have hgradΔ : ‖TauCeti.W1p.gradient
      (TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f))‖ ^ 2 ≤
      ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
    calc ‖TauCeti.W1p.gradient
            (TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f))‖ ^ 2
        ≤ (1 / PDE.boxSteklovConst l₀ l₁) *
            ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := hc.2.2.2.2.2
      _ ≤ 1 * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      _ = ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := one_mul _
  linarith

/-- Canonical domain-intrinsic Navier–biharmonic $H^4 \cap H^1_0 \hookrightarrow L^\infty(\Omega)$
constant $C_s(\Omega)$ in Lemma 3.2 `(3.8)` on a smooth bounded domain
$\Omega \subset \mathbb{R}^n$ ($2 \le n \le 7$), defined as the infimum of all nonnegative
constants $C$ satisfying $|u(x)| \le C \|\Delta_w^2 u\|_{L^2(\Omega)}$ almost everywhere on
$\Omega$ for all $u \in W^{4,2}(\Omega)$ with Navier boundary conditions
$u, \Delta_w u \in H^1_0(\Omega)$. -/
def navierSupConst {n : ℕ} (_hn : 2 ≤ n) (_hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (_hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧
    ∀ u : TauCeti.Wkp volume Ω 2 4,
      TauCeti.Wkp.firstOrder 3 u ∈ TauCeti.w1p0Submodule volume Ω 2 →
      TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 u) ∈
        TauCeti.w1p0Submodule volume Ω 2 →
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |TauCeti.Wkp.value 4 u x| ≤
          C * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖}

private lemma navierSupConst_set_nonempty {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    {C : ℝ | 0 ≤ C ∧
      ∀ u : TauCeti.Wkp volume Ω 2 4,
        TauCeti.Wkp.firstOrder 3 u ∈ TauCeti.w1p0Submodule volume Ω 2 →
        TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 u) ∈
          TauCeti.w1p0Submodule volume Ω 2 →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |TauCeti.Wkp.value 4 u x| ≤
            C * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖}.Nonempty := by
  obtain ⟨T, C, hC, hT⟩ := PDE.exists_zeroAtInfty_sup_bound_bilaplacian hn hn7 hΩ
  refine ⟨C, hC, fun u hu1 hu2 ↦ ?_⟩
  filter_upwards [(hT u).1] with x hx
  rw [hx]
  exact (hT u).2 hu1 hu2 x

/-- Nonnegativity of `navierSupConst hn hn7 hΩ`. -/
theorem navierSupConst_nonneg {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    0 ≤ navierSupConst hn hn7 hΩ :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- **Lemma 3.2 `(3.8)` (sharp almost-everywhere $L^\infty$ bound)**: for every
$u \in W^{4,2}(\Omega)$ satisfying Navier boundary conditions $u, \Delta_w u \in H^1_0(\Omega)$ on
a smooth bounded domain $\Omega \subset \mathbb{R}^n$ ($2 \le n \le 7$),
$|u(x)| \le C_s(\Omega) \|\Delta_w^2 u\|_{L^2(\Omega)}$ almost everywhere on $\Omega$. -/
theorem ae_abs_value_le_navierSupConst_mul_bilaplacian {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : TauCeti.Wkp volume Ω 2 4)
    (hu1 : TauCeti.Wkp.firstOrder 3 u ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hu2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 u) ∈
      TauCeti.w1p0Submodule volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |TauCeti.Wkp.value 4 u x| ≤
        navierSupConst hn hn7 hΩ *
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖ := by
  let S : Set ℝ := {C : ℝ | 0 ≤ C ∧
    ∀ v : TauCeti.Wkp volume Ω 2 4,
      TauCeti.Wkp.firstOrder 3 v ∈ TauCeti.w1p0Submodule volume Ω 2 →
      TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 v) ∈
        TauCeti.w1p0Submodule volume Ω 2 →
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |TauCeti.Wkp.value 4 v x| ≤
          C * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 v)‖}
  have hS_ne : S.Nonempty := navierSupConst_set_nonempty hn hn7 hΩ
  have happrox : ∀ k : ℕ, ∃ C ∈ S, C < navierSupConst hn hn7 hΩ + 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right (sInf S) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  choose C_seq hC_mem hC_lt using happrox
  have hall_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ k : ℕ, |TauCeti.Wkp.value 4 u x| ≤
        (navierSupConst hn hn7 hΩ + 1 / ((k : ℝ) + 1)) *
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖ := by
    rw [ae_all_iff]
    intro k
    filter_upwards [(hC_mem k).2 u hu1 hu2] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (hC_lt k).le (norm_nonneg _))
  have htend : Tendsto (fun k : ℕ ↦ (navierSupConst hn hn7 hΩ + 1 / ((k : ℝ) + 1)) *
      ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖) atTop
      (𝓝 (navierSupConst hn hn7 hΩ *
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using
      ((tendsto_const_nhds.add h1).mul_const
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖)
  filter_upwards [hall_ae] with x hx
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hx)

/-- **Lemma 3.2 `(3.8)` (continuous $C_0(\mathbb{R}^n)$ supremum bound with canonical constant)**:
there exists a continuous linear representative operator
$T : W^{4,2}(\Omega) \to_L C_0(\mathbb{R}^n)$ agreeing a.e. with `Wkp.value 4` on $\Omega$ and
satisfying $|(T u)(x)| \le C_s(\Omega) \|\Delta_w^2 u\|_{L^2(\Omega)}$ for every $x \in \Omega$
whenever $u, \Delta_w u \in H^1_0(\Omega)$. -/
theorem exists_continuous_navier_sup_bound {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ T : TauCeti.Wkp volume Ω 2 4 →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ),
      ∀ u : TauCeti.Wkp volume Ω 2 4,
        (TauCeti.Wkp.value 4 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          T u ∧
        (TauCeti.Wkp.firstOrder 3 u ∈ TauCeti.w1p0Submodule volume Ω 2 →
         TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 u) ∈
           TauCeti.w1p0Submodule volume Ω 2 →
         ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
           |T u x| ≤
             navierSupConst hn hn7 hΩ *
               ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖) := by
  obtain ⟨T, _, _, hT⟩ := PDE.exists_zeroAtInfty_sup_bound_bilaplacian hn hn7 hΩ
  refine ⟨T, fun u ↦ ⟨(hT u).1, fun hu1 hu2 x hx ↦ ?_⟩⟩
  let M : ℝ := navierSupConst hn hn7 hΩ *
    ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u)‖
  by_contra! hgt
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ |T u y| :=
    (T u).continuous.abs
  have hmem : {y : EuclideanSpace ℝ (Fin n) | M < |T u y|} ∈ 𝓝 x :=
    hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let δ : ℝ := min r ρ
  have hδ_pos : 0 < δ := lt_min hr_pos hρ_pos
  have hae_le : ∀ᵐ y ∂volume.restrict (Ω : Set _), |T u y| ≤ M := by
    filter_upwards [(hT u).1,
      ae_abs_value_le_navierSupConst_mul_bilaplacian hn hn7 hΩ u hu1 hu2] with y hy1 hy2
    rwa [← hy1]
  have hsub1 : Metric.ball x δ ⊆ (Ω : Set _) :=
    (Metric.ball_subset_ball (min_le_right r ρ)).trans hρ_sub
  have hsub2 : Metric.ball x δ ⊆ {y : EuclideanSpace ℝ (Fin n) | ¬ (|T u y| ≤ M)} := fun y hy ↦
    not_le.mpr (hr_ball (Metric.ball_subset_ball (min_le_left r ρ) hy))
  have hnull : volume.restrict (Ω : Set _) (Metric.ball x δ) = 0 :=
    measure_mono_null hsub2 (ae_iff.mp hae_le)
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr hsub1] at hnull
  exact (Metric.measure_ball_pos volume x hδ_pos).ne' hnull

private lemma weakLaplacianL_ofTestFunction {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    (ψ ψΔ : 𝓓(U, ℝ))
    (hψΔ : (ψΔ : EuclideanSpace ℝ (Fin n) → ℝ) =
      Laplacian.laplacian (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) :
    TauCeti.Wkp.weakLaplacianL (TauCeti.Wkp.ofTestFunctionₗ 2 ψ) =
      TauCeti.testFunctionLp (mu := volume) 2 ψΔ := by
  let f₂ : TauCeti.Wkp volume U 2 2 := TauCeti.Wkp.ofTestFunctionₗ 2 ψ
  have hker : ∀ y : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))),
      ⟪TauCeti.Wkp.weakLaplacianL f₂ - TauCeti.testFunctionLp (mu := volume) 2 ψΔ, y⟫_ℝ = 0 := by
    have hclosed : IsClosed
        {y : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) |
          ⟪TauCeti.Wkp.weakLaplacianL f₂ -
            TauCeti.testFunctionLp (mu := volume) 2 ψΔ, y⟫_ℝ = 0} :=
      isClosed_eq (innerSL ℝ _).continuous continuous_const
    intro y
    have hmem : y ∈ closure
        (Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := U) (p := 2))) := by
      rw [(TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := U)).closure_eq]
      exact Set.mem_univ y
    refine (closure_minimal ?_ hclosed) hmem
    rintro _ ⟨v, rfl⟩
    rw [Set.mem_ofPred_eq, TauCeti.W1p0.valueL_apply, inner_sub_left,
      PDE.inner_weakLaplacianL_value_eq_neg_inner_gradient f₂ v]
    have hlow : TauCeti.Wkp.lowerOrder 1 f₂ = TauCeti.W1p.ofTestFunctionₗ volume U 2 ψ := by
      apply TauCeti.W1p.ext_value
      rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_ofTestFunctionₗ,
        TauCeti.W1p.value_ofTestFunctionₗ]
    have hsupp_grad : Function.support
        (fun x ↦ ⟪∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2) x⟫_ℝ) ⊆ (U : Set _) := by
      intro x hx
      have hne : ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x ≠ 0 := fun h0 ↦
        Function.mem_support.mp hx (by rw [h0, inner_zero_left])
      exact TauCeti.support_gradient_testFunction_subset ψ hne
    have hgrad : ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 f₂),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2)⟫_ℝ =
        ∫ x, ⟪∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2) x⟫_ℝ := by
      rw [hlow, TauCeti.W1p.gradient_ofTestFunctionₗ, L2.inner_def,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx ↦ by_contra fun hne ↦ hx (hsupp_grad hne))]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x hx
      rw [hx]
    have hibp := (TauCeti.W1p.hasWeakFDerivOn
      (v : TauCeti.W1p volume U 2)).integral_laplacian_smul_eq_neg_integral_inner ψ
    have hsuppΔ : Function.support
        (fun x ↦ Laplacian.laplacian (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume U 2) x) ⊆ (U : Set _) := by
      intro x hx
      have hne : Laplacian.laplacian (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x ≠ 0 :=
        left_ne_zero_of_mul (Function.mem_support.mp hx)
      exact ψ.tsupport_subset ((TauCeti.tsupport_laplacian_subset _) (subset_tsupport _ hne))
    have hrhs : ⟪TauCeti.testFunctionLp (mu := volume) 2 ψΔ,
        TauCeti.W1p.value (v : TauCeti.W1p volume U 2)⟫_ℝ =
        ∫ x, Laplacian.laplacian (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume U 2) x := by
      rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ by_contra fun hne ↦ hx (hsuppΔ hne))]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψΔ] with x hx
      rw [hx, hψΔ, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hgrad, hrhs]
    simp only [smul_eq_mul] at hibp
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hker _))

/-- **Counterexample to Lemma 3.2 `(3.6)`–`(3.7)` without `a ≥ 1`**: on a sufficiently large open
ball `B(0, R) ⊂ ℝⁿ`, there exists a nonzero `f ∈ W^{4,2}(B(0, R))` with compact support
in `B(0, R)` (hence `f, Δ_w f ∈ H¹₀(B(0, R))`) such that both
`‖f‖_{L²}² + ‖∇f‖_{L²}² + ‖Δ_w f‖_{L²}² > 3 ‖Δ_w f‖_{L²}²` and
`‖f‖_{L²}² + ‖∇f‖_{L²}² + ‖Δ_w f‖_{L²}² + ‖∇Δ_w f‖_{L²}² + ‖Δ_w² f‖_{L²}² > 5 ‖Δ_w² f‖_{L²}²`. -/
theorem lemma3_2_largeBall_counterexample {n : ℕ} :
    ∃ R : ℝ, 0 < R ∧
      let Ω : Opens (EuclideanSpace ℝ (Fin n)) :=
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Metric.isOpen_ball⟩
      ∃ f : TauCeti.Wkp volume Ω 2 4,
        TauCeti.Wkp.firstOrder 3 f ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
        TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f) ∈
          TauCeti.w1p0Submodule volume Ω 2 ∧
        3 * ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 <
          ‖TauCeti.Wkp.value 4 f‖ ^ 2 +
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 +
            ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 ∧
        5 * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 <
          ‖TauCeti.Wkp.value 4 f‖ ^ 2 +
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 +
            ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 +
            ‖TauCeti.W1p.gradient
              (TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f))‖ ^ 2 +
            ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, Metric.isOpen_ball⟩
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have htsupp₁ : tsupport (bump : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ (B₁ : Set _) := by
    refine bump.tsupport_eq.subset.trans ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [bump] at hx
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  let ψ₁ : 𝓓(B₁, ℝ) :=
    TestFunction.mk bump bump.contDiff bump.hasCompactSupport htsupp₁
  let f₁ : TauCeti.Wkp volume B₁ 2 4 := TauCeti.Wkp.ofTestFunctionₗ 4 ψ₁
  have hval₁_pos : 0 < ‖TauCeti.Wkp.value 4 f₁‖ := by
    have h1 : (TauCeti.Wkp.value 4 f₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (B₁ : Set _)] bump := by
      rw [TauCeti.Wkp.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ₁
    by_contra h0
    have hnorm0 : ‖TauCeti.Wkp.value 4 f₁‖ = 0 :=
      le_antisymm (not_lt.mp h0) (norm_nonneg _)
    have hval0 : (TauCeti.Wkp.value 4 f₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (B₁ : Set _)] 0 := by
      rw [norm_eq_zero.mp hnorm0]
      exact Lp.coeFn_zero ℝ 2 _
    have hbump0 : (bump : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (B₁ : Set _)] 0 :=
      h1.symm.trans hval0
    have heq0 : EqOn (bump : EuclideanSpace ℝ (Fin n) → ℝ) 0 (B₁ : Set _) :=
      Measure.eqOn_open_of_ae_eq hbump0 B₁.isOpen bump.continuous.continuousOn
        continuous_zero.continuousOn
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ (B₁ : Set _) := Metric.mem_ball_self zero_lt_one
    have h1_val : bump 0 = 1 :=
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have h0_val : bump 0 = 0 := heq0 h0_mem
    linarith
  let c₀ : ℝ := ‖TauCeti.Wkp.value 4 f₁‖ ^ 2
  let c₂ : ℝ := ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f₁)‖ ^ 2
  let c₄ : ℝ := ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f₁)‖ ^ 2
  have hc₀_pos : 0 < c₀ := sq_pos_of_pos hval₁_pos
  let R : ℝ := max 2 (max (Real.sqrt (Real.sqrt (3 * c₂ / c₀ + 1)))
    (Real.sqrt (Real.sqrt (Real.sqrt (5 * c₄ / c₀ + 1)))))
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR : 0 < R := by linarith
  refine ⟨R, hR, ?_⟩
  dsimp only
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Metric.isOpen_ball⟩
  let gR : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ bump (R⁻¹ • x)
  have hsmul_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ R⁻¹ • x) :=
    (contDiff_const (c := R⁻¹)).smul contDiff_id
  have hgR_cd : ContDiff ℝ ∞ gR := bump.contDiff.comp hsmul_cd
  have hgR_cs : HasCompactSupport gR :=
    bump.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
  have htsuppR : tsupport gR ⊆ (Ω : Set _) := by
    refine (closure_minimal (fun x hx ↦ ?_)
      (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := R / 2))).trans ?_
    · have hmem : R⁻¹ • x ∈ tsupport (bump : EuclideanSpace ℝ (Fin n) → ℝ) := subset_tsupport _ hx
      rw [bump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hmem
      dsimp only [bump] at hmem
      rw [Metric.mem_closedBall, dist_zero_right]
      have hmul : R * (R⁻¹ * ‖x‖) ≤ R * (1 / 2) := mul_le_mul_of_nonneg_left hmem hR.le
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hmul
      linarith
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
      rw [Metric.mem_ball, dist_zero_right]
      linarith
  let ψR : 𝓓(Ω, ℝ) := TestFunction.mk gR hgR_cd hgR_cs htsuppR
  let f : TauCeti.Wkp volume Ω 2 4 := TauCeti.Wkp.ofTestFunctionₗ 4 ψR
  have hf1 : TauCeti.Wkp.firstOrder 3 f ∈ TauCeti.w1p0Submodule volume Ω 2 := by
    have heq : TauCeti.Wkp.firstOrder 3 f = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψR := by
      apply TauCeti.W1p.ext_value
      rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_ofTestFunctionₗ,
        TauCeti.W1p.value_ofTestFunctionₗ]
    rw [heq]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψR
  have hΔgR_tsupp : tsupport (Laplacian.laplacian gR) ⊆ (Ω : Set _) :=
    (TauCeti.tsupport_laplacian_subset gR).trans htsuppR
  let ψΔR : 𝓓(Ω, ℝ) := TestFunction.mk (Laplacian.laplacian gR)
    (hgR_cd.laplacian le_rfl) hgR_cs.laplacian hΔgR_tsupp
  have hlapR : PDE.weakLaplacianWkpL 2 f = TauCeti.Wkp.ofTestFunctionₗ 2 ψΔR := by
    apply TauCeti.Wkp.ext 2
    rw [PDE.value_weakLaplacianWkpL 2 f, TauCeti.Wkp.value_ofTestFunctionₗ]
    have hlow : TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) f =
        TauCeti.Wkp.ofTestFunctionₗ 2 ψR := by
      apply TauCeti.Wkp.ext 2
      rw [TauCeti.Wkp.value_lowerOrderIter, TauCeti.Wkp.value_ofTestFunctionₗ,
        TauCeti.Wkp.value_ofTestFunctionₗ]
    rw [hlow]
    exact weakLaplacianL_ofTestFunction ψR ψΔR rfl
  have hf2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f) ∈
      TauCeti.w1p0Submodule volume Ω 2 := by
    have heq : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f) =
        TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψΔR := by
      rw [hlapR]
      apply TauCeti.W1p.ext_value
      rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_ofTestFunctionₗ,
        TauCeti.W1p.value_ofTestFunctionₗ]
    rw [heq]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψΔR
  -- Scaling of `L²` norms under `x ↦ R⁻¹ • x`: `‖f‖_{L²}² = Rⁿ c₀`, `‖Δf‖_{L²}² = R^{n-4} c₂`,
  -- `‖Δ²f‖_{L²}² = R^{n-8} c₄`.
  have hlap_bump_cd : ContDiff ℝ ∞ (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    bump.contDiff.laplacian le_rfl
  have hlap_scale : Laplacian.laplacian gR =
      fun x ↦ R⁻¹ ^ 2 * Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x) := by
    have hsmul : gR = fun y ↦ (bump : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • y) := rfl
    rw [hsmul, TauCeti.laplacian_comp_smul_right R⁻¹ (bump : EuclideanSpace ℝ (Fin n) → ℝ)]
    ext x
    simp [smul_eq_mul]
  have hbilap_scale : Laplacian.laplacian (Laplacian.laplacian gR) =
      fun x ↦ R⁻¹ ^ 4 *
        Laplacian.laplacian (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ))
          (R⁻¹ • x) := by
    let ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • y)
    have hψ₂_cd : ContDiff ℝ ∞ ψ₂ := hlap_bump_cd.comp hsmul_cd
    have hconst : Laplacian.laplacian (fun x ↦ R⁻¹ ^ 2 * ψ₂ x) =
        fun x ↦ R⁻¹ ^ 2 * Laplacian.laplacian ψ₂ x := by
      ext x
      exact InnerProductSpace.laplacian_smul (R⁻¹ ^ 2) ((hψ₂_cd.of_le (by decide)).contDiffAt)
    have hinner : Laplacian.laplacian ψ₂ =
        fun x ↦ R⁻¹ ^ 2 *
          Laplacian.laplacian (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ))
            (R⁻¹ • x) := by
      rw [TauCeti.laplacian_comp_smul_right R⁻¹
        (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ))]
      ext x
      simp [smul_eq_mul]
    rw [hlap_scale, hconst, hinner]
    ext x
    ring
  have hnorm_scale : ∀ (h : EuclideanSpace ℝ (Fin n) → ℝ),
      tsupport h ⊆ (B₁ : Set _) →
      ∫ x in (Ω : Set _), (h (R⁻¹ • x)) ^ 2 = R ^ n * ∫ y in (B₁ : Set _), (h y) ^ 2 := by
    intro h hts
    have hsupp_R : Function.support (fun x ↦ (h (R⁻¹ • x)) ^ 2) ⊆ (Ω : Set _) := by
      intro x hx
      have hx' : h (R⁻¹ • x) ≠ 0 := by
        simpa [Function.mem_support, sq_eq_zero_iff] using hx
      have hmem : R⁻¹ • x ∈ (B₁ : Set _) := hts (subset_tsupport h hx')
      change R⁻¹ • x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 at hmem
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hmem
      change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
      rw [Metric.mem_ball, dist_zero_right]
      have hmul : R * (R⁻¹ * ‖x‖) < R * 1 := mul_lt_mul_of_pos_left hmem hR
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_one] at hmul
    have hsupp_1 : Function.support (fun y ↦ (h y) ^ 2) ⊆ (B₁ : Set _) := by
      intro y hy
      have hy' : h y ≠ 0 := by simpa [Function.mem_support, sq_eq_zero_iff] using hy
      exact hts (subset_tsupport h hy')
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
          by_contra fun hne ↦ hx (hsupp_R hne)),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦
          by_contra fun hne ↦ hy (hsupp_1 hne))]
    have hcov := Measure.integral_comp_smul volume
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (h x) ^ 2) R⁻¹
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hR n),
      smul_eq_mul] at hcov
    exact hcov
  have hlp_sq : ∀ {U : Opens (EuclideanSpace ℝ (Fin n))}
      (g : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))),
      ‖g‖ ^ 2 = ∫ x in (U : Set _), (g x) ^ 2 := fun g ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
  have hvalR_sq : ‖TauCeti.Wkp.value 4 f‖ ^ 2 = R ^ n * c₀ := by
    rw [hlp_sq, TauCeti.Wkp.value_ofTestFunctionₗ]
    have h1 : ∫ x in (Ω : Set _), (TauCeti.testFunctionLp (mu := volume) 2 ψR x) ^ 2 =
        ∫ x in (Ω : Set _), (gR x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψR] with x hx
      rw [hx]; rfl
    have h2 : c₀ = ∫ y in (B₁ : Set _), (bump y) ^ 2 := by
      dsimp only [c₀]
      rw [hlp_sq, TauCeti.Wkp.value_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ₁] with y hy
      rw [hy]; rfl
    rw [h1, h2]
    exact hnorm_scale bump htsupp₁
  let ψΔ₁ : 𝓓(B₁, ℝ) := TestFunction.mk
    (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ))
    hlap_bump_cd bump.hasCompactSupport.laplacian
    ((TauCeti.tsupport_laplacian_subset bump).trans htsupp₁)
  have hlap₁ : PDE.weakLaplacianWkpL 2 f₁ = TauCeti.Wkp.ofTestFunctionₗ 2 ψΔ₁ := by
    apply TauCeti.Wkp.ext 2
    rw [PDE.value_weakLaplacianWkpL 2 f₁, TauCeti.Wkp.value_ofTestFunctionₗ]
    have hlow : TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) f₁ =
        TauCeti.Wkp.ofTestFunctionₗ 2 ψ₁ := by
      apply TauCeti.Wkp.ext 2
      rw [TauCeti.Wkp.value_lowerOrderIter, TauCeti.Wkp.value_ofTestFunctionₗ,
        TauCeti.Wkp.value_ofTestFunctionₗ]
    rw [hlow]
    exact weakLaplacianL_ofTestFunction ψ₁ ψΔ₁ rfl
  have hΔR_sq : ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 =
      R ^ n * (R⁻¹ ^ 4 * c₂) := by
    rw [hlp_sq, hlapR, TauCeti.Wkp.value_ofTestFunctionₗ]
    have h1 : ∫ x in (Ω : Set _), (TauCeti.testFunctionLp (mu := volume) 2 ψΔR x) ^ 2 =
        ∫ x in (Ω : Set _), (Laplacian.laplacian gR x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψΔR] with x hx
      rw [hx]; rfl
    have h2 : c₂ = ∫ y in (B₁ : Set _),
        (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ) y) ^ 2 := by
      dsimp only [c₂]
      rw [hlp_sq, hlap₁, TauCeti.Wkp.value_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψΔ₁] with y hy
      rw [hy]; rfl
    rw [h1, h2, hlap_scale]
    have hmul : (fun x ↦ (R⁻¹ ^ 2 *
        Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x)) ^ 2) =
        fun x ↦ R⁻¹ ^ 4 *
          (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x)) ^ 2 :=
      funext fun x ↦ by ring
    rw [hmul, integral_const_mul,
      hnorm_scale _ ((TauCeti.tsupport_laplacian_subset bump).trans htsupp₁)]
    ring
  have hΔ2R_sq : ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 =
      R ^ n * (R⁻¹ ^ 8 * c₄) := by
    rw [hlp_sq, hlapR]
    let ψΔ2R : 𝓓(Ω, ℝ) := TestFunction.mk
      (Laplacian.laplacian (Laplacian.laplacian gR))
      ((hgR_cd.laplacian le_rfl).laplacian le_rfl)
      hgR_cs.laplacian.laplacian
      ((TauCeti.tsupport_laplacian_subset _).trans hΔgR_tsupp)
    rw [weakLaplacianL_ofTestFunction ψΔR ψΔ2R rfl]
    have h1 : ∫ x in (Ω : Set _), (TauCeti.testFunctionLp (mu := volume) 2 ψΔ2R x) ^ 2 =
        ∫ x in (Ω : Set _), (Laplacian.laplacian (Laplacian.laplacian gR) x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψΔ2R] with x hx
      rw [hx]; rfl
    let ψΔ2₁ : 𝓓(B₁, ℝ) := TestFunction.mk
      (Laplacian.laplacian (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ)))
      (hlap_bump_cd.laplacian le_rfl)
      bump.hasCompactSupport.laplacian.laplacian
      ((TauCeti.tsupport_laplacian_subset _).trans
        ((TauCeti.tsupport_laplacian_subset bump).trans htsupp₁))
    have h2 : c₄ = ∫ y in (B₁ : Set _),
        (Laplacian.laplacian
          (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ)) y) ^ 2 := by
      dsimp only [c₄]
      rw [hlp_sq, hlap₁, weakLaplacianL_ofTestFunction ψΔ₁ ψΔ2₁ rfl]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψΔ2₁] with y hy
      rw [hy]; rfl
    rw [h1, h2, hbilap_scale]
    have hmul : (fun x ↦ (R⁻¹ ^ 4 *
        Laplacian.laplacian (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ))
          (R⁻¹ • x)) ^ 2) =
        fun x ↦ R⁻¹ ^ 8 *
          (Laplacian.laplacian (Laplacian.laplacian (bump : EuclideanSpace ℝ (Fin n) → ℝ))
            (R⁻¹ • x)) ^ 2 :=
      funext fun x ↦ by ring
    rw [hmul, integral_const_mul,
      hnorm_scale _ ((TauCeti.tsupport_laplacian_subset _).trans
        ((TauCeti.tsupport_laplacian_subset bump).trans htsupp₁))]
    ring
  have hR4_gt : 3 * c₂ / c₀ < R ^ 4 := by
    let s1 : ℝ := Real.sqrt (3 * c₂ / c₀ + 1)
    let s2 : ℝ := Real.sqrt s1
    have h1 : s2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hnn0 : 0 ≤ 3 * c₂ / c₀ + 1 := by positivity
    have hnn1 : 0 ≤ s1 := Real.sqrt_nonneg _
    have h2 : s1 ≤ R ^ 2 := by
      have hsq : s2 ^ 2 = s1 := Real.sq_sqrt hnn1
      have hpow : s2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      linarith
    have h3 : 3 * c₂ / c₀ + 1 ≤ R ^ 4 := by
      have hsq : s1 ^ 2 = 3 * c₂ / c₀ + 1 := Real.sq_sqrt hnn0
      have hpow : s1 ^ 2 ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ hnn1 h2 2
      linarith [show (R ^ 2) ^ 2 = R ^ 4 by ring]
    linarith
  have hR8_gt : 5 * c₄ / c₀ < R ^ 8 := by
    let t1 : ℝ := Real.sqrt (5 * c₄ / c₀ + 1)
    let t2 : ℝ := Real.sqrt t1
    let t3 : ℝ := Real.sqrt t2
    have h1 : t3 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hnn0 : 0 ≤ 5 * c₄ / c₀ + 1 := by positivity
    have hnn1 : 0 ≤ t1 := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ t2 := Real.sqrt_nonneg _
    have h2 : t2 ≤ R ^ 2 := by
      have hsq : t3 ^ 2 = t2 := Real.sq_sqrt hnn2
      have hpow : t3 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      linarith
    have h3 : t1 ≤ R ^ 4 := by
      have hsq : t2 ^ 2 = t1 := Real.sq_sqrt hnn1
      have hpow : t2 ^ 2 ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ hnn2 h2 2
      linarith [show (R ^ 2) ^ 2 = R ^ 4 by ring]
    have h4 : 5 * c₄ / c₀ + 1 ≤ R ^ 8 := by
      have hsq : t1 ^ 2 = 5 * c₄ / c₀ + 1 := Real.sq_sqrt hnn0
      have hpow : t1 ^ 2 ≤ (R ^ 4) ^ 2 := pow_le_pow_left₀ hnn1 h3 2
      linarith [show (R ^ 4) ^ 2 = R ^ 8 by ring]
    linarith
  have hRn_pos : 0 < R ^ n := pow_pos hR n
  have hR4_pos : 0 < R ^ 4 := pow_pos hR 4
  have hR8_pos : 0 < R ^ 8 := pow_pos hR 8
  have h_ineq1 : 3 * ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 <
      ‖TauCeti.Wkp.value 4 f‖ ^ 2 := by
    rw [hvalR_sq, hΔR_sq]
    have hlt : 3 * c₂ < R ^ 4 * c₀ := (div_lt_iff₀ hc₀_pos).mp hR4_gt
    have hstep : 3 * (R⁻¹ ^ 4 * c₂) < c₀ := by
      have hmul : R ^ 4 * (3 * (R⁻¹ ^ 4 * c₂)) < R ^ 4 * c₀ := by
        have hlhs : R ^ 4 * (3 * (R⁻¹ ^ 4 * c₂)) = 3 * c₂ := by
          rw [inv_pow]
          field_simp [hR4_pos.ne']
        linarith
      exact lt_of_mul_lt_mul_left hmul hR4_pos.le
    linarith [mul_lt_mul_of_pos_left hstep hRn_pos]
  have h_ineq2 : 5 * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 <
      ‖TauCeti.Wkp.value 4 f‖ ^ 2 := by
    rw [hvalR_sq, hΔ2R_sq]
    have hlt : 5 * c₄ < R ^ 8 * c₀ := (div_lt_iff₀ hc₀_pos).mp hR8_gt
    have hstep : 5 * (R⁻¹ ^ 8 * c₄) < c₀ := by
      have hmul : R ^ 8 * (5 * (R⁻¹ ^ 8 * c₄)) < R ^ 8 * c₀ := by
        have hlhs : R ^ 8 * (5 * (R⁻¹ ^ 8 * c₄)) = 5 * c₄ := by
          rw [inv_pow]
          field_simp [hR8_pos.ne']
        linarith
      exact lt_of_mul_lt_mul_left hmul hR8_pos.le
    linarith [mul_lt_mul_of_pos_left hstep hRn_pos]
  refine ⟨f, hf1, hf2, ?_, ?_⟩
  · linarith [sq_nonneg ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖,
      sq_nonneg ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖]
  · linarith [sq_nonneg ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖,
      sq_nonneg ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖,
      sq_nonneg ‖TauCeti.W1p.gradient
        (TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f))‖,
      sq_nonneg ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f)‖]

end Lemma3_2

/-! ### 3. Remark 3.2: Thin-Domain Admissibility -/

section Remark3_2

/-- **Remark 3.2 (Divergence of the box Steklov constant as one thickness `L_0 → 0⁺`)**:
for any fixed side lengths `L_1, ..., L_{n-1} > 0` (`n ≥ 1`), sending `L_0 → 0⁺` drives
`boxSteklovConst 0 L = ∑ i, π² / L_i² → +∞`. -/
theorem tendsto_boxSteklovConst_zero_atTop {m : ℕ} (L_tail : Fin m → ℝ) :
    Tendsto (fun L₀ : ℝ ↦ PDE.boxSteklovConst (fun _ : Fin (m + 1) ↦ (0 : ℝ))
        (Fin.cons L₀ L_tail))
      (𝓝[>] 0) atTop := by
  have hpi_pos : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  have hsq_tend : Tendsto (fun L₀ : ℝ ↦ L₀ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ sq_pos_of_pos hx⟩
    have hc : Tendsto (fun L₀ : ℝ ↦ L₀ ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hinv_tend : Tendsto (fun L₀ : ℝ ↦ π ^ 2 / L₀ ^ 2) (𝓝[>] 0) atTop := by
    have hmul := Tendsto.const_mul_atTop hpi_pos (tendsto_inv_nhdsGT_zero.comp hsq_tend)
    refine hmul.congr fun L₀ ↦ ?_
    simp [div_eq_mul_inv]
  have heq : (fun L₀ : ℝ ↦ PDE.boxSteklovConst (fun _ : Fin (m + 1) ↦ (0 : ℝ))
      (Fin.cons L₀ L_tail)) =
      fun L₀ : ℝ ↦ π ^ 2 / L₀ ^ 2 + ∑ i : Fin m, π ^ 2 / L_tail i ^ 2 := by
    ext L₀
    rw [PDE.boxSteklovConst_def, Fin.sum_univ_succ]
    simp [sub_zero, div_pow]
  rw [heq]
  exact Filter.tendsto_atTop_add_const_right (𝓝[>] 0) _ hinv_tend

/-- **Remark 3.2 (Thin-domain admissibility witness)**: for any arbitrarily large transverse
dimensions `L_tail : Fin m → ℝ` (`L_tail i > 0`), choosing thickness `L₀ = π / 2` yields an
admissible box `(0, L)` with `a = boxSteklovConst 0 L ≥ 4 > 1` and `θ = 1 - 1 / a > 0`. -/
theorem exists_thinBox_admissible {m : ℕ} {L_tail : Fin m → ℝ} (hL : ∀ i, 0 < L_tail i) :
    ∃ L₀ : ℝ, 0 < L₀ ∧
      let L : Fin (m + 1) → ℝ := Fin.cons L₀ L_tail
      (∀ i, 0 < L i) ∧
      1 < PDE.boxSteklovConst (fun _ ↦ (0 : ℝ)) L ∧
      0 < 1 - 1 / PDE.boxSteklovConst (fun _ ↦ (0 : ℝ)) L := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  have hdiv2 : π / (π / 2) = 2 := by field_simp [Real.pi_ne_zero]
  refine ⟨π / 2, hpi2, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases hpi2 hL i
  · rw [PDE.boxSteklovConst_def, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, sub_zero, hdiv2, Fin.cons_succ]
    have hsum_nn : 0 ≤ ∑ i : Fin m, (π / L_tail i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    norm_num at *
    linarith
  · rw [PDE.boxSteklovConst_def, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, sub_zero, hdiv2, Fin.cons_succ]
    have hsum_nn : 0 ≤ ∑ i : Fin m, (π / L_tail i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have ha_gt : 1 < (2 : ℝ) ^ 2 + ∑ i : Fin m, (π / L_tail i) ^ 2 := by norm_num; linarith
    have hdiv : 1 / ((2 : ℝ) ^ 2 + ∑ i : Fin m, (π / L_tail i) ^ 2) < 1 := by
      rw [div_lt_one (by linarith)]
      exact ha_gt
    linarith

end Remark3_2

end Papers.arxiv_2203_14739

end
