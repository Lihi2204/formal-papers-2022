module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
   relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747,
   https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747 (v1),
https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 Yuanyang Hu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2203_08747.GraphCalculus

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Discrete Sobolev Spaces and Functional Inequalities on Weighted Finite Graphs

This module develops weighted $L^p$ and $W^{1,2}$ norms, sequential precompactness of
$W^{1,2}(V)$, Poincaré and Trudinger–Moser inequalities, Lebesgue norm interpolation, and
exponential, Jensen, and Cauchy–Schwarz moment estimates on finite weighted graphs $(G, \mu, w)$.

## Main declarations

- **Weighted $L^p$ and $W^{1,2}$ norms**: `muLpNorm`, `graphW12Norm`,
  `abs_apply_le_const_mul_graphW12Norm`, `graphW12Norm_le_const_mul_pi_norm`.
- **Discrete functional inequalities**: `exists_subseq_tendsto_graphW12Norm_of_bdd`,
  `exists_poincare_const_zeroMean`, `exists_trudinger_moser_const`,
  `exists_muIntegral_exp_le_mul_exp_grad`, `muLpNorm_le_rpow_mul_rpow`,
  `exp_muIntegral_div_graphVolume_le`, `graphVolume_le_muIntegral_exp_of_muIntegral_eq_zero`,
  `muIntegral_mul_sq_le`.

## Source correspondence

Formalizes the functional-analytic preliminaries of `arXiv:2203.08747v1`:
- Section 2 definitions (`\|u\|_{L^p(V)}` and `\|u\|_{W^{1,2}(V)}`) and preliminary lemmas;
- Section 4 Cauchy–Schwarz and Jensen moment bounds (Eq. (4.23) and `main.tex:487`) and the
  exponential gradient consequence.

## Formalization Notes

- In Lemma 2.4 (`main.tex:179`), the right-hand side prints $L^s(U)$ and $L^t(U)$ in place of
  $L^s(V)$ and $L^t(V)$ (while the proof at `main.tex:186-187` integrates over $V$).
- In Eq. (4.45) (`main.tex:610`), the intermediate exponent prints
  $\frac{w}{4\varepsilon \|\nabla w\|_2^2}$ in place of
  $\frac{w^2}{4\varepsilon \|\nabla w\|_2^2}$ before applying Lemma 2.3.
-/

public section

namespace Papers.arxiv_2203_08747

open SimpleGraph

/-! ### Weighted $L^p$ and $W^{1,2}$ Norms -/

section SobolevNorms

variable {V : Type*} [Fintype V]

/-- Discrete weighted $L^p$ quantity $\|u\|_{L^p(V)} = (\int_V |u|^p \, d\mu)^{1/p}$ for
`p : ℝ`. -/
@[expose] noncomputable def muLpNorm (μ : V → ℝ) (p : ℝ) (u : V → ℝ) : ℝ :=
  (muIntegral μ (fun x ↦ |u x| ^ p)) ^ (1 / p)

lemma muLpNorm_def (μ : V → ℝ) (p : ℝ) (u : V → ℝ) :
    muLpNorm μ p u = (muIntegral μ (fun x ↦ |u x| ^ p)) ^ (1 / p) := rfl

/-- Nonnegativity of `muLpNorm μ p u` under `IsPosVertexMeasure μ`. -/
theorem muLpNorm_nonneg {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (p : ℝ) (u : V → ℝ) :
    0 ≤ muLpNorm μ p u :=
  Real.rpow_nonneg (muIntegral_nonneg hμ fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) p) (1 / p)

/-- Raising `muLpNorm μ p u` to a nonzero exponent `p` recovers $\int_V |u|^p \, d\mu$. -/
theorem muLpNorm_rpow {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) {p : ℝ} (hp : p ≠ 0)
    (u : V → ℝ) : muLpNorm μ p u ^ p = muIntegral μ (fun x ↦ |u x| ^ p) := by
  rw [muLpNorm_def,
    ← Real.rpow_mul (muIntegral_nonneg hμ fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) p),
    one_div_mul_cancel hp, Real.rpow_one]

/-- Discrete Sobolev $W^{1,2}(V)$ norm
$\|u\|_{W^{1,2}(V)} = (\int_V (|\nabla u|^2 + u^2) \, d\mu)^{1/2}$. -/
@[expose] noncomputable def graphW12Norm (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) : ℝ :=
  Real.sqrt (muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2 + u x ^ 2))

lemma graphW12Norm_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (u : V → ℝ) :
    graphW12Norm G μ w u =
      Real.sqrt (muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2 + u x ^ 2)) := rfl

/-- Nonnegativity of `graphW12Norm`. -/
theorem graphW12Norm_nonneg (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (u : V → ℝ) :
    0 ≤ graphW12Norm G μ w u :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma graphW12Norm_zero (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) :
    graphW12Norm G μ w 0 = 0 := by simp [graphW12Norm_def]

/-- Squared $W^{1,2}(V)$ norm identity under a positive vertex measure `μ`. -/
theorem graphW12Norm_sq (G : SimpleGraph V) {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    (w : V → V → ℝ) (u : V → ℝ) :
    graphW12Norm G μ w u ^ 2 =
      muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2 + u x ^ 2) :=
  Real.sq_sqrt (muIntegral_nonneg hμ fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Explicit vertex-wise $L^\infty$–$L^2$ bound
$|u(x)| \le \mu(x)^{-1/2} (\int_V u^2 \, d\mu)^{1/2}$ under a positive vertex measure `μ`. -/
theorem abs_apply_le_inv_sqrt_mul_sqrt_muIntegral_sq {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    (u : V → ℝ) (x : V) :
    |u x| ≤ (Real.sqrt (μ x))⁻¹ * Real.sqrt (muIntegral μ (fun y ↦ u y ^ 2)) := by
  have hsingle : μ x * u x ^ 2 ≤ muIntegral μ (fun y ↦ u y ^ 2) :=
    Finset.single_le_sum (fun y _ ↦ mul_nonneg (hμ.nonneg y) (sq_nonneg (u y)))
      (Finset.mem_univ x)
  have hsq : u x ^ 2 ≤
      ((Real.sqrt (μ x))⁻¹ * Real.sqrt (muIntegral μ (fun y ↦ u y ^ 2))) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (hμ.nonneg x),
      Real.sq_sqrt (muIntegral_nonneg hμ fun _ ↦ sq_nonneg _)]
    exact (le_inv_mul_iff₀ (hμ.pos x)).mpr hsingle
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))] at hsqrt
  exact hsqrt

/-- Explicit vertex-wise bound $|u(x)| \le \mu(x)^{-1/2} \|u\|_{W^{1,2}(V)}$ under a positive
vertex measure `μ`. -/
theorem abs_apply_le_inv_sqrt_mul_graphW12Norm (G : SimpleGraph V) {μ : V → ℝ}
    (w : V → V → ℝ) (hμ : IsPosVertexMeasure μ) (u : V → ℝ) (x : V) :
    |u x| ≤ (Real.sqrt (μ x))⁻¹ * graphW12Norm G μ w u := by
  refine (abs_apply_le_inv_sqrt_mul_sqrt_muIntegral_sq hμ u x).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  exact muIntegral_mono hμ fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)

/-- Uniform pointwise control of $|u(x)|$ by $\|u\|_{W^{1,2}(V)}$ on a finite vertex set with
positive vertex measure `μ`. -/
theorem abs_apply_le_const_mul_graphW12Norm (G : SimpleGraph V) {μ : V → ℝ}
    (w : V → V → ℝ) (hμ : IsPosVertexMeasure μ) :
    ∃ C > 0, ∀ (u : V → ℝ) (x : V), |u x| ≤ C * graphW12Norm G μ w u := by
  by_cases hE : IsEmpty V
  · exact ⟨1, one_pos, fun _ x ↦ hE.elim x⟩
  · have hne : Nonempty V := not_isEmpty_iff.mp hE
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ (Real.sqrt (μ x))⁻¹)
    have hC_pos : 0 < C := by
      obtain ⟨x₀⟩ := hne
      exact lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (hμ.pos x₀)))
        (Finset.le_sup' (fun x ↦ (Real.sqrt (μ x))⁻¹) (Finset.mem_univ x₀))
    refine ⟨C, hC_pos, fun u x ↦ (abs_apply_le_inv_sqrt_mul_graphW12Norm G w hμ u x).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun y ↦ (Real.sqrt (μ y))⁻¹) (Finset.mem_univ x))
      (graphW12Norm_nonneg G μ w u)

/-- Uniform control of the supremum norm `‖u‖` on `V → ℝ` by `graphW12Norm G μ w u`. -/
theorem pi_norm_le_const_mul_graphW12Norm (G : SimpleGraph V) {μ : V → ℝ}
    (w : V → V → ℝ) (hμ : IsPosVertexMeasure μ) :
    ∃ C > 0, ∀ u : V → ℝ, ‖u‖ ≤ C * graphW12Norm G μ w u := by
  obtain ⟨C, hC_pos, hC⟩ := abs_apply_le_const_mul_graphW12Norm G w hμ
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_pos.le (graphW12Norm_nonneg G μ w u))]
  exact fun x ↦ by simpa [Real.norm_eq_abs] using hC u x

/-- Uniform control of `graphW12Norm G μ w u` by the supremum norm `‖u‖` on `V → ℝ` under
positive vertex measure `μ` and positive symmetric edge weight `w`. -/
theorem graphW12Norm_le_const_mul_pi_norm (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) :
    ∃ C > 0, ∀ u : V → ℝ, graphW12Norm G μ w u ≤ C * ‖u‖ := by
  classical
  let W : ℝ := ∑ x : V, ∑ y : V, if G.Adj x y then w x y else 0
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
    split_ifs with hadj
    · exact hw.nonneg hadj
    · exact le_rfl
  let K : ℝ := 2 * W + graphVolume μ + 1
  have hK_pos : 0 < K := by linarith [graphVolume_nonneg hμ]
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, fun u ↦ ?_⟩
  have hdiff : ∀ x y : V, (u y - u x) * (u y - u x) ≤ 4 * ‖u‖ ^ 2 := fun x y ↦ by
    have hx : |u x| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u x
    have hy : |u y| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u y
    have h1 : |u y - u x| ≤ 2 * ‖u‖ := by linarith [abs_sub (u y) (u x)]
    have hsq := pow_le_pow_left₀ (abs_nonneg (u y - u x)) h1 2
    rw [sq_abs] at hsq; linarith [sq (u y - u x)]
  have hgrad : muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2) ≤ 2 * W * ‖u‖ ^ 2 := by
    rw [muIntegral_def]
    have hpt : ∀ x : V, μ x * gradLength G μ w u x ^ 2 ≤
        2 * (∑ y : V, if G.Adj x y then w x y else 0) * ‖u‖ ^ 2 := fun x ↦ by
      rw [gradLength_sq G hμ hw u x, carreDuChamp_def, ← mul_assoc]
      have hmu : μ x * (1 / (2 * μ x)) = 1 / 2 := by have hx := hμ.ne' x; field_simp [hx]
      rw [hmu]
      have hsum : (∑ y : V, if G.Adj x y then w x y * (u y - u x) * (u y - u x) else 0) ≤
          ∑ y : V, (if G.Adj x y then w x y else 0) * (4 * ‖u‖ ^ 2) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs with hadj
        · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdiff x y) (hw.nonneg hadj)
        · simp
      rw [← Finset.sum_mul] at hsum; linarith
    exact (Finset.sum_le_sum fun x _ ↦ hpt x).trans_eq
      (by simp only [W, Finset.mul_sum, Finset.sum_mul])
  have hl2 : muIntegral μ (fun x ↦ u x ^ 2) ≤ graphVolume μ * ‖u‖ ^ 2 := by
    rw [muIntegral_def, graphVolume_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ.nonneg x)
    have hx : |u x| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u x
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u x)) hx 2
  have htot : muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2 + u x ^ 2) ≤
      (Real.sqrt K * ‖u‖) ^ 2 := by
    rw [muIntegral_fun_add, mul_pow, Real.sq_sqrt hK_pos.le]
    nlinarith [sq_nonneg ‖u‖]
  rw [graphW12Norm_def, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg u))]
  exact Real.sqrt_le_sqrt htot

end SobolevNorms

/-! ### Precompactness, Poincaré, Trudinger–Moser, $L^r$ Interpolation, and Moment Estimates -/

section FunctionalInequalities

variable {V : Type*} [Fintype V]

/-- **Sequential precompactness of $W^{1,2}(V)$**: every sequence `u : ℕ → V → ℝ` bounded in
`graphW12Norm G μ w` on a finite weighted graph admits a subsequence converging both in
`graphW12Norm G μ w` and in the product topology on `V → ℝ`. -/
theorem exists_subseq_tendsto_graphW12Norm_of_bdd (G : SimpleGraph V) {μ : V → ℝ}
    {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {u : ℕ → V → ℝ} {M : ℝ} (hbdd : ∀ j : ℕ, graphW12Norm G μ w (u j) ≤ M) :
    ∃ (u₀ : V → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ graphW12Norm G μ w (u (φ k) - u₀)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (u ∘ φ) Filter.atTop (nhds u₀) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := pi_norm_le_const_mul_graphW12Norm G w hμ
  obtain ⟨C₂, _, hC₂⟩ := graphW12Norm_le_const_mul_pi_norm G hμ hw
  let R : ℝ := C₁ * max M 0
  have hu_mem : ∀ j : ℕ, u j ∈ Metric.closedBall (0 : V → ℝ) R := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC₁ (u j)).trans (mul_le_mul_of_nonneg_left
      ((hbdd j).trans (le_max_left M 0)) hC₁_pos.le)
  obtain ⟨u₀, _, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := R)) hu_mem
  refine ⟨u₀, φ, hφ, ?_, hlim⟩
  have hnorm : Filter.Tendsto (fun k ↦ ‖u (φ k) - u₀‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hupper : Filter.Tendsto (fun k ↦ C₂ * ‖u (φ k) - u₀‖) Filter.atTop (nhds 0) := by
    simpa using hnorm.const_mul C₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ graphW12Norm_nonneg G μ w (u (φ k) - u₀)) (fun k ↦ hC₂ (u (φ k) - u₀))

/-- **Discrete Poincaré inequality on $H^0(V)$**: on a connected finite graph with positive
symmetric edge weights and positive vertex measure, there exists `C > 0` such that
$\int_V u^2 \, d\mu \le C \int_V |\nabla u|^2 \, d\mu$ for all zero-mean functions `u`. -/
theorem exists_poincare_const_zeroMean (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hμ : IsPosVertexMeasure μ) :
    ∃ C > 0, ∀ u : V → ℝ, muIntegral μ u = 0 →
      muIntegral μ (fun x ↦ u x ^ 2) ≤ C * muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2) := by
  have hne : Nonempty V := hG.nonempty
  let S : Set (V → ℝ) :=
    {u : V → ℝ | muIntegral μ u = 0 ∧ muIntegral μ (fun x ↦ u x ^ 2) = 1}
  by_cases hS : S.Nonempty
  · have hcont_int : Continuous (fun u : V → ℝ ↦ muIntegral μ u) := by
      simp only [muIntegral_def]; fun_prop
    have hcont_l2 : Continuous (fun u : V → ℝ ↦ muIntegral μ (fun x ↦ u x ^ 2)) := by
      simp only [muIntegral_def]; fun_prop
    have hcont_dir : Continuous (fun u : V → ℝ ↦
        muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2)) := by
      classical
      have heq : (fun u : V → ℝ ↦ muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2)) =
          fun u ↦ ∑ x : V, μ x * ((1 / (2 * μ x)) *
            ∑ y : V, (if G.Adj x y then w x y else 0) * (u y - u x) * (u y - u x)) := by
        ext u; rw [muIntegral_def]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [gradLength_sq G hμ hw u x, carreDuChamp_def]
        congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [heq]; fun_prop
    have hS_closed : IsClosed S :=
      (isClosed_eq hcont_int continuous_const).inter (isClosed_eq hcont_l2 continuous_const)
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ (Real.sqrt (μ x))⁻¹)
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨x₀⟩ := hne
      exact le_trans (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Finset.le_sup' (fun x ↦ (Real.sqrt (μ x))⁻¹) (Finset.mem_univ x₀))
    have hS_sub : S ⊆ Metric.closedBall (0 : V → ℝ) M := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM_nonneg]
      intro x
      have hx := abs_apply_le_inv_sqrt_mul_sqrt_muIntegral_sq hμ u x
      rw [hu.2, Real.sqrt_one, mul_one] at hx
      simpa [Real.norm_eq_abs] using
        hx.trans (Finset.le_sup' (fun y ↦ (Real.sqrt (μ y))⁻¹) (Finset.mem_univ x))
    have hS_compact : IsCompact S :=
      Metric.isCompact_of_isClosed_isBounded hS_closed (Metric.isBounded_closedBall.subset hS_sub)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_compact.exists_isMinOn hS hcont_dir.continuousOn
    have hdir_pos : 0 < muIntegral μ (fun x ↦ gradLength G μ w u₀ x ^ 2) := by
      refine lt_of_le_of_ne (muIntegral_nonneg hμ fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
      have hcarr : muIntegral μ (carreDuChamp G μ w u₀ u₀) = 0 := by
        rw [← funext (gradLength_sq G hμ hw u₀)]; exact h0.symm
      obtain ⟨c, hc⟩ :=
        (muIntegral_carreDuChamp_self_eq_zero_iff_exists_const G hG hμ hw u₀).mp hcarr
      have hc0 : c = 0 := by
        have hint := hu₀_mem.1; rw [hc, muIntegral_const] at hint
        exact (mul_eq_zero.mp hint).resolve_right (graphVolume_pos hμ).ne'
      rw [hc0] at hc
      have hl2 : muIntegral μ (fun x ↦ u₀ x ^ 2) = 0 := by rw [hc]; simp [muIntegral_def]
      linarith [hu₀_mem.2]
    let C : ℝ := (muIntegral μ (fun x ↦ gradLength G μ w u₀ x ^ 2))⁻¹
    refine ⟨C, inv_pos.mpr hdir_pos, fun u hu ↦ ?_⟩
    by_cases hl2 : muIntegral μ (fun x ↦ u x ^ 2) = 0
    · rw [hl2]
      exact mul_nonneg (inv_nonneg.mpr hdir_pos.le) (muIntegral_nonneg hμ fun _ ↦ sq_nonneg _)
    · have hl2_pos : 0 < muIntegral μ (fun x ↦ u x ^ 2) :=
        lt_of_le_of_ne (muIntegral_nonneg hμ fun _ ↦ sq_nonneg _) (Ne.symm hl2)
      let r : ℝ := Real.sqrt (muIntegral μ (fun x ↦ u x ^ 2))
      have hv_mem : r⁻¹ • u ∈ S := by
        refine ⟨by rw [muIntegral_smul, hu, mul_zero], ?_⟩
        have hsq : (fun x ↦ (r⁻¹ • u) x ^ 2) = fun x ↦ (r ^ 2)⁻¹ * u x ^ 2 :=
          funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow]
        rw [hsq, muIntegral_const_mul, Real.sq_sqrt hl2_pos.le, inv_mul_cancel₀ hl2_pos.ne']
      have hmin : muIntegral μ (fun x ↦ gradLength G μ w u₀ x ^ 2) ≤
          (muIntegral μ (fun x ↦ u x ^ 2))⁻¹ *
            muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2) := by
        have h1 : muIntegral μ (fun x ↦ gradLength G μ w u₀ x ^ 2) ≤
            muIntegral μ (fun x ↦ gradLength G μ w (r⁻¹ • u) x ^ 2) := hu₀_min hv_mem
        have hscale : (fun x ↦ gradLength G μ w (r⁻¹ • u) x ^ 2) =
            fun x ↦ (r ^ 2)⁻¹ * gradLength G μ w u x ^ 2 :=
          funext fun x ↦ by rw [gradLength_smul, mul_pow, sq_abs, inv_pow]
        rwa [hscale, muIntegral_const_mul, Real.sq_sqrt hl2_pos.le] at h1
      have hmul := mul_le_mul_of_nonneg_left hmin
        (mul_nonneg hl2_pos.le (inv_nonneg.mpr hdir_pos.le))
      have hL : muIntegral μ (fun x ↦ u x ^ 2) * C *
          muIntegral μ (fun x ↦ gradLength G μ w u₀ x ^ 2) =
            muIntegral μ (fun x ↦ u x ^ 2) := by
        dsimp only [C]; rw [mul_assoc, inv_mul_cancel₀ hdir_pos.ne', mul_one]
      have hR : muIntegral μ (fun x ↦ u x ^ 2) * C *
          ((muIntegral μ (fun x ↦ u x ^ 2))⁻¹ *
            muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2)) =
            C * muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2) := by
        have hne_l2 := hl2_pos.ne'; field_simp [hne_l2]
      linarith
  · refine ⟨1, one_pos, fun u hu ↦ ?_⟩
    have hl2_zero : muIntegral μ (fun x ↦ u x ^ 2) = 0 := by
      by_contra hne_l2
      have hpos : 0 < muIntegral μ (fun x ↦ u x ^ 2) :=
        lt_of_le_of_ne (muIntegral_nonneg hμ fun _ ↦ sq_nonneg _) (Ne.symm hne_l2)
      let r : ℝ := Real.sqrt (muIntegral μ (fun x ↦ u x ^ 2))
      have hmem : r⁻¹ • u ∈ S := by
        refine ⟨by rw [muIntegral_smul, hu, mul_zero], ?_⟩
        have hsq : (fun x ↦ (r⁻¹ • u) x ^ 2) = fun x ↦ (r ^ 2)⁻¹ * u x ^ 2 :=
          funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow]
        rw [hsq, muIntegral_const_mul, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      exact hS ⟨r⁻¹ • u, hmem⟩
    rw [hl2_zero, one_mul]; exact muIntegral_nonneg hμ fun _ ↦ sq_nonneg _

/-- **Discrete Trudinger–Moser inequality**: on a connected finite graph with positive symmetric
edge weights and positive vertex measure, for every `β : ℝ` there exists `C > 0` such that
$\int_V e^{\beta v^2} \, d\mu \le C$ for all `v : V → ℝ` with $\int_V |\nabla v|^2 \, d\mu \le 1$
and $\int_V v \, d\mu = 0$. -/
theorem exists_trudinger_moser_const (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hμ : IsPosVertexMeasure μ)
    (β : ℝ) :
    ∃ C > 0, ∀ v : V → ℝ,
      muIntegral μ (fun x ↦ gradLength G μ w v x ^ 2) ≤ 1 →
      muIntegral μ v = 0 →
      muIntegral μ (fun x ↦ Real.exp (β * v x ^ 2)) ≤ C := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_poincare_const_zeroMean G hG hw hμ
  let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hμmin_pos : 0 < μmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hμ.pos x
  let C : ℝ := Real.exp (|β| * (Cp / μmin)) * graphVolume μ
  refine ⟨C, mul_pos (Real.exp_pos _) (graphVolume_pos hμ), fun v hgrad hv0 ↦ ?_⟩
  have hl2 : muIntegral μ (fun x ↦ v x ^ 2) ≤ Cp := by
    linarith [hCp v hv0, mul_le_mul_of_nonneg_left hgrad hCp_pos.le]
  have hpt : ∀ x : V, Real.exp (β * v x ^ 2) ≤ Real.exp (|β| * (Cp / μmin)) := fun x ↦ by
    apply Real.exp_le_exp.mpr
    have hμx : μmin ≤ μ x := Finset.inf'_le μ (Finset.mem_univ x)
    have hvx_mul : μmin * v x ^ 2 ≤ Cp :=
      (mul_le_mul_of_nonneg_right hμx (sq_nonneg _)).trans
        ((Finset.single_le_sum (fun y _ ↦ mul_nonneg (hμ.nonneg y) (sq_nonneg _))
          (Finset.mem_univ x)).trans hl2)
    have hvx : v x ^ 2 ≤ Cp / μmin := (le_div_iff₀' hμmin_pos).mpr hvx_mul
    exact (mul_le_mul_of_nonneg_right (le_abs_self β) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hvx (abs_nonneg β))
  exact (muIntegral_mono hμ hpt).trans_eq (muIntegral_const μ _)

/-- Exponential Moser–Trudinger consequence: on a connected finite graph with positive symmetric
edge weights and positive vertex measure, for every `ε > 0` there exists `C > 0` such that
$\int_V e^v \, d\mu \le C \exp(\varepsilon \int_V |\nabla v|^2 \, d\mu)$ for all zero-mean
functions `v`. -/
theorem exists_muIntegral_exp_le_mul_exp_grad (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hμ : IsPosVertexMeasure μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ v : V → ℝ, muIntegral μ v = 0 →
      muIntegral μ (fun x ↦ Real.exp (v x)) ≤
        C * Real.exp (ε * muIntegral μ (fun x ↦ gradLength G μ w v x ^ 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_trudinger_moser_const G hG hw hμ ((4 * ε)⁻¹)
  refine ⟨C, hC_pos, fun v hv0 ↦ ?_⟩
  let E : ℝ := muIntegral μ (fun x ↦ gradLength G μ w v x ^ 2)
  by_cases hE0 : E = 0
  · have hcarr : muIntegral μ (carreDuChamp G μ w v v) = 0 := by
      rwa [← funext (gradLength_sq G hμ hw v)]
    obtain ⟨c, hc⟩ :=
      (muIntegral_carreDuChamp_self_eq_zero_iff_exists_const G hG hμ hw v).mp hcarr
    have hne : Nonempty V := hG.nonempty
    have hc0 : c = 0 := by
      rw [hc, muIntegral_const] at hv0
      exact (mul_eq_zero.mp hv0).resolve_right (graphVolume_pos hμ).ne'
    rw [hc0] at hc
    have hC0 : muIntegral μ (fun _ : V ↦ Real.exp 0) ≤ C := by
      simpa using hC 0 (by simp [muIntegral_def]) (muIntegral_zero μ)
    simpa [E, hE0, hc] using hC0
  · have hE_pos : 0 < E :=
      lt_of_le_of_ne (muIntegral_nonneg hμ fun _ ↦ sq_nonneg _) (Ne.symm hE0)
    let s : ℝ := Real.sqrt E
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hE_pos
    let u : V → ℝ := s⁻¹ • v
    have hu_grad : muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2) ≤ 1 := by
      have hscale : (fun x ↦ gradLength G μ w u x ^ 2) =
          fun x ↦ (s ^ 2)⁻¹ * gradLength G μ w v x ^ 2 :=
        funext fun x ↦ by rw [gradLength_smul, mul_pow, sq_abs, inv_pow]
      rw [hscale, muIntegral_const_mul, Real.sq_sqrt hE_pos.le, inv_mul_cancel₀ hE_pos.ne']
    have hu0 : muIntegral μ u = 0 := by rw [muIntegral_smul, hv0, mul_zero]
    have hu_tm := hC u hu_grad hu0
    have hpt : ∀ x : V,
        Real.exp (v x) ≤ Real.exp ((4 * ε)⁻¹ * u x ^ 2) * Real.exp (ε * E) := fun x ↦ by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hsq_nonneg : 0 ≤ ((2 * Real.sqrt ε)⁻¹ * u x - Real.sqrt ε * s) ^ 2 := sq_nonneg _
      have hexpand : ((2 * Real.sqrt ε)⁻¹ * u x - Real.sqrt ε * s) ^ 2 =
          (4 * ε)⁻¹ * u x ^ 2 - u x * s + ε * E := by
        have hε_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        have hε_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
        have hs_sq : s ^ 2 = E := Real.sq_sqrt hE_pos.le
        have h1 : (2 * Real.sqrt ε)⁻¹ ^ 2 = (4 * ε)⁻¹ := by
          rw [inv_pow, mul_pow, hε_sq]; norm_num
        have h2 : 2 * ((2 * Real.sqrt ε)⁻¹ * Real.sqrt ε) = 1 := by field_simp [hε_ne]
        calc ((2 * Real.sqrt ε)⁻¹ * u x - Real.sqrt ε * s) ^ 2
            = (2 * Real.sqrt ε)⁻¹ ^ 2 * u x ^ 2 -
                2 * ((2 * Real.sqrt ε)⁻¹ * Real.sqrt ε) * (u x * s) +
                Real.sqrt ε ^ 2 * s ^ 2 := by ring
          _ = (4 * ε)⁻¹ * u x ^ 2 - u x * s + ε * E := by rw [h1, h2, one_mul, hε_sq, hs_sq]
      have hus : u x * s = v x := by
        simp only [u, Pi.smul_apply, smul_eq_mul]
        have hs_ne := hs_pos.ne'; field_simp [hs_ne]
      linarith
    calc muIntegral μ (fun x ↦ Real.exp (v x))
        ≤ muIntegral μ (fun x ↦ Real.exp ((4 * ε)⁻¹ * u x ^ 2) * Real.exp (ε * E)) :=
          muIntegral_mono hμ hpt
      _ = muIntegral μ (fun x ↦ Real.exp ((4 * ε)⁻¹ * u x ^ 2)) * Real.exp (ε * E) :=
          muIntegral_mul_const μ _ _
      _ ≤ C * Real.exp (ε * E) :=
          mul_le_mul_of_nonneg_right hu_tm (Real.exp_nonneg _)

/-- **Interpolation inequality for weighted $L^r$ norms on finite graphs**: if `θ ∈ (0, 1)`,
`0 < θ * r ≤ s`, `0 < (1 - θ) * r ≤ t`, and `1 / r = θ / s + (1 - θ) / t`, then
$\|u\|_{L^r(V)} \le \|u\|_{L^s(V)}^\theta \|u\|_{L^t(V)}^{1 - \theta}$. -/
theorem muLpNorm_le_rpow_mul_rpow {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    {θ r s t : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hθr : 0 < θ * r) (hs : θ * r ≤ s)
    (hθr' : 0 < (1 - θ) * r) (ht : (1 - θ) * r ≤ t)
    (hinv : 1 / r = θ / s + (1 - θ) / t) (u : V → ℝ) :
    muLpNorm μ r u ≤ muLpNorm μ s u ^ θ * muLpNorm μ t u ^ (1 - θ) := by
  have hr_pos : 0 < r := pos_of_mul_pos_right hθr hθ.1.le
  have hs_pos : 0 < s := hθr.trans_le hs
  have ht_pos : 0 < t := hθr'.trans_le ht
  let p : ℝ := s / (θ * r)
  let q : ℝ := t / ((1 - θ) * r)
  have hpq_sum : p⁻¹ + q⁻¹ = 1 := by
    dsimp only [p, q]; rw [inv_div, inv_div]
    calc θ * r / s + (1 - θ) * r / t
        = r * (θ / s + (1 - θ) / t) := by ring
      _ = r * (1 / r) := by rw [← hinv]
      _ = 1 := mul_one_div_cancel hr_pos.ne'
  have hq_inv_pos : 0 < q⁻¹ := by dsimp only [q]; rw [inv_div]; exact div_pos hθr' ht_pos
  have hp_inv_pos : 0 < p⁻¹ := by dsimp only [p]; rw [inv_div]; exact div_pos hθr hs_pos
  have hp_gt_one : 1 < p := by
    rw [← inv_inv p]; exact (one_lt_inv₀ hp_inv_pos).mpr (by linarith)
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt_one
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp_gt_one, hpq_sum⟩
  have hq_pos : 0 < q := zero_lt_one.trans hpq.symm.lt
  let f : V → ℝ := fun x ↦ μ x ^ (1 / p) * |u x| ^ (θ * r)
  let g : V → ℝ := fun x ↦ μ x ^ (1 / q) * |u x| ^ ((1 - θ) * r)
  have hf_nonneg : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ f x := fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (hμ.nonneg x) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hg_nonneg : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ g x := fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (hμ.nonneg x) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hfg : ∀ x : V, f x * g x = μ x * |u x| ^ r := fun x ↦ by
    dsimp only [f, g]
    have hμ_add : μ x ^ (1 / p) * μ x ^ (1 / q) = μ x := by
      rw [← Real.rpow_add (hμ.pos x), one_div, one_div, hpq_sum, Real.rpow_one]
    by_cases hux : u x = 0
    · rw [hux, abs_zero, Real.zero_rpow hθr.ne', Real.zero_rpow hr_pos.ne']; ring
    · have hu_add : |u x| ^ (θ * r) * |u x| ^ ((1 - θ) * r) = |u x| ^ r := by
        rw [← Real.rpow_add (abs_pos.mpr hux)]; congr 1; ring
      calc μ x ^ (1 / p) * |u x| ^ (θ * r) * (μ x ^ (1 / q) * |u x| ^ ((1 - θ) * r))
          = (μ x ^ (1 / p) * μ x ^ (1 / q)) * (|u x| ^ (θ * r) * |u x| ^ ((1 - θ) * r)) := by ring
        _ = μ x * |u x| ^ r := by rw [hμ_add, hu_add]
  have hfp : ∀ x : V, f x ^ p = μ x * |u x| ^ s := fun x ↦ by
    dsimp only [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ.nonneg x) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (hμ.nonneg x), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 2; exact mul_div_cancel₀ s hθr.ne'
  have hgq : ∀ x : V, g x ^ q = μ x * |u x| ^ t := fun x ↦ by
    dsimp only [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ.nonneg x) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (hμ.nonneg x), one_div_mul_cancel hq_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 2; exact mul_div_cancel₀ t hθr'.ne'
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq hf_nonneg hg_nonneg
  simp_rw [hfg, hfp, hgq] at hholder
  change muIntegral μ (fun x ↦ |u x| ^ r) ≤
    (muIntegral μ (fun x ↦ |u x| ^ s)) ^ (1 / p) *
      (muIntegral μ (fun x ↦ |u x| ^ t)) ^ (1 / q) at hholder
  have hIs : 0 ≤ muIntegral μ (fun x ↦ |u x| ^ s) :=
    muIntegral_nonneg hμ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIt : 0 ≤ muIntegral μ (fun x ↦ |u x| ^ t) :=
    muIntegral_nonneg hμ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIr : 0 ≤ muIntegral μ (fun x ↦ |u x| ^ r) :=
    muIntegral_nonneg hμ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrpow := Real.rpow_le_rpow hIr hholder (one_div_nonneg.mpr hr_pos.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hIs _) (Real.rpow_nonneg hIt _),
    ← Real.rpow_mul hIs, ← Real.rpow_mul hIt] at hrpow
  have hexp_s : 1 / p * (1 / r) = 1 / s * θ := by
    dsimp only [p]; have hsr := hs_pos.ne'; have hrr := hr_pos.ne'; field_simp [hsr, hrr]
  have hexp_t : 1 / q * (1 / r) = 1 / t * (1 - θ) := by
    dsimp only [q]; have htr := ht_pos.ne'; have hrr := hr_pos.ne'; field_simp [htr, hrr]
  rwa [hexp_s, hexp_t, Real.rpow_mul hIs, Real.rpow_mul hIt] at hrpow

/-- **Discrete Jensen inequality for `Real.exp`**: on a nonempty finite vertex set with positive
vertex measure `μ`,
$\exp\left(\frac{1}{|V|} \int_V f \, d\mu\right) \le \frac{1}{|V|} \int_V e^f \, d\mu$. -/
theorem exp_muIntegral_div_graphVolume_le [Nonempty V] {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    (f : V → ℝ) :
    Real.exp (muIntegral μ f / graphVolume μ) ≤
      muIntegral μ (fun x ↦ Real.exp (f x)) / graphVolume μ := by
  have hvol_pos : 0 < graphVolume μ := graphVolume_pos hμ
  let m : ℝ := muIntegral μ f / graphVolume μ
  have hpt : ∀ x : V, f x - m + 1 ≤ Real.exp (f x) * (Real.exp m)⁻¹ := fun x ↦ by
    have h1 := Real.add_one_le_exp (f x - m)
    rwa [Real.exp_sub, div_eq_mul_inv] at h1
  have hint := muIntegral_mono hμ hpt
  have hL : muIntegral μ (fun x ↦ f x - m + 1) = graphVolume μ := by
    have hrew : (fun x ↦ f x - m + 1) = (f - fun _ ↦ m) + fun _ ↦ 1 := funext fun _ ↦ by simp
    rw [hrew, muIntegral_add, muIntegral_sub, muIntegral_const, muIntegral_const, one_mul]
    dsimp only [m]; rw [div_mul_cancel₀ _ hvol_pos.ne', sub_self, zero_add]
  rw [hL, muIntegral_mul_const] at hint
  have hmul := mul_le_mul_of_nonneg_right hint (Real.exp_nonneg m)
  rw [mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero m), mul_one] at hmul
  exact (le_div_iff₀' hvol_pos).mpr hmul

/-- Zero-mean specialization of Jensen's inequality: if $\int_V f \, d\mu = 0$, then
$|V| \le \int_V e^f \, d\mu$. -/
theorem graphVolume_le_muIntegral_exp_of_muIntegral_eq_zero [Nonempty V] {μ : V → ℝ}
    (hμ : IsPosVertexMeasure μ) {f : V → ℝ} (hf : muIntegral μ f = 0) :
    graphVolume μ ≤ muIntegral μ (fun x ↦ Real.exp (f x)) := by
  have hj := exp_muIntegral_div_graphVolume_le hμ f
  rw [hf, zero_div, Real.exp_zero] at hj
  exact (one_le_div (graphVolume_pos hμ)).mp hj

/-- **Discrete Cauchy–Schwarz inequality** for `muIntegral`:
$(\int_V f g \, d\mu)^2 \le (\int_V f^2 \, d\mu)(\int_V g^2 \, d\mu)$ under a positive vertex
measure `μ`. -/
theorem muIntegral_mul_sq_le {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (f g : V → ℝ) :
    (muIntegral μ (fun x ↦ f x * g x)) ^ 2 ≤
      muIntegral μ (fun x ↦ f x ^ 2) * muIntegral μ (fun x ↦ g x ^ 2) := by
  let A : ℝ := muIntegral μ (fun x ↦ f x ^ 2)
  let B : ℝ := muIntegral μ (fun x ↦ f x * g x)
  let C : ℝ := muIntegral μ (fun x ↦ g x ^ 2)
  by_cases hA : A = 0
  · have hf0 : ∀ x : V, f x = 0 := fun x ↦
      sq_eq_zero_iff.mp (eq_zero_of_muIntegral_eq_zero hμ (fun _ ↦ sq_nonneg _) hA x)
    have hB : B = 0 := by simp [B, muIntegral_def, hf0]
    simp [A, B, hA, hB]
  · have hA_pos : 0 < A :=
      lt_of_le_of_ne (muIntegral_nonneg hμ fun _ ↦ sq_nonneg _) (Ne.symm hA)
    have hquad_nonneg : 0 ≤ muIntegral μ (fun x ↦ (B * f x - A * g x) ^ 2) :=
      muIntegral_nonneg hμ fun _ ↦ sq_nonneg _
    have hquad_eq : muIntegral μ (fun x ↦ (B * f x - A * g x) ^ 2) = A * (A * C - B ^ 2) := by
      have hexp : (fun x ↦ (B * f x - A * g x) ^ 2) =
          fun x ↦ (B ^ 2 * f x ^ 2 - 2 * A * B * (f x * g x)) + A ^ 2 * g x ^ 2 :=
        funext fun _ ↦ by ring
      rw [hexp, muIntegral_fun_add, muIntegral_fun_sub, muIntegral_const_mul,
        muIntegral_const_mul, muIntegral_const_mul]
      change B ^ 2 * A - 2 * A * B * B + A ^ 2 * C = A * (A * C - B ^ 2); ring
    rw [hquad_eq] at hquad_nonneg
    linarith [nonneg_of_mul_nonneg_right hquad_nonneg hA_pos]

/-- First-to-second moment Cauchy–Schwarz consequence:
$(\int_V f \, d\mu)^2 \le |V| \int_V f^2 \, d\mu$ under a positive vertex measure `μ`. -/
theorem muIntegral_sq_le_graphVolume_mul_muIntegral_sq {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    (f : V → ℝ) :
    (muIntegral μ f) ^ 2 ≤ graphVolume μ * muIntegral μ (fun x ↦ f x ^ 2) := by
  simpa using muIntegral_mul_sq_le hμ (fun _ ↦ 1) f

end FunctionalInequalities

end arxiv_2203_08747

end Papers
