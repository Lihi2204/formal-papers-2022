module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Dung Nguyen and Nguyen The Vinh,
   "A Tseng type stochastic forward-backward algorithm for monotone inclusions",
   arXiv:2202.09759 (v1), https://arxiv.org/abs/2202.09759. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09759.ConvergenceRates
public import Papers.arxiv_2202_09759.SaddlePoint

import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity

/-!
# Remark 4.4(1) and Source Discrepancy Counterexamples

Formalizes Remark 4.4(1) of Nguyen and Vinh (`arXiv:2202.09759v1`) and commits compiling
counterexamples on genuine `SaddlePointProblem` / `StochasticPrimalDual` carriers for the
mathematical discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `remark_step_upper_bound_equivalence`: Remark 4.4(1), equivalence between the two step-size
  upper bounds `(1 - ε') / (μ + ‖K‖)` and `1 / (√(1 + ε) (μ + ‖K‖))`.
* `errata_unrepaired_inertial_gap_unbounded`: counterexample proving that the literal `x`-only
  inertial rule `\eqref{e:spd}` fails to satisfy `\eqref{inewx}` and yields an unbounded ergodic
  primal-dual gap even at `(xStar, vStar) = (0, 0)`.
* `errata_omitted_inertial_remainder_gap_unbounded`: counterexample proving that omitting the
  inertial remainder `∑ (ε_n^2 + ε_n)` from `C` in `(4.6)`–`(4.7)` violates `(4.7)` at the
  saddle point `(0, 0)` even with product-norm `α_n` and zero gradient variance.
* `errata_arbitrary_point_gap_unbounded`: 4-step counterexample (`N = 3`) proving that literal
  Theorem 4.3 `(4.7)` fails at non-saddle `(x, v)` without `0 ≤ E[G(y_n, v) - G(x, z_n)]`, even
  with product-norm `α_n` and `C_err`.

## Source correspondence

* `main.tex`, Section 4:
  * Remark 4.4(1) (`main.tex:1067`): `remark_step_upper_bound_equivalence`.

## Formalization Notes

* Eq. `(4.4)` (`\eqref{e:spd}`, `main.tex:873–876`): disproved by
  `errata_unrepaired_inertial_gap_unbounded`.
* Eq. `(4.6)`–`(4.7)` (`\eqref{e:sumgam}`, `main.tex:902–913, 1002, 1048`): disproved by
  `errata_omitted_inertial_remainder_gap_unbounded`.
* Theorem 4.3 (, `main.tex:901–916, 1050`): disproved by
  `errata_arbitrary_point_gap_unbounded`.
-/

public section

open Asymptotics Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_09759

section Helpers1D

private lemma grad_const_zero : gradient (fun _ : ℝ ↦ (0 : ℝ)) = 0 :=
  funext fun x ↦ (hasDerivAt_const x (0 : ℝ)).hasGradientAt'.gradient

private lemma half_sq_hasGradientAt (x : ℝ) :
    HasGradientAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
    simpa [sq, two_mul] using ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
  exact hd.hasGradientAt'

private lemma half_sq_gradient : gradient (fun z : ℝ ↦ z ^ 2 / 2) = id :=
  funext fun x ↦ (half_sq_hasGradientAt x).gradient

private lemma half_sq_convex : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2 / 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    have hd : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 := by
      linear_combination (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) * hab.symm
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩

private lemma half_sq_diff : Differentiable ℝ (fun z : ℝ ↦ z ^ 2 / 2) := fun x ↦
  (half_sq_hasGradientAt x).differentiableAt

private lemma proximalOp_eq_of_zero_mem {φ : ℝ → EReal} (hφ : VariationalAnalysis.InGamma0 φ)
    {lam : ℝ} (hlam : 0 < lam) {a : ℝ}
    (h0 : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) φ a) :
    VariationalAnalysis.proximalOp φ ⟨lam, hlam.le⟩ a = a := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ.isProperPotential
    hφ.convex_epigraph hφ.lowerSemicontinuous (show (0 : ℝ≥0) < ⟨lam, hlam.le⟩ from hlam),
    sub_self, smul_zero]
  exact h0

private lemma proximalOp_const_zero {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    VariationalAnalysis.proximalOp (fun _ : ℝ ↦ (0 : EReal)) ⟨lam, hlam.le⟩ a = a :=
  proximalOp_eq_of_zero_mem VariationalAnalysis.inGamma0_const_zero hlam
    ((TauCeti.mem_subdifferential_iff (innerₗ ℝ)).2
      ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun _ ↦ by simp⟩)

private lemma proximalOp_charIndicator_singleton_zero {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    VariationalAnalysis.proximalOp
      (TauCeti.fenchelConjugate (innerₗ ℝ) (VariationalAnalysis.charIndicator ({0} : Set ℝ)))
      ⟨lam, hlam.le⟩ a = a := by
  rw [VariationalAnalysis.fenchelConjugate_charIndicator_singleton_zero]
  exact proximalOp_const_zero hlam a

end Helpers1D

section Remark4_4

/-- **Step-size upper bound equivalence** (`Remark 4.4(1)`): for `ε' ∈ (0, 1)`, `0 < c`, and
`0 < ε < 1 / (1 - ε')^2 - 1`, any step size `lam < (1 - ε') / c` satisfies
`lam < 1 / (√(1 + ε) * c)`; conversely, for any `0 < ε` and `0 < c`, `lam < 1 / (√(1 + ε) * c)`
implies `lam < (1 - ε') / c` for `ε' = 1 - 1 / √(1 + ε) ∈ (0, 1)`. -/
theorem remark_step_upper_bound_equivalence :
    (∀ {ε' ε c lam : ℝ}, 0 < ε' → ε' < 1 → 0 < ε → ε < 1 / (1 - ε') ^ 2 - 1 → 0 < c →
      lam < (1 - ε') / c → lam < 1 / (Real.sqrt (1 + ε) * c)) ∧
    (∀ {ε c lam : ℝ}, 0 < ε → 0 < c → lam < 1 / (Real.sqrt (1 + ε) * c) →
      ∃ ε' : ℝ, 0 < ε' ∧ ε' < 1 ∧ lam < (1 - ε') / c) := by
  refine ⟨fun {ε' ε c lam} _ hε'_lt _ hε_lt hc_pos hlam ↦ ?_,
    fun {ε c lam} hε_pos hc_pos hlam ↦ ?_⟩
  · have h1e' : 0 < 1 - ε' := sub_pos.2 hε'_lt
    have h1e : 0 < 1 + ε := by linarith
    have hsqrt_lt : Real.sqrt (1 + ε) < 1 / (1 - ε') := by
      have hsq := Real.sqrt_lt_sqrt h1e.le (show 1 + ε < 1 / (1 - ε') ^ 2 by linarith)
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq h1e'.le] at hsq
    have hinv_lt : 1 - ε' < 1 / Real.sqrt (1 + ε) :=
      (lt_div_iff₀' (Real.sqrt_pos.2 h1e)).2 ((lt_div_iff₀ h1e').1 hsqrt_lt)
    exact hlam.trans (by rw [div_mul_eq_div_div]; exact div_lt_div_of_pos_right hinv_lt hc_pos)
  · have h1e : 1 < 1 + ε := by linarith
    have hsqrt_gt : 1 < Real.sqrt (1 + ε) := (Real.lt_sqrt (by positivity)).2 (by linarith)
    refine ⟨1 - 1 / Real.sqrt (1 + ε), sub_pos.2 ((div_lt_one (by positivity)).2 hsqrt_gt),
      by linarith [show (0 : ℝ) < 1 / Real.sqrt (1 + ε) by positivity], ?_⟩
    simpa [sub_sub_cancel, div_mul_eq_div_div] using hlam

end Remark4_4

section ErrataCounterexamples

private noncomputable def unrepairedIter (lam : ℕ → ℝ) (f g : ℝ → EReal) (h ℓ : ℝ → ℝ)
    (K : ℝ →L[ℝ] ℝ) : ℕ → (ℝ × ℝ) × (ℝ × ℝ) :=
  Nat.rec ((0, 1), (0, 0)) fun n st ↦
    let xn := st.1.1; let vn := st.1.2; let xPrev := st.2.1; let vPrev := st.2.2
    let α : ℝ := if xn = xPrev then 1 else min (0 / ‖xn - xPrev‖) 1
    let wn := xn + α * (xn - xPrev); let un := vn + α * (vn - vPrev)
    let yn := VariationalAnalysis.proximalOp f (Real.toNNReal (lam n))
      (wn - lam n * gradient h wn - lam n * K.adjoint un)
    let zn := VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ ℝ) g)
      (Real.toNNReal (lam n)) (un - lam n * gradient ℓ un + lam n * K wn)
    ((yn - lam n * (gradient h yn - gradient h wn) - lam n * K.adjoint (zn - un),
      zn - lam n * (gradient ℓ zn - gradient ℓ un) + lam n * K (yn - wn)), (xn, vn))

/-- **Counterexample to the unrepaired `x`-only inertial rule in eq. `(4.4)`**: on `H = ℝ`,
`G = ℝ` with `f = 0`, `g = δ_{(-∞, 0]}`, `h(x) = x^2 / 2`, `ℓ(v) = v`, `K = 0`, saddle point
`(0, 0)`, initialization `x_{-1} = x_0 = 0`, `v_{-1} = 0`, `v_0 = 1`, `θ = 1`, `ε_n = 0`, `ε = 1`,
and `λ_n = 1 / (2 (n + 2)^2)`, evolving by the literal `x`-only rule of eq. `(4.4)` yields
`x_n = 0`, `α_n = 1`, `v_n ≥ (n + 1) / 2`, and `ẑ_N ≥ (N + 1) / 2`, so the ergodic primal-dual
gap at `(0, 0)` grows without bound while the right-hand side of eq. `(4.7)` remains `≤ 4`. -/
theorem errata_unrepaired_inertial_gap_unbounded :
    ∃ (prob : SaddlePointProblem ℝ ℝ) (lam : ℕ → ℝ) (x v w u y z : ℕ → ℝ),
      prob.xStar = 0 ∧ prob.vStar = 0 ∧ (∀ n, 0 < lam n) ∧
      (let μ : ℝ := max (prob.Lh : ℝ) (prob.Lℓ : ℝ)
        ∀ n, lam n < 1 / (Real.sqrt (1 + 1) * (μ + ‖prob.K‖))) ∧ x 0 = 0 ∧ v 0 = 1 ∧
      (∀ n, let α : ℝ := if x n = (if n = 0 then 0 else x (n - 1)) then 1
          else min (0 / ‖x n - (if n = 0 then 0 else x (n - 1))‖) 1
        w n = x n + α * (x n - (if n = 0 then 0 else x (n - 1)))) ∧
      (∀ n, let α : ℝ := if x n = (if n = 0 then 0 else x (n - 1)) then 1
          else min (0 / ‖x n - (if n = 0 then 0 else x (n - 1))‖) 1
        u n = v n + α * (v n - (if n = 0 then 0 else v (n - 1)))) ∧
      (∀ n, y n = VariationalAnalysis.proximalOp prob.f (Real.toNNReal (lam n))
        (w n - lam n * gradient prob.h (w n) - lam n * prob.K.adjoint (u n))) ∧
      (∀ n, z n = VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) prob.g) (Real.toNNReal (lam n))
        (u n - lam n * gradient prob.ℓ (u n) + lam n * prob.K (w n))) ∧
      (∀ n, v (n + 1) = z n - lam n * (gradient prob.ℓ (z n) - gradient prob.ℓ (u n)) +
        lam n * prob.K (y n - w n)) ∧
      (∀ n, x (n + 1) = y n - lam n * (gradient prob.h (y n) - gradient prob.h (w n)) -
        lam n * prob.K.adjoint (z n - u n)) ∧ (∀ n, x n = 0) ∧
      (∀ n, (if x n = (if n = 0 then 0 else x (n - 1)) then (1 : ℝ)
        else min (0 / ‖x n - (if n = 0 then 0 else x (n - 1))‖) 1) = 1) ∧
      (∀ n : ℕ, ((n : ℝ) + 1) / 2 ≤ v n) ∧ (∀ N : ℕ, 1 ≤
        (∑ n ∈ Finset.range (N + 1), lam n)⁻¹ * (∑ n ∈ Finset.range (N + 1), lam n * z n)) ∧
      (∀ M : ℝ, ∃ N : ℕ,
        let yHat :=
          (∑ n ∈ Finset.range (N + 1), lam n)⁻¹ * (∑ n ∈ Finset.range (N + 1), lam n * y n)
        let zHat :=
          (∑ n ∈ Finset.range (N + 1), lam n)⁻¹ * (∑ n ∈ Finset.range (N + 1), lam n * z n)
        M < (primalDualGap prob (yHat, 0) - primalDualGap prob (0, zHat)).toReal) ∧
      (∀ N : ℕ, ((1 / 2 : ℝ) * (1 + 0 * 1) * (0 ^ 2 + 1 ^ 2 + 0)) /
        (∑ n ∈ Finset.range (N + 1), lam n) ≤ 4) := by
  let f₀ : ℝ → EReal := fun _ ↦ 0; let g₀ := VariationalAnalysis.charIndicator (Set.Iic (0 : ℝ))
  let h₀ : ℝ → ℝ := fun x ↦ x ^ 2 / 2; let ℓ₀ : ℝ → ℝ := fun v ↦ v
  have hg₀ : VariationalAnalysis.InGamma0 g₀ := (VariationalAnalysis.inGamma0_charIndicator_iff
    (E := ℝ)).2 ⟨⟨0, Set.mem_Iic.2 le_rfl⟩, isClosed_Iic, convex_Iic 0⟩
  have hℓ₀_grad : ∀ v : ℝ, gradient ℓ₀ v = 1 := fun v ↦ (hasDerivAt_id v).hasGradientAt'.gradient
  have h0_mem : (0 : ℝ) ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.2 le_rfl
  have hg₀_conj_nonneg (v : ℝ) : 0 ≤ TauCeti.fenchelConjugate (innerₗ ℝ) g₀ v := by
    dsimp only [g₀]; rw [VariationalAnalysis.fenchelConjugate_charIndicator]
    simpa using VariationalAnalysis.le_supportFun (innerₗ ℝ) h0_mem v
  have hg₀_conj_of_nonneg {v : ℝ} (hv : 0 ≤ v) : TauCeti.fenchelConjugate (innerₗ ℝ) g₀ v = 0 := by
    dsimp only [g₀]; rw [VariationalAnalysis.fenchelConjugate_charIndicator]
    refine le_antisymm ((VariationalAnalysis.supportFun_le_iff (innerₗ ℝ)).2 fun x hx ↦ ?_)
      (by simpa using VariationalAnalysis.le_supportFun (innerₗ ℝ) h0_mem v)
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    exact EReal.coe_nonpos.2 (mul_nonpos_of_nonneg_of_nonpos hv (Set.mem_Iic.1 hx))
  have hg₀_conj_of_neg {v : ℝ} (hv : v < 0) : TauCeti.fenchelConjugate (innerₗ ℝ) g₀ v = ⊤ := by
    dsimp only [g₀]; rw [VariationalAnalysis.fenchelConjugate_charIndicator, eq_top_iff]
    refine le_of_not_gt fun hlt ↦ ?_
    have hnb : VariationalAnalysis.supportFun (innerₗ ℝ) (Set.Iic (0 : ℝ)) v ≠ ⊥ := ne_bot_of_gt
      (lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (by simpa using VariationalAnalysis.le_supportFun (innerₗ ℝ) h0_mem v))
    set r := (VariationalAnalysis.supportFun (innerₗ ℝ) (Set.Iic (0 : ℝ)) v).toReal
    have hle := VariationalAnalysis.le_supportFun (innerₗ ℝ)
      (Set.mem_Iic.2 (min_le_left 0 ((r + 1) / v))) v
    rw [← EReal.coe_toReal hlt.ne hnb, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
      EReal.coe_le_coe_iff] at hle
    have hmul := (le_div_iff_of_neg hv).1 (min_le_right 0 ((r + 1) / v)); linarith
  let prob : SaddlePointProblem ℝ ℝ :=
    { f := f₀, g := g₀, h := h₀, ℓ := ℓ₀, K := 0, Lh := 1, Lℓ := 0
      f_gamma0 := VariationalAnalysis.inGamma0_const_zero, g_gamma0 := hg₀
      h_convex := half_sq_convex, h_diff := half_sq_diff
      h_grad_lip := by rw [show gradient h₀ = id from half_sq_gradient]; exact LipschitzWith.id
      ℓ_convex := convexOn_id convex_univ, ℓ_diff := differentiable_id
      ℓ_grad_lip := by
        rw [show gradient ℓ₀ = fun _ ↦ (1 : ℝ) from funext hℓ₀_grad]; exact LipschitzWith.const 1
      xStar := 0, vStar := 0
      saddle := fun x v ↦ by
        rw [show ((h₀ 0 : EReal) + f₀ 0 + (⟪(0 : ℝ →L[ℝ] ℝ) 0, (0 : ℝ)⟫_ℝ : EReal) -
            TauCeti.fenchelConjugate (innerₗ ℝ) g₀ 0 - (ℓ₀ 0 : EReal)) = 0 by
          simp [h₀, f₀, ℓ₀, hg₀_conj_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]]; refine ⟨?_, ?_⟩
        · rcases le_or_gt 0 v with hv | hv
          · simp only [h₀, f₀, ℓ₀, zero_apply, inner_zero_left, EReal.coe_zero, add_zero,
              hg₀_conj_of_nonneg hv, sub_zero]
            rw [← EReal.coe_zero, ← EReal.coe_sub]; exact EReal.coe_nonpos.2 (by linarith)
          · simp [h₀, f₀, ℓ₀, hg₀_conj_of_neg hv, sub_eq_add_neg]
        · simp only [h₀, f₀, ℓ₀, zero_apply, inner_zero_left, EReal.coe_zero, add_zero,
            hg₀_conj_of_nonneg (le_rfl : (0 : ℝ) ≤ 0), sub_zero]
          exact EReal.coe_nonneg.2 (by positivity) }
  let lam : ℕ → ℝ := fun n ↦ 1 / (2 * ((n + 2 : ℝ) ^ 2))
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
  have hterm_le : ∀ n, lam n ≤ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := fun n ↦ by
    dsimp only [lam]; rw [show (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        1 / (2 * (((n : ℝ) + 1) * ((n : ℝ) + 2))) by
      field_simp [(by positivity : (0 : ℝ) < n + 1).ne', (by positivity : (0 : ℝ) < n + 2).ne']
      ring]; gcongr; nlinarith
  have hlam_sum_ub : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), lam n ≤ 1 / 2 := fun N ↦ by
    have hc : ∑ n ∈ Finset.range (N + 1), (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        ∑ n ∈ Finset.range (N + 1), (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) :=
      Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    calc ∑ n ∈ Finset.range (N + 1), lam n
        ≤ ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / 2 : ℝ) * (1 / ((0 : ℝ) + 1) - 1 / (((N + 1 : ℕ) : ℝ) + 1)) := by
          rw [hc, Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (N + 1)]; simp
      _ ≤ 1 / 2 := by
        have hnn : 0 ≤ 1 / (((N + 1 : ℕ) : ℝ) + 1) := by positivity
        norm_num at hnn ⊢; linarith
  have hlam_sum_lb : ∀ N : ℕ, 1 / 8 ≤ ∑ n ∈ Finset.range (N + 1), lam n := fun N ↦ by
    have h0 := Finset.single_le_sum (f := lam) (fun n _ ↦ (hlam_pos n).le)
      (Finset.mem_range.2 (Nat.zero_lt_succ N))
    exact (by dsimp only [lam]; push_cast; norm_num : (1 / 8 : ℝ) ≤ lam 0).trans h0
  let st := unrepairedIter lam prob.f prob.g prob.h prob.ℓ prob.K
  let x : ℕ → ℝ := fun n ↦ (st n).1.1; let v : ℕ → ℝ := fun n ↦ (st n).1.2
  let α : ℕ → ℝ := fun n ↦ if x n = (if n = 0 then 0 else x (n - 1)) then 1
    else min (0 / ‖x n - (if n = 0 then 0 else x (n - 1))‖) 1
  let w : ℕ → ℝ := fun n ↦ x n + α n * (x n - (if n = 0 then 0 else x (n - 1)))
  let u : ℕ → ℝ := fun n ↦ v n + α n * (v n - (if n = 0 then 0 else v (n - 1)))
  let y : ℕ → ℝ := fun n ↦ VariationalAnalysis.proximalOp prob.f (Real.toNNReal (lam n))
    (w n - lam n * gradient prob.h (w n) - lam n * prob.K.adjoint (u n))
  let z : ℕ → ℝ := fun n ↦ VariationalAnalysis.proximalOp
    (TauCeti.fenchelConjugate (innerₗ ℝ) prob.g) (Real.toNNReal (lam n))
    (u n - lam n * gradient prob.ℓ (u n) + lam n * prob.K (w n))
  have hprox_f0 (n : ℕ) (a : ℝ) : VariationalAnalysis.proximalOp prob.f (Real.toNNReal (lam n)) a =
      a := by
    have hnn : Real.toNNReal (lam n) = ⟨lam n, (hlam_pos n).le⟩ := by
      ext; exact Real.coe_toNNReal (lam n) (hlam_pos n).le
    change VariationalAnalysis.proximalOp (fun _ : ℝ ↦ (0 : EReal)) (Real.toNNReal (lam n)) a = a
    rw [hnn]
    exact proximalOp_const_zero (hlam_pos n) a
  have hprox_gs (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : VariationalAnalysis.proximalOp
      (TauCeti.fenchelConjugate (innerₗ ℝ) prob.g) (Real.toNNReal (lam n)) a = a := by
    have hnn : Real.toNNReal (lam n) = ⟨lam n, (hlam_pos n).le⟩ := by
      ext; exact Real.coe_toNNReal (lam n) (hlam_pos n).le
    rw [hnn]
    exact proximalOp_eq_of_zero_mem prob.g_gamma0.fenchelConjugate (hlam_pos n)
      ((TauCeti.mem_subdifferential_iff (innerₗ ℝ)).2 ⟨by simp [prob, hg₀_conj_of_nonneg ha],
        by simp [prob, hg₀_conj_of_nonneg ha], fun _ ↦ by
          simp only [prob, hg₀_conj_of_nonneg ha, map_zero, EReal.coe_zero, add_zero]
          exact hg₀_conj_nonneg _⟩)
  have hx_step_eq : ∀ n, x (n + 1) = y n - lam n * (gradient prob.h (y n) - gradient prob.h (w n)) -
      lam n * prob.K.adjoint (z n - u n) := fun n ↦ by cases n <;> rfl
  have hv_step_eq : ∀ n, v (n + 1) = z n := fun n ↦ by
    rw [show v (n + 1) = z n - lam n * (gradient prob.ℓ (z n) - gradient prob.ℓ (u n)) +
        lam n * prob.K (y n - w n) by cases n <;> rfl]; simp [prob, ℓ₀, hℓ₀_grad]
  have hx_zero : ∀ n, x n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
      cases n with | zero => rfl | succ m =>
        have hxp : (if m = 0 then (0 : ℝ) else x (m - 1)) = 0 := by
          split_ifs with hm0; · rfl
          · exact ih (m - 1) (Nat.lt_succ_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one))
        have hwm : w m = 0 := by dsimp only [w]; rw [ih m (Nat.lt_succ_self m), hxp]; simp
        have hym : y m = 0 := by
          dsimp only [y]; rw [hwm, hprox_f0]
          simp [prob, h₀, show gradient h₀ 0 = 0 from congrFun half_sq_gradient 0]
        rw [hx_step_eq m, hym, hwm]
        simp [prob, h₀, show gradient h₀ 0 = 0 from congrFun half_sq_gradient 0]
  have hy_zero : ∀ n, y n = 0 := fun n ↦ by
    have hwn : w n = 0 := by dsimp only [w]; rw [hx_zero n]; split_ifs <;> simp [hx_zero]
    dsimp only [y]; rw [hwn, hprox_f0]
    simp [prob, h₀, show gradient h₀ 0 = 0 from congrFun half_sq_gradient 0]
  have hα_one : ∀ n, α n = 1 := fun n ↦ by
    have h2 : (if n = 0 then (0 : ℝ) else x (n - 1)) = 0 := by split_ifs <;> simp [hx_zero]
    dsimp only [α]; rw [hx_zero n, h2]; exact ite_eq_left_iff.2 fun hne ↦ absurd rfl hne
  have hv_diff_and_lb : ∀ n : ℕ,
      v (n + 1) - v n = 1 - ∑ k ∈ Finset.range (n + 1), lam k ∧ ((n : ℝ) + 1) / 2 ≤ v n := by
    intro n; induction n with
    | zero =>
      have hv0 : v 0 = 1 := rfl
      have hz0 : z 0 = 2 - lam 0 := by
        have hu0 : u 0 = 2 := by dsimp only [u]; rw [hα_one 0, hv0]; norm_num
        dsimp only [z]; rw [hu0, hℓ₀_grad 2, show prob.K (w 0) = 0 by simp [prob]]
        simpa using hprox_gs 0 (by dsimp only [lam]; push_cast; norm_num)
      exact ⟨by rw [hv_step_eq 0, hz0, hv0, Finset.range_one, Finset.sum_singleton]; ring,
        by rw [hv0]; norm_num⟩
    | succ m ih =>
      obtain ⟨hdiff_m, hlb_m⟩ := ih; have hsum_le := hlam_sum_ub m
      have hlb_m1 : (((m + 1 : ℕ) : ℝ) + 1) / 2 ≤ v (m + 1) := by push_cast; linarith
      have hum1 : u (m + 1) = 2 * v (m + 1) - v m := by
        dsimp only [u]; rw [hα_one (m + 1)]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
      have hlam_le : lam (m + 1) ≤ 1 / 8 := by
        dsimp only [lam]; refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
        push_cast; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have hpos_arg : 0 ≤ u (m + 1) - lam (m + 1) * gradient prob.ℓ (u (m + 1)) +
          lam (m + 1) * prob.K (w (m + 1)) := by
        rw [hℓ₀_grad _, show prob.K (w (m + 1)) = 0 by simp [prob], hum1]
        have hvm_ub : v m ≤ v (m + 1) - 1 / 2 := by linarith
        linarith [hlb_m1, hlam_le, hvm_ub, show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have hzm1 : z (m + 1) = 2 * v (m + 1) - v m - lam (m + 1) := by
        dsimp only [z]; rw [hprox_gs (m + 1) hpos_arg, hum1, hℓ₀_grad _,
          show prob.K (w (m + 1)) = 0 by simp [prob]]; ring
      exact ⟨by rw [hv_step_eq (m + 1), hzm1, Finset.sum_range_succ]; linarith, hlb_m1⟩
  have hv_lb : ∀ n : ℕ, ((n : ℝ) + 1) / 2 ≤ v n := fun n ↦ (hv_diff_and_lb n).2
  have hz_lb : ∀ n : ℕ, ((n : ℝ) + 2) / 2 ≤ z n := fun n ↦ by
    rw [← hv_step_eq n]; have h1 := hv_lb (n + 1); push_cast at h1 ⊢; linarith
  have hzHat_ge_one : ∀ N : ℕ, 1 ≤
      (∑ n ∈ Finset.range (N + 1), lam n)⁻¹ * (∑ n ∈ Finset.range (N + 1), lam n * z n) := by
    intro N; have hΛ_pos : 0 < ∑ n ∈ Finset.range (N + 1), lam n := by linarith [hlam_sum_lb N]
    rw [← div_eq_inv_mul, one_le_div hΛ_pos]
    refine Finset.sum_le_sum fun n _ ↦ by
      nlinarith [hz_lb n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n), hlam_pos n]
  have hharmonic_pow : ∀ K : ℕ,
      (K : ℝ) / 4 ≤ ∑ n ∈ Finset.range (2 ^ K + 1), (1 / ((n : ℝ) + 2)) := by
    intro K; induction K with | zero => norm_num | succ K ih =>
      have hpow_le : 2 ^ K + 1 ≤ 2 ^ (K + 1) + 1 := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ K); omega
      let term : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      have hblock : (1 / 4 : ℝ) ≤ ∑ n ∈ Finset.Ico (2 ^ K + 1) (2 ^ (K + 1) + 1), term n := by
        have hterm : ∀ n ∈ Finset.Ico (2 ^ K + 1) (2 ^ (K + 1) + 1),
            1 / ((2 ^ (K + 2) : ℕ) : ℝ) ≤ term n := fun n hn ↦ by
          have hn_le : n ≤ 2 ^ (K + 1) := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hn).2
          have h2k : 2 ≤ 2 ^ (K + 1) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 K))
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (show n + 2 ≤ 2 ^ (K + 2) by rw [pow_succ]; omega))
        calc (1 / 4 : ℝ) = ((2 ^ K : ℕ) : ℝ) * (1 / ((2 ^ (K + 2) : ℕ) : ℝ)) := by
              push_cast; rw [pow_add]; field_simp; ring
          _ = ∑ _n ∈ Finset.Ico (2 ^ K + 1) (2 ^ (K + 1) + 1), (1 / ((2 ^ (K + 2) : ℕ) : ℝ)) := by
              simp [Finset.sum_const, Nat.card_Ico,
                show 2 ^ (K + 1) + 1 - (2 ^ K + 1) = 2 ^ K by rw [pow_succ]; omega]
          _ ≤ ∑ n ∈ Finset.Ico (2 ^ K + 1) (2 ^ (K + 1) + 1), term n := Finset.sum_le_sum hterm
      change (K + 1 : ℕ) / (4 : ℝ) ≤ ∑ n ∈ Finset.range (2 ^ (K + 1) + 1), term n
      rw [← Finset.sum_range_add_sum_Ico term hpow_le]; push_cast; linarith
  refine ⟨prob, lam, x, v, w, u, y, z, rfl, rfl, hlam_pos, ?_, rfl, rfl,
    fun n ↦ by cases n <;> rfl, fun n ↦ by cases n <;> rfl, fun n ↦ by cases n <;> rfl,
    fun n ↦ by cases n <;> rfl, fun n ↦ by cases n <;> rfl, hx_step_eq,
    hx_zero, hα_one, hv_lb, hzHat_ge_one, ?_, ?_⟩
  · dsimp only [prob, lam]; intro n; have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlt1 : 1 / (2 * ((n + 2 : ℝ) ^ 2)) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
    have hlt2 := one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by norm_num))
      ((Real.sqrt_lt' (by norm_num)).2 (by norm_num : (1 + 1 : ℝ) < 2 ^ 2))
    simp only [NNReal.coe_one, NNReal.coe_zero, max_eq_left zero_le_one, norm_zero, add_zero,
      mul_one]; linarith
  · intro M; obtain ⟨K, hK⟩ := exists_nat_gt (8 * max M 0); refine ⟨2 ^ K, ?_⟩
    set N := 2 ^ K; set Λ : ℝ := ∑ n ∈ Finset.range (N + 1), lam n
    set zHat := Λ⁻¹ * (∑ n ∈ Finset.range (N + 1), lam n * z n)
    have hgap_eq : (primalDualGap prob (Λ⁻¹ * (∑ n ∈ Finset.range (N + 1), lam n * y n), 0) -
        primalDualGap prob (0, zHat)).toReal = zHat := by
      have hz0 : TauCeti.fenchelConjugate (innerₗ ℝ) g₀ 0 = 0 :=
        hg₀_conj_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)
      have hzN : TauCeti.fenchelConjugate (innerₗ ℝ) g₀ zHat = 0 :=
        hg₀_conj_of_nonneg (le_trans zero_le_one (hzHat_ge_one N))
      simp only [hy_zero, mul_zero, Finset.sum_const_zero]
      rw [primalDualGap_eq_coe prob (by simp [prob, f₀]) (by simp [prob, hz0]),
        primalDualGap_eq_coe prob (by simp [prob, f₀]) (by simp [prob, hzN]),
        ← EReal.coe_sub, EReal.toReal_coe]; simp [prob, h₀, f₀, ℓ₀, hz0, hzN]
    have hnum_lb : (1 / 4 : ℝ) * ∑ n ∈ Finset.range (N + 1), (1 / ((n : ℝ) + 2)) ≤
        ∑ n ∈ Finset.range (N + 1), lam n * z n := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [show (1 / 4 : ℝ) * (1 / ((n : ℝ) + 2)) = lam n * (((n : ℝ) + 2) / 2) by
        dsimp only [lam]; field_simp [(by positivity : (0 : ℝ) < n + 2).ne']; ring]
      exact mul_le_mul_of_nonneg_left (hz_lb n) (hlam_pos n).le
    have hΛ_pos : 0 < Λ := by linarith [hlam_sum_lb N]
    have hzHat_big : (K : ℝ) / 8 ≤ zHat :=
      (show (K : ℝ) / 8 = (1 / 2 : ℝ)⁻¹ * ((K : ℝ) / 16) by norm_num; ring).trans_le
        ((mul_le_mul_of_nonneg_right (inv_anti₀ hΛ_pos (hlam_sum_ub N)) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by linarith [hharmonic_pow K]) (inv_nonneg.2 hΛ_pos.le)))
    dsimp only; rw [hgap_eq]; linarith [le_max_left M 0]
  · intro N; have hpos : 0 < ∑ n ∈ Finset.range (N + 1), lam n := by linarith [hlam_sum_lb N]
    rw [div_le_iff₀ hpos]; linarith [hlam_sum_lb N]

private noncomputable def remIter : ℕ → ℝ × ℝ :=
  Nat.rec (0, -2) fun n st ↦
    let xn := st.1; let xPrev := st.2
    let epsn : ℝ := if n = 0 then 1 else 0
    let α := inertialParam 1 epsn (WithLp.toLp 2 (xn, (0 : ℝ))) (WithLp.toLp 2 (xPrev, (0 : ℝ)))
    let wn := xn + α * (xn - xPrev)
    let yn := wn / 2
    (yn - (1 / 2 : ℝ) * (yn - wn), xn)

/-- **Counterexample to omitting the inertial remainder from `C` in eqs. `(4.6)`–`(4.7)`**:
on `H = ℝ`, `G = ℝ` with `f = 0`, `g = δ_{0}`, `h(x) = x^2 / 2`, `ℓ = 0`, `K = 0`, saddle point
`(0, 0)`, deterministic `P = dirac ()`, exact gradients (`C_grad = 0`), `θ = 1`, `λ_n = 1 / 2`,
`ε_0 = 1`, `ε_{n+1} = 0`, `x_{-1} = -2`, `x_0 = 0`, `v_{-1} = v_0 = 0`, and `ε = 1`, the
repaired `StochasticPrimalDual` iteration produces `w_0 = 1`, `y_0 = 1 / 2`, `z_0 = 0`, so at
`N = 0` and `(x, v) = (xStar, vStar) = (0, 0)`, literal eq. `(4.7)` with `C = C_grad = 0` fails
(`0 < 1 / 8`), whereas including the inertial remainder `C_err = 2` restores `1 / 8 ≤ 6`. -/
theorem errata_omitted_inertial_remainder_gap_unbounded :
    ∃ (prob : SaddlePointProblem ℝ ℝ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit))
      (alg : StochasticPrimalDual prob ℱ (Measure.dirac PUnit.unit)),
      prob.xStar = 0 ∧ prob.vStar = 0 ∧
      alg.x 0 = (fun _ ↦ 0) ∧ alg.v 0 = (fun _ ↦ 0) ∧
      (let μ : ℝ := max (prob.Lh : ℝ) (prob.Lℓ : ℝ)
        ∀ n, alg.lam n * (Real.sqrt (1 + 1) * (μ + ‖prob.K‖)) < 1) ∧
      (∀ n ω, alg.rH n ω = gradient prob.h (alg.w n ω) ∧
        alg.sH n ω = gradient prob.h (alg.y n ω) ∧
        alg.rL n ω = gradient prob.ℓ (alg.u n ω) ∧
        alg.sL n ω = gradient prob.ℓ (alg.z n ω)) ∧
      (let S : ℝ := ∑' n, alg.eps n; let T : ℝ := ∏' n, (1 + alg.eps n)
        let LHS : ℝ := ∫ ω, (primalDualGap prob (ergodicPrimalAvg alg 0 ω, prob.vStar) -
          primalDualGap prob (prob.xStar, ergodicDualAvg alg 0 ω)).toReal
          ∂(Measure.dirac PUnit.unit)
        ((1 / 2 : ℝ) * (1 + S * T) *
            (‖(0 : ℝ) - prob.xStar‖ ^ 2 + ‖(0 : ℝ) - prob.vStar‖ ^ 2 + 0)) /
            (∑ n ∈ Finset.range 1, alg.lam n) < LHS ∧
        LHS ≤ ((1 / 2 : ℝ) * (1 + S * T) * (‖(0 : ℝ) - prob.xStar‖ ^ 2 +
            ‖(0 : ℝ) - prob.vStar‖ ^ 2 + ∑' n, ((alg.eps n) ^ 2 + alg.eps n))) /
            (∑ n ∈ Finset.range 1, alg.lam n)) := by
  let prob : SaddlePointProblem ℝ ℝ :=
    { f := fun _ ↦ 0, g := VariationalAnalysis.charIndicator ({0} : Set ℝ)
      h := fun x ↦ x ^ 2 / 2, ℓ := fun _ ↦ 0, K := 0, Lh := 1, Lℓ := 0
      f_gamma0 := VariationalAnalysis.inGamma0_const_zero
      g_gamma0 := VariationalAnalysis.inGamma0_charIndicator_singleton_zero
      h_convex := half_sq_convex, h_diff := half_sq_diff
      h_grad_lip := by rw [half_sq_gradient]; exact LipschitzWith.id
      ℓ_convex := convexOn_const 0 convex_univ, ℓ_diff := differentiable_const 0
      ℓ_grad_lip := by rw [grad_const_zero]; exact LipschitzWith.const 0
      xStar := 0, vStar := 0
      saddle := fun x v ↦ by
        simp only [VariationalAnalysis.fenchelConjugate_charIndicator_singleton_zero,
          zero_apply, inner_zero_left, EReal.coe_zero, add_zero, sub_zero, zero_pow two_ne_zero,
          zero_div]
        exact ⟨le_rfl, EReal.coe_nonneg.2 (by positivity)⟩ }
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit) :=
    { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  let epsSeq : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  let xSeq : ℕ → ℝ := fun n ↦ (remIter n).1
  let wSeq : ℕ → ℝ := fun n ↦ xSeq n + inertialParam 1 (epsSeq n)
    (WithLp.toLp 2 (xSeq n, (0 : ℝ)))
    (WithLp.toLp 2 (if n = 0 then (-2 : ℝ) else xSeq (n - 1), (0 : ℝ))) *
    (xSeq n - (if n = 0 then (-2 : ℝ) else xSeq (n - 1)))
  let ySeq : ℕ → ℝ := fun n ↦ wSeq n / 2
  have hprev : ∀ n, (if n = 0 then (-2 : ℝ) else xSeq (n - 1)) = (remIter n).2 := fun n ↦ by
    cases n <;> rfl
  have hw_eq' : ∀ n, wSeq n = (remIter n).1 + inertialParam 1 (epsSeq n)
      (WithLp.toLp 2 ((remIter n).1, (0 : ℝ))) (WithLp.toLp 2 ((remIter n).2, (0 : ℝ))) *
      ((remIter n).1 - (remIter n).2) := fun n ↦ by dsimp only [wSeq, xSeq]; rw [hprev n]
  let alg : StochasticPrimalDual prob ℱ (Measure.dirac PUnit.unit) :=
    { θ := 1, θ_nonneg := zero_le_one, θ_le_one := le_rfl
      lam := fun _ ↦ 1 / 2, lam_pos := fun _ ↦ by norm_num
      eps := epsSeq, eps_nonneg := fun n ↦ by dsimp only [epsSeq]; split_ifs <;> norm_num
      eps_summable := ⟨1, hasSum_ite_eq 0 1⟩
      xNeg1 := fun _ ↦ -2, vNeg1 := fun _ ↦ 0
      x := fun n _ ↦ xSeq n, v := fun _ _ ↦ 0, w := fun n _ ↦ wSeq n, u := fun _ _ ↦ 0
      y := fun n _ ↦ ySeq n, z := fun _ _ ↦ 0
      rH := fun n _ ↦ wSeq n, sH := fun n _ ↦ ySeq n, rL := fun _ _ ↦ 0, sL := fun _ _ ↦ 0
      w_eq := fun n _ ↦ by dsimp only [wSeq]; simp only [ite_self]; rfl
      u_eq := fun n _ ↦ by simp
      y_eq := fun n _ ↦ by
        simp only [prob, map_zero, smul_eq_mul, mul_zero, sub_zero]
        rw [proximalOp_const_zero (lam := 1 / 2) (by norm_num)]
        dsimp only [ySeq]; ring
      z_eq := fun n _ ↦ by
        simp only [prob, zero_apply, smul_eq_mul, mul_zero, sub_zero, add_zero]
        exact (proximalOp_charIndicator_singleton_zero (lam := 1 / 2) (by norm_num) 0).symm
      v_succ_eq := fun n _ ↦ by simp [prob]
      x_succ_eq := fun n _ ↦ by
        simp only [prob, sub_self, map_zero, smul_eq_mul, mul_zero, sub_zero]
        change (remIter (n + 1)).1 = ySeq n - (1 / 2 : ℝ) * (ySeq n - wSeq n)
        dsimp only [ySeq]; rw [hw_eq' n]; rfl
      x_adapted := fun _ ↦ stronglyMeasurable_const
      v_adapted := fun _ ↦ stronglyMeasurable_const
      w_adapted := fun _ ↦ stronglyMeasurable_const
      u_adapted := fun _ ↦ stronglyMeasurable_const
      y_adapted := fun _ ↦ stronglyMeasurable_const
      z_adapted := fun _ ↦ stronglyMeasurable_const
      rH_adapted := fun _ ↦ stronglyMeasurable_const
      rL_adapted := fun _ ↦ stronglyMeasurable_const
      sH_measurable := fun _ ↦ measurable_const, sL_measurable := fun _ ↦ measurable_const
      x_memLp := fun _ ↦ memLp_const _, v_memLp := fun _ ↦ memLp_const _
      w_memLp := fun _ ↦ memLp_const _, u_memLp := fun _ ↦ memLp_const _
      y_memLp := fun _ ↦ memLp_const _, z_memLp := fun _ ↦ memLp_const _
      rH_memLp := fun _ ↦ memLp_const _, rL_memLp := fun _ ↦ memLp_const _
      sH_memLp := fun _ ↦ memLp_const _, sL_memLp := fun _ ↦ memLp_const _
      sH_unbiased := fun n ↦ by
        simp only [prob, half_sq_gradient, id_eq]
        exact EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_const (integrable_const _))
      sL_unbiased := fun n ↦ by
        simp only [prob, grad_const_zero, Pi.zero_apply]
        exact EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_const (integrable_const _)) }
  refine ⟨prob, ℱ, alg, rfl, rfl, rfl, rfl, fun _ ↦ ?_,
    fun n _ ↦ ⟨by simp [alg, prob, half_sq_gradient], by simp [alg, prob, half_sq_gradient],
      by simp [alg, prob], by simp [alg, prob]⟩, ?_⟩
  · simp only [alg, prob, NNReal.coe_one, NNReal.coe_zero, max_eq_left zero_le_one, norm_zero,
      add_zero, mul_one]
    have hsq : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  · have hα0 : inertialParam 1 (epsSeq 0) (WithLp.toLp 2 (xSeq 0, (0 : ℝ)))
        (WithLp.toLp 2 (-2, (0 : ℝ))) = 1 / 2 := by
      have hne : WithLp.toLp 2 (xSeq 0, (0 : ℝ)) ≠ WithLp.toLp 2 (-2, (0 : ℝ)) := by
        intro heq; have h1 := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ p.ofLp.1) heq
        change (0 : ℝ) = -2 at h1; norm_num at h1
      have hnorm : ‖WithLp.toLp 2 (xSeq 0, (0 : ℝ)) - WithLp.toLp 2 (-2, (0 : ℝ))‖ = 2 := by
        have hsq : ‖WithLp.toLp 2 (xSeq 0, (0 : ℝ)) - WithLp.toLp 2 (-2, (0 : ℝ))‖ ^ 2 = 4 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          change (0 - (-2 : ℝ)) ^ 2 + (0 - 0 : ℝ) ^ 2 = 4
          norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 (xSeq 0, (0 : ℝ)) - WithLp.toLp 2 (-2, (0 : ℝ)))]
      rw [inertialParam_of_ne 1 (epsSeq 0) hne, hnorm]
      norm_num [epsSeq]
    have hy0 : ergodicPrimalAvg alg 0 PUnit.unit = 1 / 2 := by
      rw [ergodicPrimalAvg_zero]
      dsimp only [alg, ySeq, wSeq]; simp only [↓reduceIte]
      rw [hα0, show xSeq 0 = 0 from rfl]; norm_num
    have hz0 : ergodicDualAvg alg 0 PUnit.unit = 0 := by
      rw [ergodicDualAvg_zero]
    have hLHS : ∫ ω, (primalDualGap prob (ergodicPrimalAvg alg 0 ω, prob.vStar) -
        primalDualGap prob (prob.xStar, ergodicDualAvg alg 0 ω)).toReal
        ∂(Measure.dirac PUnit.unit) = 1 / 8 := by
      rw [integral_dirac _ PUnit.unit, hy0, hz0, primalDualGap_mk, primalDualGap_mk]
      simp only [prob, VariationalAnalysis.fenchelConjugate_charIndicator_singleton_zero,
        zero_apply, inner_zero_left, EReal.coe_zero, add_zero, sub_zero, zero_pow two_ne_zero,
        zero_div]
      norm_num
    have hS : ∑' n, alg.eps n = 1 := tsum_ite_eq 0 1
    have hT : ∏' n, (1 + alg.eps n) = 2 := by
      have heq : (fun n ↦ 1 + alg.eps n) = fun n ↦ if n = 0 then (2 : ℝ) else 1 :=
        funext fun n ↦ by dsimp only [alg, epsSeq]; split_ifs <;> norm_num
      rw [heq]; exact tprod_ite_eq 0 (fun _ ↦ (2 : ℝ))
    have hCerr : ∑' n, ((alg.eps n) ^ 2 + alg.eps n) = 2 := by
      have heq : (fun n : ℕ ↦ (alg.eps n) ^ 2 + alg.eps n) = fun n ↦ if n = 0 then (2 : ℝ) else 0 :=
        funext fun n ↦ by dsimp only [alg, epsSeq]; split_ifs <;> norm_num
      rw [heq]; exact tsum_ite_eq 0 2
    rw [hLHS, hS, hT, hCerr]
    simp only [prob, alg, Finset.range_one, Finset.sum_singleton, sub_self, norm_zero,
      zero_pow two_ne_zero]
    norm_num

private noncomputable def arbIter : ℕ → (ℝ × ℝ) × (ℝ × ℝ) :=
  Nat.rec ((1000, 0), (1000, 0)) fun n st ↦
    let xn := st.1.1; let vn := st.1.2; let xPrev := st.2.1; let vPrev := st.2.2
    let lam0 : ℝ := 9999 / 10000
    let epsn : ℝ := if n = 2 then 1 else 0
    let α := inertialParam 1 epsn (WithLp.toLp 2 (xn, vn)) (WithLp.toLp 2 (xPrev, vPrev))
    let wn := xn + α * (xn - xPrev); let un := vn + α * (vn - vPrev)
    let yn := wn - lam0 * un; let zn := un + lam0 * wn
    ((yn - lam0 * (zn - un), zn + lam0 * (yn - wn)), (xn, vn))

private lemma div_bounds_of_neg {x d : ℝ} (hd_lo : 1413 < d) (hd_hi : d < 1415)
    (hx_lo : -1003.23 < x) (hx_hi : x < -997.575) :
    -0.71 < x / d ∧ x / d < -0.705 := by
  have hd_pos : 0 < d := by linarith
  rw [lt_div_iff₀ hd_pos, div_lt_iff₀ hd_pos]
  exact ⟨by linarith, by linarith⟩

private lemma arb_step34_bounds {w2 u2 : ℝ} (hw2_hi : w2 < -1000.5) (hu2_hi : u2 < -0.3) :
    let lam0 : ℝ := 9999 / 10000
    (1 - lam0 ^ 2) * u2 + lam0 * w2 < 0 ∧
      1000.28 < ((1 - lam0 ^ 2) ^ 2 - lam0 ^ 2) * w2 - 2 * lam0 * (1 - lam0 ^ 2) * u2 := by
  intro lam0
  have hc0_pos : 0 < 1 - lam0 ^ 2 := by norm_num [lam0]
  have hlam_pos : 0 < lam0 := by norm_num [lam0]
  have hv3 : (1 - lam0 ^ 2) * u2 + lam0 * w2 < 0 := by
    have h1 : (1 - lam0 ^ 2) * u2 < 0 := mul_neg_of_pos_of_neg hc0_pos (by linarith)
    have h2 : lam0 * w2 < 0 := mul_neg_of_pos_of_neg hlam_pos (by linarith)
    linarith
  have hc1 : ((1 - lam0 ^ 2) ^ 2 - lam0 ^ 2) < -0.99979 := by norm_num [lam0]
  have hc2 : 0 < 2 * lam0 * (1 - lam0 ^ 2) := by norm_num [lam0]
  have hprod1 : 1000.28 < ((1 - lam0 ^ 2) ^ 2 - lam0 ^ 2) * w2 := by
    have hpos1 : (0.99979 : ℝ) < -((1 - lam0 ^ 2) ^ 2 - lam0 ^ 2) := by linarith
    have hpos2 : (1000.5 : ℝ) < -w2 := by linarith
    have hm := mul_lt_mul' hpos1.le hpos2 (by norm_num) (by norm_num)
    have hnum : (1000.28 : ℝ) < 0.99979 * 1000.5 := by norm_num
    have hid : -((1 - lam0 ^ 2) ^ 2 - lam0 ^ 2) * (-w2) =
        ((1 - lam0 ^ 2) ^ 2 - lam0 ^ 2) * w2 := by ring
    linarith
  have hprod2 : 2 * lam0 * (1 - lam0 ^ 2) * u2 < 0 := mul_neg_of_pos_of_neg hc2 (by linarith)
  exact ⟨hv3, by linarith⟩

/-- **Counterexample to Theorem 4.3 `(4.7)` at general `(x, v)` without `hgap_nn`**: on `H = ℝ`,
`G = ℝ` with `f = 0`, `g = δ_{0}`, `h = 0`, `ℓ = 0`, `K = id` (`μ + ‖K‖ = 1`), saddle point
`(0, 0)`, deterministic `P = dirac ()`, exact gradients (`C_grad = 0`), `θ = 1`, `λ_n = 9999/10000`,
`ε_2 = 1` (`ε_n = 0` for `n ≠ 2`, so `S = 1`, `T = 2`, `C_err = 2`), `x_{-1} = x_0 = 1000`,
`v_{-1} = v_0 = 0`, target `(x, v) = (1000, 0)` (so `‖(x_0, v_0) - (x, v)‖ = 0`), and `N = 3`,
the repaired `StochasticPrimalDual` iteration produces a strictly larger ergodic gap than the
`(4.7)` upper bound (`240 < LHS` while `RHS < 1`), violating `(4.7)` when `hgap_nn` is omitted. -/
theorem errata_arbitrary_point_gap_unbounded :
    ∃ (prob : SaddlePointProblem ℝ ℝ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit))
      (alg : StochasticPrimalDual prob ℱ (Measure.dirac PUnit.unit)),
      prob.xStar = 0 ∧ prob.vStar = 0 ∧
      alg.x 0 = (fun _ ↦ 1000) ∧ alg.v 0 = (fun _ ↦ 0) ∧
      (let μ : ℝ := max (prob.Lh : ℝ) (prob.Lℓ : ℝ)
        ∀ n, alg.lam n * (Real.sqrt (1 + 1 / 100000) * (μ + ‖prob.K‖)) < 1) ∧
      (∀ n ω, alg.rH n ω = gradient prob.h (alg.w n ω) ∧
        alg.sH n ω = gradient prob.h (alg.y n ω) ∧
        alg.rL n ω = gradient prob.ℓ (alg.u n ω) ∧
        alg.sL n ω = gradient prob.ℓ (alg.z n ω)) ∧
      (let S : ℝ := ∑' n, alg.eps n; let T : ℝ := ∏' n, (1 + alg.eps n)
        let C_err : ℝ := ∑' n, ((alg.eps n) ^ 2 + alg.eps n)
        ((1 / 2 : ℝ) * (1 + S * T) * (‖(1000 : ℝ) - 1000‖ ^ 2 + ‖(0 : ℝ) - 0‖ ^ 2 + C_err)) /
            (∑ n ∈ Finset.range 4, alg.lam n) <
          ∫ ω, (primalDualGap prob (ergodicPrimalAvg alg 3 ω, (0 : ℝ)) -
            primalDualGap prob ((1000 : ℝ), ergodicDualAvg alg 3 ω)).toReal
            ∂(Measure.dirac PUnit.unit)) := by
  let prob : SaddlePointProblem ℝ ℝ :=
    { f := fun _ ↦ 0, g := VariationalAnalysis.charIndicator ({0} : Set ℝ)
      h := fun _ ↦ 0, ℓ := fun _ ↦ 0, K := ContinuousLinearMap.id ℝ ℝ, Lh := 0, Lℓ := 0
      f_gamma0 := VariationalAnalysis.inGamma0_const_zero
      g_gamma0 := VariationalAnalysis.inGamma0_charIndicator_singleton_zero
      h_convex := convexOn_const 0 convex_univ, h_diff := differentiable_const 0
      h_grad_lip := by rw [grad_const_zero]; exact LipschitzWith.const 0
      ℓ_convex := convexOn_const 0 convex_univ, ℓ_diff := differentiable_const 0
      ℓ_grad_lip := by rw [grad_const_zero]; exact LipschitzWith.const 0
      xStar := 0, vStar := 0
      saddle := fun x v ↦ by
        rw [VariationalAnalysis.fenchelConjugate_charIndicator_singleton_zero]
        simp }
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit) :=
    { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  let lam0 : ℝ := 9999 / 10000
  have hlam0_pos : 0 < lam0 := by norm_num [lam0]
  let epsSeq : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
  let xSeq : ℕ → ℝ := fun n ↦ (arbIter n).1.1
  let vSeq : ℕ → ℝ := fun n ↦ (arbIter n).1.2
  let αSeq : ℕ → ℝ := fun n ↦ inertialParam 1 (epsSeq n)
    (WithLp.toLp 2 (xSeq n, vSeq n))
    (WithLp.toLp 2 (if n = 0 then (1000 : ℝ) else xSeq (n - 1),
      if n = 0 then (0 : ℝ) else vSeq (n - 1)))
  let wSeq : ℕ → ℝ := fun n ↦
    xSeq n + αSeq n * (xSeq n - (if n = 0 then (1000 : ℝ) else xSeq (n - 1)))
  let uSeq : ℕ → ℝ := fun n ↦
    vSeq n + αSeq n * (vSeq n - (if n = 0 then (0 : ℝ) else vSeq (n - 1)))
  let ySeq : ℕ → ℝ := fun n ↦ wSeq n - lam0 * uSeq n
  let zSeq : ℕ → ℝ := fun n ↦ uSeq n + lam0 * wSeq n
  have hprev : ∀ n, (if n = 0 then (1000 : ℝ) else xSeq (n - 1)) = (arbIter n).2.1 ∧
      (if n = 0 then (0 : ℝ) else vSeq (n - 1)) = (arbIter n).2.2 := fun n ↦ by
    cases n <;> exact ⟨rfl, rfl⟩
  have hα_eq : ∀ n, αSeq n = inertialParam 1 (epsSeq n)
      (WithLp.toLp 2 ((arbIter n).1.1, (arbIter n).1.2))
      (WithLp.toLp 2 ((arbIter n).2.1, (arbIter n).2.2)) := fun n ↦ by
    dsimp only [αSeq, xSeq, vSeq]; rw [(hprev n).1, (hprev n).2]
  have hw_eq' : ∀ n, wSeq n = (arbIter n).1.1 + inertialParam 1 (epsSeq n)
      (WithLp.toLp 2 ((arbIter n).1.1, (arbIter n).1.2))
      (WithLp.toLp 2 ((arbIter n).2.1, (arbIter n).2.2)) *
      ((arbIter n).1.1 - (arbIter n).2.1) := fun n ↦ by
    dsimp only [wSeq]; rw [hα_eq n, (hprev n).1]
  have hu_eq' : ∀ n, uSeq n = (arbIter n).1.2 + inertialParam 1 (epsSeq n)
      (WithLp.toLp 2 ((arbIter n).1.1, (arbIter n).1.2))
      (WithLp.toLp 2 ((arbIter n).2.1, (arbIter n).2.2)) *
      ((arbIter n).1.2 - (arbIter n).2.2) := fun n ↦ by
    dsimp only [uSeq]; rw [hα_eq n, (hprev n).2]
  let alg : StochasticPrimalDual prob ℱ (Measure.dirac PUnit.unit) :=
    { θ := 1, θ_nonneg := zero_le_one, θ_le_one := le_rfl
      lam := fun _ ↦ lam0, lam_pos := fun _ ↦ hlam0_pos
      eps := epsSeq, eps_nonneg := fun n ↦ by dsimp only [epsSeq]; split_ifs <;> norm_num
      eps_summable := ⟨1, hasSum_ite_eq 2 1⟩
      xNeg1 := fun _ ↦ 1000, vNeg1 := fun _ ↦ 0
      x := fun n _ ↦ xSeq n, v := fun n _ ↦ vSeq n
      w := fun n _ ↦ wSeq n, u := fun n _ ↦ uSeq n
      y := fun n _ ↦ ySeq n, z := fun n _ ↦ zSeq n
      rH := fun _ _ ↦ 0, sH := fun _ _ ↦ 0, rL := fun _ _ ↦ 0, sL := fun _ _ ↦ 0
      w_eq := fun n _ ↦ rfl, u_eq := fun n _ ↦ rfl
      y_eq := fun n _ ↦ by
        simp only [prob, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul,
          mul_zero, sub_zero]
        exact (proximalOp_const_zero hlam0_pos _).symm
      z_eq := fun n _ ↦ by
        simp only [prob, ContinuousLinearMap.id_apply, smul_eq_mul, mul_zero, sub_zero]
        exact (proximalOp_charIndicator_singleton_zero hlam0_pos _).symm
      v_succ_eq := fun n _ ↦ by
        simp only [prob, ContinuousLinearMap.id_apply, smul_eq_mul, sub_self, mul_zero, sub_zero]
        change (arbIter (n + 1)).1.2 = zSeq n + lam0 * (ySeq n - wSeq n)
        dsimp only [zSeq, ySeq]; rw [hw_eq' n, hu_eq' n]; rfl
      x_succ_eq := fun n _ ↦ by
        simp only [prob, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul,
          sub_self, mul_zero, sub_zero]
        change (arbIter (n + 1)).1.1 = ySeq n - lam0 * (zSeq n - uSeq n)
        dsimp only [ySeq, zSeq]; rw [hw_eq' n, hu_eq' n]; rfl
      x_adapted := fun _ ↦ stronglyMeasurable_const, v_adapted := fun _ ↦ stronglyMeasurable_const
      w_adapted := fun _ ↦ stronglyMeasurable_const, u_adapted := fun _ ↦ stronglyMeasurable_const
      y_adapted := fun _ ↦ stronglyMeasurable_const, z_adapted := fun _ ↦ stronglyMeasurable_const
      rH_adapted := fun _ ↦ stronglyMeasurable_const, rL_adapted := fun _ ↦ stronglyMeasurable_const
      sH_measurable := fun _ ↦ measurable_const, sL_measurable := fun _ ↦ measurable_const
      x_memLp := fun _ ↦ memLp_const _, v_memLp := fun _ ↦ memLp_const _
      w_memLp := fun _ ↦ memLp_const _, u_memLp := fun _ ↦ memLp_const _
      y_memLp := fun _ ↦ memLp_const _, z_memLp := fun _ ↦ memLp_const _
      rH_memLp := fun _ ↦ memLp_const _, rL_memLp := fun _ ↦ memLp_const _
      sH_memLp := fun _ ↦ memLp_const _, sL_memLp := fun _ ↦ memLp_const _
      sH_unbiased := fun n ↦ by
        simp only [prob, grad_const_zero, Pi.zero_apply]
        exact EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_const (integrable_const _))
      sL_unbiased := fun n ↦ by
        simp only [prob, grad_const_zero, Pi.zero_apply]
        exact EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_const (integrable_const _)) }
  refine ⟨prob, ℱ, alg, rfl, rfl, rfl, rfl, fun _ ↦ ?_,
    fun _ _ ↦ ⟨by simp [alg, prob], by simp [alg, prob], by simp [alg, prob], by simp [alg, prob]⟩,
    ?_⟩
  · have hK : ‖prob.K‖ = 1 := by simp [prob]
    simp only [alg, prob, NNReal.coe_zero, max_self, hK, zero_add, mul_one]
    have hsqrt_lt : Real.sqrt (1 + 1 / 100000) < 10000 / 9999 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    nlinarith
  · have hα0 : αSeq 0 = 1 := by
      have heq : WithLp.toLp 2 (xSeq 0, vSeq 0) = WithLp.toLp 2 ((1000 : ℝ), (0 : ℝ)) := rfl
      dsimp only [αSeq]; simp only [↓reduceIte]; rw [heq, inertialParam_self]
    have hw0 : wSeq 0 = 1000 := by
      dsimp only [wSeq]; rw [hα0]; dsimp only [xSeq]; simp only [↓reduceIte]; norm_num [arbIter]
    have hu0 : uSeq 0 = 0 := by
      dsimp only [uSeq]; rw [hα0]; dsimp only [vSeq]; simp only [↓reduceIte]; norm_num [arbIter]
    have hx_step : ∀ n, xSeq (n + 1) = ySeq n - lam0 * (zSeq n - uSeq n) := fun n ↦ by
      have h := alg.x_succ_eq n PUnit.unit
      simp only [alg, prob, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        smul_eq_mul, sub_self, mul_zero, sub_zero] at h
      exact h
    have hv_step : ∀ n, vSeq (n + 1) = zSeq n + lam0 * (ySeq n - wSeq n) := fun n ↦ by
      have h := alg.v_succ_eq n PUnit.unit
      simp only [alg, prob, ContinuousLinearMap.id_apply, smul_eq_mul, sub_self, mul_zero,
        sub_zero] at h
      exact h
    have hx1 : xSeq 1 = 1000 * (1 - lam0 ^ 2) := by
      rw [hx_step 0]; dsimp only [ySeq, zSeq]; rw [hw0, hu0]; ring
    have hv1 : vSeq 1 = 1000 * lam0 := by
      rw [hv_step 0]; dsimp only [ySeq, zSeq]; rw [hw0, hu0]; ring
    have hα1 : αSeq 1 = 0 := by
      have hne : WithLp.toLp 2 (xSeq 1, vSeq 1) ≠ WithLp.toLp 2 (xSeq 0, vSeq 0) := by
        intro heq; have h2 := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ p.ofLp.2) heq
        change vSeq 1 = vSeq 0 at h2; rw [hv1, show vSeq 0 = 0 from rfl] at h2
        norm_num [lam0] at h2
      dsimp only [αSeq]; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
      rw [inertialParam_of_ne 1 (epsSeq 1) hne]
      simp only [epsSeq, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_div]
      exact min_eq_left zero_le_one
    have hw1 : wSeq 1 = xSeq 1 := by simp [wSeq, hα1]
    have hu1 : uSeq 1 = vSeq 1 := by simp [uSeq, hα1]
    have hx2 : xSeq 2 = 1000 * ((1 - lam0 ^ 2) ^ 2 - lam0 ^ 2) := by
      rw [hx_step 1]; dsimp only [ySeq, zSeq]; rw [hw1, hu1, hx1, hv1]; ring
    have hv2 : vSeq 2 = 2000 * lam0 * (1 - lam0 ^ 2) := by
      rw [hv_step 1]; dsimp only [ySeq, zSeq]; rw [hw1, hu1, hx1, hv1]; ring
    set dx : ℝ := xSeq 2 - xSeq 1; set dv : ℝ := vSeq 2 - vSeq 1
    set d2 : ℝ := ‖WithLp.toLp 2 (xSeq 2, vSeq 2) - WithLp.toLp 2 (xSeq 1, vSeq 1)‖
    have hdx_bounds : -1000.1 < dx ∧ dx < -999.9 := by
      dsimp only [dx]; rw [hx2, hx1]; norm_num [lam0]
    have hdv_bounds : -999.6 < dv ∧ dv < -999.4 := by
      dsimp only [dv]; rw [hv2, hv1]; norm_num [lam0]
    have hd2_sq : d2 ^ 2 = dx ^ 2 + dv ^ 2 := by
      have hsub : WithLp.toLp 2 (xSeq 2, vSeq 2) - WithLp.toLp 2 (xSeq 1, vSeq 1) =
          WithLp.toLp 2 (dx, dv) := rfl
      dsimp only [d2]; rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]; rfl
    have hd2_bounds : 1413 < d2 ∧ d2 < 1415 := by
      have hlo : (1413 : ℝ) ^ 2 < d2 ^ 2 := by rw [hd2_sq]; nlinarith [hdx_bounds.2, hdv_bounds.2]
      have hhi : d2 ^ 2 < (1415 : ℝ) ^ 2 := by rw [hd2_sq]; nlinarith [hdx_bounds.1, hdv_bounds.1]
      exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlo,
        lt_of_pow_lt_pow_left₀ 2 (by norm_num) hhi⟩
    have hα2 : αSeq 2 = 1 / d2 := by
      have hne : WithLp.toLp 2 (xSeq 2, vSeq 2) ≠ WithLp.toLp 2 (xSeq 1, vSeq 1) := by
        intro heq; have h1 : d2 = 0 := by dsimp only [d2]; rw [heq, sub_self, norm_zero]
        linarith [hd2_bounds.1]
      have hlt : 1 / d2 ≤ 1 :=
        (div_le_one (by linarith [hd2_bounds.1])).2 (by linarith [hd2_bounds.1])
      dsimp only [αSeq]; simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [show (2 - 1 : ℕ) = 1 from rfl, inertialParam_of_ne 1 (epsSeq 2) hne]
      dsimp only [epsSeq, d2]; simp only [↓reduceIte]; exact min_eq_left hlt
    have hw2 : wSeq 2 = xSeq 2 + dx / d2 := by
      dsimp only [wSeq]; rw [hα2]; simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [show (2 - 1 : ℕ) = 1 from rfl]; dsimp only [dx]; ring
    have hu2 : uSeq 2 = vSeq 2 + dv / d2 := by
      dsimp only [uSeq]; rw [hα2]; simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [show (2 - 1 : ℕ) = 1 from rfl]; dsimp only [dv]; ring
    have hdx_d2 : -0.71 < dx / d2 ∧ dx / d2 < -0.705 :=
      div_bounds_of_neg hd2_bounds.1 hd2_bounds.2 (by linarith [hdx_bounds.1])
        (by linarith [hdx_bounds.2])
    have hdv_d2 : -0.71 < dv / d2 ∧ dv / d2 < -0.705 :=
      div_bounds_of_neg hd2_bounds.1 hd2_bounds.2 (by linarith [hdv_bounds.1])
        (by linarith [hdv_bounds.2])
    have hx3 : xSeq 3 = (1 - lam0 ^ 2) * wSeq 2 - lam0 * uSeq 2 := by
      rw [hx_step 2]; dsimp only [ySeq, zSeq]; ring
    have hv3 : vSeq 3 = (1 - lam0 ^ 2) * uSeq 2 + lam0 * wSeq 2 := by
      rw [hv_step 2]; dsimp only [ySeq, zSeq]; ring
    have hx2_hi : xSeq 2 < -999.799 := by rw [hx2]; norm_num [lam0]
    have hv2_hi : vSeq 2 < 0.4 := by rw [hv2]; norm_num [lam0]
    have hw2_hi : wSeq 2 < -1000.5 := by rw [hw2]; linarith [hx2_hi, hdx_d2.2]
    have hu2_hi : uSeq 2 < -0.3 := by rw [hu2]; linarith [hv2_hi, hdv_d2.2]
    have h34 := arb_step34_bounds hw2_hi hu2_hi
    have hv3_neg : vSeq 3 < 0 := by rw [hv3]; exact h34.1
    have hv2_pos : 0 < vSeq 2 := by rw [hv2]; norm_num [lam0]
    have hα3 : αSeq 3 = 0 := by
      have hne : WithLp.toLp 2 (xSeq 3, vSeq 3) ≠ WithLp.toLp 2 (xSeq 2, vSeq 2) := by
        intro heq; have h2 := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ p.ofLp.2) heq
        change vSeq 3 = vSeq 2 at h2; linarith
      dsimp only [αSeq]; simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [show (3 - 1 : ℕ) = 2 from rfl, inertialParam_of_ne 1 (epsSeq 3) hne]
      simp only [epsSeq, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_div]
      exact min_eq_left zero_le_one
    have hw3 : wSeq 3 = xSeq 3 := by simp [wSeq, hα3]
    have hu3 : uSeq 3 = vSeq 3 := by simp [uSeq, hα3]
    have hx4 : xSeq 4 = ((1 - lam0 ^ 2) ^ 2 - lam0 ^ 2) * wSeq 2 -
        2 * lam0 * (1 - lam0 ^ 2) * uSeq 2 := by
      rw [hx_step 3]; dsimp only [ySeq, zSeq]; rw [hw3, hu3, hx3, hv3]; ring
    have hx4_lb : 1000.28 < xSeq 4 := by rw [hx4]; exact h34.2
    have hstep_tel : ∀ n, lam0 * zSeq n = wSeq n - xSeq (n + 1) := fun n ↦ by
      have h := hx_step n; dsimp only [ySeq] at h; linarith
    have hsum_z : ∑ n ∈ Finset.range 4, lam0 * zSeq n =
        (xSeq 0 - xSeq 4) + (wSeq 2 - xSeq 2) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hstep_tel,
        hw0, hw1, hw3, show xSeq 0 = 1000 from rfl]; ring
    have hS : ∑' n, alg.eps n = 1 := tsum_ite_eq 2 1
    have hT : ∏' n, (1 + alg.eps n) = 2 := by
      have heq : (fun n ↦ 1 + alg.eps n) = fun n ↦ if n = 2 then (2 : ℝ) else 1 :=
        funext fun n ↦ by dsimp only [alg, epsSeq]; split_ifs <;> norm_num
      rw [heq]; exact tprod_ite_eq 2 (fun _ ↦ (2 : ℝ))
    have hCerr : ∑' n, ((alg.eps n) ^ 2 + alg.eps n) = 2 := by
      have heq : (fun n : ℕ ↦ (alg.eps n) ^ 2 + alg.eps n) = fun n ↦ if n = 2 then (2 : ℝ) else 0 :=
        funext fun n ↦ by dsimp only [alg, epsSeq]; split_ifs <;> norm_num
      rw [heq]; exact tsum_ite_eq 2 2
    have hΛ : ∑ n ∈ Finset.range 4, alg.lam n = 4 * lam0 := by
      simp only [alg, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
    have hgap_val : ∫ ω, (primalDualGap prob (ergodicPrimalAvg alg 3 ω, (0 : ℝ)) -
        primalDualGap prob ((1000 : ℝ), ergodicDualAvg alg 3 ω)).toReal
        ∂(Measure.dirac PUnit.unit) =
        -(1000 / (4 * lam0)) * ∑ n ∈ Finset.range 4, lam0 * zSeq n := by
      rw [integral_dirac _ PUnit.unit]
      have hz_eq : ergodicDualAvg alg 3 PUnit.unit =
          (4 * lam0)⁻¹ * ∑ n ∈ Finset.range 4, lam0 * zSeq n := by
        rw [ergodicDualAvg_def]; simp only [hΛ, smul_eq_mul, alg]
      have hg_zero : ∀ z : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) prob.g z = (0 : EReal) :=
        fun z ↦ congrFun VariationalAnalysis.fenchelConjugate_charIndicator_singleton_zero z
      rw [primalDualGap_eq_coe prob (by simp [prob]) (by simp [hg_zero]),
        primalDualGap_eq_coe prob (by simp [prob]) (by simp [hg_zero]),
        ← EReal.coe_sub, EReal.toReal_coe]
      simp only [prob, ContinuousLinearMap.id_apply, hg_zero, EReal.toReal_zero,
        add_zero, sub_zero, hz_eq, RCLike.inner_apply, conj_trivial]
      ring
    rw [hS, hT, hCerr, hΛ, hgap_val, hsum_z, show xSeq 0 = 1000 from rfl, hw2]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    have hLHS_lb : 240 < -(1000 / (4 * lam0)) *
        ((1000 - xSeq 4) + (xSeq 2 + dx / d2 - xSeq 2)) := by
      have hlam4_pos : 0 < 4 * lam0 := by norm_num [lam0]
      have hnum_lb : 0.985 < (xSeq 4 - 1000) - dx / d2 := by linarith [hx4_lb, hdx_d2.2]
      have hid : -(1000 / (4 * lam0)) * ((1000 - xSeq 4) + (xSeq 2 + dx / d2 - xSeq 2)) =
          1000 * ((xSeq 4 - 1000) - dx / d2) / (4 * lam0) := by ring
      rw [hid, lt_div_iff₀ hlam4_pos]; norm_num [lam0] at hnum_lb ⊢; linarith
    have hRHS_ub : (1 / 2 : ℝ) * (1 + 1 * 2) * 2 / (4 * lam0) < 1 := by norm_num [lam0]
    linarith

end ErrataCounterexamples

end Papers.arxiv_2202_09759
