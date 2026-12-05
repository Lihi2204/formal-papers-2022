module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.TechnicalLemmas

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# **Lemma 4.7** (`Lemma_uniform_poten`) and Deterministic $\mathcal{C}^s(\Omega)$ Stability

Formalization of **Lemma 4.7** (, `sinkhornFINAL.tex:767–815`) and the
deterministic one-sample and two-sample optimal potential stability inequalities
`\eqref{solve_inequation}` and `\eqref{bound_for_fnn}` (`sinkhornFINAL.tex:822–908`) of
`arXiv:2204.09105v1`.

## Main declarations

- `Papers.arxiv_2204_09105.marginal_L2_sum_ge_sup_sq`,
  `Papers.arxiv_2204_09105.marginal_L2_sum_ge_sup_sq_diam_ge_one`: **Lemma 4.7**.
- `Papers.arxiv_2204_09105.zeroMean_holderSmoothNorm_diff_le`: deterministic one-sample stability
  bound `\eqref{solve_inequation}`.
- `Papers.arxiv_2204_09105.zeroMean_holderSmoothNorm_diff_twoSample_le`: deterministic two-sample
  stability bound `\eqref{bound_for_fnn}`.

## Source correspondence

-  (`sinkhornFINAL.tex:767–815`):
  `marginal_L2_sum_ge_sup_sq`, `marginal_L2_sum_ge_sup_sq_diam_ge_one`.
- `\eqref{solve_inequation}` & `\eqref{bound_for_fnn}` (`sinkhornFINAL.tex:822–908`):
  `zeroMean_holderSmoothNorm_diff_le`, `zeroMean_holderSmoothNorm_diff_twoSample_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

private lemma exp_min_mul_abs_le_abs_exp_sub_exp (a b : ℝ) :
    Real.exp (min a b) * |a - b| ≤ |Real.exp a - Real.exp b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [min_comm, abs_sub_comm a, abs_sub_comm (Real.exp a)]
    exact this b a (le_of_not_ge hab)
  rw [min_eq_left hab, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 hab),
    abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab))]
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_nonneg a)
  have hexp_can : Real.exp a * Real.exp (b - a) = Real.exp b := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add, mul_one, hexp_can] at h1
  linarith

private lemma abs_exp_sub_exp_le_exp_max_mul_abs (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [max_comm, abs_sub_comm a, abs_sub_comm (Real.exp a)]
    exact this b a (le_of_not_ge hab)
  rw [max_eq_right hab, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 hab),
    abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab))]
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(b - a))) (Real.exp_nonneg b)
  have hexp_can : Real.exp (-(b - a)) * Real.exp b = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  rw [add_mul, one_mul, hexp_can] at h1
  linarith

/-! ### 1. **Lemma 4.7** (`Lemma_uniform_poten`) -/

private lemma exp_single_potential_smoothNorm_le {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsZeroMeanOptimalPotentialPair P Q f g →
      ∀ y ∈ Ω,
        holderSmoothNorm s Ω (fun x ↦ Real.exp (f x - ‖x - y‖ ^ 2 / 2)) ≤
          c_ds * Real.exp (Metric.diam Ω ^ 2 / 2) * (1 + Metric.diam Ω) ^ s := by
  let E := EuclideanSpace ℝ (Fin d)
  choose C_ord hC_pos hreg_ord using fun α : Fin d → ℕ ↦ compact_potential_regularity (d := d) α
  let S_idx := Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)
  let C_max : ℝ := 1 + ∑ α ∈ S_idx, C_ord α
  have hC_ge1 : 1 ≤ C_max := le_add_of_nonneg_right (Finset.sum_nonneg fun α _ ↦ (hC_pos α).le)
  let M_ψ : ℝ := (d : ℝ) ^ s * (2 * C_max) + 2
  have hM_ge1 : 1 ≤ M_ψ := by
    dsimp only [M_ψ]
    linarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg d) s) (by linarith : (0 : ℝ) ≤ 2 * C_max)]
  let M_exp : ℝ := (s.factorial : ℝ) * M_ψ ^ s
  let N_tot : ℝ := ∑ k ∈ Finset.range (s + 1),
    (((Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
      (fun α : Fin d → ℕ ↦ ∑ i, α i = k)).card : ℝ)
  refine ⟨(1 + N_tot) * M_exp + 1, by
    have : 0 ≤ N_tot := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have : 0 < M_exp := by dsimp only [M_exp]; positivity
    positivity, fun {Ω} hΩ {P Q} _ _ hPΩ hQΩ {f g} hfg y hy ↦ ?_⟩
  let D := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have h1D_nn : 0 ≤ 1 + D := by linarith
  have hΩ_ne : Ω.Nonempty := ⟨y, hy⟩
  obtain ⟨_, hf_c, -, -⟩ := hreg_ord 0 hΩ hPΩ hQΩ hfg.1
  obtain ⟨hf_sup, _⟩ := zeroMean_potential_sup_le hΩ hPΩ hQΩ hfg
  let ψ : E → ℝ := fun x ↦ f x - ‖x - y‖ ^ 2 / 2
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hf_c.sub (((contDiff_norm_sq ℝ).div_const 2).comp (contDiff_id.sub contDiff_const))
  have hψ_exp : ∀ x ∈ Ω, Real.exp (ψ x) ≤ Real.exp (D ^ 2 / 2) := fun x hx ↦
    Real.exp_le_exp.2 <| by
      have h1 := (abs_le.1 (hf_sup x (subset_convexHull ℝ Ω hx))).2
      dsimp only [ψ, D]; linarith [sq_nonneg ‖x - y‖]
  have hψ_der : ∀ x ∈ Ω, ∀ j : ℕ, 1 ≤ j → j ≤ s →
      ‖iteratedFDeriv ℝ j ψ x‖ ≤ (M_ψ * (1 + D)) ^ j := fun x hx j hj1 hjs ↦ by
    have hf_j : ‖iteratedFDeriv ℝ j f x‖ ≤ (d : ℝ) ^ j * (2 * C_max * (1 + D) ^ j) := by
      refine Analysis.norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv (by positivity)
        (hf_c.of_le (WithTop.coe_le_coe.2 le_top)) fun γ hγ ↦ ?_
      obtain ⟨-, -, -, -, -, -, hder_γ⟩ := hreg_ord γ hΩ hPΩ hQΩ hfg.1
      have h1 := (hder_γ (by omega) x (subset_convexHull ℝ Ω hx)).1
      rw [hγ] at h1
      have hγ_mem : γ ∈ S_idx := Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 <| by
        have := Finset.single_le_sum (f := γ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hCγ : C_ord γ ≤ C_max := by
        dsimp only [C_max]; linarith [Finset.single_le_sum (fun β _ ↦ (hC_pos β).le) hγ_mem]
      have hp : 1 + D ^ j ≤ 2 * (1 + D) ^ j := by
        have : 1 ≤ (1 + D) ^ j := one_le_pow₀ (by linarith)
        have : D ^ j ≤ (1 + D) ^ j := pow_le_pow_left₀ hD_nn (by linarith) j
        linarith
      exact h1.trans ((mul_le_mul hCγ hp (by positivity) (by positivity)).trans_eq (by ring))
    let q_y : E → ℝ := fun z ↦ ‖z - y‖ ^ 2 / 2
    have hq_c : ContDiff ℝ (⊤ : ℕ∞) q_y :=
      ((contDiff_norm_sq ℝ).div_const 2).comp (contDiff_id.sub contDiff_const)
    have hq_j : ‖iteratedFDeriv ℝ j q_y x‖ ≤ (1 + D) ^ j := by
      have hxy : ‖x - y‖ ≤ D := by
        rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hx hy
      let q₀ : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
      have hfderiv_q₀ : fderiv ℝ q₀ = fun z : E ↦ innerSL ℝ z := by
        ext z v
        have hq0_eq : q₀ = fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2 := by ext w; dsimp only [q₀]; ring
        have hd : HasFDerivAt q₀ ((2⁻¹ : ℝ) • (2 • innerSL ℝ z)) z := by
          rw [hq0_eq]; exact (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (2⁻¹ : ℝ)
        rw [hd.fderiv]; simp
      have hfderiv2_q₀ : fderiv ℝ (fderiv ℝ q₀) = fun _ : E ↦ innerSL ℝ (E := E) := by
        ext z v w; rw [hfderiv_q₀, (innerSL ℝ (E := E)).hasFDerivAt.fderiv]
      rw [show iteratedFDeriv ℝ j q_y x = iteratedFDeriv ℝ j q₀ (x - y) from
        iteratedFDeriv_comp_sub (f := q₀) j y x]
      refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg h1D_nn j) fun w ↦ ?_
      match j with
      | 0 => omega
      | 1 =>
        rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := q₀) (x := x - y) w,
          iteratedFDeriv_zero_apply, hfderiv_q₀]
        simp only [Fin.last, innerSL_apply_apply, Real.norm_eq_abs, Fin.prod_univ_one, pow_one]
        exact (abs_real_inner_le_norm (x - y) (w 0)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      | 2 =>
        have hval : iteratedFDeriv ℝ 2 q₀ (x - y) w = ⟪w 0, w 1⟫ := by
          rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 1) (f := q₀) (x := x - y) w,
            iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := fderiv ℝ q₀) (x := x - y)
              (Fin.init w),
            iteratedFDeriv_zero_apply, hfderiv2_q₀]
          simp only [Fin.init, Fin.last]; rfl
        rw [hval, Real.norm_eq_abs, Fin.prod_univ_two]
        exact (abs_real_inner_le_norm (w 0) (w 1)).trans (le_mul_of_one_le_left
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (one_le_pow₀ (by linarith)))
      | m + 3 =>
        have hconst : iteratedFDeriv ℝ (m + 1) (fderiv ℝ (fderiv ℝ q₀)) (x - y) = 0 := by
          rw [hfderiv2_q₀]
          exact congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero m)
            (innerSL ℝ (E := E))) (x - y)
        have hval : iteratedFDeriv ℝ (m + 3) q₀ (x - y) w = 0 := by
          rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 2) (f := q₀) (x := x - y) w,
            iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 1) (f := fderiv ℝ q₀) (x := x - y)
              (Fin.init w), hconst]; rfl
        rw [hval, norm_zero]
        exact mul_nonneg (pow_nonneg h1D_nn _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hψ_sub : iteratedFDeriv ℝ j ψ x = iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j q_y x := by
      change iteratedFDeriv ℝ j (f - q_y) x = _
      ext w
      rw [iteratedFDeriv_sub_apply (hf_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
        (hq_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), sub_apply]
    rw [hψ_sub]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
    have hdj : (d : ℝ) ^ j ≤ (d : ℝ) ^ s := pow_le_pow_right₀ hd1 hjs
    have hsum_le : ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j q_y x‖ ≤ M_ψ * (1 + D) ^ j := by
      refine (norm_sub_le _ _).trans ?_
      have hf_j' : ‖iteratedFDeriv ℝ j f x‖ ≤ (d : ℝ) ^ s * (2 * C_max) * (1 + D) ^ j :=
        hf_j.trans ((mul_le_mul_of_nonneg_right hdj (by positivity)).trans_eq (by ring))
      dsimp only [M_ψ]; linarith [pow_nonneg h1D_nn j]
    rw [mul_pow]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hM_ge1 (by omega)) (pow_nonneg h1D_nn j))
  have hpt_α : ∀ (k : ℕ), k ≤ s → ∀ (α : Fin d → ℕ), ∑ i, α i = k → ∀ x ∈ Ω,
      |Analysis.euclideanPartialDeriv α (fun z ↦ Real.exp (ψ z)) x| ≤
        M_exp * Real.exp (D ^ 2 / 2) * (1 + D) ^ s := fun k hks α hαk x hx ↦ by
    have hexp_r : ∀ r : ℕ, ‖iteratedFDeriv ℝ r Real.exp (ψ x)‖ ≤ Real.exp (D ^ 2 / 2) := fun r ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
      have hit : deriv^[r] Real.exp = Real.exp := by
        induction r with
        | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih, Real.deriv_exp]
      rw [hit, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hψ_exp x hx
    have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hψ_c
      (WithTop.coe_le_coe.2 le_top) (x := x) (n := k)
      (fun r _ ↦ hexp_r r) (fun j hj1 hjk ↦ hψ_der x hx j hj1 (hjk.trans hks))
    have h1 := Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv α
      (fun z ↦ Real.exp (ψ z)) x
    rw [hαk] at h1
    refine (h1.trans hcomp).trans ?_
    rw [mul_pow]
    have hk_fac : (k.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hks
    have hM_pow : M_ψ ^ k ≤ M_ψ ^ s := pow_le_pow_right₀ hM_ge1 hks
    have hD_pow : (1 + D) ^ k ≤ (1 + D) ^ s := pow_le_pow_right₀ (by linarith) hks
    calc (k.factorial : ℝ) * Real.exp (D ^ 2 / 2) * (M_ψ ^ k * (1 + D) ^ k)
      _ = ((k.factorial : ℝ) * M_ψ ^ k) * Real.exp (D ^ 2 / 2) * (1 + D) ^ k := by ring
      _ ≤ ((s.factorial : ℝ) * M_ψ ^ s) * Real.exp (D ^ 2 / 2) * (1 + D) ^ s :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hk_fac hM_pow (by positivity) (by positivity)) (Real.exp_nonneg _))
            hD_pow (pow_nonneg h1D_nn k) (by positivity)
      _ = M_exp * Real.exp (D ^ 2 / 2) * (1 + D) ^ s := rfl
  rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
  let Bd := M_exp * Real.exp (D ^ 2 / 2) * (1 + D) ^ s
  have hsum_le : (∑ k ∈ Finset.range (s + 1),
      ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
        sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α (fun z ↦ Real.exp (ψ z)) x|) '' Ω)) ≤
      N_tot * Bd := by
    calc _ ≤ ∑ k ∈ Finset.range (s + 1),
          ∑ _ ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
            (fun α : Fin d → ℕ ↦ ∑ i, α i = k), Bd :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun α hα ↦
          csSup_le (hΩ_ne.image _) (by
            rintro _ ⟨x, hx, rfl⟩; dsimp only
            exact hpt_α k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) α
              (Finset.mem_filter.1 hα).2 x hx)
      _ = N_tot * Bd := by
        dsimp only [N_tot]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [nsmul_eq_mul]
  have hN_nn : 0 ≤ N_tot := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hM_nn : 0 ≤ M_exp := by dsimp only [M_exp]; positivity
  calc _ ≤ N_tot * Bd := hsum_le
    _ ≤ ((1 + N_tot) * M_exp + 1) * Real.exp (D ^ 2 / 2) * (1 + D) ^ s := by
        dsimp only [Bd]
        have hcoef : N_tot * M_exp ≤ (1 + N_tot) * M_exp + 1 := by nlinarith
        exact (by ring_nf : N_tot * (M_exp * Real.exp (D ^ 2 / 2) * (1 + D) ^ s) =
          (N_tot * M_exp) * (Real.exp (D ^ 2 / 2) * (1 + D) ^ s)).le.trans <|
          (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq (by ring)

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α]
    {M : Measure α} [IsProbabilityMeasure M] {φ : α → ℝ}
    (hφ : Integrable φ M) (hφ2 : Integrable (fun u ↦ (φ u) ^ 2) M) :
    (∫ u, φ u ∂M) ^ 2 ≤ ∫ u, (φ u) ^ 2 ∂M := by
  let c := ∫ u, φ u ∂M
  have hnn : 0 ≤ ∫ u, (φ u - c) ^ 2 ∂M := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ u, (φ u - c) ^ 2 ∂M = (∫ u, (φ u) ^ 2 ∂M) - c ^ 2 := by
    have heq : (fun u ↦ (φ u - c) ^ 2) = fun u ↦ ((φ u) ^ 2 - (2 * c) * φ u) + c ^ 2 :=
      funext fun _ ↦ by ring
    have h12 : Integrable (fun u ↦ (φ u) ^ 2 - (2 * c) * φ u) M :=
      hφ2.sub (hφ.const_mul (2 * c))
    rw [heq, integral_add h12 (integrable_const (c ^ 2)),
      integral_sub hφ2 (hφ.const_mul (2 * c)), integral_const_mul, integral_const]
    have h1 : M.real univ = 1 := by simp
    rw [smul_eq_mul, h1, one_mul]; dsimp only [c]; ring
  linarith

/-- **Lemma 4.7** (, `sinkhornFINAL.tex:767–815`), valid across all
compact supports $\Omega \subset \mathbb{R}^d$ with $(1 + D_\Omega)^{2s}$ (and verbatim
$D_\Omega^{2s}$ when $D_\Omega \ge 1$). -/
theorem marginal_L2_sum_ge_sup_sq {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      P Ωᶜ = 0 → Q Ωᶜ = 0 → Pn Ωᶜ = 0 →
      ∀ {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f g →
      IsZeroMeanOptimalPotentialPair Pn Q fn gn →
        (1 / 2 : ℝ) * Real.exp (-2 * Metric.diam Ω ^ 2) *
          ((sSup ((fun x ↦ |fn x - f x|) '' Ω)) ^ 2 +
            (sSup ((fun y ↦ |gn y - g y|) '' Ω)) ^ 2) -
          c_ds * (1 + Metric.diam Ω) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 ≤
          (∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q := by
  obtain ⟨c₀, hc₀_pos, hexp_sm⟩ := exp_single_potential_smoothNorm_le (d := d) s
  refine ⟨c₀ ^ 2 + 1, by positivity,
    fun {Ω} hΩ {P Q Pn} _ _ _ hPΩ hQΩ hPnΩ {f g fn gn} hfg hfgn ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hQΩ hfg.1
  obtain ⟨-, hfn_c, hgn_c, -⟩ := hreg hΩ hPnΩ hQΩ hfgn.1
  obtain ⟨hf_b, hg_b⟩ := zeroMean_potential_sup_le hΩ hPΩ hQΩ hfg
  obtain ⟨hfn_b, hgn_b⟩ := zeroMean_potential_sup_le hΩ hPnΩ hQΩ hfgn
  have hP_ae : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
  have hQ_ae : ∀ᵐ y ∂Q, y ∈ Ω := by rwa [ae_iff]
  have hopt_s := (isOptimalPotentialPair_iff 1 P Q f g).1 hfg.1
  have hopt_n := (isOptimalPotentialPair_iff 1 Pn Q fn gn).1 hfgn.1
  let D := Metric.diam Ω
  have hdg2_int : Integrable (fun y ↦ (gn y - g y) ^ 2) Q :=
    (integrable_const (sSup ((fun y ↦ (gn y - g y) ^ 2) '' Ω))).mono'
      ((hgn_c.continuous.sub hg_c.continuous).pow 2).aestronglyMeasurable
      (hQ_ae.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_csSup (hΩ.image ((hgn_c.continuous.sub hg_c.continuous).pow 2)).bddAbove
          ⟨y, hy, rfl⟩)
  have hdg_abs_int : Integrable (fun y ↦ |gn y - g y|) Q :=
    (integrable_const (sSup ((fun y ↦ |gn y - g y|) '' Ω))).mono'
      (hgn_c.continuous.sub hg_c.continuous).abs.aestronglyMeasurable
      (hQ_ae.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact le_csSup (hΩ.image (hgn_c.continuous.sub hg_c.continuous).abs).bddAbove ⟨y, hy, rfl⟩)
  have hdf2_int : Integrable (fun x ↦ (fn x - f x) ^ 2) P :=
    (integrable_const (sSup ((fun x ↦ (fn x - f x) ^ 2) '' Ω))).mono'
      ((hfn_c.continuous.sub hf_c.continuous).pow 2).aestronglyMeasurable
      (hP_ae.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_csSup (hΩ.image ((hfn_c.continuous.sub hf_c.continuous).pow 2)).bddAbove
          ⟨x, hx, rfl⟩)
  have hdf_abs_int : Integrable (fun x ↦ |fn x - f x|) P :=
    (integrable_const (sSup ((fun x ↦ |fn x - f x|) '' Ω))).mono'
      (hfn_c.continuous.sub hf_c.continuous).abs.aestronglyMeasurable
      (hP_ae.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact le_csSup (hΩ.image (hfn_c.continuous.sub hf_c.continuous).abs).bddAbove ⟨x, hx, rfl⟩)
  have hpt_f : ∀ x ∈ Ω, |fn x - f x| ≤
      Real.exp (D ^ 2) * Real.sqrt (∫ y, (gn y - g y) ^ 2 ∂Q) := fun x hx ↦ by
    have hr_s := hopt_s.2.2.2.2.1 x
    have hr_n := hopt_n.2.2.2.2.1 x
    simp only [NNReal.coe_one, div_one] at hr_s hr_n
    have hexp_s : Real.exp (-f x) = ∫ y, Real.exp (g y - ‖x - y‖ ^ 2 / 2) ∂Q := by
      have heq : (fun y ↦ Real.exp (g y - ‖x - y‖ ^ 2 / 2)) =
          fun y ↦ Real.exp (-f x) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) :=
        funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul, hr_s.2, mul_one]
    have hexp_n : Real.exp (-fn x) = ∫ y, Real.exp (gn y - ‖x - y‖ ^ 2 / 2) ∂Q := by
      have heq : (fun y ↦ Real.exp (gn y - ‖x - y‖ ^ 2 / 2)) =
          fun y ↦ Real.exp (-fn x) * Real.exp (fn x + gn y - ‖x - y‖ ^ 2 / 2) :=
        funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul, hr_n.2, mul_one]
    have hi_s : Integrable (fun y ↦ Real.exp (g y - ‖x - y‖ ^ 2 / 2)) Q := by
      have heq : (fun y ↦ Real.exp (g y - ‖x - y‖ ^ 2 / 2)) =
          fun y ↦ Real.exp (-f x) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) :=
        funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact hr_s.1.const_mul _
    have hi_n : Integrable (fun y ↦ Real.exp (gn y - ‖x - y‖ ^ 2 / 2)) Q := by
      have heq : (fun y ↦ Real.exp (gn y - ‖x - y‖ ^ 2 / 2)) =
          fun y ↦ Real.exp (-fn x) * Real.exp (fn x + gn y - ‖x - y‖ ^ 2 / 2) :=
        funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact hr_n.1.const_mul _
    have hlow : Real.exp (-(D ^ 2 / 2)) * |fn x - f x| ≤ |Real.exp (-f x) - Real.exp (-fn x)| := by
      have hmin : -(D ^ 2 / 2) ≤ min (-f x) (-fn x) :=
        le_min (by linarith [(abs_le.1 (hf_b x (subset_convexHull ℝ Ω hx))).2])
          (by linarith [(abs_le.1 (hfn_b x (subset_convexHull ℝ Ω hx))).2])
      have h1 := exp_min_mul_abs_le_abs_exp_sub_exp (-f x) (-fn x)
      rw [show -f x - -fn x = fn x - f x by ring] at h1
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hmin) (abs_nonneg _)).trans h1
    have hupp : |Real.exp (-f x) - Real.exp (-fn x)| ≤
        Real.exp (D ^ 2 / 2) * Real.sqrt (∫ y, (gn y - g y) ^ 2 ∂Q) := by
      rw [hexp_s, hexp_n, ← integral_sub hi_s hi_n]
      have hint_le : |∫ y, (Real.exp (g y - ‖x - y‖ ^ 2 / 2) -
            Real.exp (gn y - ‖x - y‖ ^ 2 / 2)) ∂Q| ≤
          Real.exp (D ^ 2 / 2) * ∫ y, |gn y - g y| ∂Q := by
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono_ae (hi_s.sub hi_n).abs (hdg_abs_int.const_mul _)
          (hQ_ae.mono fun y hy ↦ ?_)).trans_eq (integral_const_mul _ _)
        have hmax : max (g y - ‖x - y‖ ^ 2 / 2) (gn y - ‖x - y‖ ^ 2 / 2) ≤ D ^ 2 / 2 :=
          max_le (by linarith [(abs_le.1 (hg_b y (subset_convexHull ℝ Ω hy))).2,
            sq_nonneg ‖x - y‖])
            (by linarith [(abs_le.1 (hgn_b y (subset_convexHull ℝ Ω hy))).2,
              sq_nonneg ‖x - y‖])
        have hmvt := abs_exp_sub_exp_le_exp_max_mul_abs
          (g y - ‖x - y‖ ^ 2 / 2) (gn y - ‖x - y‖ ^ 2 / 2)
        have hsub : (g y - ‖x - y‖ ^ 2 / 2) - (gn y - ‖x - y‖ ^ 2 / 2) = -(gn y - g y) := by ring
        rw [hsub, abs_neg] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hmax) (abs_nonneg _))
      have hcs : ∫ y, |gn y - g y| ∂Q ≤ Real.sqrt (∫ y, (gn y - g y) ^ 2 ∂Q) := by
        have hsq := sq_integral_le_integral_sq_prob hdg_abs_int
          (by simpa only [sq_abs] using hdg2_int)
        simpa only [sq_abs] using Real.le_sqrt_of_sq_le hsq
      exact hint_le.trans (mul_le_mul_of_nonneg_left hcs (Real.exp_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans hupp) (Real.exp_nonneg (D ^ 2 / 2))
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, add_halves] at hmul
  have hsup_f_sq : Real.exp (-2 * D ^ 2) * (sSup ((fun x ↦ |fn x - f x|) '' Ω)) ^ 2 ≤
      ∫ y, (gn y - g y) ^ 2 ∂Q := by
    have hsup_le : sSup ((fun x ↦ |fn x - f x|) '' Ω) ≤
        Real.exp (D ^ 2) * Real.sqrt (∫ y, (gn y - g y) ^ 2 ∂Q) :=
      csSup_le (hΩ_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hpt_f x hx)
    have hsup_nn : 0 ≤ sSup ((fun x ↦ |fn x - f x|) '' Ω) := by
      rcases hΩ_ne with ⟨u₀, hu₀⟩
      exact (abs_nonneg _).trans (le_csSup
        (hΩ.image (hfn_c.continuous.sub hf_c.continuous).abs).bddAbove ⟨u₀, hu₀, rfl⟩)
    have hsq := pow_le_pow_left₀ hsup_nn hsup_le 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      sq (Real.exp (D ^ 2)), ← Real.exp_add] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg (-2 * D ^ 2))
    rwa [← mul_assoc, ← Real.exp_add, show -2 * D ^ 2 + (D ^ 2 + D ^ 2) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
  have hdual_nn := (holderDualNorm_properties s hΩ hΩ_ne hPΩ hPnΩ hQΩ).1
  have hpt_g : ∀ y ∈ Ω, Real.exp (-(D ^ 2 / 2)) * |gn y - g y| ≤
      Real.exp (D ^ 2 / 2) * Real.sqrt (∫ x, (fn x - f x) ^ 2 ∂P) +
        c₀ * Real.exp (D ^ 2 / 2) * (1 + D) ^ s * holderDualNorm s Ω P Pn := fun y hy ↦ by
    have hc_s := hopt_s.2.2.2.2.2 y
    have hc_n := hopt_n.2.2.2.2.2 y
    simp only [NNReal.coe_one, div_one] at hc_s hc_n
    have hexp_s : Real.exp (-g y) = ∫ x, Real.exp (f x - ‖x - y‖ ^ 2 / 2) ∂P := by
      have heq : (fun x ↦ Real.exp (f x - ‖x - y‖ ^ 2 / 2)) =
          fun x ↦ Real.exp (-g y) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) :=
        funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul, hc_s.2, mul_one]
    have hexp_n : Real.exp (-gn y) = ∫ x, Real.exp (fn x - ‖x - y‖ ^ 2 / 2) ∂Pn := by
      have heq : (fun x ↦ Real.exp (fn x - ‖x - y‖ ^ 2 / 2)) =
          fun x ↦ Real.exp (-gn y) * Real.exp (fn x + gn y - ‖x - y‖ ^ 2 / 2) :=
        funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul, hc_n.2, mul_one]
    have hi_sP : Integrable (fun x ↦ Real.exp (f x - ‖x - y‖ ^ 2 / 2)) P := by
      have heq : (fun x ↦ Real.exp (f x - ‖x - y‖ ^ 2 / 2)) =
          fun x ↦ Real.exp (-g y) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) :=
        funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact hc_s.1.const_mul _
    have hψn_c : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.exp (fn x - ‖x - y‖ ^ 2 / 2)) :=
      Real.contDiff_exp.comp
        (hfn_c.sub (((contDiff_norm_sq ℝ).div_const 2).comp (contDiff_id.sub contDiff_const)))
    have hi_nP : Integrable (fun x ↦ Real.exp (fn x - ‖x - y‖ ^ 2 / 2)) P :=
      (integrable_const (sSup ((fun x ↦ |Real.exp (fn x - ‖x - y‖ ^ 2 / 2)|) '' Ω))).mono'
        hψn_c.continuous.aestronglyMeasurable
        (hP_ae.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact le_csSup (hΩ.image hψn_c.continuous.abs).bddAbove ⟨x, hx, rfl⟩)
    have hlow : Real.exp (-(D ^ 2 / 2)) * |gn y - g y| ≤ |Real.exp (-g y) - Real.exp (-gn y)| := by
      have hmin : -(D ^ 2 / 2) ≤ min (-g y) (-gn y) :=
        le_min (by linarith [(abs_le.1 (hg_b y (subset_convexHull ℝ Ω hy))).2])
          (by linarith [(abs_le.1 (hgn_b y (subset_convexHull ℝ Ω hy))).2])
      have h1 := exp_min_mul_abs_le_abs_exp_sub_exp (-g y) (-gn y)
      rw [show -g y - -gn y = gn y - g y by ring] at h1
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hmin) (abs_nonneg _)).trans h1
    have ht1 : |∫ x, Real.exp (f x - ‖x - y‖ ^ 2 / 2) ∂P -
          ∫ x, Real.exp (fn x - ‖x - y‖ ^ 2 / 2) ∂P| ≤
        Real.exp (D ^ 2 / 2) * Real.sqrt (∫ x, (fn x - f x) ^ 2 ∂P) := by
      rw [← integral_sub hi_sP hi_nP]
      have hint_le : |∫ x, (Real.exp (f x - ‖x - y‖ ^ 2 / 2) -
            Real.exp (fn x - ‖x - y‖ ^ 2 / 2)) ∂P| ≤
          Real.exp (D ^ 2 / 2) * ∫ x, |fn x - f x| ∂P := by
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono_ae (hi_sP.sub hi_nP).abs (hdf_abs_int.const_mul _)
          (hP_ae.mono fun x hx ↦ ?_)).trans_eq (integral_const_mul _ _)
        have hmax : max (f x - ‖x - y‖ ^ 2 / 2) (fn x - ‖x - y‖ ^ 2 / 2) ≤ D ^ 2 / 2 :=
          max_le (by linarith [(abs_le.1 (hf_b x (subset_convexHull ℝ Ω hx))).2,
            sq_nonneg ‖x - y‖])
            (by linarith [(abs_le.1 (hfn_b x (subset_convexHull ℝ Ω hx))).2,
              sq_nonneg ‖x - y‖])
        have hmvt := abs_exp_sub_exp_le_exp_max_mul_abs
          (f x - ‖x - y‖ ^ 2 / 2) (fn x - ‖x - y‖ ^ 2 / 2)
        have hsub : (f x - ‖x - y‖ ^ 2 / 2) - (fn x - ‖x - y‖ ^ 2 / 2) = -(fn x - f x) := by ring
        rw [hsub, abs_neg] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hmax) (abs_nonneg _))
      have hcs : ∫ x, |fn x - f x| ∂P ≤ Real.sqrt (∫ x, (fn x - f x) ^ 2 ∂P) := by
        have hsq := sq_integral_le_integral_sq_prob hdf_abs_int
          (by simpa only [sq_abs] using hdf2_int)
        simpa only [sq_abs] using Real.le_sqrt_of_sq_le hsq
      exact hint_le.trans (mul_le_mul_of_nonneg_left hcs (Real.exp_nonneg _))
    have ht2 : |∫ x, Real.exp (fn x - ‖x - y‖ ^ 2 / 2) ∂P -
          ∫ x, Real.exp (fn x - ‖x - y‖ ^ 2 / 2) ∂Pn| ≤
        c₀ * Real.exp (D ^ 2 / 2) * (1 + D) ^ s * holderDualNorm s Ω P Pn := by
      rw [abs_sub_comm]
      exact (((holderDualNorm_properties s hΩ hΩ_ne hPΩ hPnΩ hQΩ).2.2.2
        (hψn_c.of_le (WithTop.coe_le_coe.2 le_top))).trans
        (mul_le_mul_of_nonneg_left (hexp_sm hΩ hPnΩ hQΩ hfgn y hy) hdual_nn)).trans_eq (by ring)
    refine hlow.trans ?_
    rw [hexp_s, hexp_n]
    exact (abs_sub_le _ (∫ x, Real.exp (fn x - ‖x - y‖ ^ 2 / 2) ∂P) _).trans (add_le_add ht1 ht2)
  have hsup_g_sq : (1 / 2 : ℝ) * Real.exp (-2 * D ^ 2) *
      (sSup ((fun y ↦ |gn y - g y|) '' Ω)) ^ 2 -
      c₀ ^ 2 * (1 + D) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 ≤
      ∫ x, (fn x - f x) ^ 2 ∂P := by
    have hsup_le : sSup ((fun y ↦ |gn y - g y|) '' Ω) ≤
        Real.exp (D ^ 2) * Real.sqrt (∫ x, (fn x - f x) ^ 2 ∂P) +
          c₀ * Real.exp (D ^ 2) * (1 + D) ^ s * holderDualNorm s Ω P Pn := by
      refine csSup_le (hΩ_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hm := mul_le_mul_of_nonneg_left (hpt_g y hy) (Real.exp_nonneg (D ^ 2 / 2))
      have he1 : Real.exp (D ^ 2 / 2) * (Real.exp (-(D ^ 2 / 2)) * |gn y - g y|) =
          |gn y - g y| := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have he2 : Real.exp (D ^ 2 / 2) * Real.exp (D ^ 2 / 2) = Real.exp (D ^ 2) := by
        rw [← Real.exp_add, add_halves]
      rw [he1] at hm
      calc |gn y - g y| ≤ _ := hm
        _ = Real.exp (D ^ 2) * Real.sqrt (∫ x, (fn x - f x) ^ 2 ∂P) +
              c₀ * Real.exp (D ^ 2) * (1 + D) ^ s * holderDualNorm s Ω P Pn := by
            rw [mul_add, ← mul_assoc, he2,
              show Real.exp (D ^ 2 / 2) *
                (c₀ * Real.exp (D ^ 2 / 2) * (1 + D) ^ s * holderDualNorm s Ω P Pn) =
                c₀ * (Real.exp (D ^ 2 / 2) * Real.exp (D ^ 2 / 2)) *
                (1 + D) ^ s * holderDualNorm s Ω P Pn by ring, he2]
    have hsup_nn : 0 ≤ sSup ((fun y ↦ |gn y - g y|) '' Ω) := by
      rcases hΩ_ne with ⟨u₀, hu₀⟩
      exact (abs_nonneg _).trans (le_csSup
        (hΩ.image (hgn_c.continuous.sub hg_c.continuous).abs).bddAbove ⟨u₀, hu₀, rfl⟩)
    let A := Real.exp (D ^ 2) * Real.sqrt (∫ x, (fn x - f x) ^ 2 ∂P)
    let B := c₀ * Real.exp (D ^ 2) * (1 + D) ^ s * holderDualNorm s Ω P Pn
    have hsq := (pow_le_pow_left₀ hsup_nn hsup_le 2).trans
      (by nlinarith [sq_nonneg (A - B)] : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2)
    have hmul := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-2 * D ^ 2))
    have hA2 : (1 / 2 : ℝ) * Real.exp (-2 * D ^ 2) * (2 * A ^ 2) = ∫ x, (fn x - f x) ^ 2 ∂P := by
      dsimp only [A]
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        sq (Real.exp (D ^ 2)), ← Real.exp_add]
      calc (1 / 2 : ℝ) * Real.exp (-2 * D ^ 2) *
              (2 * (Real.exp (D ^ 2 + D ^ 2) * ∫ x, (fn x - f x) ^ 2 ∂P))
        _ = (Real.exp (-2 * D ^ 2) * Real.exp (D ^ 2 + D ^ 2)) * ∫ x, (fn x - f x) ^ 2 ∂P := by
            ring
        _ = ∫ x, (fn x - f x) ^ 2 ∂P := by
            rw [← Real.exp_add, show -2 * D ^ 2 + (D ^ 2 + D ^ 2) = 0 by ring,
              Real.exp_zero, one_mul]
    have hB2 : (1 / 2 : ℝ) * Real.exp (-2 * D ^ 2) * (2 * B ^ 2) =
        c₀ ^ 2 * (1 + D) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 := by
      dsimp only [B]
      have hexp_c : Real.exp (-2 * D ^ 2) * (Real.exp (D ^ 2)) ^ 2 = 1 := by
        rw [sq (Real.exp (D ^ 2)), ← Real.exp_add, ← Real.exp_add,
          show -2 * D ^ 2 + (D ^ 2 + D ^ 2) = 0 by ring, Real.exp_zero]
      have hpow_s : ((1 + D) ^ s) ^ 2 = (1 + D) ^ (2 * s) := by rw [mul_comm 2 s, pow_mul]
      calc (1 / 2 : ℝ) * Real.exp (-2 * D ^ 2) *
              (2 * (c₀ * Real.exp (D ^ 2) * (1 + D) ^ s * holderDualNorm s Ω P Pn) ^ 2)
        _ = (Real.exp (-2 * D ^ 2) * (Real.exp (D ^ 2)) ^ 2) *
              (c₀ ^ 2 * ((1 + D) ^ s) ^ 2 * (holderDualNorm s Ω P Pn) ^ 2) := by ring
        _ = c₀ ^ 2 * (1 + D) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 := by
            rw [hexp_c, hpow_s, one_mul]
    rw [mul_add, hA2, hB2] at hmul
    linarith
  have h1_nn : 0 ≤ Real.exp (-2 * D ^ 2) * (sSup ((fun x ↦ |fn x - f x|) '' Ω)) ^ 2 :=
    by positivity
  have hcoef_nn : 0 ≤ (1 + D) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 := by positivity
  linarith

/-- Verbatim **Lemma 4.7** (, `sinkhornFINAL.tex:767–774`) when
$D_\Omega \ge 1$. -/
theorem marginal_L2_sum_ge_sup_sq_diam_ge_one {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω → 1 ≤ Metric.diam Ω →
      ∀ {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      P Ωᶜ = 0 → Q Ωᶜ = 0 → Pn Ωᶜ = 0 →
      ∀ {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f g →
      IsZeroMeanOptimalPotentialPair Pn Q fn gn →
        (1 / 2 : ℝ) * Real.exp (-2 * Metric.diam Ω ^ 2) *
          ((sSup ((fun x ↦ |fn x - f x|) '' Ω)) ^ 2 +
            (sSup ((fun y ↦ |gn y - g y|) '' Ω)) ^ 2) -
          c_ds * Metric.diam Ω ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 ≤
          (∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q := by
  obtain ⟨c₀, hc₀_pos, hbd⟩ := marginal_L2_sum_ge_sup_sq (d := d) s
  refine ⟨c₀ * (2 : ℝ) ^ (2 * s), by positivity,
    fun {Ω} hΩ hD1 {P Q Pn} _ _ _ hPΩ hQΩ hPnΩ {f g fn gn} hfg hfgn ↦ ?_⟩
  have hmain := hbd hΩ hPΩ hQΩ hPnΩ hfg hfgn
  have h2s : (1 + Metric.diam Ω) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) * Metric.diam Ω ^ (2 * s) :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 + Metric.diam Ω ≤ 2 * Metric.diam Ω)
      (2 * s)).trans_eq (mul_pow _ _ _)
  have hsub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2s hc₀_pos.le)
    (sq_nonneg (holderDualNorm s Ω P Pn))
  linarith [show c₀ * ((2 : ℝ) ^ (2 * s) * Metric.diam Ω ^ (2 * s)) *
      (holderDualNorm s Ω P Pn) ^ 2 =
    c₀ * (2 : ℝ) ^ (2 * s) * Metric.diam Ω ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 by ring]

/-! ### 2. Deterministic Stability (`\eqref{solve_inequation}` and `\eqref{bound_for_fnn}`) -/

/-- Deterministic one-sample stability bound `\eqref{solve_inequation}`
(`sinkhornFINAL.tex:822–883`):
$\sqrt{\|f_n - f^*\|_{\mathcal{C}^s(\Omega)}^2 + \|g_n - g^*\|_{\mathcal{C}^s(\Omega)}^2} \le
c_{d, s} (1 + D_\Omega)^{2s} e^{\frac{15}{2} D_\Omega^2} \|P - P_n\|_{\mathcal{C}^s_1(\Omega)}$. -/
theorem zeroMean_holderSmoothNorm_diff_le {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      P Ωᶜ = 0 → Q Ωᶜ = 0 → Pn Ωᶜ = 0 →
      ∀ {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f g →
      IsZeroMeanOptimalPotentialPair Pn Q fn gn →
        Real.sqrt ((holderSmoothNorm s Ω (fn - f)) ^ 2 + (holderSmoothNorm s Ω (gn - g)) ^ 2) ≤
          c_ds * (1 + Metric.diam Ω) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * Metric.diam Ω ^ 2) *
            holderDualNorm s Ω P Pn := by
  obtain ⟨c_tech, hc_tech_pos, htech⟩ := potential_partialDeriv_diff_sq_le (d := d) s
  obtain ⟨c_unif, hc_unif_pos, hunif⟩ := marginal_L2_sum_ge_sup_sq (d := d) s
  let N_tot : ℝ := ∑ k ∈ Finset.range (s + 1),
    (((Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
      (fun α : Fin d → ℕ ↦ ∑ i, α i = k)).card : ℝ)
  obtain ⟨A_cs, hA_pos, hA_eq⟩ : ∃ A_cs : ℝ, 0 < A_cs ∧
      A_cs = (1 + N_tot ^ 2) * (2 + 8 * c_tech) :=
    ⟨_, mul_pos (by linarith [sq_nonneg N_tot]) (by linarith), rfl⟩
  let K_quad : ℝ := 16 * A_cs ^ 2 + 2 * A_cs * (2 * c_unif + 1)
  have hKquad_nn : 0 ≤ K_quad := by
    dsimp only [K_quad]
    nlinarith [hA_pos.le, hc_unif_pos.le]
  refine ⟨Real.sqrt K_quad + 1,
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one,
    fun {Ω} hΩ {P Q Pn} _ _ _ hPΩ hQΩ hPnΩ {f g fn gn} hfg hfgn ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hQΩ hfg.1
  obtain ⟨-, hfn_c, hgn_c, -⟩ := hreg hΩ hPnΩ hQΩ hfgn.1
  let D := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have h1D_pos : 0 < 1 + D := by linarith
  let dual := holderDualNorm s Ω P Pn
  have hdual_nn := (holderDualNorm_properties s hΩ hΩ_ne hPΩ hPnΩ hQΩ).1
  let sup_f := sSup ((fun x ↦ |fn x - f x|) '' Ω)
  let sup_g := sSup ((fun y ↦ |gn y - g y|) '' Ω)
  let S₀ := sup_f ^ 2 + sup_g ^ 2
  let M_h := sSup ((fun z : E × E ↦ |(fn z.1 + gn z.2) - (f z.1 + g z.2)|) '' (Ω ×ˢ Ω))
  have hMh_le : M_h ≤ sup_f + sup_g := by
    refine csSup_le ((hΩ_ne.prod hΩ_ne).image _) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have h1 : |(fn x + gn y) - (f x + g y)| ≤ |fn x - f x| + |gn y - g y| := by
      rw [show (fn x + gn y) - (f x + g y) = (fn x - f x) + (gn y - g y) by ring]
      exact abs_add_le _ _
    exact h1.trans (add_le_add
      (le_csSup (hΩ.image (hfn_c.continuous.sub hf_c.continuous).abs).bddAbove ⟨x, hx, rfl⟩)
      (le_csSup (hΩ.image (hgn_c.continuous.sub hg_c.continuous).abs).bddAbove ⟨y, hy, rfl⟩))
  have hMh_nn : 0 ≤ M_h := by
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    have hc : Continuous (fun z : E × E ↦ |(fn z.1 + gn z.2) - (f z.1 + g z.2)|) :=
      (((hfn_c.continuous.comp continuous_fst).add (hgn_c.continuous.comp continuous_snd)).sub
        ((hf_c.continuous.comp continuous_fst).add (hg_c.continuous.comp continuous_snd))).abs
    exact (abs_nonneg _).trans
      (le_csSup ((hΩ.prod hΩ).image hc).bddAbove ⟨(u₀, u₀), ⟨hu₀, hu₀⟩, rfl⟩)
  have hMh_sq : M_h ^ 2 ≤ 2 * S₀ := by
    have h1 := pow_le_pow_left₀ hMh_nn hMh_le 2
    dsimp only [S₀]; nlinarith [sq_nonneg (sup_f - sup_g)]
  have hMh_2D2 : M_h ≤ 2 * D ^ 2 := by
    refine csSup_le ((hΩ_ne.prod hΩ_ne).image _) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hs1 := zeroMean_sum_sup_le hΩ hPΩ hQΩ hfg
      (subset_convexHull ℝ Ω hx) (subset_convexHull ℝ Ω hy)
    have hs2 := zeroMean_sum_sup_le hΩ hPnΩ hQΩ hfgn
      (subset_convexHull ℝ Ω hx) (subset_convexHull ℝ Ω hy)
    linarith [abs_sub (fn x + gn y) (f x + g y)]
  let Δ_sq := (holderSmoothNorm s Ω (fn - f)) ^ 2 + (holderSmoothNorm s Ω (gn - g)) ^ 2
  have hΔ_sq_nn : 0 ≤ Δ_sq := by dsimp only [Δ_sq]; positivity
  have hnf_nn : 0 ≤ holderSmoothNorm s Ω (fn - f) := by
    rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    exact (abs_nonneg _).trans (le_csSup (hΩ.image
      (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        ((hfn_c.sub hf_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
      ⟨u₀, hu₀, rfl⟩)
  have hng_nn : 0 ≤ holderSmoothNorm s Ω (gn - g) := by
    rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    exact (abs_nonneg _).trans (le_csSup (hΩ.image
      (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        ((hgn_c.sub hg_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
      ⟨u₀, hu₀, rfl⟩)
  have hΔ_sq_le : Δ_sq ≤ A_cs * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
      (S₀ + (1 + D) ^ (2 * s) * dual ^ 2) := by
    let T_bound := (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) * (S₀ + (1 + D) ^ (2 * s) * dual ^ 2)
    have hpt_sum : ∀ (k : ℕ), k ≤ s → ∀ (α : Fin d → ℕ), ∑ i, α i = k →
        sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α (fn - f) x|) '' Ω) +
          sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α (gn - g) y|) '' Ω) ≤
          Real.sqrt ((2 + 8 * c_tech) * T_bound) := fun k hks α hαk ↦ by
      let a_f := sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α (fn - f) x|) '' Ω)
      let a_g := sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α (gn - g) y|) '' Ω)
      refine Real.le_sqrt_of_sq_le ((by nlinarith [sq_nonneg (a_f - a_g)] :
        (a_f + a_g) ^ 2 ≤ 2 * (a_f ^ 2 + a_g ^ 2)).trans ?_)
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <| by
          have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        subst hα0
        have haf_eq : a_f = sup_f := by
          dsimp only [a_f, sup_f]; simp only [Analysis.euclideanPartialDeriv_zero, Pi.sub_apply]
        have hag_eq : a_g = sup_g := by
          dsimp only [a_g, sup_g]; simp only [Analysis.euclideanPartialDeriv_zero, Pi.sub_apply]
        rw [haf_eq, hag_eq]
        have h1_ge : 1 ≤ (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
            (Real.one_le_exp (by positivity))
        have hS0_le : S₀ ≤ T_bound := by
          dsimp only [T_bound]
          have hm : 0 ≤ (1 + D) ^ (2 * s) * dual ^ 2 := by positivity
          exact (le_mul_of_one_le_left (by dsimp only [S₀]; positivity) h1_ge).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        exact (mul_le_mul_of_nonneg_left hS0_le zero_le_two).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [T_bound, S₀]; positivity))
      · obtain ⟨ht_f, ht_g⟩ := htech hΩ hPΩ hQΩ hPnΩ hfg hfgn (hαk ▸ hk_pos) (hαk ▸ hks)
        have heq_af : a_f = sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α f x -
            Analysis.euclideanPartialDeriv α fn x|) '' Ω) := by
          dsimp only [a_f]; congr 1; ext t; simp only [mem_image]
          refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
          rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
            Analysis.euclideanPartialDeriv_def,
            iteratedFDeriv_sub_apply (hfn_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
              (hf_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
            sub_apply, abs_sub_comm]
        have heq_ag : a_g = sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α g y -
            Analysis.euclideanPartialDeriv α gn y|) '' Ω) := by
          dsimp only [a_g]; congr 1; ext t; simp only [mem_image]
          refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
          rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
            Analysis.euclideanPartialDeriv_def,
            iteratedFDeriv_sub_apply (hgn_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
              (hg_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
            sub_apply, abs_sub_comm]
        rw [← heq_af, hαk] at ht_f
        rw [← heq_ag, hαk] at ht_g
        have hpow_k : D ^ (2 * k) ≤ (1 + D) ^ (2 * s) :=
          (pow_le_pow_left₀ hD_nn (by linarith) (2 * k)).trans
            (pow_le_pow_right₀ (by linarith) (by omega))
        have hpow1_k : (1 + D) ^ (2 * k) ≤ (1 + D) ^ (2 * s) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have h1_exp : 1 ≤ Real.exp (2 * D ^ 2) := Real.one_le_exp (by positivity)
        have hb1 : c_tech * D ^ (2 * k) * M_h ^ 2 ≤ 2 * c_tech * T_bound := by
          dsimp only [T_bound]
          have hsub1 : 2 * S₀ ≤ 2 * (S₀ + (1 + D) ^ (2 * s) * dual ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) zero_le_two
          calc c_tech * D ^ (2 * k) * M_h ^ 2
            _ ≤ c_tech * (1 + D) ^ (2 * s) * 1 * (2 * S₀) := by
                have := mul_le_mul (mul_le_mul_of_nonneg_left hpow_k hc_tech_pos.le) hMh_sq
                  (sq_nonneg _) (by positivity)
                linarith
            _ ≤ c_tech * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
                  (2 * (S₀ + (1 + D) ^ (2 * s) * dual ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1_exp (by positivity))
                  hsub1 (by dsimp only [S₀]; positivity) (by positivity)
            _ = 2 * c_tech * ((1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
                  (S₀ + (1 + D) ^ (2 * s) * dual ^ 2)) := by ring
        have hb2 : c_tech * (1 + D) ^ (2 * k) * Real.exp (2 * D ^ 2) *
            (M_h ^ 2 + (1 + D) ^ (2 * s) * dual ^ 2) ≤ 2 * c_tech * T_bound := by
          dsimp only [T_bound]
          have hsub2 : M_h ^ 2 + (1 + D) ^ (2 * s) * dual ^ 2 ≤
              2 * (S₀ + (1 + D) ^ (2 * s) * dual ^ 2) := by
            linarith [mul_nonneg (pow_nonneg h1D_pos.le (2 * s)) (sq_nonneg dual)]
          calc c_tech * (1 + D) ^ (2 * k) * Real.exp (2 * D ^ 2) *
                (M_h ^ 2 + (1 + D) ^ (2 * s) * dual ^ 2)
            _ ≤ c_tech * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
                  (2 * (S₀ + (1 + D) ^ (2 * s) * dual ^ 2)) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow1_k hc_tech_pos.le) (Real.exp_nonneg _))
                  hsub2 (by positivity) (by positivity)
            _ = 2 * c_tech * ((1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
                  (S₀ + (1 + D) ^ (2 * s) * dual ^ 2)) := by ring
        have h1_af : a_f ^ 2 ≤ 2 * c_tech * T_bound :=
          (ht_f : a_f ^ 2 ≤ c_tech * D ^ (2 * k) * M_h ^ 2).trans hb1
        have h1_ag : a_g ^ 2 ≤ 2 * c_tech * T_bound :=
          (ht_g : a_g ^ 2 ≤ c_tech * (1 + D) ^ (2 * k) * Real.exp (2 * D ^ 2) *
            (M_h ^ 2 + (1 + D) ^ (2 * s) * dual ^ 2)).trans hb2
        have hT_nn : 0 ≤ T_bound := by dsimp only [T_bound, S₀]; positivity
        linarith
    have hsum_norms : holderSmoothNorm s Ω (fn - f) + holderSmoothNorm s Ω (gn - g) ≤
        N_tot * Real.sqrt ((2 + 8 * c_tech) * T_bound) := by
      rw [holderSmoothNorm_def, holderSmoothNorm_def, Analysis.smoothNormOn_def,
        Analysis.smoothNormOn_def, ← Finset.sum_add_distrib]
      calc _ ≤ ∑ k ∈ Finset.range (s + 1),
            ∑ _ ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
              (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
              Real.sqrt ((2 + 8 * c_tech) * T_bound) :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun α hα ↦
              hpt_sum k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) α
                (Finset.mem_filter.1 hα).2
        _ = N_tot * Real.sqrt ((2 + 8 * c_tech) * T_bound) := by
            dsimp only [N_tot]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [nsmul_eq_mul]
    have hsq_sum := pow_le_pow_left₀ (add_nonneg hnf_nn hng_nn) hsum_norms 2
    rw [mul_pow, Real.sq_sqrt (by dsimp only [T_bound, S₀]; positivity)] at hsq_sum
    have hΔ_le_sum : Δ_sq ≤
        (holderSmoothNorm s Ω (fn - f) + holderSmoothNorm s Ω (gn - g)) ^ 2 := by
      dsimp only [Δ_sq]; nlinarith
    have hT_nn : 0 ≤ T_bound := by dsimp only [T_bound, S₀]; positivity
    calc Δ_sq ≤ N_tot ^ 2 * ((2 + 8 * c_tech) * T_bound) := hΔ_le_sum.trans hsq_sum
      _ ≤ ((1 + N_tot ^ 2) * (2 + 8 * c_tech)) * T_bound :=
          (by ring_nf : N_tot ^ 2 * ((2 + 8 * c_tech) * T_bound) =
            (N_tot ^ 2 * (2 + 8 * c_tech)) * T_bound).le.trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hT_nn)
      _ = A_cs * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
            (S₀ + (1 + D) ^ (2 * s) * dual ^ 2) := by
          rw [← hA_eq]; dsimp only [T_bound]; ring
  clear hA_eq N_tot
  -- Combine Lemma 4.4 (`potential_dual_quadratic_upper`), `\eqref{eq:boundfgh}`, & Lemmas 4.7, 4.5
  have hquad_s := potential_dual_quadratic_upper hΩ hPΩ hQΩ hPnΩ hfg.1 hfgn.1
  have hquad_n := potential_dual_quadratic_upper hΩ hPnΩ hQΩ hPΩ hfgn.1 hfg.1
  have hLn_ge : 0 ≤ entropicDualObjective 1 Pn Q fn gn - entropicDualObjective 1 Pn Q f g := by
    have hnn_int : 0 ≤ ∫ z, ((f z.1 + g z.2) - (fn z.1 + gn z.2)) ^ 2
        ∂optimalGibbsPlan 1 Pn Q fn gn := integral_nonneg fun _ ↦ sq_nonneg _
    have hprod_le : -(1 / 2 : ℝ) * Real.exp
        (-sSup ((fun z : E × E ↦ |(f z.1 + g z.2) - (fn z.1 + gn z.2)|) '' (Ω ×ˢ Ω))) *
        ∫ z, ((f z.1 + g z.2) - (fn z.1 + gn z.2)) ^ 2 ∂optimalGibbsPlan 1 Pn Q fn gn ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_nonneg _)) hnn_int
    linarith [hquad_n]
  have hnf_le_sqrt : holderSmoothNorm s Ω (fn - f) ≤ Real.sqrt Δ_sq :=
    Real.le_sqrt_of_sq_le
      (by dsimp only [Δ_sq]; linarith [sq_nonneg (holderSmoothNorm s Ω (gn - g))])
  have hdual_gap_upp : entropicDualObjective 1 P Q f g - entropicDualObjective 1 P Q fn gn ≤
      dual * Real.sqrt Δ_sq := by
    have hlip := (potential_dual_diff_lipschitz s hΩ hPΩ hQΩ hPnΩ hfg.1 hfgn.1).2
    have h1 : entropicDualObjective 1 P Q f g - entropicDualObjective 1 P Q fn gn ≤
        dual * holderSmoothNorm s Ω (fn - f) := by dsimp only [dual]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hnf_le_sqrt hdual_nn)
  have hgibbs_low := gibbs_L2_ge_marginal_L2_sum hΩ hPΩ hQΩ hPnΩ hfg hfgn
  have hdual_gap_low : (1 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * D ^ 2) *
      ((∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q) ≤
      entropicDualObjective 1 P Q f g - entropicDualObjective 1 P Q fn gn := by
    have hexp_M : Real.exp (-2 * D ^ 2) ≤ Real.exp (-M_h) :=
      Real.exp_le_exp.2 (by linarith [hMh_2D2])
    have hπ_nn : 0 ≤ ∫ z, ((fn z.1 + gn z.2) - (f z.1 + g z.2)) ^ 2
        ∂optimalGibbsPlan 1 P Q f g := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : (1 / 2 : ℝ) * Real.exp (-M_h) *
        ∫ z, ((fn z.1 + gn z.2) - (f z.1 + g z.2)) ^ 2 ∂optimalGibbsPlan 1 P Q f g ≤
        entropicDualObjective 1 P Q f g - entropicDualObjective 1 P Q fn gn := by
      dsimp only [M_h]; linarith [hquad_s]
    have h2 : (1 / 2 : ℝ) * Real.exp (-2 * D ^ 2) *
        (Real.exp (-(3 / 2 : ℝ) * D ^ 2) *
          ((∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q)) ≤
        (1 / 2 : ℝ) * Real.exp (-M_h) *
          ∫ z, ((fn z.1 + gn z.2) - (f z.1 + g z.2)) ^ 2 ∂optimalGibbsPlan 1 P Q f g :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp_M (by norm_num)) hgibbs_low
        (mul_nonneg (Real.exp_nonneg _) (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _))) (by positivity)
    refine (le_of_eq ?_).trans (h2.trans h1)
    calc (1 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * D ^ 2) *
            ((∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q)
      _ = (1 / 2 : ℝ) * (Real.exp (-2 * D ^ 2) * Real.exp (-(3 / 2 : ℝ) * D ^ 2)) *
            ((∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q) := by
          rw [← Real.exp_add, show -2 * D ^ 2 + -(3 / 2 : ℝ) * D ^ 2 = -(7 / 2 : ℝ) * D ^ 2 by ring]
      _ = _ := by ring
  have hunif_ineq := hunif hΩ hPΩ hQΩ hPnΩ hfg hfgn
  have hS0_le : S₀ ≤ 4 * Real.exp ((11 / 2 : ℝ) * D ^ 2) * dual * Real.sqrt Δ_sq +
      2 * c_unif * Real.exp (2 * D ^ 2) * (1 + D) ^ (2 * s) * dual ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hunif_ineq
      (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * D ^ 2))
    have hm2 := (hm1.trans hdual_gap_low).trans hdual_gap_upp
    have hm3 := mul_le_mul_of_nonneg_left hm2
      (by positivity : 0 ≤ 4 * Real.exp ((11 / 2 : ℝ) * D ^ 2))
    have hexp_11 : Real.exp ((11 / 2 : ℝ) * D ^ 2) *
        Real.exp (-(7 / 2 : ℝ) * D ^ 2) * Real.exp (-2 * D ^ 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add,
        show (11 / 2 : ℝ) * D ^ 2 + -(7 / 2 : ℝ) * D ^ 2 + -2 * D ^ 2 = 0 by ring,
        Real.exp_zero]
    have hexp_2 : Real.exp ((11 / 2 : ℝ) * D ^ 2) *
        Real.exp (-(7 / 2 : ℝ) * D ^ 2) = Real.exp (2 * D ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlhs_simp : 4 * Real.exp ((11 / 2 : ℝ) * D ^ 2) *
        ((1 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * D ^ 2) *
          ((1 / 2 : ℝ) * Real.exp (-2 * D ^ 2) * S₀ -
            c_unif * (1 + D) ^ (2 * s) * dual ^ 2)) =
        S₀ - 2 * c_unif * Real.exp (2 * D ^ 2) * (1 + D) ^ (2 * s) * dual ^ 2 := by
      calc 4 * Real.exp ((11 / 2 : ℝ) * D ^ 2) *
              ((1 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * D ^ 2) *
                ((1 / 2 : ℝ) * Real.exp (-2 * D ^ 2) * S₀ -
                  c_unif * (1 + D) ^ (2 * s) * dual ^ 2))
        _ = (Real.exp ((11 / 2 : ℝ) * D ^ 2) * Real.exp (-(7 / 2 : ℝ) * D ^ 2) *
              Real.exp (-2 * D ^ 2)) * S₀ -
            2 * c_unif * (Real.exp ((11 / 2 : ℝ) * D ^ 2) * Real.exp (-(7 / 2 : ℝ) * D ^ 2)) *
              (1 + D) ^ (2 * s) * dual ^ 2 := by ring
        _ = S₀ - 2 * c_unif * Real.exp (2 * D ^ 2) * (1 + D) ^ (2 * s) * dual ^ 2 := by
            rw [hexp_11, hexp_2, one_mul]
    dsimp only [S₀, sup_f, sup_g, dual, D] at hlhs_simp hm3 ⊢
    linarith
  -- Solve quadratic inequality in `Real.sqrt Δ_sq`
  let U := (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * dual
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hΔ_U : Δ_sq ≤ (4 * A_cs * U) * Real.sqrt Δ_sq +
      A_cs * (2 * c_unif + 1) * U ^ 2 := by
    have hplug := hΔ_sq_le.trans <| mul_le_mul_of_nonneg_left
      (add_le_add hS0_le le_rfl)
      (mul_nonneg (mul_nonneg hA_pos.le (pow_nonneg h1D_pos.le _)) (Real.exp_nonneg _))
    have hexp_15 : Real.exp (2 * D ^ 2) * Real.exp ((11 / 2 : ℝ) * D ^ 2) =
        Real.exp ((15 / 2 : ℝ) * D ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_4_le : Real.exp (2 * D ^ 2) * Real.exp (2 * D ^ 2) ≤
        (Real.exp ((15 / 2 : ℝ) * D ^ 2)) ^ 2 := by
      rw [← Real.exp_add, sq (Real.exp _), ← Real.exp_add]
      exact Real.exp_le_exp.2 (by have := sq_nonneg D; linarith)
    have hexp_2_le : Real.exp (2 * D ^ 2) ≤ (Real.exp ((15 / 2 : ℝ) * D ^ 2)) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add]
      exact Real.exp_le_exp.2 (by have := sq_nonneg D; linarith)
    have ht_split : A_cs * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
        (4 * Real.exp ((11 / 2 : ℝ) * D ^ 2) * dual * Real.sqrt Δ_sq +
          2 * c_unif * Real.exp (2 * D ^ 2) * (1 + D) ^ (2 * s) * dual ^ 2 +
          (1 + D) ^ (2 * s) * dual ^ 2) ≤
        (4 * A_cs * U) * Real.sqrt Δ_sq + A_cs * (2 * c_unif + 1) * U ^ 2 := by
      have hpart1 : A_cs * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
          (4 * Real.exp ((11 / 2 : ℝ) * D ^ 2) * dual * Real.sqrt Δ_sq) =
          (4 * A_cs * U) * Real.sqrt Δ_sq := by
        dsimp only [U]
        calc A_cs * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
                (4 * Real.exp ((11 / 2 : ℝ) * D ^ 2) * dual * Real.sqrt Δ_sq)
          _ = 4 * A_cs * (1 + D) ^ (2 * s) *
                (Real.exp (2 * D ^ 2) * Real.exp ((11 / 2 : ℝ) * D ^ 2)) *
                dual * Real.sqrt Δ_sq := by ring
          _ = (4 * A_cs * ((1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * dual)) *
                Real.sqrt Δ_sq := by rw [hexp_15]; ring
      have hpart2 : A_cs * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
          (2 * c_unif * Real.exp (2 * D ^ 2) * (1 + D) ^ (2 * s) * dual ^ 2 +
            (1 + D) ^ (2 * s) * dual ^ 2) ≤
          A_cs * (2 * c_unif + 1) * U ^ 2 := by
        dsimp only [U]
        have hU2 : (((1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * dual)) ^ 2 =
            ((1 + D) ^ (2 * s)) ^ 2 * (Real.exp ((15 / 2 : ℝ) * D ^ 2)) ^ 2 * dual ^ 2 := by ring
        rw [hU2]
        have he_comb : 2 * c_unif * (Real.exp (2 * D ^ 2) * Real.exp (2 * D ^ 2)) +
            Real.exp (2 * D ^ 2) ≤
            (2 * c_unif + 1) * (Real.exp ((15 / 2 : ℝ) * D ^ 2)) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hexp_4_le (mul_nonneg zero_le_two hc_unif_pos.le)
          linarith [hexp_2_le]
        calc A_cs * (1 + D) ^ (2 * s) * Real.exp (2 * D ^ 2) *
                (2 * c_unif * Real.exp (2 * D ^ 2) * (1 + D) ^ (2 * s) * dual ^ 2 +
                  (1 + D) ^ (2 * s) * dual ^ 2)
          _ = (A_cs * ((1 + D) ^ (2 * s)) ^ 2 * dual ^ 2) *
                (2 * c_unif * (Real.exp (2 * D ^ 2) * Real.exp (2 * D ^ 2)) +
                  Real.exp (2 * D ^ 2)) := by ring
          _ ≤ (A_cs * ((1 + D) ^ (2 * s)) ^ 2 * dual ^ 2) *
                ((2 * c_unif + 1) * (Real.exp ((15 / 2 : ℝ) * D ^ 2)) ^ 2) :=
              mul_le_mul_of_nonneg_left he_comb
                (mul_nonneg (mul_nonneg hA_pos.le (sq_nonneg _)) (sq_nonneg _))
          _ = A_cs * (2 * c_unif + 1) *
                (((1 + D) ^ (2 * s)) ^ 2 * (Real.exp ((15 / 2 : ℝ) * D ^ 2)) ^ 2 * dual ^ 2) := by
              ring
      linarith
    exact hplug.trans ht_split
  have hyoung : (4 * A_cs * U) * Real.sqrt Δ_sq ≤ Δ_sq / 2 + 8 * A_cs ^ 2 * U ^ 2 := by
    have h1 : 0 ≤ (Real.sqrt Δ_sq - 4 * A_cs * U) ^ 2 / 2 := div_nonneg (sq_nonneg _) zero_le_two
    have h2 : (Real.sqrt Δ_sq - 4 * A_cs * U) ^ 2 / 2 =
        (Real.sqrt Δ_sq) ^ 2 / 2 - (4 * A_cs * U) * Real.sqrt Δ_sq + 8 * A_cs ^ 2 * U ^ 2 := by
      ring
    rw [h2, Real.sq_sqrt hΔ_sq_nn] at h1
    linarith
  have hΔ_final : Δ_sq ≤ K_quad * U ^ 2 := by
    dsimp only [K_quad]; linarith
  have hsqrt_le := Real.sqrt_le_sqrt hΔ_final
  rw [Real.sqrt_mul hKquad_nn, Real.sqrt_sq hU_nn] at hsqrt_le
  exact hsqrt_le.trans ((mul_le_mul_of_nonneg_right
    (by linarith : Real.sqrt K_quad ≤ Real.sqrt K_quad + 1) hU_nn).trans_eq
    (by dsimp only [U, D, dual]; ring))

private lemma holderSmoothNorm_add_const_le {d : ℕ} (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (c : ℝ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    holderSmoothNorm s Ω (fun x ↦ h x + c) ≤ holderSmoothNorm s Ω h + |c| := by
  rw [holderSmoothNorm_def, holderSmoothNorm_def, Analysis.smoothNormOn_def,
    Analysis.smoothNormOn_def]
  have hterm : ∀ k ∈ Finset.range (s + 1),
      (∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
        sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α (fun z ↦ h z + c) x|) '' Ω)) ≤
      (∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
        sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α h x|) '' Ω)) +
      (if k = 0 then |c| else 0) := fun k _ ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hflt : (Fintype.piFinset fun _ : Fin d ↦ Finset.range (0 + 1)).filter
          (fun α : Fin d → ℕ ↦ ∑ i, α i = 0) = {0} := by
        ext α; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ Nat.lt_one_iff.1 (h.1 i), fun h ↦ by subst h; simp⟩
      rw [hflt, Finset.sum_singleton, Finset.sum_singleton]
      simp only [↓reduceIte, Analysis.euclideanPartialDeriv_zero]
      refine csSup_le (hΩ_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (abs_add_le (h x) c).trans (add_le_add
        (le_csSup (hΩ.image hh.continuous.abs).bddAbove ⟨x, hx, rfl⟩) le_rfl)
    · simp only [hk_pos.ne', ↓reduceIte, add_zero]
      refine Finset.sum_le_sum fun α hα ↦ le_of_eq ?_
      congr 1; ext t; simp only [mem_image]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      have hα_ne : ∑ i, α i ≠ 0 := by rw [(Finset.mem_filter.1 hα).2]; omega
      rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
        show (fun z ↦ h z + c) = h + fun _ ↦ c from rfl,
        iteratedFDeriv_add_apply (hh.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          contDiffAt_const,
        congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) hα_ne c) x]
      simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  have hsum_ite : (∑ k ∈ Finset.range (s + 1), if k = 0 then |c| else 0) = |c| := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_range.2 (Nat.succ_pos s)))
  rw [hsum_ite]

private lemma holderSmoothNorm_add_le {d : ℕ} (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₁ : ContDiff ℝ (⊤ : ℕ∞) h₁) (hh₂ : ContDiff ℝ (⊤ : ℕ∞) h₂) :
    holderSmoothNorm s Ω (h₁ + h₂) ≤ holderSmoothNorm s Ω h₁ + holderSmoothNorm s Ω h₂ := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp [holderSmoothNorm_def, Analysis.smoothNormOn_def]
  · rw [holderSmoothNorm_def, holderSmoothNorm_def, holderSmoothNorm_def,
      Analysis.smoothNormOn_def, Analysis.smoothNormOn_def, Analysis.smoothNormOn_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ ↦ csSup_le (hΩ_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hadd_d : Analysis.euclideanPartialDeriv α (h₁ + h₂) x =
        Analysis.euclideanPartialDeriv α h₁ x + Analysis.euclideanPartialDeriv α h₂ x := by
      rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
        Analysis.euclideanPartialDeriv_def,
        iteratedFDeriv_add_apply (hh₁.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          (hh₂.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
        add_apply]
    dsimp only; rw [hadd_d]
    exact (abs_add_le _ _).trans (add_le_add
      (le_csSup (hΩ.image (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hh₁.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove ⟨x, hx, rfl⟩)
      (le_csSup (hΩ.image (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hh₂.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove ⟨x, hx, rfl⟩))

private lemma holderSmoothNorm_mono_set {d : ℕ} (s : ℕ)
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hsub : Ω ⊆ K)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    holderSmoothNorm s Ω h ≤ holderSmoothNorm s K h := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hemp : holderSmoothNorm s (∅ : Set (EuclideanSpace ℝ (Fin d))) h = 0 := by
      simp [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    rw [hemp]
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    · rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
      rcases hK_ne with ⟨u₀, hu₀⟩
      exact (abs_nonneg _).trans (le_csSup (hK.image
        (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
          (hh.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove ⟨u₀, hu₀, rfl⟩)
  · rw [holderSmoothNorm_def, holderSmoothNorm_def, Analysis.smoothNormOn_def,
      Analysis.smoothNormOn_def]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
    exact csSup_le_csSup (hK.image
      (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hh.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
      (hΩ_ne.image _) (Set.image_mono hsub)

private lemma isOptimalPotentialPair_symm_shift {d : ℕ}
    {M₁ M₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (huv : IsOptimalPotentialPair 1 M₁ M₂ u v) (c : ℝ) :
    IsOptimalPotentialPair 1 M₂ M₁ (fun y ↦ v y + c) (fun x ↦ u x - c) := by
  rw [isOptimalPotentialPair_iff] at huv ⊢
  refine ⟨huv.2.1.add_const c, huv.1.sub_const c,
    huv.2.2.2.1.add (integrable_const c), huv.2.2.1.sub (integrable_const c),
    fun y ↦ ?_, fun x ↦ ?_⟩
  · have hcol := huv.2.2.2.2.2 y
    have heq : (fun x ↦ Real.exp (((v y + c) + (u x - c) - ‖y - x‖ ^ 2 / 2) / (1 : ℝ≥0))) =
        fun x ↦ Real.exp ((u x + v y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)) :=
      funext fun x ↦ by rw [norm_sub_rev y x]; congr 1; ring
    rwa [heq]
  · have hrow := huv.2.2.2.2.1 x
    have heq : (fun y ↦ Real.exp (((v y + c) + (u x - c) - ‖y - x‖ ^ 2 / 2) / (1 : ℝ≥0))) =
        fun y ↦ Real.exp ((u x + v y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)) :=
      funext fun y ↦ by rw [norm_sub_rev y x]; congr 1; ring
    rwa [heq]

/-- Deterministic two-sample stability bound `\eqref{bound_for_fnn}`
(`sinkhornFINAL.tex:896–908`). -/
theorem zeroMean_holderSmoothNorm_diff_twoSample_le {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q Pn Qm : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        [IsProbabilityMeasure Pn] [IsProbabilityMeasure Qm],
      P Ωᶜ = 0 → Q Ωᶜ = 0 → Pn Ωᶜ = 0 → Qm Ωᶜ = 0 →
      ∀ {f g fnm gnm : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f g →
      IsZeroMeanOptimalPotentialPair Pn Qm fnm gnm →
        (holderSmoothNorm s Ω (fnm - f)) ^ 2 ≤
          c_ds * (1 + Metric.diam Ω) ^ (4 * s) * Real.exp (15 * Metric.diam Ω ^ 2) *
            ((holderDualNorm s Ω P Pn) ^ 2 + (holderDualNorm s Ω Q Qm) ^ 2) ∧
        (holderSmoothNorm s Ω (gnm - g)) ^ 2 ≤
          c_ds * (1 + Metric.diam Ω) ^ (4 * s) * Real.exp (15 * Metric.diam Ω ^ 2) *
            ((holderDualNorm s Ω P Pn) ^ 2 + (holderDualNorm s Ω Q Qm) ^ 2) := by
  obtain ⟨c₁, hc₁_pos, h1s⟩ := zeroMean_holderSmoothNorm_diff_le (d := d) s
  choose C_ord hC_pos hreg_ord using fun α : Fin d → ℕ ↦ compact_potential_regularity (d := d) α
  let S_idx := Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)
  let N_tot : ℝ := ∑ k ∈ Finset.range (s + 1),
    (((Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
      (fun α : Fin d → ℕ ↦ ∑ i, α i = k)).card : ℝ)
  obtain ⟨C_gn, hCgn_eq⟩ : ∃ C_gn : ℝ,
      C_gn = 1 + N_tot * (2 * (1 + ∑ α ∈ S_idx, C_ord α)) := ⟨_, rfl⟩
  let C_2 : ℝ := 2 * c₁ + C_gn
  refine ⟨2 * (max c₁ C_2) ^ 2 + 1, by positivity,
    fun {Ω} hΩ {P Q Pn Qm} _ _ _ _ hPΩ hQΩ hPnΩ hQmΩ {f g fnm gnm} hfg hfnm ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hΩ_ne, hf_c, hg_c, -⟩ := hreg_ord 0 hΩ hPΩ hQΩ hfg.1
  obtain ⟨-, hfnm_c, hgnm_c, -⟩ := hreg_ord 0 hΩ hPnΩ hQmΩ hfnm.1
  obtain ⟨σPn, hPn_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hPnΩ
  obtain ⟨σQ, hQ_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hQΩ
  obtain ⟨hfn_c, hgn_c, hfgn, _, _⟩ := zeroMeanPotentialPair_spec hPn_sub hQ_sub
  let fn := zeroMeanPotentialLeft Pn Q
  let gn := zeroMeanPotentialRight Pn Q
  let D := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  -- Step 1: `(fn - f, gn - g)` controlled by `P - Pn`
  have hstep1 := h1s hΩ hPΩ hQΩ hPnΩ hfg hfgn
  have hfn_f : holderSmoothNorm s Ω (fn - f) ≤
      c₁ * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * holderDualNorm s Ω P Pn :=
    (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (holderSmoothNorm s Ω (gn - g))])).trans hstep1
  have hgn_g : holderSmoothNorm s Ω (gn - g) ≤
      c₁ * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * holderDualNorm s Ω P Pn :=
    (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (holderSmoothNorm s Ω (fn - f))])).trans hstep1
  -- Step 2: Shifted swapped pairs `(u₁, v₁)` for `(Q, Pn)` and `(u₂, v₂)` for `(Qm, Pn)`
  let c₁_sh := ∫ x, fn x ∂Pn
  let c₂_sh := ∫ x, fnm x ∂Pn
  let u₁ : E → ℝ := fun y ↦ gn y + c₁_sh
  let v₁ : E → ℝ := fun x ↦ fn x - c₁_sh
  let u₂ : E → ℝ := fun y ↦ gnm y + c₂_sh
  let v₂ : E → ℝ := fun x ↦ fnm x - c₂_sh
  have hopt_fn := (isOptimalPotentialPair_iff 1 Pn Q fn gn).1 hfgn.1
  have hopt_fnm := (isOptimalPotentialPair_iff 1 Pn Qm fnm gnm).1 hfnm.1
  have huv₁ : IsZeroMeanOptimalPotentialPair Q Pn u₁ v₁ := by
    refine ⟨isOptimalPotentialPair_symm_shift hfgn.1 c₁_sh, ?_⟩
    dsimp only [v₁]
    rw [integral_sub hopt_fn.2.2.1 (integrable_const c₁_sh), integral_const]
    have h1 : Pn.real univ = 1 := by simp
    rw [smul_eq_mul, h1, one_mul]; dsimp only [c₁_sh]; ring
  have huv₂ : IsZeroMeanOptimalPotentialPair Qm Pn u₂ v₂ := by
    refine ⟨isOptimalPotentialPair_symm_shift hfnm.1 c₂_sh, ?_⟩
    dsimp only [v₂]
    rw [integral_sub hopt_fnm.2.2.1 (integrable_const c₂_sh), integral_const]
    have h1 : Pn.real univ = 1 := by simp
    rw [smul_eq_mul, h1, one_mul]; dsimp only [c₂_sh]; ring
  have hstep2 := h1s hΩ hQΩ hPnΩ hQmΩ huv₁ huv₂
  have hu_diff : holderSmoothNorm s Ω (u₂ - u₁) ≤
      c₁ * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * holderDualNorm s Ω Q Qm :=
    (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (holderSmoothNorm s Ω (v₂ - v₁))])).trans hstep2
  have hv_diff : holderSmoothNorm s Ω (v₂ - v₁) ≤
      c₁ * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * holderDualNorm s Ω Q Qm :=
    (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (holderSmoothNorm s Ω (u₂ - u₁))])).trans hstep2
  -- Bound the shift difference `δ := c₂_sh - c₁_sh`
  let δ := c₂_sh - c₁_sh
  have hQm_ae : ∀ᵐ y ∂Qm, y ∈ Ω := by rwa [ae_iff]
  have hgn_Qm_int : Integrable gn Qm :=
    (integrable_const (sSup ((fun y ↦ |gn y|) '' Ω))).mono' hgn_c.continuous.aestronglyMeasurable
      (hQm_ae.mono fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact le_csSup (hΩ.image hgn_c.continuous.abs).bddAbove ⟨y, hy, rfl⟩)
  have hu_Qm_int : Integrable (u₂ - u₁) Qm := by
    have heq : u₂ - u₁ = fun y ↦ (gnm y - gn y) + δ := funext fun y ↦ by
      dsimp only [Pi.sub_apply, u₂, u₁, δ]; ring
    rw [heq]
    exact (hopt_fnm.2.2.2.1.sub hgn_Qm_int).add (integrable_const δ)
  have hδ_id : δ = (∫ y, (u₂ - u₁) y ∂Qm) + (∫ y, gn y ∂Qm - ∫ y, gn y ∂Q) := by
    have heq : (u₂ - u₁) = fun y ↦ (gnm y - gn y) + δ := funext fun y ↦ by
      dsimp only [Pi.sub_apply, u₂, u₁, δ]; ring
    have hgn_diff_int : Integrable (fun y ↦ gnm y - gn y) Qm :=
      hopt_fnm.2.2.2.1.sub hgn_Qm_int
    rw [heq, integral_add hgn_diff_int (integrable_const δ),
      integral_sub hopt_fnm.2.2.2.1 hgn_Qm_int, integral_const, hfnm.2, hfgn.2]
    have h1 : Qm.real univ = 1 := by simp
    rw [smul_eq_mul, h1, one_mul]; ring
  have hu_int_le : |∫ y, (u₂ - u₁) y ∂Qm| ≤ holderSmoothNorm s Ω (u₂ - u₁) := by
    have hu_c : ContDiff ℝ (⊤ : ℕ∞) (u₂ - u₁) :=
      (hgnm_c.add contDiff_const).sub (hgn_c.add contDiff_const)
    have h0_le : sSup ((fun y ↦ |(u₂ - u₁) y|) '' Ω) ≤ holderSmoothNorm s Ω (u₂ - u₁) := by
      rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
      have h0_m : 0 ∈ Finset.range (s + 1) := Finset.mem_range.2 (Nat.succ_pos s)
      have hα_m : (0 : Fin d → ℕ) ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (0 + 1)).filter
          (fun α : Fin d → ℕ ↦ ∑ i, α i = 0) :=
        Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_range.2 Nat.one_pos,
          Finset.sum_const_zero⟩
      have hnn : ∀ (k : ℕ) (α : Fin d → ℕ),
          0 ≤ sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α (u₂ - u₁) y|) '' Ω) :=
        fun _ α ↦ by
          rcases hΩ_ne with ⟨u₀, hu₀⟩
          exact (abs_nonneg _).trans (le_csSup (hΩ.image
            (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
              (hu_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove ⟨u₀, hu₀, rfl⟩)
      have heq0 : sSup ((fun y ↦ |(u₂ - u₁) y|) '' Ω) =
          sSup ((fun y ↦ |Analysis.euclideanPartialDeriv 0 (u₂ - u₁) y|) '' Ω) := by
        congr 1; congr 1; ext y; rw [Analysis.euclideanPartialDeriv_zero]
      have hle_inner : sSup ((fun y ↦ |Analysis.euclideanPartialDeriv 0 (u₂ - u₁) y|) '' Ω) ≤
          ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (0 + 1)).filter
            (fun α : Fin d → ℕ ↦ ∑ i, α i = 0),
            sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α (u₂ - u₁) y|) '' Ω) :=
        Finset.single_le_sum (fun α _ ↦ hnn 0 α) hα_m
      have hle_outer := Finset.single_le_sum
        (f := fun k ↦ ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
          (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
          sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α (u₂ - u₁) y|) '' Ω))
        (fun k _ ↦ Finset.sum_nonneg fun α _ ↦ hnn k α) h0_m
      exact heq0.le.trans (hle_inner.trans hle_outer)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (hQm_ae.mono fun y hy ↦ by
      rw [Real.norm_eq_abs]
      exact (le_csSup (hΩ.image hu_c.continuous.abs).bddAbove ⟨y, hy, rfl⟩).trans h0_le)).trans_eq
      (by simp only [probReal_univ, mul_one])
  have hgn_norm : holderSmoothNorm s Ω gn ≤
      C_gn * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) := by
    obtain ⟨_, hgn_sup⟩ := zeroMean_potential_sup_le hΩ hPnΩ hQΩ hfgn
    let B_ord : ℝ := 2 * (1 + ∑ α ∈ S_idx, C_ord α)
    have hterm : ∀ k ∈ Finset.range (s + 1),
        (∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
          (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
          sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α gn y|) '' Ω)) ≤
        (if k = 0 then Real.exp ((15 / 2 : ℝ) * D ^ 2) else 0) +
          (((Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
            (fun α : Fin d → ℕ ↦ ∑ i, α i = k)).card : ℝ) *
            (B_ord * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2)) := fun k hk ↦ by
      have hks : k ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hflt : (Fintype.piFinset fun _ : Fin d ↦ Finset.range (0 + 1)).filter
            (fun α : Fin d → ℕ ↦ ∑ i, α i = 0) = {0} := by
          ext α; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Finset.mem_singleton]
          exact ⟨fun h ↦ funext fun i ↦ Nat.lt_one_iff.1 (h.1 i), fun h ↦ by subst h; simp⟩
        rw [hflt, Finset.sum_singleton]
        simp only [↓reduceIte, Analysis.euclideanPartialDeriv_zero]
        have h0_bd : sSup ((fun y ↦ |gn y|) '' Ω) ≤ Real.exp ((15 / 2 : ℝ) * D ^ 2) := by
          refine csSup_le (hΩ_ne.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          have h1 := hgn_sup y (subset_convexHull ℝ Ω hy)
          have h2 := Real.add_one_le_exp ((15 / 2 : ℝ) * D ^ 2)
          linarith [sq_nonneg D]
        have hpos_r : 0 ≤ (((({0} : Finset (Fin d → ℕ)).card : ℝ)) *
            (B_ord * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2))) := by
          have : 0 ≤ ∑ α ∈ S_idx, C_ord α := Finset.sum_nonneg fun α _ ↦ (hC_pos α).le
          dsimp only [B_ord]; positivity
        linarith
      · simp only [hk_pos.ne', ↓reduceIte, zero_add]
        calc _ ≤ ∑ _ ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
              (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
              (B_ord * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2)) :=
            Finset.sum_le_sum fun α hα ↦ csSup_le (hΩ_ne.image _) (by
              rintro _ ⟨y, hy, rfl⟩; dsimp only
              have hαk : ∑ i, α i = k := (Finset.mem_filter.1 hα).2
              obtain ⟨-, -, -, -, -, -, hder⟩ := hreg_ord α hΩ hPnΩ hQΩ hfgn.1
              have h1 := (hder (by omega) y (subset_convexHull ℝ Ω hy)).2
              rw [hαk] at h1
              have hα_m : α ∈ S_idx := Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 <| by
                have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
                omega
              have hCα : C_ord α ≤ 1 + ∑ β ∈ S_idx, C_ord β := by
                linarith [Finset.single_le_sum (fun β _ ↦ (hC_pos β).le) hα_m]
              have hp : 1 + D ^ k ≤ 2 * (1 + D) ^ (2 * s) := by
                have : 1 ≤ (1 + D) ^ (2 * s) := one_le_pow₀ (by linarith)
                have : D ^ k ≤ (1 + D) ^ (2 * s) :=
                  (pow_le_pow_left₀ hD_nn (by linarith) k).trans
                    (pow_le_pow_right₀ (by linarith) (by omega))
                linarith
              have h1_e : 1 ≤ Real.exp ((15 / 2 : ℝ) * D ^ 2) := Real.one_le_exp (by positivity)
              have h2 := h1.trans (mul_le_mul hCα hp (by positivity) (by linarith [(hC_pos α).le]))
              have h3 : (1 + ∑ β ∈ S_idx, C_ord β) * (2 * (1 + D) ^ (2 * s)) =
                  B_ord * (1 + D) ^ (2 * s) * 1 := by dsimp only [B_ord]; ring
              rw [h3] at h2
              exact h2.trans (mul_le_mul_of_nonneg_left h1_e
                (by have : 0 ≤ ∑ β ∈ S_idx, C_ord β := Finset.sum_nonneg fun β _ ↦ (hC_pos β).le
                    dsimp only [B_ord]; positivity)))
          _ = _ := by simp [nsmul_eq_mul]
    rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsum_ite : (∑ k ∈ Finset.range (s + 1),
        if k = 0 then Real.exp ((15 / 2 : ℝ) * D ^ 2) else 0) =
        Real.exp ((15 / 2 : ℝ) * D ^ 2) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_range.2 (Nat.succ_pos s)))
    rw [hsum_ite]
    have h1_pow : 1 ≤ (1 + D) ^ (2 * s) := one_le_pow₀ (by linarith)
    have h1_le : Real.exp ((15 / 2 : ℝ) * D ^ 2) ≤
        1 * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) := by
      rw [one_mul]; exact le_mul_of_one_le_left (Real.exp_nonneg _) h1_pow
    rw [hCgn_eq]
    dsimp only [N_tot, B_ord] at h1_le ⊢
    linarith
  have hdualQ_nn := (holderDualNorm_properties s hΩ hΩ_ne hQΩ hQmΩ hPΩ).1
  have hδ_le : |δ| ≤ (c₁ + C_gn) * (1 + D) ^ (2 * s) *
      Real.exp ((15 / 2 : ℝ) * D ^ 2) * holderDualNorm s Ω Q Qm := by
    rw [hδ_id]
    have h2_bd : |∫ y, gn y ∂Qm - ∫ y, gn y ∂Q| ≤
        C_gn * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) *
          holderDualNorm s Ω Q Qm :=
      (((holderDualNorm_properties s hΩ hΩ_ne hQΩ hQmΩ hPΩ).2.2.2
        (hgn_c.of_le (WithTop.coe_le_coe.2 le_top))).trans
        (mul_le_mul_of_nonneg_left hgn_norm hdualQ_nn)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add (hu_int_le.trans hu_diff) h2_bd).trans_eq (by ring))
  -- Combine `fnm - f = (fn - f) + ((v₂ - v₁) + δ)` and `gnm - g = (gn - g) + ((u₂ - u₁) + (-δ))`
  have hfnm_fn : holderSmoothNorm s Ω (fnm - fn) ≤
      C_2 * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * holderDualNorm s Ω Q Qm := by
    have heq : fnm - fn = fun x ↦ (v₂ - v₁) x + δ := funext fun x ↦ by
      dsimp only [Pi.sub_apply, v₂, v₁, δ]; ring
    rw [heq]
    exact (holderSmoothNorm_add_const_le s hΩ hΩ_ne δ
      ((hfnm_c.sub contDiff_const).sub (hfn_c.sub contDiff_const))).trans
      ((add_le_add hv_diff hδ_le).trans_eq (by dsimp only [C_2]; ring))
  have hgnm_gn : holderSmoothNorm s Ω (gnm - gn) ≤
      C_2 * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * holderDualNorm s Ω Q Qm := by
    have heq : gnm - gn = fun y ↦ (u₂ - u₁) y + (-δ) := funext fun y ↦ by
      dsimp only [Pi.sub_apply, u₂, u₁, δ]; ring
    rw [heq]
    have h1 := holderSmoothNorm_add_const_le s hΩ hΩ_ne (-δ) (h := u₂ - u₁)
      ((hgnm_c.add contDiff_const).sub (hgn_c.add contDiff_const))
    rw [abs_neg] at h1
    exact h1.trans ((add_le_add hu_diff hδ_le).trans_eq (by dsimp only [C_2]; ring))
  have hdualP_nn := (holderDualNorm_properties s hΩ hΩ_ne hPΩ hPnΩ hQΩ).1
  let M_c := max c₁ C_2
  let F_D := (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2)
  have hFD_nn : 0 ≤ F_D := by dsimp only [F_D]; positivity
  have hFD_sq : F_D ^ 2 = (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) := by
    dsimp only [F_D]
    rw [mul_pow, ← pow_mul, show 2 * s * 2 = 4 * s by omega,
      sq (Real.exp _), ← Real.exp_add,
      show (15 / 2 : ℝ) * D ^ 2 + (15 / 2 : ℝ) * D ^ 2 = 15 * D ^ 2 by ring]
  have hsq_pair : ∀ {h_tot h_a h_b : E → ℝ},
      h_tot = h_a + h_b → ContDiff ℝ (⊤ : ℕ∞) h_tot →
      ContDiff ℝ (⊤ : ℕ∞) h_a → ContDiff ℝ (⊤ : ℕ∞) h_b →
      holderSmoothNorm s Ω h_a ≤ c₁ * F_D * holderDualNorm s Ω P Pn →
      holderSmoothNorm s Ω h_b ≤ C_2 * F_D * holderDualNorm s Ω Q Qm →
      (holderSmoothNorm s Ω h_tot) ^ 2 ≤
        (2 * M_c ^ 2 + 1) * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) *
          ((holderDualNorm s Ω P Pn) ^ 2 + (holderDualNorm s Ω Q Qm) ^ 2) := by
    intro h_tot h_a h_b h_eq htot_c ha_c hb_c ha_bd hb_bd
    have hnn : 0 ≤ holderSmoothNorm s Ω h_tot := by
      rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
      rcases hΩ_ne with ⟨u₀, hu₀⟩
      exact (abs_nonneg _).trans (le_csSup (hΩ.image
        (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
          (htot_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove ⟨u₀, hu₀, rfl⟩)
    have hsum : holderSmoothNorm s Ω h_tot ≤
        M_c * F_D * (holderDualNorm s Ω P Pn + holderDualNorm s Ω Q Qm) := by
      rw [h_eq]
      refine (holderSmoothNorm_add_le s hΩ ha_c hb_c).trans ?_
      have h1 : c₁ * F_D * holderDualNorm s Ω P Pn ≤ M_c * F_D * holderDualNorm s Ω P Pn :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left c₁ C_2) hFD_nn) hdualP_nn
      have h2 : C_2 * F_D * holderDualNorm s Ω Q Qm ≤ M_c * F_D * holderDualNorm s Ω Q Qm :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right c₁ C_2) hFD_nn) hdualQ_nn
      linarith
    have hsq := pow_le_pow_left₀ hnn hsum 2
    have h2ab : (holderDualNorm s Ω P Pn + holderDualNorm s Ω Q Qm) ^ 2 ≤
        2 * ((holderDualNorm s Ω P Pn) ^ 2 + (holderDualNorm s Ω Q Qm) ^ 2) := by
      nlinarith [sq_nonneg (holderDualNorm s Ω P Pn - holderDualNorm s Ω Q Qm)]
    calc (holderSmoothNorm s Ω h_tot) ^ 2
      _ ≤ (M_c * F_D) ^ 2 * (holderDualNorm s Ω P Pn + holderDualNorm s Ω Q Qm) ^ 2 := by
          simpa only [mul_pow] using hsq
      _ ≤ M_c ^ 2 * F_D ^ 2 *
            (2 * ((holderDualNorm s Ω P Pn) ^ 2 + (holderDualNorm s Ω Q Qm) ^ 2)) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h2ab (by positivity)
      _ = (2 * M_c ^ 2) * ((1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) *
            ((holderDualNorm s Ω P Pn) ^ 2 + (holderDualNorm s Ω Q Qm) ^ 2)) := by
          rw [hFD_sq]; ring
      _ ≤ (2 * M_c ^ 2 + 1) * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) *
            ((holderDualNorm s Ω P Pn) ^ 2 + (holderDualNorm s Ω Q Qm) ^ 2) := by
          have : 0 ≤ (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) *
              ((holderDualNorm s Ω P Pn) ^ 2 + (holderDualNorm s Ω Q Qm) ^ 2) := by positivity
          linarith
  exact ⟨hsq_pair (h_tot := fnm - f) (h_a := fn - f) (h_b := fnm - fn)
      (funext fun x ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
      (hfnm_c.sub hf_c) (hfn_c.sub hf_c) (hfnm_c.sub hfn_c)
      (hfn_f.trans_eq (by dsimp only [F_D]; ring))
      (hfnm_fn.trans_eq (by dsimp only [F_D]; ring)),
    hsq_pair (h_tot := gnm - g) (h_a := gn - g) (h_b := gnm - gn)
      (funext fun y ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
      (hgnm_c.sub hg_c) (hgn_c.sub hg_c) (hgnm_c.sub hgn_c)
      (hgn_g.trans_eq (by dsimp only [F_D]; ring))
      (hgnm_gn.trans_eq (by dsimp only [F_D]; ring))⟩

end Papers.arxiv_2204_09105
