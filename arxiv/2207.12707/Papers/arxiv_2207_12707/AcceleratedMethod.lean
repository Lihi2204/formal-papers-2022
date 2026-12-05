module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Sonntag, Sebastian Peitz, "Fast
   Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like
   Systems", arXiv:2207.12707, https://arxiv.org/abs/2207.12707. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12707.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Nesterov-Accelerated Multiobjective Gradient Method and $\mathcal{O}(k^{-2})$ Convergence Rate

This module formalizes the Nesterov-accelerated multiobjective gradient method on real Hilbert
spaces, its implicit finite-difference derivation from the asymptotically vanishing damping system,
discrete Lyapunov energy dissipation, strong primal-dual characterization of the simplicial
subproblem, fast $\mathcal{O}(k^{-2})$ function-value and merit-function convergence rates, a
counterexample and unconditional positive-semidefinite Lyapunov repair for the initial-step gap
estimate, and the algebraic equivalence with the linearized Tanabe–Fukuda–Yamashita subproblem,
all under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2207_12707.avd_eq_zero_iff_add_metricProj_eq_zero`,
  `finiteDiffScheme_iff_eq_sub_metricProj`, `existsUnique_finiteDiffScheme`,
  `finiteDiffScheme_eq_of_isMinOn`, `IsAccMOGSeq.eq_accGradSeq_fun`,
  `IsAccMOGSeq.sub_add_metricProj_eq_zero`: implicit finite-difference scheme equivalence, unique
  solvability, and canonical trajectory uniqueness.
* `Papers.arxiv_2207_12707.accGradEnergy_sub_le`, `antitone_accGradEnergy`,
  `apply_accGrad_le_init`, `mem_objSublevelSet_accGrad`: discrete energy dissipation inequality and
  initial objective sublevel invariance.
* `Papers.arxiv_2207_12707.sigmaSeq_succ_le`, `accPrimalObj`, `accPrimalFeasible`,
  `accPrimalLagrangian`, `accPrimal_dual_eq`, `inner_sum_theta_grad_eq_sup'`,
  `sigmaSeq_succ_sub_le`: one-step gap upper bound, strong Lagrangian duality, maximum
  inner-product identity, and consecutive gap difference bound.
* `Papers.arxiv_2207_12707.accGradAuxZ`, `sigmaSeq_weighted_sub_le`,
  `sigmaSeq_le_two_div_sq_of_nonpos_of_nonneg`, `sigmaSeq_one_gt_paper_bound_counterexample`,
  `sigmaSeq_le_eleven_init_div_sq`, `sigmaSeq_le_eleven_div_sq`: intermediate weighted recurrence,
  conditional constant-$2$ regime, scalar counterexample at $k = 1$ refuting the literal constant
  $2$, and unconditional positive-semidefinite Lyapunov $\mathcal{O}(k^{-2})$ bound for all
  $k \in \mathbb{N}$ and $z \in H$.
* `Papers.arxiv_2207_12707.optSublevelSet`, `exists_infDist_le_iff_sInf_le`,
  `exists_infDist_le_iff_iSup_iInf_lt_top`, `mopMerit_accGrad_eq_iSup_optSublevelSet`,
  `exists_meritU0_rate_accGrad`, `exists_meritU0_rate_accGrad_of_iSup_lt_top`,
  `tendsto_mopMerit_accGrad_zero`: $\mathcal{O}(k^{-2})$ convergence rate of the unconstrained
  Tanabe–Fukuda–Yamashita merit function.
* `Papers.arxiv_2207_12707.tanabeSubproblemObj`, `tanabeLinearizedObj`, `accQPSubproblemObj`,
  `accQPSubproblemObj_eq_add`, `isMinOn_tanabeLinearizedObj_iff_accQPSubproblemObj`: equivalence
  between the accelerated quadratic subproblem and the linearized Tanabe–Fukuda–Yamashita
  subproblem.

## Source correspondence

* Section 6.2 in `paper_arXiv.tex`
  (`arXiv:2207.12707`).
* Section 6.3, Proposition 6.1 and Corollary 6.2 in
  `paper_arXiv.tex`.
* Section 6.4, Lemma 6.3, Lemma 6.4,
  Lemma 6.5, Theorem 6.6,
  and Theorem 6.7 in
  `paper_arXiv.tex`.
* Section 6.5 (relation to Tanabe–Fukuda–Yamashita subproblem) in
  `paper_arXiv.tex`.
-/

public section

namespace Papers.arxiv_2207_12707

open Filter Set
open scoped Pointwise InnerProductSpace Topology

/-! ### Section 6.2: Finite-difference discretization and Algorithm 1 well-posedness -/

private lemma isClosed_sub_singleton_aux {E : Type*} [NormedAddCommGroup E] {C : Set E}
    (hcl : IsClosed C) (ξ : E) : IsClosed (C - {ξ}) := by
  have heq : C - ({ξ} : Set E) = (fun u : E ↦ u + ξ) ⁻¹' C := by
    ext u; simp only [Set.sub_singleton, Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hu ↦ ⟨u + ξ, hu, add_sub_cancel_right u ξ⟩⟩
  exact heq ▸ hcl.preimage (continuous_id.add continuous_const)

section Discretization

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma smul_gradHull_nonempty [Nonempty ι] (J : H → ι → ℝ) (s : ℝ) (y : H) :
    (s • gradHull J y).Nonempty := (nonempty_gradHull J y).smul_set

private lemma smul_gradHull_isClosed [Finite ι] (J : H → ι → ℝ) (s : ℝ) (y : H) :
    IsClosed (s • gradHull J y) := by
  have heq : s • gradHull J y = (fun u : H ↦ s • u) '' gradHull J y := by
    ext u; simp [Set.mem_smul_set]
  exact heq ▸ ((isCompact_gradHull J y).image (continuous_const.smul continuous_id)).isClosed

private lemma smul_gradHull_convex (J : H → ι → ℝ) (s : ℝ) (y : H) :
    Convex ℝ (s • gradHull J y) := (convex_gradHull J y).smul s

/-- Equivalence between the second-order asymptotically vanishing damping inclusion equation and its
shifted metric-projection form. -/
theorem avd_eq_zero_iff_add_metricProj_eq_zero [Finite ι] [Nonempty ι] {J : H → ι → ℝ} {t : ℝ}
    {x v a : H} :
    a + (3 / t) • v + Optimization.metricProj (gradHull J x) (-a) = 0 ↔
      (3 / t) • v + Optimization.metricProj (gradHull J x + {a}) 0 = 0 := by
  rw [imog_eq_zero_iff_neg_smul_eq_metricProj_add_singleton, neg_smul, neg_eq_iff_add_eq_zero]

/-- Equivalence between the implicit finite-difference discretization of the asymptotically
vanishing damping multiobjective system and the explicit shifted metric-projection update for
`k ≥ 1`. -/
theorem finiteDiffScheme_iff_eq_sub_metricProj [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (s : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (xk xPrev yk xNext : H) :
    (3 / (k : ℝ)) • (xNext - xk) +
        Optimization.metricProj (s • gradHull J yk + {xNext - 2 • xk + xPrev}) 0 = 0 ↔
      xNext = xk - ((k : ℝ) / ((k : ℝ) + 3)) •
        Optimization.metricProj (s • gradHull J yk - {xk - xPrev}) 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3_pos : (0 : ℝ) < (k : ℝ) + 3 := by linarith
  have ha_pos : (0 : ℝ) < 3 / (k : ℝ) := div_pos (by norm_num) hk_pos
  set C : Set H := s • gradHull J yk
  have hne : C.Nonempty := smul_gradHull_nonempty J s yk
  have hcl : IsClosed C := smul_gradHull_isClosed J s yk
  have hconv : Convex ℝ C := smul_gradHull_convex J s yk
  set ξ : H := xNext - 2 • xk + xPrev
  set ν : H := xk - xPrev
  have hξν : ξ + ν = xNext - xk := by simp only [ξ, ν, two_smul]; abel
  rw [← hξν, ← neg_eq_iff_add_eq_zero, ← neg_smul,
    neg_smul_add_eq_metricProj_add_singleton_zero_iff hne hcl hconv ha_pos ν ξ,
    metricProj_sub_singleton hne hcl hconv ν 0, zero_add]
  have hc1 : 1 / (1 + 3 / (k : ℝ)) = (k : ℝ) / ((k : ℝ) + 3) := by field_simp
  have hc2 : (3 / (k : ℝ)) / (1 + 3 / (k : ℝ)) = 3 / ((k : ℝ) + 3) := by field_simp
  have hc3 : 1 - 3 / ((k : ℝ) + 3) = (k : ℝ) / ((k : ℝ) + 3) := by field_simp; ring
  have hξ_sub : ξ = xNext - xk - ν := by simp only [ξ, ν, two_smul]; abel
  rw [hc1, hc2, hξ_sub]
  constructor <;> intro h
  · have hstep : xNext - xk = ν - (((k : ℝ) / ((k : ℝ) + 3)) • Optimization.metricProj C ν +
        (3 / ((k : ℝ) + 3)) • ν) := (sub_eq_iff_eq_add.mp h).trans (by abel)
    calc xNext = xk + (xNext - xk) := by abel
      _ = xk + ((1 - 3 / ((k : ℝ) + 3)) • ν -
            ((k : ℝ) / ((k : ℝ) + 3)) • Optimization.metricProj C ν) := by rw [hstep]; module
      _ = xk - ((k : ℝ) / ((k : ℝ) + 3)) • (Optimization.metricProj C ν - ν) := by
          rw [hc3]; module
  · rw [h]
    have hc4 : (k : ℝ) / ((k : ℝ) + 3) - 1 = -(3 / ((k : ℝ) + 3)) := by field_simp; ring
    calc xk - ((k : ℝ) / ((k : ℝ) + 3)) • (Optimization.metricProj C ν - ν) - xk - ν
        = -((k : ℝ) / ((k : ℝ) + 3)) • Optimization.metricProj C ν +
            ((k : ℝ) / ((k : ℝ) + 3) - 1) • ν := by module
      _ = -(((k : ℝ) / ((k : ℝ) + 3)) • Optimization.metricProj C ν +
            (3 / ((k : ℝ) + 3)) • ν) := by rw [hc4]; module

/-- Unique solvability of the implicit finite-difference discretization at every step `k ≥ 1`. -/
theorem existsUnique_finiteDiffScheme [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (s : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (xk xPrev yk : H) :
    ∃! xNext : H, (3 / (k : ℝ)) • (xNext - xk) +
      Optimization.metricProj (s • gradHull J yk + {xNext - 2 • xk + xPrev}) 0 = 0 := by
  simp_rw [finiteDiffScheme_iff_eq_sub_metricProj J s hk xk xPrev yk]
  exact existsUnique_eq

/-- Explicit multiplier representation of the finite-difference step in terms of any minimizer on
`unitSimplex ι` of the unshifted quadratic subproblem. -/
theorem finiteDiffScheme_eq_of_isMinOn [Fintype ι] [Nonempty ι] (J : H → ι → ℝ) (s : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (xk xPrev yk xNext : H) {θ : ι → ℝ} (hθ : θ ∈ unitSimplex ι)
    (hmin : IsMinOn (fun w : ι → ℝ ↦
      ‖s • (∑ i, w i • gradient (fun y ↦ J y i) yk) - (xk - xPrev)‖ ^ 2) (unitSimplex ι) θ) :
    (3 / (k : ℝ)) • (xNext - xk) +
        Optimization.metricProj (s • gradHull J yk + {xNext - 2 • xk + xPrev}) 0 = 0 ↔
      xNext = xk + ((k : ℝ) / ((k : ℝ) + 3)) • (xk - xPrev) -
        (s * (k : ℝ) / ((k : ℝ) + 3)) • ∑ i, θ i • gradient (fun y ↦ J y i) yk := by
  rw [finiteDiffScheme_iff_eq_sub_metricProj J s hk xk xPrev yk xNext]
  have hproj := (isMinOn_unitSimplex_norm_sq_iff_eq_metricProj J s yk (xk - xPrev) hθ).mp hmin
  rw [← hproj]
  have hrhs : xk - ((k : ℝ) / ((k : ℝ) + 3)) •
      (s • ∑ i, θ i • gradient (fun y ↦ J y i) yk - (xk - xPrev)) =
      xk + ((k : ℝ) / ((k : ℝ) + 3)) • (xk - xPrev) -
        (s * (k : ℝ) / ((k : ℝ) + 3)) • ∑ i, θ i • gradient (fun y ↦ J y i) yk := by module
  rw [hrhs]

/-- Every iterate sequence satisfying `IsAccMOGSeq J s x θ` equals the canonical sequence
`accGradSeq J s (x 0)`. -/
theorem IsAccMOGSeq.eq_accGradSeq_fun [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsAccMOGSeq J s x θ) :
    x = accGradSeq J s (x 0) :=
  funext hx.eq_accGradSeq

/-- Zero-sum shifted metric-projection equation satisfied by every `IsAccMOGSeq` trajectory at step
`k ≥ 1`. -/
theorem IsAccMOGSeq.sub_add_metricProj_eq_zero [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) - x k + Optimization.metricProj
      (s • gradHull J (accGradAuxY x k) -
        {(((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))}) 0 = 0 := by
  rw [hx.step_eq_sub_metricProj hk]; abel

end Discretization

/-! ### Section 6.3: Discrete energy dissipation and objective sublevel invariance -/

section EnergyEstimate

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma convex_smooth_three_point_le {L s : ℝ} {f : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hs : 0 < s) (hsL : s * L ≤ 1) (xNext w y : H) :
    f xNext - f w ≤ ⟪gradient f y, xNext - w⟫_ℝ + (1 / (2 * s)) * ‖xNext - y‖ ^ 2 := by
  have hsm := hLip.apply_le_add_inner_add_div_norm_sq y xNext
  have hcv := hconv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt y) w
  have hL_le : L ≤ 1 / s := (le_div_iff₀ hs).mpr (by linarith)
  have hquad : L / 2 * ‖xNext - y‖ ^ 2 ≤ 1 / (2 * s) * ‖xNext - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by calc L / 2 ≤ (1 / s) / 2 := by linarith
      _ = 1 / (2 * s) := by ring) (sq_nonneg _)
  have hinner : ⟪gradient f y, xNext - y⟫_ℝ - ⟪gradient f y, w - y⟫_ℝ =
      ⟪gradient f y, xNext - w⟫_ℝ := by rw [← inner_sub_right]; congr 1; abel
  linarith

/-- One-step dissipation inequality for the discrete energy `accGradEnergy J s i x` along any
accelerated multiobjective gradient trajectory when `0 < s` and `s * L ≤ 1`. -/
theorem accGradEnergy_sub_le [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) (i : ι) {k : ℕ} (hk : 1 ≤ k) :
    accGradEnergy J s i x (k + 1) - accGradEnergy J s i x k ≤
      -(1 / (2 * s)) * (3 / ((k : ℝ) + 2)) * ‖x k - x (k - 1)‖ ^ 2 := by
  set n : ℝ := (k : ℝ)
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr hk
  have hn2_pos : 0 < n + 2 := by linarith
  set β : ℝ := (n - 1) / (n + 2)
  have hβ_nonneg : 0 ≤ β := div_nonneg (by linarith) hn2_pos.le
  have h1β : 1 - β = 3 / (n + 2) := by simp only [β]; field_simp [hn2_pos.ne']; ring
  have hβ_le_one : β ≤ 1 := by have : 0 < 1 - β := by rw [h1β]; positivity
                               linarith
  set yk : H := accGradAuxY x k
  set dNext : H := x (k + 1) - x k
  set dCurr : H := x k - x (k - 1)
  set C : Set H := s • gradHull J yk - {β • dCurr}
  have hC_ne : C.Nonempty := (smul_gradHull_nonempty J s yk).sub (Set.singleton_nonempty _)
  have hC_cl : IsClosed C := isClosed_sub_singleton_aux (smul_gradHull_isClosed J s yk) _
  have hC_conv : Convex ℝ C := (smul_gradHull_convex J s yk).sub (convex_singleton _)
  set p : H := Optimization.metricProj C 0
  have hp_eq : -p = dNext := by
    have hstep := hx.step_eq_sub_metricProj hk
    simp only [dNext]; rw [hstep]; abel
  set gi : H := gradient (fun y ↦ J y i) yk
  have hci_mem : s • gi - β • dCurr ∈ C :=
    Set.sub_mem_sub (Set.smul_mem_smul_set (gradient_mem_gradHull J yk i)) rfl
  have hvi := Optimization.inner_sub_metricProj_le_zero hC_ne hC_cl hC_conv 0 hci_mem
  have hvi' : s * ⟪gi, dNext⟫_ℝ ≤ -‖dNext‖ ^ 2 + β * ⟪dNext, dCurr⟫_ℝ := by
    have h0p : 0 - p = dNext := by rw [zero_sub, hp_eq]
    have hcp : s • gi - β • dCurr - p = s • gi - β • dCurr + dNext := by
      rw [sub_eq_add_neg, hp_eq]
    rw [h0p, hcp, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm gi dNext] at hvi
    linarith
  have hyk_diff : x (k + 1) - yk = dNext - β • dCurr := by
    simp only [yk, accGradAuxY_apply, dNext, dCurr, β, n]; abel
  have hnorm_yk : ‖x (k + 1) - yk‖ ^ 2 =
      ‖dNext‖ ^ 2 - 2 * β * ⟪dNext, dCurr⟫_ℝ + β ^ 2 * ‖dCurr‖ ^ 2 := by
    rw [hyk_diff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hβ_nonneg,
      mul_pow]; ring
  have h3pt := convex_smooth_three_point_le (hconv i) (hLip i) hs hsL (x (k + 1)) (x k) yk
  have hs_3pt : s * (J (x (k + 1)) i - J (x k) i) ≤
      s * ⟪gi, dNext⟫_ℝ + (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h3pt hs.le
    have hsc : s * (1 / (2 * s) * ‖x (k + 1) - yk‖ ^ 2) = (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 := by
      field_simp [hs.ne']
    linarith
  have hquad_le : β ^ 2 * ‖dCurr‖ ^ 2 ≤ β * ‖dCurr‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hs_comb : (J (x (k + 1)) i - J (x k) i) * s ≤
      (1 / 2 : ℝ) * (‖dCurr‖ ^ 2 - ‖dNext‖ ^ 2) - (1 / 2 : ℝ) * (3 / (n + 2)) * ‖dCurr‖ ^ 2 := by
    have h1β_id : β = 1 - 3 / (n + 2) := by linarith
    rw [hnorm_yk] at hs_3pt
    linarith [show -(1 / 2 : ℝ) * ‖dNext‖ ^ 2 + (1 / 2 : ℝ) * (β * ‖dCurr‖ ^ 2) =
      (1 / 2 : ℝ) * (‖dCurr‖ ^ 2 - ‖dNext‖ ^ 2) - (1 / 2 : ℝ) * (3 / (n + 2)) * ‖dCurr‖ ^ 2 by
        rw [h1β_id]; ring]
  rw [accGradEnergy_apply, accGradEnergy_apply, Nat.add_sub_cancel]
  have hdiv := (le_div_iff₀ hs).mpr hs_comb
  have hrhs : ((1 / 2 : ℝ) * (‖dCurr‖ ^ 2 - ‖dNext‖ ^ 2) -
      (1 / 2 : ℝ) * (3 / (n + 2)) * ‖dCurr‖ ^ 2) / s =
      (1 / (2 * s)) * ‖dCurr‖ ^ 2 - (1 / (2 * s)) * ‖dNext‖ ^ 2 -
        (1 / (2 * s)) * (3 / (n + 2)) * ‖dCurr‖ ^ 2 := by field_simp [hs.ne']
  rw [hrhs] at hdiv
  linarith

/-- One-step energy dissipation along the canonical sequence `accGradSeq J s x₀`. -/
theorem accGradEnergy_accGradSeq_sub_le [Finite ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (x₀ : H) (i : ι) {k : ℕ} (hk : 1 ≤ k) :
    accGradEnergy J s i (accGradSeq J s x₀) (k + 1) -
        accGradEnergy J s i (accGradSeq J s x₀) k ≤
      -(1 / (2 * s)) * (3 / ((k : ℝ) + 2)) *
        ‖accGradSeq J s x₀ k - accGradSeq J s x₀ (k - 1)‖ ^ 2 := by
  cases nonempty_fintype ι
  obtain ⟨θ, hθ⟩ := exists_isAccMOGSeq_accGradSeq J s x₀
  exact accGradEnergy_sub_le hconv hLip hs hsL hθ i hk

/-- Global monotonicity (`Antitone`) of `accGradEnergy J s i x` on all `ℕ`. -/
theorem antitone_accGradEnergy [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) (i : ι) :
    Antitone (accGradEnergy J s i x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hx01 : x 0 = x 1 := (isAccMOGSeq_iff.mp hx).1
    simp [accGradEnergy_apply, ← hx01]
  · have hsub := accGradEnergy_sub_le hconv hLip hs hsL hx i hk
    have hpos : 0 ≤ (1 / (2 * s)) * (3 / ((k : ℝ) + 2)) * ‖x k - x (k - 1)‖ ^ 2 := by positivity
    linarith

/-- Componentwise objective bound `J (x k) i ≤ J (x 0) i` for every iterate `k : ℕ` of an
accelerated multiobjective gradient sequence. -/
theorem apply_accGrad_le_init [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) (k : ℕ) (i : ι) :
    J (x k) i ≤ J (x 0) i := by
  have hanti := antitone_accGradEnergy hconv hLip hs hsL hx i (Nat.zero_le k)
  rw [accGradEnergy_apply, accGradEnergy_apply] at hanti
  have h0 : ‖x 0 - x (0 - 1)‖ ^ 2 = 0 := by simp
  rw [h0, mul_zero, add_zero] at hanti
  have hknonneg : 0 ≤ (1 / (2 * s)) * ‖x k - x (k - 1)‖ ^ 2 := by positivity
  linarith

/-- Every iterate `x k` of an accelerated multiobjective gradient sequence remains in the initial
joint sublevel set `objSublevelSet J (x 0)`. -/
theorem mem_objSublevelSet_accGrad [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) (k : ℕ) :
    x k ∈ objSublevelSet J (x 0) :=
  mem_objSublevelSet_iff.mpr (apply_accGrad_le_init hconv hLip hs hsL hx k)

/-- Componentwise objective bound along the canonical sequence `accGradSeq J s x₀`. -/
theorem apply_accGradSeq_le_init [Finite ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (x₀ : H) (k : ℕ) (i : ι) :
    J (accGradSeq J s x₀ k) i ≤ J x₀ i := by
  cases nonempty_fintype ι
  obtain ⟨θ, hθ⟩ := exists_isAccMOGSeq_accGradSeq J s x₀
  simpa using apply_accGrad_le_init hconv hLip hs hsL hθ k i

end EnergyEstimate

/-! ### Section 6.4: Primal-dual subproblem characterization and gap recurrences -/

section PrimalObjDef

/-- Primal objective `(1 / 2) * ‖s • v + (yk - xk)‖ ^ 2 + α` associated with the accelerated
direction subproblem. -/
noncomputable def accPrimalObj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (s : ℝ)
    (xk yk : H) (v : H) (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖s • v + (yk - xk)‖ ^ 2 + α

/-- Unapplied definitional equality for `accPrimalObj`. -/
theorem accPrimalObj_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (s : ℝ)
    (xk yk : H) :
    accPrimalObj s xk yk = fun v α ↦ (1 / 2 : ℝ) * ‖s • v + (yk - xk)‖ ^ 2 + α := by rfl

/-- Pointwise evaluation of `accPrimalObj`. -/
@[simp, grind =] theorem accPrimalObj_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s : ℝ) (xk yk v : H) (α : ℝ) :
    accPrimalObj s xk yk v α = (1 / 2 : ℝ) * ‖s • v + (yk - xk)‖ ^ 2 + α := by rfl

end PrimalObjDef

section PrimalDualAndStepGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Linear-constraint feasible region in `H × ℝ` of the primal direction subproblem. -/
def accPrimalFeasible (J : H → ι → ℝ) (s : ℝ) (xk yk : H) : Set (H × ℝ) :=
  {p | ∀ i, ⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), s • p.1 + (yk - xk)⟫_ℝ - p.2 ≤ 0}

/-- Definitional equality for `accPrimalFeasible`. -/
theorem accPrimalFeasible_def (J : H → ι → ℝ) (s : ℝ) (xk yk : H) :
    accPrimalFeasible J s xk yk =
      {p | ∀ i,
        ⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), s • p.1 + (yk - xk)⟫_ℝ - p.2 ≤ 0} := by rfl

/-- Membership characterization for `accPrimalFeasible`. -/
@[simp, grind =] theorem mem_accPrimalFeasible_iff {J : H → ι → ℝ} {s : ℝ} {xk yk : H}
    {p : H × ℝ} :
    p ∈ accPrimalFeasible J s xk yk ↔
      ∀ i, ⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), s • p.1 + (yk - xk)⟫_ℝ - p.2 ≤ 0 := by
  rfl

/-- Lagrangian function of the primal direction subproblem paired with dual weights `θ : ι → ℝ`. -/
noncomputable def accPrimalLagrangian [Fintype ι] (J : H → ι → ℝ) (s : ℝ) (xk yk : H) (v : H)
    (α : ℝ) (θ : ι → ℝ) : ℝ :=
  accPrimalObj s xk yk v α +
    ∑ i, θ i * (⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), s • v + (yk - xk)⟫_ℝ - α)

/-- Unapplied definitional equality for `accPrimalLagrangian`. -/
theorem accPrimalLagrangian_def [Fintype ι] (J : H → ι → ℝ) (s : ℝ) (xk yk : H) :
    accPrimalLagrangian J s xk yk = fun v α θ ↦ accPrimalObj s xk yk v α +
      ∑ i, θ i * (⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), s • v + (yk - xk)⟫_ℝ - α) := by
  rfl

/-- Pointwise evaluation of `accPrimalLagrangian`. -/
@[simp, grind =] theorem accPrimalLagrangian_apply [Fintype ι] (J : H → ι → ℝ) (s : ℝ)
    (xk yk v : H) (α : ℝ) (θ : ι → ℝ) :
    accPrimalLagrangian J s xk yk v α θ = accPrimalObj s xk yk v α +
      ∑ i, θ i * (⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), s • v + (yk - xk)⟫_ℝ - α) := by
  rfl

/-- Upper bound on `sigmaSeq J x (k + 1) z` in terms of the extrapolation point `accGradAuxY x k`
for `k ≥ 1`. -/
theorem sigmaSeq_succ_le [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 1 ≤ k) (z : H) :
    sigmaSeq J x (k + 1) z ≤
      -(1 / s) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - z⟫_ℝ -
        (1 / (2 * s)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2 := by
  rcases (isAccMOGSeq_iff.mp hx).2 k hk with ⟨hθ_mem, _, hstep⟩
  rcases mem_unitSimplex_iff.mp hθ_mem with ⟨hθ_nonneg, hθ_sum⟩
  set yk : H := accGradAuxY x k
  have hσ_le : sigmaSeq J x (k + 1) z ≤ ∑ i, θ k i * (J (x (k + 1)) i - J z i) := by
    calc sigmaSeq J x (k + 1) z
        = ∑ i, θ k i * sigmaSeq J x (k + 1) z := by rw [← Finset.sum_mul, hθ_sum, one_mul]
      _ ≤ ∑ i, θ k i * (J (x (k + 1)) i - J z i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (sigmaSeq_apply J x (k + 1) z ▸ Multiobjective.meritStepGap_le J (x (k + 1)) z i)
            (hθ_nonneg i)
  have hsum_3pt : ∑ i, θ k i * (J (x (k + 1)) i - J z i) ≤
      ⟪∑ i, θ k i • gradient (fun y ↦ J y i) yk, x (k + 1) - z⟫_ℝ +
        (1 / (2 * s)) * ‖x (k + 1) - yk‖ ^ 2 := by
    calc ∑ i, θ k i * (J (x (k + 1)) i - J z i)
        ≤ ∑ i, θ k i * (⟪gradient (fun y ↦ J y i) yk, x (k + 1) - z⟫_ℝ +
            (1 / (2 * s)) * ‖x (k + 1) - yk‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (convex_smooth_three_point_le (hconv i) (hLip i) hs hsL (x (k + 1)) z yk)
            (hθ_nonneg i)
      _ = ⟪∑ i, θ k i • gradient (fun y ↦ J y i) yk, x (k + 1) - z⟫_ℝ +
            (1 / (2 * s)) * ‖x (k + 1) - yk‖ ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul, sum_inner,
            real_inner_smul_left]
  have hgrad_sum : ∑ i, θ k i • gradient (fun y ↦ J y i) yk = -(1 / s) • (x (k + 1) - yk) := by
    have hsub : s • ∑ i, θ k i • gradient (fun y ↦ J y i) yk = -(x (k + 1) - yk) := by
      rw [hstep]; abel
    calc ∑ i, θ k i • gradient (fun y ↦ J y i) yk
        = s⁻¹ • -(x (k + 1) - yk) := by rw [← hsub, inv_smul_smul₀ hs.ne']
      _ = -(1 / s) • (x (k + 1) - yk) := by rw [smul_neg, neg_smul, one_div]
  have hsplit : x (k + 1) - z = (x (k + 1) - yk) + (yk - z) := by abel
  rw [hgrad_sum, hsplit, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hsum_3pt
  have hcoef : -(1 / s) * ‖x (k + 1) - yk‖ ^ 2 + -(1 / s) * ⟪x (k + 1) - yk, yk - z⟫_ℝ +
      (1 / (2 * s)) * ‖x (k + 1) - yk‖ ^ 2 =
      -(1 / s) * ⟪x (k + 1) - yk, yk - z⟫_ℝ - (1 / (2 * s)) * ‖x (k + 1) - yk‖ ^ 2 := by ring
  linarith

private lemma lagrangian_eq_complete_sq [Fintype ι] (J : H → ι → ℝ) (s : ℝ) (xk yk v : H)
    (α : ℝ) {θ : ι → ℝ} (hθ : θ ∈ unitSimplex ι) :
    accPrimalLagrangian J s xk yk v α θ =
      (1 / 2 : ℝ) *
          ‖(s • v + (yk - xk)) +
            (s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) - (yk - xk))‖ ^ 2 -
        (1 / 2 : ℝ) * ‖s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) - (yk - xk)‖ ^ 2 := by
  rcases mem_unitSimplex_iff.mp hθ with ⟨_, hθ_sum⟩
  set w : H := s • v + (yk - xk)
  set q : H := s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) - (yk - xk)
  have hsum_term : ∑ i, θ i * (⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), w⟫_ℝ - α) =
      ⟪q, w⟫_ℝ - α := by
    have h1 : ∑ i, θ i * (⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), w⟫_ℝ - α) =
        (∑ i, θ i * ⟪s • gradient (fun y ↦ J y i) yk - (yk - xk), w⟫_ℝ) - (∑ i, θ i) * α := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h2 : ∑ i, θ i • (s • gradient (fun y ↦ J y i) yk - (yk - xk)) = q := by
      rw [Finset.sum_congr rfl fun i _ ↦ smul_sub (θ i) _ _, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hθ_sum, one_smul]
      simp only [q, Finset.smul_sum, smul_comm s]
    rw [h1, hθ_sum, one_mul, ← h2, sum_inner]
    simp only [real_inner_smul_left]
  have hw_def : s • v + (yk - xk) = w := rfl
  rw [accPrimalLagrangian_apply, accPrimalObj_apply, hw_def, hsum_term, norm_add_sq_real w q,
    real_inner_comm w q]
  ring

/-- Dual function evaluation and strong Lagrangian duality between `accPrimalObj` on
`accPrimalFeasible J s xk yk` and the simplicial quadratic subproblem on `unitSimplex ι`. -/
theorem accPrimal_dual_eq [Fintype ι] [Nonempty ι] (J : H → ι → ℝ) (s : ℝ) (xk yk : H) :
    (∀ θ ∈ unitSimplex ι,
      BddBelow (Set.range fun p : H × ℝ ↦ accPrimalLagrangian J s xk yk p.1 p.2 θ) ∧
      (⨅ p : H × ℝ, accPrimalLagrangian J s xk yk p.1 p.2 θ) =
        -(1 / 2 : ℝ) * ‖s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) - (yk - xk)‖ ^ 2) ∧
    ∀ θStar ∈ unitSimplex ι,
      IsMinOn (fun w : ι → ℝ ↦
        ‖s • (∑ i, w i • gradient (fun y ↦ J y i) yk) - (yk - xk)‖ ^ 2)
        (unitSimplex ι) θStar →
      let vStar : H := -∑ i, θStar i • gradient (fun y ↦ J y i) yk
      let αStar : ℝ := -‖s • (∑ i, θStar i • gradient (fun y ↦ J y i) yk) - (yk - xk)‖ ^ 2
      (vStar, αStar) ∈ accPrimalFeasible J s xk yk ∧
      IsMinOn (fun p : H × ℝ ↦ accPrimalObj s xk yk p.1 p.2)
        (accPrimalFeasible J s xk yk) (vStar, αStar) ∧
      accPrimalObj s xk yk vStar αStar =
        -(1 / 2 : ℝ) * ‖s • (∑ i, θStar i • gradient (fun y ↦ J y i) yk) - (yk - xk)‖ ^ 2 ∧
      IsMaxOn (fun θ : ι → ℝ ↦ ⨅ p : H × ℝ, accPrimalLagrangian J s xk yk p.1 p.2 θ)
        (unitSimplex ι) θStar := by
  have hdual : ∀ θ ∈ unitSimplex ι,
      BddBelow (Set.range fun p : H × ℝ ↦ accPrimalLagrangian J s xk yk p.1 p.2 θ) ∧
      (⨅ p : H × ℝ, accPrimalLagrangian J s xk yk p.1 p.2 θ) =
        -(1 / 2 : ℝ) * ‖s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) - (yk - xk)‖ ^ 2 := by
    intro θ hθ
    set q : H := s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) - (yk - xk)
    have hlow : ∀ p : H × ℝ, -(1 / 2 : ℝ) * ‖q‖ ^ 2 ≤
        accPrimalLagrangian J s xk yk p.1 p.2 θ := fun p ↦ by
      rw [lagrangian_eq_complete_sq J s xk yk p.1 p.2 hθ]
      linarith [show 0 ≤ (1 / 2 : ℝ) * ‖(s • p.1 + (yk - xk)) + q‖ ^ 2 by positivity]
    have hbdd : BddBelow (Set.range fun p : H × ℝ ↦ accPrimalLagrangian J s xk yk p.1 p.2 θ) :=
      ⟨-(1 / 2 : ℝ) * ‖q‖ ^ 2, by rintro _ ⟨p, rfl⟩; exact hlow p⟩
    refine ⟨hbdd, le_antisymm ?_ (le_ciInf hlow)⟩
    set v₀ : H := -∑ i, θ i • gradient (fun y ↦ J y i) yk
    have hatt : accPrimalLagrangian J s xk yk v₀ 0 θ = -(1 / 2 : ℝ) * ‖q‖ ^ 2 := by
      rw [lagrangian_eq_complete_sq J s xk yk v₀ 0 hθ]
      have hzero : (s • v₀ + (yk - xk)) + q = 0 := by simp only [v₀, q, smul_neg]; abel
      rw [hzero, norm_zero]; ring
    exact hatt ▸ ciInf_le hbdd (v₀, (0 : ℝ))
  refine ⟨hdual, fun θStar hθStar hmin ↦ ?_⟩
  dsimp only
  set gStar : H := ∑ i, θStar i • gradient (fun y ↦ J y i) yk
  set qStar : H := s • gStar - (yk - xk)
  set vStar : H := -gStar
  set αStar : ℝ := -‖qStar‖ ^ 2
  have hwStar : s • vStar + (yk - xk) = -qStar := by simp only [vStar, qStar, smul_neg]; abel
  have hproj := (isMinOn_unitSimplex_norm_sq_iff_eq_metricProj J s yk (yk - xk) hθStar).mp hmin
  set C : Set H := s • gradHull J yk - {yk - xk}
  change qStar = Optimization.metricProj C 0 at hproj
  have hC_ne : C.Nonempty := (smul_gradHull_nonempty J s yk).sub (Set.singleton_nonempty _)
  have hC_cl : IsClosed C := isClosed_sub_singleton_aux (smul_gradHull_isClosed J s yk) _
  have hC_conv : Convex ℝ C := (smul_gradHull_convex J s yk).sub (convex_singleton _)
  have hfeas : (vStar, αStar) ∈ accPrimalFeasible J s xk yk := by
    rw [mem_accPrimalFeasible_iff]; intro i
    set qi : H := s • gradient (fun y ↦ J y i) yk - (yk - xk)
    have hqi_mem : qi ∈ C :=
      Set.sub_mem_sub (Set.smul_mem_smul_set (gradient_mem_gradHull J yk i)) rfl
    have hvi := Optimization.inner_sub_metricProj_le_zero hC_ne hC_cl hC_conv 0 hqi_mem
    rw [← hproj, zero_sub] at hvi
    change ⟪qi, s • vStar + (yk - xk)⟫_ℝ - αStar ≤ 0
    rw [hwStar]
    have hid : ⟪qi, -qStar⟫_ℝ - αStar = ⟪-qStar, qi - qStar⟫_ℝ := by
      simp only [αStar, inner_sub_right, inner_neg_left, inner_neg_right,
        real_inner_self_eq_norm_sq, real_inner_comm qi qStar]
    linarith
  have hval : accPrimalObj s xk yk vStar αStar = -(1 / 2 : ℝ) * ‖qStar‖ ^ 2 := by
    rw [accPrimalObj_apply, hwStar, norm_neg]; simp only [αStar]; ring
  have hpmin : IsMinOn (fun p : H × ℝ ↦ accPrimalObj s xk yk p.1 p.2)
      (accPrimalFeasible J s xk yk) (vStar, αStar) := by
    rw [isMinOn_iff]; intro p hp
    rcases mem_unitSimplex_iff.mp hθStar with ⟨hθ_nonneg, _⟩
    have hlag_le : accPrimalLagrangian J s xk yk p.1 p.2 θStar ≤ accPrimalObj s xk yk p.1 p.2 := by
      rw [accPrimalLagrangian_apply]
      linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
        mul_nonpos_of_nonneg_of_nonpos (hθ_nonneg i) (mem_accPrimalFeasible_iff.mp hp i)]
    have hlow : -(1 / 2 : ℝ) * ‖qStar‖ ^ 2 ≤ accPrimalLagrangian J s xk yk p.1 p.2 θStar := by
      rw [lagrangian_eq_complete_sq J s xk yk p.1 p.2 hθStar]
      linarith [show 0 ≤ (1 / 2 : ℝ) * ‖(s • p.1 + (yk - xk)) + qStar‖ ^ 2 by positivity]
    linarith
  have hdmax : IsMaxOn (fun θ : ι → ℝ ↦ ⨅ p : H × ℝ, accPrimalLagrangian J s xk yk p.1 p.2 θ)
      (unitSimplex ι) θStar := by
    rw [isMaxOn_iff]; intro θ hθ
    rw [(hdual θ hθ).2, (hdual θStar hθStar).2]
    linarith [isMinOn_iff.mp hmin θ hθ]
  exact ⟨hfeas, hpmin, hval, hdmax⟩

/-- General maximum inner-product identity for any minimizer `θStar ∈ unitSimplex ι` of the
quadratic subproblem residual `‖s • (∑ i, w i • ∇J_i(yk)) - (yk - xk)‖ ^ 2`. -/
theorem inner_sum_grad_eq_sup'_of_isMinOn [Fintype ι] [Nonempty ι] (J : H → ι → ℝ) (s : ℝ)
    (xk yk : H) {θStar : ι → ℝ} (hθStar : θStar ∈ unitSimplex ι)
    (hmin : IsMinOn (fun w : ι → ℝ ↦
      ‖s • (∑ i, w i • gradient (fun y ↦ J y i) yk) - (yk - xk)‖ ^ 2) (unitSimplex ι) θStar) :
    let xNext := yk - s • ∑ i, θStar i • gradient (fun y ↦ J y i) yk
    ⟪s • ∑ i, θStar i • gradient (fun y ↦ J y i) yk, xNext - xk⟫_ℝ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ⟪s • gradient (fun y ↦ J y i) yk, xNext - xk⟫_ℝ := by
  dsimp only
  rcases mem_unitSimplex_iff.mp hθStar with ⟨hθ_nonneg, hθ_sum⟩
  set gStar : H := ∑ i, θStar i • gradient (fun y ↦ J y i) yk
  set qStar : H := s • gStar - (yk - xk)
  set dNext : H := (yk - s • gStar) - xk
  have hd_eq : dNext = -qStar := by simp only [dNext, qStar]; abel
  have hproj := (isMinOn_unitSimplex_norm_sq_iff_eq_metricProj J s yk (yk - xk) hθStar).mp hmin
  set C : Set H := s • gradHull J yk - {yk - xk}
  change qStar = Optimization.metricProj C 0 at hproj
  have hC_ne : C.Nonempty := (smul_gradHull_nonempty J s yk).sub (Set.singleton_nonempty _)
  have hC_cl : IsClosed C := isClosed_sub_singleton_aux (smul_gradHull_isClosed J s yk) _
  have hC_conv : Convex ℝ C := (smul_gradHull_convex J s yk).sub (convex_singleton _)
  apply le_antisymm
  · set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ⟪s • gradient (fun y ↦ J y i) yk, dNext⟫_ℝ
    have hsum_smul : s • gStar = ∑ i, θStar i • (s • gradient (fun y ↦ J y i) yk) := by
      simp only [gStar, Finset.smul_sum, smul_comm s]
    calc ⟪s • gStar, dNext⟫_ℝ
        = ∑ i, θStar i * ⟪s • gradient (fun y ↦ J y i) yk, dNext⟫_ℝ := by
          rw [hsum_smul, sum_inner]; simp only [real_inner_smul_left]
      _ ≤ ∑ i, θStar i * M := Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ ⟪s • gradient (fun y ↦ J y j) yk, dNext⟫_ℝ) hi) (hθ_nonneg i)
      _ = M := by rw [← Finset.sum_mul, hθ_sum, one_mul]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    set qi : H := s • gradient (fun y ↦ J y i) yk - (yk - xk)
    have hqi_mem : qi ∈ C :=
      Set.sub_mem_sub (Set.smul_mem_smul_set (gradient_mem_gradHull J yk i)) rfl
    have hvi := Optimization.inner_sub_metricProj_le_zero hC_ne hC_cl hC_conv 0 hqi_mem
    rw [← hproj, zero_sub, ← hd_eq] at hvi
    have hsub : qi - qStar = s • gradient (fun y ↦ J y i) yk - s • gStar := by
      simp only [qi, qStar]; abel
    rw [hsub, inner_sub_right, real_inner_comm (s • gradient (fun y ↦ J y i) yk) dNext,
      real_inner_comm (s • gStar) dNext] at hvi
    linarith

/-- Maximum inner-product identity satisfied at every step `k ≥ 1` of an `IsAccMOGSeq` sequence. -/
theorem inner_sum_theta_grad_eq_sup' [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 1 ≤ k) :
    ⟪s • ∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k), x (k + 1) - x k⟫_ℝ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ⟪s • gradient (fun y ↦ J y i) (accGradAuxY x k), x (k + 1) - x k⟫_ℝ := by
  rcases (isAccMOGSeq_iff.mp hx).2 k hk with ⟨hθ_mem, hθ_min, hstep⟩
  have hyk_sub : accGradAuxY x k - x k = (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1)) := by
    rw [accGradAuxY_apply]; abel
  have hmin' : IsMinOn (fun w : ι → ℝ ↦
      ‖s • (∑ i, w i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
        (accGradAuxY x k - x k)‖ ^ 2) (unitSimplex ι) (θ k) := by rwa [hyk_sub]
  have heq := inner_sum_grad_eq_sup'_of_isMinOn J s (x k) (accGradAuxY x k) hθ_mem hmin'
  dsimp only at heq
  rwa [← hstep] at heq

/-- Upper bound on the consecutive gap difference `sigmaSeq J x (k + 1) z - sigmaSeq J x k z` for
`k ≥ 1`. -/
theorem sigmaSeq_succ_sub_le [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 1 ≤ k) (z : H) :
    sigmaSeq J x (k + 1) z - sigmaSeq J x k z ≤
      -(1 / s) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - x k⟫_ℝ -
        (1 / (2 * s)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2 := by
  rcases (isAccMOGSeq_iff.mp hx).2 k hk with ⟨_, _, hstep⟩
  set yk : H := accGradAuxY x k
  have hgap_sup : sigmaSeq J x (k + 1) z - sigmaSeq J x k z ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ J (x (k + 1)) i - J (x k) i := by
    rw [sigmaSeq_apply, sigmaSeq_apply]
    exact Multiobjective.meritStepGap_sub_meritStepGap_le_sup' J (x (k + 1)) (x k) z
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
    ⟪s • gradient (fun y ↦ J y i) yk, x (k + 1) - x k⟫_ℝ
  have hle_div : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ J (x (k + 1)) i - J (x k) i) ≤
      (M + (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2) / s := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ (le_div_iff₀ hs).mpr ?_
    have h3pt := convex_smooth_three_point_le (hconv i) (hLip i) hs hsL (x (k + 1)) (x k) yk
    have hMi : ⟪s • gradient (fun y ↦ J y i) yk, x (k + 1) - x k⟫_ℝ ≤ M :=
      Finset.le_sup' (fun j ↦ ⟪s • gradient (fun y ↦ J y j) yk, x (k + 1) - x k⟫_ℝ) hi
    rw [real_inner_smul_left] at hMi
    have hm := mul_le_mul_of_nonneg_left h3pt hs.le
    have hsc : s * (1 / (2 * s) * ‖x (k + 1) - yk‖ ^ 2) = (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 := by
      field_simp [hs.ne']
    linarith
  have hs_sup := (le_div_iff₀ hs).mp hle_div
  have hmax_eq : ⟪s • ∑ i, θ k i • gradient (fun y ↦ J y i) yk, x (k + 1) - x k⟫_ℝ = M :=
    inner_sum_theta_grad_eq_sup' hx hk
  have hs_grad : s • ∑ i, θ k i • gradient (fun y ↦ J y i) yk = -(x (k + 1) - yk) := by
    rw [hstep]; abel
  have hsplit : x (k + 1) - x k = (x (k + 1) - yk) + (yk - x k) := by abel
  have hrhs_eq : M + (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 =
      -⟪x (k + 1) - yk, yk - x k⟫_ℝ - (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 := by
    rw [← hmax_eq, hs_grad, hsplit, inner_neg_left, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hs_diff : (sigmaSeq J x (k + 1) z - sigmaSeq J x k z) * s ≤
      -⟪x (k + 1) - yk, yk - x k⟫_ℝ - (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hgap_sup hs.le]
  have hdiv := (le_div_iff₀ hs).mpr hs_diff
  have hdiv_eq : (-⟪x (k + 1) - yk, yk - x k⟫_ℝ - (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2) / s =
      -(1 / s) * ⟪x (k + 1) - yk, yk - x k⟫_ℝ - (1 / (2 * s)) * ‖x (k + 1) - yk‖ ^ 2 := by
    field_simp [hs.ne']
  linarith

end PrimalDualAndStepGap

/-! ### Section 6.4: Auxiliary sequence, counterexample at `k = 1`, and PSD Lyapunov repair -/

section AuxZDef

/-- Auxiliary anchor sequence `z^k = x^k + ((k - 1) / 2) • (x^k - x^{k-1})` for the weighted gap
recurrence. -/
noncomputable def accGradAuxZ {H : Type*} [AddCommGroup H] [Module ℝ H] (x : ℕ → H) (k : ℕ) : H :=
  x k + (((k : ℝ) - 1) / 2) • (x k - x (k - 1))

/-- Unapplied definitional equality for `accGradAuxZ`. -/
theorem accGradAuxZ_def {H : Type*} [AddCommGroup H] [Module ℝ H] (x : ℕ → H) :
    accGradAuxZ x = fun k ↦ x k + (((k : ℝ) - 1) / 2) • (x k - x (k - 1)) := by rfl

/-- Pointwise evaluation of `accGradAuxZ`. -/
@[simp, grind =] theorem accGradAuxZ_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (x : ℕ → H)
    (k : ℕ) :
    accGradAuxZ x k = x k + (((k : ℝ) - 1) / 2) • (x k - x (k - 1)) := by rfl

/-- Linear combination representation `z^k = ((k + 2) / 2) • y^k - (k / 2) • x^k` of `accGradAuxZ`.
-/
theorem accGradAuxZ_eq_sub {H : Type*} [AddCommGroup H] [Module ℝ H] (x : ℕ → H) (k : ℕ) :
    accGradAuxZ x k = (((k : ℝ) + 2) / 2) • accGradAuxY x k - ((k : ℝ) / 2) • x k := by
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [accGradAuxZ_apply, accGradAuxY_apply, smul_add, smul_smul]
  have hmul : (((k : ℝ) + 2) / 2) * (((k : ℝ) - 1) / ((k : ℝ) + 2)) = ((k : ℝ) - 1) / 2 := by
    field_simp [hk2_ne]
  rw [hmul]
  module

/-- One-step recursion `z^{k+1} = z^k + ((k + 2) / 2) • (x^{k+1} - y^k)` for `accGradAuxZ`. -/
theorem accGradAuxZ_succ {H : Type*} [AddCommGroup H] [Module ℝ H] (x : ℕ → H) (k : ℕ) :
    accGradAuxZ x (k + 1) =
      accGradAuxZ x k + (((k : ℝ) + 2) / 2) • (x (k + 1) - accGradAuxY x k) := by
  rw [accGradAuxZ_eq_sub x k, accGradAuxZ_apply x (k + 1), Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, add_sub_cancel_right]
  module

end AuxZDef

section RateAndLyapunov

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unconditional weighted gap recurrence
`(k + 2) ^ 2 * σ_{k+1}(z) - k * (k + 2) * σ_k(z) ≤ (2 / s) * (‖z^k - z‖ ^ 2 - ‖z^{k+1} - z‖ ^ 2)`
valid for all `k ≥ 1` and all `z : H`. -/
theorem sigmaSeq_weighted_sub_le [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 1 ≤ k) (z : H) :
    ((k : ℝ) + 2) ^ 2 * sigmaSeq J x (k + 1) z - (k : ℝ) * ((k : ℝ) + 2) * sigmaSeq J x k z ≤
      (2 / s) * (‖accGradAuxZ x k - z‖ ^ 2 - ‖accGradAuxZ x (k + 1) - z‖ ^ 2) := by
  set n : ℝ := (k : ℝ)
  have h1 := mul_le_mul_of_nonneg_left (sigmaSeq_succ_le hconv hLip hs hsL hx hk z)
    (show 0 ≤ 2 * (n + 2) * s by positivity)
  have h2 := mul_le_mul_of_nonneg_left (sigmaSeq_succ_sub_le hconv hLip hs hsL hx hk z)
    (show 0 ≤ n * (n + 2) * s by positivity)
  set yk : H := accGradAuxY x k
  set d : H := x (k + 1) - yk
  have hs1 : 2 * (n + 2) * s * (-(1 / s) * ⟪d, yk - z⟫_ℝ - (1 / (2 * s)) * ‖d‖ ^ 2) =
      -2 * (n + 2) * ⟪d, yk - z⟫_ℝ - (n + 2) * ‖d‖ ^ 2 := by field_simp [hs.ne']
  have hs2 : n * (n + 2) * s * (-(1 / s) * ⟪d, yk - x k⟫_ℝ - (1 / (2 * s)) * ‖d‖ ^ 2) =
      -n * (n + 2) * ⟪d, yk - x k⟫_ℝ - n * (n + 2) / 2 * ‖d‖ ^ 2 := by field_simp [hs.ne']
  rw [hs1] at h1
  rw [hs2] at h2
  have hcomb_vec : (2 : ℝ) • (yk - z) + n • (yk - x k) = (2 : ℝ) • (accGradAuxZ x k - z) := by
    rw [accGradAuxZ_eq_sub]; module
  have hinner_id : -2 * (n + 2) * ⟪d, yk - z⟫_ℝ + (-n * (n + 2) * ⟪d, yk - x k⟫_ℝ) =
      -2 * (n + 2) * ⟪d, accGradAuxZ x k - z⟫_ℝ := by
    have h3 : (2 : ℝ) * ⟪d, yk - z⟫_ℝ + n * ⟪d, yk - x k⟫_ℝ =
        2 * ⟪d, accGradAuxZ x k - z⟫_ℝ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb_vec,
        real_inner_smul_right]
    linear_combination -(n + 2) * h3
  have hz_diff : accGradAuxZ x (k + 1) - z = (accGradAuxZ x k - z) + ((n + 2) / 2) • d := by
    rw [accGradAuxZ_succ]; abel
  have hnorm_z : 2 * (‖accGradAuxZ x k - z‖ ^ 2 - ‖accGradAuxZ x (k + 1) - z‖ ^ 2) =
      -2 * (n + 2) * ⟪d, accGradAuxZ x k - z⟫_ℝ - (n + 2) ^ 2 / 2 * ‖d‖ ^ 2 := by
    rw [hz_diff, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n + 2) / 2), mul_pow,
      real_inner_comm d (accGradAuxZ x k - z)]
    ring
  have hsum_s : (((k : ℝ) + 2) ^ 2 * sigmaSeq J x (k + 1) z -
      (k : ℝ) * ((k : ℝ) + 2) * sigmaSeq J x k z) * s ≤
      2 * (‖accGradAuxZ x k - z‖ ^ 2 - ‖accGradAuxZ x (k + 1) - z‖ ^ 2) := by
    have hlhs : 2 * (n + 2) * s * sigmaSeq J x (k + 1) z +
        n * (n + 2) * s * (sigmaSeq J x (k + 1) z - sigmaSeq J x k z) =
        ((n + 2) ^ 2 * sigmaSeq J x (k + 1) z - n * (n + 2) * sigmaSeq J x k z) * s := by ring
    have hrhs : (-2 * (n + 2) * ⟪d, yk - z⟫_ℝ - (n + 2) * ‖d‖ ^ 2) +
        (-n * (n + 2) * ⟪d, yk - x k⟫_ℝ - n * (n + 2) / 2 * ‖d‖ ^ 2) =
        -2 * (n + 2) * ⟪d, accGradAuxZ x k - z⟫_ℝ - (n + 2) ^ 2 / 2 * ‖d‖ ^ 2 := by
      linear_combination hinner_id
    linarith
  have hdiv := (le_div_iff₀ hs).mpr hsum_s
  have hrhs_div : 2 * (‖accGradAuxZ x k - z‖ ^ 2 - ‖accGradAuxZ x (k + 1) - z‖ ^ 2) / s =
      (2 / s) * (‖accGradAuxZ x k - z‖ ^ 2 - ‖accGradAuxZ x (k + 1) - z‖ ^ 2) := by ring
  linarith

/-- Conditional constant-`2` convergence rate valid for `k ≥ 2` whenever `sigmaSeq J x 1 z ≤ 0` and
all intermediate gaps `sigmaSeq J x j z` (`2 ≤ j < k`) are nonnegative. -/
theorem sigmaSeq_le_two_div_sq_of_nonpos_of_nonneg [Fintype ι] [Nonempty ι] {J : H → ι → ℝ}
    {L s : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 2 ≤ k) {z : H}
    (h1 : sigmaSeq J x 1 z ≤ 0) (hnonneg : ∀ j, 2 ≤ j → j < k → 0 ≤ sigmaSeq J x j z) :
    sigmaSeq J x k z ≤ 2 * ‖x 1 - z‖ ^ 2 / (s * ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have htel : ∀ r : ℕ, (∀ j, 2 ≤ j → j < 2 + r → 0 ≤ sigmaSeq J x j z) →
      (((2 + r : ℕ) : ℝ) + 1) ^ 2 * sigmaSeq J x (2 + r) z +
          (2 / s) * ‖accGradAuxZ x (2 + r) - z‖ ^ 2 ≤
        (2 / s) * ‖x 1 - z‖ ^ 2 + 3 * sigmaSeq J x 1 z := by
    intro r
    induction r with
    | zero =>
      intro _
      have hrec1 := sigmaSeq_weighted_sub_le hconv hLip hs hsL hx (k := 1) le_rfl z
      have hz1 : accGradAuxZ x 1 = x 1 := by simp [accGradAuxZ_apply]
      rw [hz1] at hrec1
      push_cast at hrec1 ⊢
      linarith
    | succ r ih =>
      intro hnn
      have ih' := ih fun j hj1 hj2 ↦ hnn j hj1 (by omega)
      have hstep := sigmaSeq_weighted_sub_le hconv hLip hs hsL hx (k := 2 + r) (by omega) z
      have hσ_nn : 0 ≤ sigmaSeq J x (2 + r) z := hnn (2 + r) (by omega) (by omega)
      set nr : ℝ := ((2 + r : ℕ) : ℝ)
      have hsq : nr * (nr + 2) * sigmaSeq J x (2 + r) z ≤
          (nr + 1) ^ 2 * sigmaSeq J x (2 + r) z := by nlinarith
      have hcast : ((2 + (r + 1) : ℕ) : ℝ) + 1 = nr + 2 := by simp only [nr]; push_cast; ring
      have hidx : 2 + (r + 1) = (2 + r) + 1 := by omega
      rw [hcast, hidx]
      linarith
  have hbound := htel m hnonneg
  have hz_nn : 0 ≤ (2 / s) * ‖accGradAuxZ x (2 + m) - z‖ ^ 2 := by positivity
  have hle : (((2 + m : ℕ) : ℝ) + 1) ^ 2 * sigmaSeq J x (2 + m) z ≤ (2 / s) * ‖x 1 - z‖ ^ 2 := by
    linarith
  have hpos_den : 0 < s * (((2 + m : ℕ) : ℝ) + 1) ^ 2 := by positivity
  rw [le_div_iff₀ hpos_den]
  have hm := mul_le_mul_of_nonneg_left hle hs.le
  have hrhs : s * ((2 / s) * ‖x 1 - z‖ ^ 2) = 2 * ‖x 1 - z‖ ^ 2 := by field_simp [hs.ne']
  linarith

/-- One-dimensional strongly convex quadratic counterexample showing that at `k = 1` the literal
constant-`2` bound `sigmaSeq J x 1 z ≤ 2 * (‖x 1 - z‖ ^ 2 + ‖x 2 - z‖ ^ 2) / (s * (1 + 1) ^ 2)`
fails under all standing smoothness, convexity, and step-size assumptions. -/
theorem sigmaSeq_one_gt_paper_bound_counterexample :
    let J : ℝ → Fin 1 → ℝ := fun x _ ↦ x + (1 / 200 : ℝ) * x ^ 2
    let L : ℝ := 1 / 100
    let s : ℝ := 1
    let x := accGradSeq J s 0
    (∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i))) ∧
    0 < s ∧ s * L ≤ 1 ∧
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = -1 ∧
    sigmaSeq J x 1 (-1) = 199 / 200 ∧
    2 * (‖x 1 - (-1 : ℝ)‖ ^ 2 + ‖x 2 - (-1 : ℝ)‖ ^ 2) / (s * ((1 : ℝ) + 1) ^ 2) = 1 / 2 ∧
    sigmaSeq J x 1 (-1) >
      2 * (‖x 1 - (-1 : ℝ)‖ ^ 2 + ‖x 2 - (-1 : ℝ)‖ ^ 2) / (s * ((1 : ℝ) + 1) ^ 2) := by
  dsimp only
  set f : ℝ → ℝ := fun y ↦ y + (1 / 200 : ℝ) * y ^ 2
  set g : ℝ → ℝ := fun y ↦ 1 + (1 / 100 : ℝ) * y
  set J₀ : ℝ → Fin 1 → ℝ := fun x _ ↦ f x
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hdiff : a * (u + 1 / 200 * u ^ 2) + b * (v + 1 / 200 * v ^ 2) -
        (a * u + b * v + 1 / 200 * (a * u + b * v) ^ 2) =
        (1 / 200 : ℝ) * a * b * (u - v) ^ 2 := by
      calc a * (u + 1 / 200 * u ^ 2) + b * (v + 1 / 200 * v ^ 2) -
            (a * u + b * v + 1 / 200 * (a * u + b * v) ^ 2)
          = (1 / 200 : ℝ) * ((a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2) := by
            rw [hab]; ring
        _ = (1 / 200 : ℝ) * a * b * (u - v) ^ 2 := by ring
    linarith [show 0 ≤ (1 / 200 : ℝ) * a * b * (u - v) ^ 2 by positivity]
  have hf_fderiv : ∀ y : ℝ, HasFDerivAt f (innerSL ℝ (g y)) y := fun y ↦ by
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have hd : HasDerivAt f (g y) y := by
      convert (hasDerivAt_id y).fun_add (hpow.const_mul (1 / 200 : ℝ)) using 1
      · ext z; dsimp [f]
      · ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext; simp
  have hg_lip : TauCeti.HasLipschitzGrad (1 / 100 : ℝ) f g := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, hf_fderiv, fun u v ↦ ?_⟩
    have hsub : g u - g v = (1 / 100 : ℝ) * (u - v) := by simp only [g]; ring
    rw [hsub, norm_mul]; norm_num
  have hgrad_eq : gradient f = g := funext (gradient_eq_of_hasLipschitzGrad hg_lip)
  have hf_lip_grad : TauCeti.HasLipschitzGrad (1 / 100 : ℝ) f (gradient f) := hgrad_eq.symm ▸ hg_lip
  have hx2 : accGradSeq J₀ 1 0 2 = -1 := by
    rw [accGradSeq_succ_of_ge_one J₀ 1 0 (k := 1) le_rfl]
    have hy1 : accGradAuxY (accGradSeq J₀ 1 0) 1 = 0 := by
      simp [accGradAuxY_apply, accGradSeq_one]
    rw [accGradSeq_one, hy1]
    push_cast
    simp only [sub_self, zero_div, zero_smul]
    have hgh : gradHull J₀ 0 = ({1} : Set ℝ) := by
      rw [gradHull_apply]
      have hrng : (Set.range fun _ : Fin 1 ↦ gradient f 0) = ({1} : Set ℝ) := by
        ext z; simp [hgrad_eq, g]
      rw [hrng, convexHull_singleton]
    have hset : (1 : ℝ) • gradHull J₀ 0 - ({0} : Set ℝ) = ({1} : Set ℝ) := by
      rw [hgh, one_smul]; ext z; simp
    have hproj : Optimization.metricProj ({1} : Set ℝ) 0 = 1 := by
      symm
      rw [Optimization.eq_metricProj_iff (Set.singleton_nonempty 1) isClosed_singleton
        (convex_singleton 1)]
      exact ⟨rfl, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩
    rw [hset, hproj]; norm_num
  have hσ1 : sigmaSeq J₀ (accGradSeq J₀ 1 0) 1 (-1) = 199 / 200 := by
    rw [sigmaSeq_apply, Multiobjective.meritStepGap_apply, accGradSeq_one]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [huniv, Finset.inf'_singleton, J₀, f]; norm_num
  have hrhs : 2 * (‖accGradSeq J₀ 1 0 1 - (-1 : ℝ)‖ ^ 2 + ‖accGradSeq J₀ 1 0 2 - (-1 : ℝ)‖ ^ 2) /
      ((1 : ℝ) * ((1 : ℝ) + 1) ^ 2) = 1 / 2 := by rw [accGradSeq_one, hx2]; norm_num
  exact ⟨fun _ ↦ hf_conv, fun _ ↦ hf_lip_grad, by norm_num, by norm_num, accGradSeq_zero J₀ 1 0,
    accGradSeq_one J₀ 1 0, hx2, hσ1, hrhs, by rw [hσ1, hrhs]; norm_num⟩

private noncomputable def lyapA (n : ℝ) : ℝ := (n + 2) ^ 2 / 2 - 4 * n / (n + 1)

private noncomputable def lyapB (n : ℝ) : ℝ :=
  -(n - 1) * (n ^ 3 + 7 * n ^ 2 + 12 * n + 1) / (2 * (n + 2) ^ 2)

private noncomputable def lyapC (n : ℝ) : ℝ := (n - 1) ^ 2 * (n + 3) ^ 2 / (2 * (n + 2) ^ 2)

private noncomputable def lyapPhi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℝ) (u v : E) : ℝ :=
  lyapA n * ‖u‖ ^ 2 + 2 * lyapB n * ⟪u, v⟫_ℝ + lyapC n * ‖v‖ ^ 2

private lemma lyapPhi_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℝ}
    (hn : 1 ≤ n) (u v : E) : 0 ≤ lyapPhi n u v := by
  have hn1_pos : 0 < n + 1 := by linarith
  have hn2_pos : 0 < n + 2 := by linarith
  have hA_eq : lyapA n = (n ^ 3 + 5 * n ^ 2 + 4) / (2 * (n + 1)) := by
    simp only [lyapA]; field_simp [hn1_pos.ne']; ring
  have hA_pos : 0 < lyapA n := by rw [hA_eq]; positivity
  have hdet_eq : lyapA n * lyapC n - lyapB n ^ 2 =
      (n - 1) ^ 2 * (6 * n ^ 4 + 48 * n ^ 3 + 146 * n ^ 2 + 215 * n + 143) /
        (4 * (n + 1) * (n + 2) ^ 4) := by
    simp only [lyapA, lyapB, lyapC]; field_simp [hn1_pos.ne', hn2_pos.ne']; ring
  have hdet_nn : 0 ≤ lyapA n * lyapC n - lyapB n ^ 2 := by
    rw [hdet_eq]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
  have hsq_id : lyapPhi n u v =
      lyapA n * ‖u + (lyapB n / lyapA n) • v‖ ^ 2 +
        ((lyapA n * lyapC n - lyapB n ^ 2) / lyapA n) * ‖v‖ ^ 2 := by
    simp only [lyapPhi]
    rw [← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v,
      ← real_inner_self_eq_norm_sq (u + (lyapB n / lyapA n) • v)]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u v]
    field_simp [hA_pos.ne']
    ring
  rw [hsq_id]
  exact add_nonneg (mul_nonneg hA_pos.le (sq_nonneg _))
    (mul_nonneg (div_nonneg hdet_nn hA_pos.le) (sq_nonneg _))

private lemma lyapPhi_step_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℝ} (hn : 1 ≤ n) (uNext uCurr uPrev : E) :
    let yRel : E := uCurr + ((n - 1) / (n + 2)) • (uCurr - uPrev)
    (2 * n + 5) * (-⟪uNext - yRel, yRel⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
        (n + 2) ^ 2 * (-⟪uNext - yRel, yRel - uCurr⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
        lyapPhi (n + 1) uNext uCurr - lyapPhi n uCurr uPrev ≤ 0 := by
  dsimp only
  have hn1_ne : n + 1 ≠ 0 := by linarith
  have hn2_ne : n + 2 ≠ 0 := by linarith
  have hn3_ne : n + 3 ≠ 0 := by linarith
  have hn11_ne : n + 1 + 1 ≠ 0 := by linarith
  have hn12_ne : n + 1 + 2 ≠ 0 := by linarith
  set yRel : E := uCurr + ((n - 1) / (n + 2)) • (uCurr - uPrev)
  set cCoeff : ℝ := (n + 2) * (8 * n ^ 2 + 39 * n + 36) / (8 * (n + 1) * (n + 3) ^ 2)
  set dCoeff : ℝ :=
    3 * (5 * n ^ 5 + 54 * n ^ 4 + 292 * n ^ 3 + 1008 * n ^ 2 + 1944 * n + 1512) /
      (16 * (n + 1) * (n + 2) ^ 2 * (n + 3) ^ 4)
  have hid : (2 * n + 5) * (-⟪uNext - yRel, yRel⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
      (n + 2) ^ 2 * (-⟪uNext - yRel, yRel - uCurr⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
      lyapPhi (n + 1) uNext uCurr - lyapPhi n uCurr uPrev =
      -(4 * (n + 1) / (n + 2)) * ‖uNext - cCoeff • uCurr‖ ^ 2 - dCoeff * ‖uCurr‖ ^ 2 := by
    simp only [lyapPhi]
    rw [← real_inner_self_eq_norm_sq (uNext - yRel), ← real_inner_self_eq_norm_sq uNext,
      ← real_inner_self_eq_norm_sq uCurr, ← real_inner_self_eq_norm_sq uPrev,
      ← real_inner_self_eq_norm_sq (uNext - cCoeff • uCurr)]
    simp only [yRel, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm uNext uCurr, real_inner_comm uNext uPrev, real_inner_comm uCurr uPrev]
    simp only [lyapA, lyapB, lyapC, cCoeff, dCoeff]
    field_simp [hn1_ne, hn2_ne, hn3_ne, hn11_ne, hn12_ne]
    ring
  rw [hid]
  have h1 : 0 ≤ (4 * (n + 1) / (n + 2)) * ‖uNext - cCoeff • uCurr‖ ^ 2 := by positivity
  have h2 : 0 ≤ dCoeff * ‖uCurr‖ ^ 2 := by simp only [dCoeff]; positivity
  linarith

private lemma lyapPhi_base_two_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u2 u1 : E) :
    16 * (-⟪u2 - u1, u1⟫_ℝ - (1 / 2 : ℝ) * ‖u2 - u1‖ ^ 2) + lyapPhi 2 u2 u1 ≤
      11 * ‖u1‖ ^ 2 := by
  have hid : 16 * (-⟪u2 - u1, u1⟫_ℝ - (1 / 2 : ℝ) * ‖u2 - u1‖ ^ 2) + lyapPhi 2 u2 u1 =
      -(8 / 3 : ℝ) * ‖u2 + (183 / 256 : ℝ) • u1‖ ^ 2 + (83099 / 8192 : ℝ) * ‖u1‖ ^ 2 := by
    simp only [lyapPhi, lyapA, lyapB, lyapC]
    rw [← real_inner_self_eq_norm_sq (u2 - u1), ← real_inner_self_eq_norm_sq u2,
      ← real_inner_self_eq_norm_sq u1, ← real_inner_self_eq_norm_sq (u2 + (183 / 256 : ℝ) • u1)]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u2 u1]
    norm_num
    ring
  rw [hid]
  have hsq : 0 ≤ (8 / 3 : ℝ) * ‖u2 + (183 / 256 : ℝ) • u1‖ ^ 2 := by positivity
  have hcoef : (83099 / 8192 : ℝ) * ‖u1‖ ^ 2 ≤ 11 * ‖u1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  linarith

private lemma mul_sigmaSeq_add_lyapPhi_le [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 2 ≤ k) (z : H) :
    s * ((k : ℝ) + 2) ^ 2 * sigmaSeq J x k z + lyapPhi (k : ℝ) (x k - z) (x (k - 1) - z) ≤
      11 * ‖x 1 - z‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    have h1 := mul_le_mul_of_nonneg_left (sigmaSeq_succ_le hconv hLip hs hsL hx (k := 1) le_rfl z)
      (show 0 ≤ 16 * s by positivity)
    have hy1 : accGradAuxY x 1 = x 1 := by simp [accGradAuxY_apply]
    have hsub : x 2 - x 1 = (x 2 - z) - (x 1 - z) := by abel
    have hs1 : 16 * s * (-(1 / s) * ⟪x 2 - x 1, x 1 - z⟫_ℝ - (1 / (2 * s)) * ‖x 2 - x 1‖ ^ 2) =
        16 * (-⟪(x 2 - z) - (x 1 - z), x 1 - z⟫_ℝ -
          (1 / 2 : ℝ) * ‖(x 2 - z) - (x 1 - z)‖ ^ 2) := by rw [hsub]; field_simp [hs.ne']
    rw [hy1] at h1
    change 16 * s * sigmaSeq J x 2 z ≤ _ at h1
    rw [hs1] at h1
    have hbase := lyapPhi_base_two_le (x 2 - z) (x 1 - z)
    change s * (((2 : ℕ) : ℝ) + 2) ^ 2 * sigmaSeq J x 2 z +
      lyapPhi ((2 : ℕ) : ℝ) (x 2 - z) (x 1 - z) ≤ 11 * ‖x 1 - z‖ ^ 2
    push_cast; linarith
  | succ m ih =>
    set k : ℕ := 2 + m
    have hk_ge1 : 1 ≤ k := by omega
    set n : ℝ := (k : ℝ)
    have hn_ge1 : 1 ≤ n := Nat.one_le_cast.mpr hk_ge1
    have hU1 := mul_le_mul_of_nonneg_left (sigmaSeq_succ_le hconv hLip hs hsL hx hk_ge1 z)
      (show 0 ≤ (2 * n + 5) * s by positivity)
    have hU2 := mul_le_mul_of_nonneg_left (sigmaSeq_succ_sub_le hconv hLip hs hsL hx hk_ge1 z)
      (show 0 ≤ (n + 2) ^ 2 * s by positivity)
    set uNext : H := x (k + 1) - z
    set uCurr : H := x k - z
    set uPrev : H := x (k - 1) - z
    set yRel : H := uCurr + ((n - 1) / (n + 2)) • (uCurr - uPrev)
    have hy_sub_z : accGradAuxY x k - z = yRel := by
      simp only [accGradAuxY_apply, yRel, uCurr, uPrev, n]
      have hsub : (x k - z) - (x (k - 1) - z) = x k - x (k - 1) := by abel
      rw [hsub]; abel
    have hx_sub_y : x (k + 1) - accGradAuxY x k = uNext - yRel := by
      rw [← hy_sub_z]; simp only [uNext]; abel
    have hy_sub_xk : accGradAuxY x k - x k = yRel - uCurr := by
      rw [← hy_sub_z]; simp only [uCurr]; abel
    have hsU1 : (2 * n + 5) * s *
        (-(1 / s) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - z⟫_ℝ -
          (1 / (2 * s)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2) =
        (2 * n + 5) * (-⟪uNext - yRel, yRel⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) := by
      rw [hx_sub_y, hy_sub_z]; field_simp [hs.ne']
    have hsU2 : (n + 2) ^ 2 * s *
        (-(1 / s) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - x k⟫_ℝ -
          (1 / (2 * s)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2) =
        (n + 2) ^ 2 * (-⟪uNext - yRel, yRel - uCurr⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) := by
      rw [hx_sub_y, hy_sub_xk]; field_simp [hs.ne']
    rw [hsU1] at hU1; rw [hsU2] at hU2
    have hstep := lyapPhi_step_nonpos hn_ge1 uNext uCurr uPrev
    change (2 * n + 5) * (-⟪uNext - yRel, yRel⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
      (n + 2) ^ 2 * (-⟪uNext - yRel, yRel - uCurr⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
      lyapPhi (n + 1) uNext uCurr - lyapPhi n uCurr uPrev ≤ 0 at hstep
    have hcomb_w : (2 * n + 5) * s * sigmaSeq J x (k + 1) z +
        (n + 2) ^ 2 * s * (sigmaSeq J x (k + 1) z - sigmaSeq J x k z) =
        s * (n + 3) ^ 2 * sigmaSeq J x (k + 1) z - s * (n + 2) ^ 2 * sigmaSeq J x k z := by ring
    have hidx : 2 + (m + 1) = k + 1 := by omega
    have hcast1 : (((k + 1 : ℕ) : ℝ) + 2) ^ 2 = (n + 3) ^ 2 := by simp only [n]; push_cast; ring
    have hcast2 : ((k + 1 : ℕ) : ℝ) = n + 1 := by simp only [n]; push_cast; rfl
    rw [hidx, Nat.add_sub_cancel, hcast1, hcast2]
    change s * (n + 3) ^ 2 * sigmaSeq J x (k + 1) z + lyapPhi (n + 1) uNext uCurr ≤
      11 * ‖x 1 - z‖ ^ 2
    linarith

/-- Unconditional initial-distance gap rate
`sigmaSeq J x k z ≤ 11 * ‖x 0 - z‖ ^ 2 / (s * ((k : ℝ) + 2) ^ 2)` valid for all `k ≥ 2` and all
`z : H` with zero sign assumptions on `sigmaSeq`. -/
theorem sigmaSeq_le_eleven_init_div_sq [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 2 ≤ k) (z : H) :
    sigmaSeq J x k z ≤ 11 * ‖x 0 - z‖ ^ 2 / (s * ((k : ℝ) + 2) ^ 2) := by
  have hlyap := mul_sigmaSeq_add_lyapPhi_le hconv hLip hs hsL hx hk z
  have hphi_nn := lyapPhi_nonneg (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k))
    (x k - z) (x (k - 1) - z)
  rw [← (isAccMOGSeq_iff.mp hx).1] at hlyap
  rw [le_div_iff₀ (by positivity : 0 < s * ((k : ℝ) + 2) ^ 2)]; linarith

/-- Unconditional repaired global `O(k⁻²)` bound
`sigmaSeq J x k z ≤ 11 * (‖x 1 - z‖ ^ 2 + ‖x 2 - z‖ ^ 2) / (s * ((k : ℝ) + 1) ^ 2)` valid for all
`k : ℕ` and all `z : H`. -/
theorem sigmaSeq_le_eleven_div_sq [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ) (k : ℕ) (z : H) :
    sigmaSeq J x k z ≤ 11 * (‖x 1 - z‖ ^ 2 + ‖x 2 - z‖ ^ 2) / (s * ((k : ℝ) + 1) ^ 2) := by
  by_cases hk2 : 2 ≤ k
  · have hinit := sigmaSeq_le_eleven_init_div_sq hconv hLip hs hsL hx hk2 z
    rw [(isAccMOGSeq_iff.mp hx).1] at hinit
    have hnum : 11 * ‖x 1 - z‖ ^ 2 ≤ 11 * (‖x 1 - z‖ ^ 2 + ‖x 2 - z‖ ^ 2) := by
      nlinarith [sq_nonneg ‖x 2 - z‖]
    have hden_le : s * ((k : ℝ) + 1) ^ 2 ≤ s * ((k : ℝ) + 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hs.le
    exact hinit.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le))
  · rcases (isAccMOGSeq_iff.mp hx).2 1 le_rfl with ⟨hθ1_mem, _, hstep1⟩
    rcases mem_unitSimplex_iff.mp hθ1_mem with ⟨hθ1_nn, hθ1_sum⟩
    have hy1 : accGradAuxY x 1 = x 1 := by simp [accGradAuxY_apply]
    rw [hy1] at hstep1
    have hσ1_le : s * sigmaSeq J x 1 z ≤ (3 / 2 : ℝ) * (‖x 1 - z‖ ^ 2 + ‖x 2 - z‖ ^ 2) := by
      have hmin_le : sigmaSeq J x 1 z ≤ ∑ i, θ 1 i * (J (x 1) i - J z i) := by
        rw [show sigmaSeq J x 1 z = ∑ i, θ 1 i * sigmaSeq J x 1 z by
          rw [← Finset.sum_mul, hθ1_sum, one_mul]]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (sigmaSeq_apply J x 1 z ▸ Multiobjective.meritStepGap_le J (x 1) z i) (hθ1_nn i)
      have hcv_sum : ∑ i, θ 1 i * (J (x 1) i - J z i) ≤
          ⟪∑ i, θ 1 i • gradient (fun y ↦ J y i) (x 1), x 1 - z⟫_ℝ := by
        rw [sum_inner]; simp only [real_inner_smul_left]
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ1_nn i)
        have hcv := (hconv i).add_inner_le_of_hasFDerivAt ((hLip i).hasFDerivAt (x 1)) z
        have hneg : z - x 1 = -(x 1 - z) := by abel
        rw [hneg, inner_neg_right] at hcv; linarith
      have hs_grad : s • ∑ i, θ 1 i • gradient (fun y ↦ J y i) (x 1) = (x 1 - z) - (x 2 - z) := by
        change x 2 = x 1 - s • ∑ i, θ 1 i • gradient (fun y ↦ J y i) (x 1) at hstep1
        rw [hstep1]; abel
      have hs_inner : s * ⟪∑ i, θ 1 i • gradient (fun y ↦ J y i) (x 1), x 1 - z⟫_ℝ =
          ‖x 1 - z‖ ^ 2 - ⟪x 2 - z, x 1 - z⟫_ℝ := by
        rw [← real_inner_smul_left, hs_grad, inner_sub_left, real_inner_self_eq_norm_sq]
      have hcs : -⟪x 2 - z, x 1 - z⟫_ℝ ≤ (1 / 2 : ℝ) * (‖x 2 - z‖ ^ 2 + ‖x 1 - z‖ ^ 2) := by
        have hsq : 0 ≤ ‖(x 2 - z) + (x 1 - z)‖ ^ 2 := sq_nonneg _
        rw [norm_add_sq_real] at hsq; linarith
      have hm := mul_le_mul_of_nonneg_left (hmin_le.trans hcv_sum) hs.le
      rw [hs_inner] at hm; linarith [sq_nonneg ‖x 2 - z‖]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [show sigmaSeq J x 0 z = sigmaSeq J x 1 z by
        simp only [sigmaSeq_apply, (isAccMOGSeq_iff.mp hx).1]]
      push_cast; rw [le_div_iff₀ (by positivity : 0 < s * ((0 : ℝ) + 1) ^ 2)]
      nlinarith [sq_nonneg ‖x 1 - z‖, sq_nonneg ‖x 2 - z‖]
    · push_cast; rw [le_div_iff₀ (by positivity : 0 < s * ((1 : ℝ) + 1) ^ 2)]
      nlinarith [sq_nonneg ‖x 1 - z‖, sq_nonneg ‖x 2 - z‖]

/-- Unconditional global `O(k⁻²)` bound for `sigmaSeq` along the canonical sequence
`accGradSeq J s x₀`. -/
theorem sigmaSeq_accGradSeq_le_eleven_div_sq [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (x₀ : H) (k : ℕ) (z : H) :
    sigmaSeq J (accGradSeq J s x₀) k z ≤
      11 * (‖accGradSeq J s x₀ 1 - z‖ ^ 2 + ‖accGradSeq J s x₀ 2 - z‖ ^ 2) /
        (s * ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨θ, hθ⟩ := exists_isAccMOGSeq_accGradSeq J s x₀
  exact sigmaSeq_le_eleven_div_sq hconv hLip hs hsL hθ k z

end RateAndLyapunov

/-! ### Section 6.4: Merit-function `O(k⁻²)` convergence rate -/

section OptSublevelDef

/-- Weakly Pareto optimal intersection `weakParetoSet Set.univ J ∩ objSublevelSet J x₀` of the
initial sublevel set. -/
def optSublevelSet {U ι : Type*} (J : U → ι → ℝ) (x₀ : U) : Set U :=
  Multiobjective.weakParetoSet Set.univ J ∩ objSublevelSet J x₀

/-- Definitional equality for `optSublevelSet`. -/
theorem optSublevelSet_def {U ι : Type*} (J : U → ι → ℝ) (x₀ : U) :
    optSublevelSet J x₀ = Multiobjective.weakParetoSet Set.univ J ∩ objSublevelSet J x₀ := by rfl

/-- Membership characterization for `optSublevelSet`. -/
@[simp, grind =] theorem mem_optSublevelSet_iff {U ι : Type*} {J : U → ι → ℝ} {x₀ x : U} :
    x ∈ optSublevelSet J x₀ ↔
      x ∈ Multiobjective.weakParetoSet Set.univ J ∧ x ∈ objSublevelSet J x₀ := by rfl

/-- Equivalence between uniform `Metric.infDist` fiber boundedness over `optSublevelSet J x₀` and
real `sInf` fiber-norm boundedness over `J '' optSublevelSet J x₀`. -/
theorem exists_infDist_le_iff_sInf_le {E ι : Type*} [NormedAddCommGroup E] (J : E → ι → ℝ)
    (x₀ : E) :
    (∃ B ≥ 0, ∀ xStar ∈ optSublevelSet J x₀, Metric.infDist x₀ (J ⁻¹' {J xStar}) ≤ B) ↔
      ∃ B ≥ 0, ∀ fStar ∈ J '' optSublevelSet J x₀,
        sInf ((fun z : E ↦ ‖z - x₀‖) '' (J ⁻¹' {fStar})) ≤ B := by
  have heq : ∀ S : Set E, sInf ((fun z : E ↦ ‖z - x₀‖) '' S) = Metric.infDist x₀ S := fun S ↦ by
    rw [sInf_image', Metric.infDist_eq_iInf]; congr 1; ext y; rw [dist_eq_norm, norm_sub_rev]
  refine exists_congr fun B ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro hB _ ⟨xStar, hxStar, rfl⟩; rw [heq]; exact hB xStar hxStar
  · intro hB xStar hxStar; rw [← heq]; exact hB (J xStar) ⟨xStar, hxStar, rfl⟩

/-- Equivalence between uniform `Metric.infDist` fiber boundedness over `optSublevelSet J x₀` and
finiteness in `EReal` of `⨆ fStar ∈ J '' optSublevelSet J x₀, ⨅ z ∈ J ⁻¹' {fStar}, ‖z - x₀‖`. -/
theorem exists_infDist_le_iff_iSup_iInf_lt_top {E ι : Type*} [NormedAddCommGroup E]
    (J : E → ι → ℝ) (x₀ : E) :
    (∃ B ≥ 0, ∀ xStar ∈ optSublevelSet J x₀, Metric.infDist x₀ (J ⁻¹' {J xStar}) ≤ B) ↔
      (⨆ fStar ∈ J '' optSublevelSet J x₀, ⨅ z ∈ J ⁻¹' {fStar}, (‖z - x₀‖ : EReal)) < ⊤ := by
  constructor
  · rintro ⟨B, _, hB⟩
    refine lt_of_le_of_lt (iSup₂_le ?_) (EReal.coe_lt_top (B + 1))
    rintro _ ⟨xStar, hxStar, rfl⟩
    obtain ⟨w, hw_mem, hw_dist⟩ := (Metric.infDist_lt_iff ⟨xStar, rfl⟩).mp
      (lt_of_le_of_lt (hB xStar hxStar) (lt_add_one B))
    exact iInf₂_le_of_le w hw_mem (EReal.coe_le_coe_iff.mpr (by
      rw [dist_eq_norm, norm_sub_rev] at hw_dist; exact hw_dist.le))
  · intro hlt
    set S : EReal := ⨆ fStar ∈ J '' optSublevelSet J x₀, ⨅ z ∈ J ⁻¹' {fStar}, (‖z - x₀‖ : EReal)
    rcases eq_bot_or_bot_lt S with hbot | hbot_lt
    · refine ⟨0, le_rfl, fun xStar hxStar ↦ ?_⟩
      have hge0 : (0 : EReal) ≤ ⨅ z ∈ J ⁻¹' {J xStar}, (‖z - x₀‖ : EReal) :=
        le_iInf₂ fun z _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _)
      have hle_bot : (⨅ z ∈ J ⁻¹' {J xStar}, (‖z - x₀‖ : EReal)) ≤ ⊥ :=
        hbot ▸ le_iSup₂ (f := fun fStar (_ : fStar ∈ J '' optSublevelSet J x₀) ↦
          ⨅ z ∈ J ⁻¹' {fStar}, (‖z - x₀‖ : EReal)) (J xStar) ⟨xStar, hxStar, rfl⟩
      exact False.elim (not_le_of_gt EReal.bot_lt_zero (hge0.trans hle_bot))
    · have hS_eq : ((S.toReal : ℝ) : EReal) = S := EReal.coe_toReal hlt.ne hbot_lt.ne'
      refine ⟨max S.toReal 0, le_max_right _ _, fun xStar hxStar ↦ ?_⟩
      have h1 : (⨅ z ∈ J ⁻¹' {J xStar}, (‖z - x₀‖ : EReal)) ≤ S :=
        le_iSup₂ (f := fun fStar (_ : fStar ∈ J '' optSublevelSet J x₀) ↦
          ⨅ z ∈ J ⁻¹' {fStar}, (‖z - x₀‖ : EReal)) (J xStar) ⟨xStar, hxStar, rfl⟩
      rw [← hS_eq] at h1
      have hinf_le : (Metric.infDist x₀ (J ⁻¹' {J xStar}) : EReal) ≤
          ⨅ z ∈ J ⁻¹' {J xStar}, (‖z - x₀‖ : EReal) :=
        le_iInf₂ fun z hz ↦ EReal.coe_le_coe_iff.mpr
          (by rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hz)
      exact EReal.coe_le_coe_iff.mp
        (hinf_le.trans (h1.trans (EReal.coe_le_coe_iff.mpr (le_max_left S.toReal 0))))

end OptSublevelDef

section MeritRate

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Reduction of the unconstrained merit function `mopMerit J (x k)` to the supremum of
`sigmaSeq J x k` over `optSublevelSet J (x 0)` under sublevel Pareto domination. -/
theorem mopMerit_accGrad_eq_iSup_optSublevelSet [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ)
    (hdom : ∀ y ∈ objSublevelSet J (x 0),
      ∃ xStar ∈ optSublevelSet J (x 0), ∀ i, J xStar i ≤ J y i)
    (k : ℕ) :
    mopMerit J (x k) = ⨆ z ∈ optSublevelSet J (x 0), (sigmaSeq J x k z : EReal) := by
  rw [mopMerit_apply]
  refine le_antisymm (Multiobjective.meritU0_le_iff.mpr fun z _ ↦ ?_) (iSup₂_le fun z _ ↦ ?_)
  · rw [← sigmaSeq_apply]
    by_cases hz : z ∈ objSublevelSet J (x 0)
    · obtain ⟨xStar, hxStar, hle⟩ := hdom z hz
      have hσ : sigmaSeq J x k z ≤ sigmaSeq J x k xStar := by
        rw [sigmaSeq_apply, sigmaSeq_apply, Multiobjective.le_meritStepGap_iff]
        intro i; linarith [Multiobjective.meritStepGap_le J (x k) z i, hle i]
      exact (EReal.coe_le_coe_iff.mpr hσ).trans
        (le_iSup₂ (f := fun w (_ : w ∈ optSublevelSet J (x 0)) ↦ (sigmaSeq J x k w : EReal))
          xStar hxStar)
    · rw [mem_objSublevelSet_iff] at hz; push Not at hz; obtain ⟨i₀, hi₀⟩ := hz
      have hxk_le := apply_accGrad_le_init hconv hLip hs hsL hx k i₀
      have hσ_neg : sigmaSeq J x k z ≤ 0 := by
        rw [sigmaSeq_apply]; linarith [Multiobjective.meritStepGap_le J (x k) z i₀]
      obtain ⟨xStar, hxStar, hle_xk⟩ :=
        hdom (x k) (mem_objSublevelSet_accGrad hconv hLip hs hsL hx k)
      have h0_le : 0 ≤ sigmaSeq J x k xStar := by
        rw [sigmaSeq_apply, Multiobjective.le_meritStepGap_iff]; intro i; linarith [hle_xk i]
      exact (EReal.coe_le_coe_iff.mpr (hσ_neg.trans h0_le)).trans
        (le_iSup₂ (f := fun w (_ : w ∈ optSublevelSet J (x 0)) ↦ (sigmaSeq J x k w : EReal))
          xStar hxStar)
  · rw [sigmaSeq_apply]; exact Multiobjective.le_meritU0_of_mem (Set.mem_univ z)

/-- Fast `O(k⁻²)` convergence rate of `mopMerit J (x k)` and `⨆ z, sigmaSeq J x k z` under
sublevel weak-Pareto domination and uniform `Metric.infDist` fiber boundedness. -/
theorem exists_meritU0_rate_accGrad [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ)
    (hdom : ∀ y ∈ objSublevelSet J (x 0),
      ∃ xStar ∈ optSublevelSet J (x 0), ∀ i, J xStar i ≤ J y i)
    (hbdd : ∃ B ≥ 0,
      ∀ xStar ∈ optSublevelSet J (x 0), Metric.infDist (x 0) (J ⁻¹' {J xStar}) ≤ B) :
    ∃ R ≥ 0, ∀ k : ℕ,
      mopMerit J (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
      Multiobjective.meritU0 Set.univ J (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
      BddAbove (Set.range (sigmaSeq J x k)) ∧
      (⨆ z : H, sigmaSeq J x k z) ≤ R / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := hbdd
  set R : ℝ := 11 * ((B + 1) ^ 2 + (‖x 2 - x 0‖ + (B + 1)) ^ 2) / s
  refine ⟨R, by positivity, fun k ↦ ?_⟩
  have hpt : ∀ z : H, sigmaSeq J x k z ≤ R / ((k : ℝ) + 1) ^ 2 := fun z ↦ by
    by_cases hz : z ∈ objSublevelSet J (x 0)
    · obtain ⟨xStar, hxStar, hle⟩ := hdom z hz
      have hσ_z : sigmaSeq J x k z ≤ sigmaSeq J x k xStar := by
        rw [sigmaSeq_apply, sigmaSeq_apply, Multiobjective.le_meritStepGap_iff]
        intro i; linarith [Multiobjective.meritStepGap_le J (x k) z i, hle i]
      obtain ⟨w, hw_mem, hw_dist⟩ := (Metric.infDist_lt_iff ⟨xStar, rfl⟩).mp
        (lt_of_le_of_lt (hB xStar hxStar) (lt_add_one B))
      have hJw : J w = J xStar := hw_mem
      have hσ_eq : sigmaSeq J x k xStar = sigmaSeq J x k w := by
        simp only [sigmaSeq_apply, Multiobjective.meritStepGap_apply, hJw]
      have hw0 : ‖x 0 - w‖ ≤ B + 1 := by rw [← dist_eq_norm]; exact hw_dist.le
      have hw1 : ‖x 1 - w‖ ≤ B + 1 := (isAccMOGSeq_iff.mp hx).1 ▸ hw0
      have hw2 : ‖x 2 - w‖ ≤ ‖x 2 - x 0‖ + (B + 1) := by
        calc ‖x 2 - w‖ = ‖(x 2 - x 0) + (x 0 - w)‖ := by congr 1; abel
          _ ≤ ‖x 2 - x 0‖ + ‖x 0 - w‖ := norm_add_le _ _
          _ ≤ ‖x 2 - x 0‖ + (B + 1) := by linarith
      have hw1_sq : ‖x 1 - w‖ ^ 2 ≤ (B + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw1 2
      have hw2_sq : ‖x 2 - w‖ ^ 2 ≤ (‖x 2 - x 0‖ + (B + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw2 2
      have hnum : 11 * (‖x 1 - w‖ ^ 2 + ‖x 2 - w‖ ^ 2) ≤
          11 * ((B + 1) ^ 2 + (‖x 2 - x 0‖ + (B + 1)) ^ 2) := by linarith
      exact (hσ_eq ▸ hσ_z).trans ((sigmaSeq_le_eleven_div_sq hconv hLip hs hsL hx k w).trans
        ((div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_mul_eq_div_div _ _ _).le))
    · rw [mem_objSublevelSet_iff] at hz; push Not at hz; obtain ⟨i₀, hi₀⟩ := hz
      have hxk_le := apply_accGrad_le_init hconv hLip hs hsL hx k i₀
      have hσ_neg : sigmaSeq J x k z ≤ 0 := by
        rw [sigmaSeq_apply]; linarith [Multiobjective.meritStepGap_le J (x k) z i₀]
      exact hσ_neg.trans (by positivity)
  have hu0 : Multiobjective.meritU0 Set.univ J (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) :=
    Multiobjective.meritU0_univ_le_coe_of_forall_le fun z ↦ sigmaSeq_apply J x k z ▸ hpt z
  have hsup := Multiobjective.bddAbove_and_iSup_le_of_meritU0_univ_le_coe hu0
  rw [show Multiobjective.meritStepGap J (x k) = sigmaSeq J x k by ext z; rw [sigmaSeq_apply]]
    at hsup
  exact ⟨(mopMerit_apply J (x k)).symm ▸ hu0, hu0, hsup.1, hsup.2⟩

/-- Fast `O(k⁻²)` merit-function convergence rate directly under the `EReal` fiber-distance
finiteness condition
`(⨆ fStar ∈ J '' optSublevelSet J (x 0), ⨅ z ∈ J ⁻¹' {fStar}, ‖z - x 0‖) < ⊤`. -/
theorem exists_meritU0_rate_accGrad_of_iSup_lt_top [Fintype ι] [Nonempty ι] {J : H → ι → ℝ}
    {L s : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ)
    (hdom : ∀ y ∈ objSublevelSet J (x 0),
      ∃ xStar ∈ optSublevelSet J (x 0), ∀ i, J xStar i ≤ J y i)
    (hbdd : (⨆ fStar ∈ J '' optSublevelSet J (x 0),
      ⨅ z ∈ J ⁻¹' {fStar}, (‖z - x 0‖ : EReal)) < ⊤) :
    ∃ R ≥ 0, ∀ k : ℕ,
      mopMerit J (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
      Multiobjective.meritU0 Set.univ J (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
      BddAbove (Set.range (sigmaSeq J x k)) ∧
      (⨆ z : H, sigmaSeq J x k z) ≤ R / ((k : ℝ) + 1) ^ 2 :=
  exists_meritU0_rate_accGrad hconv hLip hs hsL hx hdom
    ((exists_infDist_le_iff_iSup_iInf_lt_top J (x 0)).mpr hbdd)

/-- Convergence `mopMerit J (x k) → 0` as `k → ∞` along any accelerated multiobjective gradient
trajectory satisfying the assumptions of the merit-function rate theorem. -/
theorem tendsto_mopMerit_accGrad_zero [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {L s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hs : 0 < s) (hsL : s * L ≤ 1) (hx : IsAccMOGSeq J s x θ)
    (hdom : ∀ y ∈ objSublevelSet J (x 0),
      ∃ xStar ∈ optSublevelSet J (x 0), ∀ i, J xStar i ≤ J y i)
    (hbdd : ∃ B ≥ 0,
      ∀ xStar ∈ optSublevelSet J (x 0), Metric.infDist (x 0) (J ⁻¹' {J xStar}) ≤ B) :
    Tendsto (fun k ↦ mopMerit J (x k)) atTop (𝓝 0) := by
  obtain ⟨R, _, hR⟩ := exists_meritU0_rate_accGrad hconv hLip hs hsL hx hdom hbdd
  have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop := by
    simpa only [sq] using hlin.atTop_mul_atTop₀ hlin
  have hreal_lim : Tendsto (fun k : ℕ ↦ R / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hereal_lim : Tendsto (fun k : ℕ ↦ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal)) atTop (𝓝 0) :=
    (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp hreal_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hereal_lim
    (fun k ↦ (mopMerit_nonneg_and_eq_zero_iff J (x k)).1) (fun k ↦ (hR k).1)

end MeritRate

/-! ### Section 6.5: Relation to the Tanabe–Fukuda–Yamashita subproblem -/

section TanabeSubproblem

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]

/-- Smooth-case dual subproblem objective
`(s / 2) * ‖∑ i, θ i • ∇J_i(yk)‖ ^ 2 + ∑ i, θ i * (J xk i - J yk i)` of the
Tanabe–Fukuda–Yamashita accelerated multiobjective method. -/
noncomputable def tanabeSubproblemObj (J : H → ι → ℝ) (s : ℝ) (xk yk : H) (θ : ι → ℝ) : ℝ :=
  (s / 2) * ‖∑ i, θ i • gradient (fun y ↦ J y i) yk‖ ^ 2 + ∑ i, θ i * (J xk i - J yk i)

/-- Unapplied definitional equality for `tanabeSubproblemObj`. -/
theorem tanabeSubproblemObj_def (J : H → ι → ℝ) (s : ℝ) (xk yk : H) :
    tanabeSubproblemObj J s xk yk = fun θ ↦
      (s / 2) * ‖∑ i, θ i • gradient (fun y ↦ J y i) yk‖ ^ 2 +
        ∑ i, θ i * (J xk i - J yk i) := by rfl

/-- Pointwise evaluation of `tanabeSubproblemObj`. -/
@[simp, grind =] theorem tanabeSubproblemObj_apply (J : H → ι → ℝ) (s : ℝ) (xk yk : H)
    (θ : ι → ℝ) :
    tanabeSubproblemObj J s xk yk θ =
      (s / 2) * ‖∑ i, θ i • gradient (fun y ↦ J y i) yk‖ ^ 2 +
        ∑ i, θ i * (J xk i - J yk i) := by rfl

/-- First-order linearized Tanabe–Fukuda–Yamashita subproblem objective
`(s / 2) * ‖∑ i, θ i • ∇J_i(yk)‖ ^ 2 + ⟪∑ i, θ i • ∇J_i(yk), xk - yk⟫_ℝ`. -/
noncomputable def tanabeLinearizedObj (J : H → ι → ℝ) (s : ℝ) (xk yk : H) (θ : ι → ℝ) : ℝ :=
  (s / 2) * ‖∑ i, θ i • gradient (fun y ↦ J y i) yk‖ ^ 2 +
    ⟪∑ i, θ i • gradient (fun y ↦ J y i) yk, xk - yk⟫_ℝ

/-- Unapplied definitional equality for `tanabeLinearizedObj`. -/
theorem tanabeLinearizedObj_def (J : H → ι → ℝ) (s : ℝ) (xk yk : H) :
    tanabeLinearizedObj J s xk yk = fun θ ↦
      (s / 2) * ‖∑ i, θ i • gradient (fun y ↦ J y i) yk‖ ^ 2 +
        ⟪∑ i, θ i • gradient (fun y ↦ J y i) yk, xk - yk⟫_ℝ := by rfl

/-- Pointwise evaluation of `tanabeLinearizedObj`. -/
@[simp, grind =] theorem tanabeLinearizedObj_apply (J : H → ι → ℝ) (s : ℝ) (xk yk : H)
    (θ : ι → ℝ) :
    tanabeLinearizedObj J s xk yk θ =
      (s / 2) * ‖∑ i, θ i • gradient (fun y ↦ J y i) yk‖ ^ 2 +
        ⟪∑ i, θ i • gradient (fun y ↦ J y i) yk, xk - yk⟫_ℝ := by rfl

/-- Rescaled quadratic subproblem objective `(1 / 2) * ‖s • (∑ i, θ i • ∇J_i(yk)) + (xk - yk)‖ ^ 2`
of the accelerated multiobjective gradient method. -/
noncomputable def accQPSubproblemObj (J : H → ι → ℝ) (s : ℝ) (xk yk : H) (θ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) + (xk - yk)‖ ^ 2

/-- Unapplied definitional equality for `accQPSubproblemObj`. -/
theorem accQPSubproblemObj_def (J : H → ι → ℝ) (s : ℝ) (xk yk : H) :
    accQPSubproblemObj J s xk yk = fun θ ↦
      (1 / 2 : ℝ) * ‖s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) + (xk - yk)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `accQPSubproblemObj`. -/
@[simp, grind =] theorem accQPSubproblemObj_apply (J : H → ι → ℝ) (s : ℝ) (xk yk : H)
    (θ : ι → ℝ) :
    accQPSubproblemObj J s xk yk θ =
      (1 / 2 : ℝ) * ‖s • (∑ i, θ i • gradient (fun y ↦ J y i) yk) + (xk - yk)‖ ^ 2 := by rfl

/-- Exact affine-rescaling identity between `accQPSubproblemObj` and `tanabeLinearizedObj`. -/
theorem accQPSubproblemObj_eq_add (J : H → ι → ℝ) (s : ℝ) (xk yk : H) (θ : ι → ℝ) :
    accQPSubproblemObj J s xk yk θ =
      s * tanabeLinearizedObj J s xk yk θ + (1 / 2 : ℝ) * ‖xk - yk‖ ^ 2 := by
  rw [accQPSubproblemObj_apply, tanabeLinearizedObj_apply, norm_add_sq_real, real_inner_smul_left,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Equivalence of minimizers over `unitSimplex ι` between `tanabeLinearizedObj` and
`accQPSubproblemObj` for any positive step size `0 < s`. -/
theorem isMinOn_tanabeLinearizedObj_iff_accQPSubproblemObj (J : H → ι → ℝ) {s : ℝ} (hs : 0 < s)
    (xk yk : H) (θ : ι → ℝ) :
    IsMinOn (tanabeLinearizedObj J s xk yk) (unitSimplex ι) θ ↔
      IsMinOn (accQPSubproblemObj J s xk yk) (unitSimplex ι) θ := by
  simp only [isMinOn_iff, accQPSubproblemObj_eq_add]
  refine forall₂_congr fun w _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h hs.le]
  · exact le_of_mul_le_mul_left (by linarith) hs

/-- At the Nesterov extrapolation point `yk = accGradAuxY x k`, `accQPSubproblemObj` equals half
the squared residual minimized in each step of `IsAccMOGSeq`. -/
theorem accQPSubproblemObj_accGradAuxY_eq (J : H → ι → ℝ) (s : ℝ) (x : ℕ → H) (k : ℕ)
    (θ : ι → ℝ) :
    accQPSubproblemObj J s (x k) (accGradAuxY x k) θ =
      (1 / 2 : ℝ) * ‖s • (∑ i, θ i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
        (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))‖ ^ 2 := by
  rw [accQPSubproblemObj_apply]
  congr 2
  rw [accGradAuxY_apply]
  abel

end TanabeSubproblem

end Papers.arxiv_2207_12707
