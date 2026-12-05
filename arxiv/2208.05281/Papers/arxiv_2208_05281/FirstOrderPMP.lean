module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05281.Defs
public import Papers.arxiv_2208_05281.FirstOrderAdjoint

import Papers.arxiv_2208_05281.FirstOrder
import Papers.arxiv_2208_05281.FirstOrderVariation
import Papers.arxiv_2208_05281.VariationalTools
import Papers.arxiv_2208_05281.WeakL2Compactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-Order Pontryagin Minimum Principle and Algorithm 1

Pontryagin Minimum Principle first-order necessary optimality conditions (gradient vanishing and
pointwise Hamiltonian minimization) and termination/secant properties of the Barzilai–Borwein
gradient descent loop (Algorithm 1) for Hui Huang and Hansol Park, *Optimal consensus control
models on the sphere* (`arXiv:2208.05281`, Sections 2.2 and 3.1).

## Main declarations

* `Papers.arxiv_2208_05281.firstOrder_pmp_grad_eq_zero`,
  `Papers.arxiv_2208_05281.firstOrder_pmp_hamiltonian_min`: Pontryagin Minimum Principle
  first-order necessary conditions (`L326–330`).
* `Papers.arxiv_2208_05281.firstOrderGradOp`, `Papers.arxiv_2208_05281.firstOrderBBRun`,
  `Papers.arxiv_2208_05281.firstOrderBBRun_steps_le`,
  `Papers.arxiv_2208_05281.firstOrderBBRun_termination`,
  `Papers.arxiv_2208_05281.barzilaiBorwein_secant_orth`: Algorithm 1
  iteration driver, step bound, stopping criterion, and Barzilai–Borwein secant orthogonality.

## Source correspondence

* `optimal_consensus_HuPa.tex` (`arXiv:2208.05281`, Sections 2.2 & 3.1):
  - Eq. `(2.12)`, `(2.13)`: via `FirstOrderAdjoint`
    and `FirstOrderVariation`.
  - Unnumbered optimality condition (L326–330): `firstOrder_pmp_grad_eq_zero`,
    `firstOrder_pmp_hamiltonian_min`.
  - Algorithm 1 (`\label{FirstAlg}`, L345–362): `firstOrderGradOp`, `firstOrderBBRun`,
    `firstOrderBBRun_steps_le`, `firstOrderBBRun_termination`, `barzilaiBorwein_secant_orth`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Pontryagin Minimum Principle necessary optimality conditions (L326–330) -/

section FirstOrderPMPOptimality

/-- **Pontryagin Minimum Principle gradient vanishing condition (L326–330)**: if `(u*, x*)`
minimizes `firstOrderCost T lam` over admissible controls on `[0, T]` (`T > 0`, `λ > 0`, `N > 0`)
and `p*` solves the corrected backward adjoint system `(2.12)`, then `firstOrderGrad` vanishes
a.e. on `[0, T]`, equivalently `u_i^*(t) = -(N / (2λ)) (p_i^*(t) - ⟪p_i^*(t), x_i^*(t)⟫ x_i^*(t))`
a.e. on `[0, T]`. -/
theorem firstOrder_pmp_grad_eq_zero {N d : ℕ} {κ T lam : ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hN : 0 < N)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsOnSphereConfig x₀)
    {u_star : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu_star : IsAdmissibleControl T u_star)
    {x_star : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx_star : IsFirstOrderSol κ T x₀ u_star x_star)
    {p_star : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hp_star : IsFirstOrderAdjointSol κ T x_star u_star p_star)
    (hmin : ∀ (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
      (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleControl T u → IsFirstOrderSol κ T x₀ u x →
      firstOrderCost T lam x_star u_star ≤ firstOrderCost T lam x u) :
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ∀ i : Fin N, firstOrderGrad lam u_star x_star p_star i t = 0) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ∀ i : Fin N, u_star i t =
        -((N : ℝ) / (2 * lam)) • (p_star t i - ⟪p_star t i, x_star t i⟫_ℝ • x_star t i)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let g := firstOrderGrad lam u_star x_star p_star
  obtain ⟨hx_ac, _, _⟩ := (isFirstOrderSol_iff κ T x₀ u_star x_star).mp hx_star
  obtain ⟨hp_ac, _, _⟩ := (isFirstOrderAdjointSol_iff κ T x_star u_star p_star).mp hp_star
  have hx_cont : ContinuousOn x_star (Icc 0 T) := by
    have h := hx_ac.continuousOn; rwa [uIcc_of_le hT.le] at h
  have hp_cont : ContinuousOn p_star (Icc 0 T) := by
    have h := hp_ac.continuousOn; rwa [uIcc_of_le hT.le] at h
  have hg_adm : IsAdmissibleControl T g := by
    refine (isAdmissibleControl_iff T g).mpr fun i ↦ ?_
    have hmem_proj := memLp_two_of_continuousOn
      (((continuous_apply i).comp_continuousOn hp_cont).sub
        ((ContinuousOn.inner (𝕜 := ℝ)
          ((continuous_apply i).comp_continuousOn hp_cont)
          ((continuous_apply i).comp_continuousOn hx_cont)).smul
          ((continuous_apply i).comp_continuousOn hx_cont)))
    have hsum_mem := (((isAdmissibleControl_iff T u_star).mp hu_star i).const_smul
      ((2 * lam) / N)).add hmem_proj
    have heq_gi : g i = fun t ↦
        ((2 * lam) / N) • u_star i t +
          (p_star t i - ⟪p_star t i, x_star t i⟫_ℝ • x_star t i) := by
      funext t; exact firstOrderGrad_def lam u_star x_star p_star i t
    rw [heq_gi]; exact hsum_mem
  let u_eps : ℝ → Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun ε i t ↦ u_star i t + ε • g i t
  have hu_eps_adm : ∀ ε : ℝ, IsAdmissibleControl T (u_eps ε) := fun ε ↦
    isAdmissibleControl_pert hu_star hg_adm ε
  have hex_uniq := fun ε : ℝ ↦ firstOrder_existsUnique_global (κ := κ) hT hinit (hu_eps_adm ε)
  let x_eps : ℝ → ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun ε ↦ Classical.choose (hex_uniq ε)
  have hx_eps_sol : ∀ ε : ℝ, IsFirstOrderSol κ T x₀ (u_eps ε) (x_eps ε) := fun ε ↦
    (Classical.choose_spec (hex_uniq ε)).1
  have hderiv := firstOrderCost_hasDerivAt_perturbation (lam := lam) hT hinit hu_star hg_adm
    hx_star hp_star x_eps hx_eps_sol
  let φ : ℝ → ℝ := fun ε ↦ firstOrderCost T lam (x_eps ε) (u_eps ε)
  have hu0 : u_eps 0 = u_star := by ext i t; simp [u_eps]
  have hφ0 : φ 0 = firstOrderCost T lam x_star u_star := by
    dsimp only [φ]
    have huniq0 := (Classical.choose_spec (hex_uniq 0)).2.2 x_star (hu0 ▸ hx_star)
    rw [firstOrderCost_def, firstOrderCost_def, hu0]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht
    rw [huniq0 ht]
  have hloc_min : IsLocalMin φ 0 := Filter.Eventually.of_forall fun ε ↦ by
    rw [hφ0]; exact hmin (u_eps ε) (x_eps ε) (hu_eps_adm ε) (hx_eps_sol ε)
  have hderiv_zero : (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i t, g i t⟫_ℝ) = 0 :=
    hloc_min.hasDerivAt_eq_zero hderiv
  have hsq_eq : (fun t ↦ ∑ i : Fin N, ⟪g i t, g i t⟫_ℝ) = fun t ↦ ∑ i : Fin N, ‖g i t‖ ^ 2 := by
    ext t; exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (g i t)
  rw [hsq_eq, intervalIntegral.integral_of_le hT.le] at hderiv_zero
  have hint_g : IntegrableOn (fun t ↦ ∑ i : Fin N, ‖g i t‖ ^ 2) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegrable_finset_sum_real fun i ↦
        intervalIntegrable_norm_sq_of_memLp_two hT.le ((isAdmissibleControl_iff T g).mp hg_adm i))
  have hae_ioc := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hint_g).mp hderiv_zero
  have hae_icc : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∑ i : Fin N, ‖g i t‖ ^ 2 = 0 := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hgrad_zero : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ i : Fin N, g i t = 0 := by
    filter_upwards [hae_icc] with t ht i
    have hi_le : ‖g i t‖ ^ 2 ≤ ∑ j : Fin N, ‖g j t‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖g j t‖)) (Finset.mem_univ i)
    rw [ht] at hi_le
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg (g i t)])
  refine ⟨hgrad_zero, ?_⟩
  filter_upwards [hgrad_zero] with t ht i
  have hgi := ht i
  dsimp only [g] at hgi
  rw [firstOrderGrad_def] at hgi
  have hsc : ((2 * lam) / (N : ℝ)) • u_star i t =
      -(p_star t i - ⟪p_star t i, x_star t i⟫_ℝ • x_star t i) :=
    eq_neg_of_add_eq_zero_left hgi
  calc u_star i t
    _ = (((N : ℝ) / (2 * lam)) * ((2 * lam) / (N : ℝ))) • u_star i t := by
        have hc : ((N : ℝ) / (2 * lam)) * ((2 * lam) / (N : ℝ)) = 1 := by
          field_simp [hlam.ne', hNpos.ne']
        rw [hc, one_smul]
    _ = ((N : ℝ) / (2 * lam)) • (((2 * lam) / (N : ℝ)) • u_star i t) := (smul_smul _ _ _).symm
    _ = ((N : ℝ) / (2 * lam)) • -(p_star t i - ⟪p_star t i, x_star t i⟫_ℝ • x_star t i) := by
        rw [hsc]
    _ = -((N : ℝ) / (2 * lam)) • (p_star t i - ⟪p_star t i, x_star t i⟫_ℝ • x_star t i) := by
        rw [smul_neg, neg_smul]

/-- **Pointwise Hamiltonian minimization (L326–330)**: when `u*(t)` satisfies the PMP stationarity
relation `u_i^*(t) = -(N / (2λ)) (p_i^*(t) - ⟪p_i^*(t), x_i^*(t)⟫ x_i^*(t))` (`N > 0`, `λ > 0`),
`u*(t)` minimizes the control Hamiltonian `∑_j (⟪p_j^*(t), f_j(x^*(t), w)⟫ + (λ/N) ‖w_j‖²)` over
all `w ∈ (ℝ^d)^N`, with strict inequality whenever `w ≠ u*(t)`. -/
theorem firstOrder_pmp_hamiltonian_min {N d : ℕ} {κ lam t : ℝ}
    (hN : 0 < N) (hlam : 0 < lam)
    {x_star p_star : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {u_star : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_stat : ∀ i : Fin N, u_star i t =
      -((N : ℝ) / (2 * lam)) • (p_star t i - ⟪p_star t i, x_star t i⟫_ℝ • x_star t i))
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin N,
        (⟪p_star t j, firstOrderRHS κ u_star t (x_star t) j⟫_ℝ + (lam / N) * ‖u_star j t‖ ^ 2) ≤
      ∑ j : Fin N,
        (⟪p_star t j, firstOrderRHS κ (fun i _ ↦ w i) t (x_star t) j⟫_ℝ +
          (lam / N) * ‖w j‖ ^ 2)) ∧
    (w ≠ (fun i ↦ u_star i t) →
      ∑ j : Fin N,
        (⟪p_star t j, firstOrderRHS κ u_star t (x_star t) j⟫_ℝ + (lam / N) * ‖u_star j t‖ ^ 2) <
      ∑ j : Fin N,
        (⟪p_star t j, firstOrderRHS κ (fun i _ ↦ w i) t (x_star t) j⟫_ℝ +
          (lam / N) * ‖w j‖ ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff_j : ∀ j : Fin N,
      (⟪p_star t j, firstOrderRHS κ (fun i _ ↦ w i) t (x_star t) j⟫_ℝ + (lam / N) * ‖w j‖ ^ 2) -
        (⟪p_star t j, firstOrderRHS κ u_star t (x_star t) j⟫_ℝ + (lam / N) * ‖u_star j t‖ ^ 2) =
      (lam / N) * ‖w j - u_star j t‖ ^ 2 := by
    intro j
    rw [firstOrderRHS_apply, firstOrderRHS_apply]
    have hlin :
        ⟪p_star t j,
          ((κ / N) • ∑ k : Fin N, (x_star t k - ⟪x_star t j, x_star t k⟫_ℝ • x_star t j) +
            (w j - ⟪w j, x_star t j⟫_ℝ • x_star t j))⟫_ℝ -
        ⟪p_star t j,
          ((κ / N) • ∑ k : Fin N, (x_star t k - ⟪x_star t j, x_star t k⟫_ℝ • x_star t j) +
            (u_star j t - ⟪u_star j t, x_star t j⟫_ℝ • x_star t j))⟫_ℝ =
        ⟪p_star t j - ⟪p_star t j, x_star t j⟫_ℝ • x_star t j, w j - u_star j t⟫_ℝ := by
      rw [inner_add_right, inner_add_right, add_sub_add_left_eq_sub]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
      rw [real_inner_comm (x_star t j) (w j), real_inner_comm (x_star t j) (u_star j t)]
      ring
    have hq_eq : p_star t j - ⟪p_star t j, x_star t j⟫_ℝ • x_star t j =
        -((2 * lam) / (N : ℝ)) • u_star j t := by
      rw [hu_stat j, smul_smul]
      have hc : (-((2 * lam) / (N : ℝ))) * (-((N : ℝ) / (2 * lam))) = 1 := by
        field_simp [hlam.ne', hNpos.ne']
      rw [hc, one_smul]
    have hnorm_sq : ‖w j - u_star j t‖ ^ 2 =
        ‖w j‖ ^ 2 - 2 * ⟪u_star j t, w j⟫_ℝ + ‖u_star j t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (w j) (u_star j t)]
      ring
    have hinner_sub : ⟪u_star j t, w j - u_star j t⟫_ℝ =
        ⟪u_star j t, w j⟫_ℝ - ‖u_star j t‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    calc _ = ⟪p_star t j - ⟪p_star t j, x_star t j⟫_ℝ • x_star t j, w j - u_star j t⟫_ℝ +
            (lam / N) * (‖w j‖ ^ 2 - ‖u_star j t‖ ^ 2) := by linarith [hlin]
      _ = -((2 * lam) / (N : ℝ)) * ⟪u_star j t, w j - u_star j t⟫_ℝ +
            (lam / N) * (‖w j‖ ^ 2 - ‖u_star j t‖ ^ 2) := by
          rw [hq_eq, neg_smul, inner_neg_left, inner_smul_left, conj_trivial]; ring
      _ = (lam / N) * (‖w j‖ ^ 2 - 2 * ⟪u_star j t, w j⟫_ℝ + ‖u_star j t‖ ^ 2) := by
          rw [hinner_sub]; ring
      _ = (lam / N) * ‖w j - u_star j t‖ ^ 2 := by rw [hnorm_sq]
  have hdiff_sum :
      (∑ j : Fin N,
          (⟪p_star t j, firstOrderRHS κ (fun i _ ↦ w i) t (x_star t) j⟫_ℝ +
            (lam / N) * ‖w j‖ ^ 2)) -
        (∑ j : Fin N,
          (⟪p_star t j, firstOrderRHS κ u_star t (x_star t) j⟫_ℝ + (lam / N) * ‖u_star j t‖ ^ 2)) =
      (lam / N) * ∑ j : Fin N, ‖w j - u_star j t‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hdiff_j j
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hnn : 0 ≤ (lam / N) * ∑ j : Fin N, ‖w j - u_star j t‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hdiff_sum]
  · have hex_j : ∃ j₀ : Fin N, w j₀ ≠ u_star j₀ t := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hpos_j₀ : 0 < ‖w j₀ - u_star j₀ t‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hj₀))
    have hle_sum : ‖w j₀ - u_star j₀ t‖ ^ 2 ≤ ∑ j : Fin N, ‖w j - u_star j t‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖w j - u_star j t‖)) (Finset.mem_univ j₀)
    have hpos : 0 < (lam / N) * ∑ j : Fin N, ‖w j - u_star j t‖ ^ 2 :=
      mul_pos (by positivity) (hpos_j₀.trans_le hle_sum)
    linarith [hdiff_sum]

end FirstOrderPMPOptimality

/-! ### Algorithm 1: Barzilai–Borwein gradient descent loop -/

section FirstOrderAlgorithm1

private noncomputable def firstOrderStateOf {N d : ℕ} (κ T : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ℝ → Fin N → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : 0 < T ∧ IsOnSphereConfig x₀ ∧ IsAdmissibleControl T u then
    Classical.choose (firstOrder_existsUnique_global (κ := κ) h.1 h.2.1 h.2.2)
  else fun _ _ ↦ 0

private noncomputable def firstOrderAdjointOf {N d : ℕ} (κ T : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ℝ → Fin N → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : 0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ IsAdmissibleControl T u then
    Classical.choose (firstOrder_adjoint_existsUnique (κ := κ) h.1 h.2.1 h.2.2)
  else fun _ _ ↦ 0

/-- Reduced `L²`-gradient operator `∇ J̃(u)` evaluated via the forward trajectory `(2.10)` and
backward adjoint `(2.12)` (Steps 1–2 of Algorithm 1). -/
noncomputable def firstOrderGradOp {N d : ℕ} (κ T lam : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
  let x := firstOrderStateOf κ T x₀ u
  let p := firstOrderAdjointOf κ T x u
  firstOrderGrad lam u x p

private noncomputable def firstOrderBBLoop {N d : ℕ} (κ T lam tol : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → ℕ → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
    (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
    (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) × ℕ
  | 0, k, uCurr, _ => (uCurr, k)
  | rem + 1, k, uCurr, uPrev =>
      let gCurr := firstOrderGradOp κ T lam x₀ uCurr
      let gPrev := firstOrderGradOp κ T lam x₀ uPrev
      let gNorm := Real.sqrt (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖gCurr i t‖ ^ 2)
      if tol < gNorm then
        let uNext := firstOrderBBUpdate T uCurr uPrev gCurr gPrev
        firstOrderBBLoop κ T lam tol x₀ rem (k + 1) uNext uCurr
      else
        (uCurr, k)

/-- Barzilai–Borwein gradient descent loop for the first-order optimal control problem
(Algorithm 1), executing at most `k_max` iterations while
`tol < ‖∇ J̃(u^k)‖_{L²}` and returning `(u_final, k_final)`. -/
noncomputable def firstOrderBBRun {N d : ℕ} (κ T lam tol : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (k_max : ℕ)
    (u₀ u_neg1 : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) × ℕ :=
  firstOrderBBLoop κ T lam tol x₀ k_max 0 u₀ u_neg1

private lemma firstOrderBBLoop_steps_le {N d : ℕ} (κ T lam tol : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∀ (rem k : ℕ) (uCurr uPrev : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      (firstOrderBBLoop κ T lam tol x₀ rem k uCurr uPrev).2 ≤ k + rem
  | 0, k, uCurr, uPrev => by simp [firstOrderBBLoop]
  | rem + 1, k, uCurr, uPrev => by
      dsimp only [firstOrderBBLoop]
      split_ifs
      · calc (firstOrderBBLoop κ T lam tol x₀ rem (k + 1) _ uCurr).2
          _ ≤ (k + 1) + rem := firstOrderBBLoop_steps_le κ T lam tol x₀ rem (k + 1) _ uCurr
          _ = k + (rem + 1) := by ring
      · exact Nat.le_add_right k (rem + 1)

/-- Iteration count bound `k_final ≤ k_max` for Algorithm 1. -/
theorem firstOrderBBRun_steps_le {N d : ℕ} (κ T lam tol : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (k_max : ℕ)
    (u₀ u_neg1 : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    (firstOrderBBRun κ T lam tol x₀ k_max u₀ u_neg1).2 ≤ k_max := by
  simpa [firstOrderBBRun] using firstOrderBBLoop_steps_le κ T lam tol x₀ k_max 0 u₀ u_neg1

private lemma firstOrderBBLoop_termination {N d : ℕ} (κ T lam tol : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∀ (rem k : ℕ) (uCurr uPrev : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      let res := firstOrderBBLoop κ T lam tol x₀ rem k uCurr uPrev
      res.2 = k + rem ∨
        Real.sqrt (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖firstOrderGradOp κ T lam x₀ res.1 i t‖ ^ 2) ≤
          tol
  | 0, k, uCurr, uPrev => Or.inl (by simp [firstOrderBBLoop])
  | rem + 1, k, uCurr, uPrev => by
      dsimp only [firstOrderBBLoop]
      split_ifs with hgt
      · have ih := firstOrderBBLoop_termination κ T lam tol x₀ rem (k + 1)
          (firstOrderBBUpdate T uCurr uPrev
            (firstOrderGradOp κ T lam x₀ uCurr) (firstOrderGradOp κ T lam x₀ uPrev)) uCurr
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih
      · exact Or.inr (le_of_not_gt hgt)

/-- Stopping criterion for Algorithm 1: upon termination `(u_final, k_final)`,
either `k_final = k_max` or `‖∇ J̃(u_final)‖_{L²} ≤ tol`. -/
theorem firstOrderBBRun_termination {N d : ℕ} (κ T lam tol : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (k_max : ℕ)
    (u₀ u_neg1 : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    let res := firstOrderBBRun κ T lam tol x₀ k_max u₀ u_neg1
    res.2 = k_max ∨
      Real.sqrt (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖firstOrderGradOp κ T lam x₀ res.1 i t‖ ^ 2) ≤
        tol := by
  simpa [firstOrderBBRun] using firstOrderBBLoop_termination κ T lam tol x₀ k_max 0 u₀ u_neg1

/-- Barzilai–Borwein secant orthogonality (Step 3 of Algorithm 1): when
`‖g_curr - g_prev‖²_{L²} ≠ 0`, the residual `(u_curr - u_prev) - α_k (g_curr - g_prev)` is
`L²`-orthogonal to `g_curr - g_prev`. -/
theorem barzilaiBorwein_secant_orth {N d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {uCurr uPrev gCurr gPrev : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (huCurr : IsAdmissibleControl T uCurr) (huPrev : IsAdmissibleControl T uPrev)
    (hgCurr : IsAdmissibleControl T gCurr) (hgPrev : IsAdmissibleControl T gPrev)
    (hden : (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖gCurr i t - gPrev i t‖ ^ 2) ≠ 0) :
    ∫ t in (0 : ℝ)..T, ∑ i : Fin N,
      ⟪gCurr i t - gPrev i t,
        (uCurr i t - uPrev i t) -
          barzilaiBorweinStep T uCurr uPrev gCurr gPrev • (gCurr i t - gPrev i t)⟫_ℝ = 0 := by
  let α : ℝ := barzilaiBorweinStep T uCurr uPrev gCurr gPrev
  have huCurr' := (isAdmissibleControl_iff T uCurr).mp huCurr
  have huPrev' := (isAdmissibleControl_iff T uPrev).mp huPrev
  have hgCurr' := (isAdmissibleControl_iff T gCurr).mp hgCurr
  have hgPrev' := (isAdmissibleControl_iff T gPrev).mp hgPrev
  have hsum_inner :
      IntervalIntegrable (fun t ↦ ∑ i : Fin N, ⟪gCurr i t - gPrev i t, uCurr i t - uPrev i t⟫_ℝ)
        volume 0 T :=
    intervalIntegrable_finset_sum_real fun i ↦
      intervalIntegrable_inner_of_memLp_two hT
        ((hgCurr' i).sub (hgPrev' i)) ((huCurr' i).sub (huPrev' i))
  have hsum_sq :
      IntervalIntegrable (fun t ↦ ∑ i : Fin N, α * ‖gCurr i t - gPrev i t‖ ^ 2) volume 0 T :=
    intervalIntegrable_finset_sum_real fun i ↦
      (intervalIntegrable_norm_sq_of_memLp_two hT ((hgCurr' i).sub (hgPrev' i))).const_mul α
  have hpoint :
      (fun t ↦ ∑ i : Fin N,
        ⟪gCurr i t - gPrev i t,
          (uCurr i t - uPrev i t) - α • (gCurr i t - gPrev i t)⟫_ℝ) =
      fun t ↦
        (∑ i : Fin N, ⟪gCurr i t - gPrev i t, uCurr i t - uPrev i t⟫_ℝ) -
        ∑ i : Fin N, α * ‖gCurr i t - gPrev i t‖ ^ 2 := by
    ext t
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  change ∫ t in (0 : ℝ)..T, ∑ i : Fin N,
      ⟪gCurr i t - gPrev i t,
        (uCurr i t - uPrev i t) - α • (gCurr i t - gPrev i t)⟫_ℝ = 0
  rw [hpoint, intervalIntegral.integral_sub hsum_inner hsum_sq]
  have hpull :
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, α * ‖gCurr i t - gPrev i t‖ ^ 2) =
      α * ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖gCurr i t - gPrev i t‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, intervalIntegral.integral_const_mul]
  have hcomm :
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪gCurr i t - gPrev i t, uCurr i t - uPrev i t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪uCurr i t - uPrev i t, gCurr i t - gPrev i t⟫_ℝ :=
    intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  rw [hpull, hcomm]
  dsimp only [α]
  rw [barzilaiBorweinStep_def, div_mul_cancel₀ _ hden, sub_self]

end FirstOrderAlgorithm1

end Papers.arxiv_2208_05281
