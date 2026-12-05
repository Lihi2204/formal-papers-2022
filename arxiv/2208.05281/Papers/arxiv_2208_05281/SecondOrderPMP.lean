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
public import Papers.arxiv_2208_05281.SecondOrderAdjoint

import Papers.arxiv_2208_05281.SecondOrder
import Papers.arxiv_2208_05281.SecondOrderVariation
import Papers.arxiv_2208_05281.VariationalTools
import Papers.arxiv_2208_05281.WeakL2Compactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Second-Order Pontryagin Minimum Principle Necessary Conditions

Pontryagin Minimum Principle first-order necessary optimality conditions (gradient vanishing and
pointwise Hamiltonian minimization) and a standing-hypothesis non-vacuity witness on `T S¹` for
Hui Huang and Hansol Park, *Optimal consensus control models on the sphere* (`arXiv:2208.05281`,
Section 2.1).

## Main declarations

* `Papers.arxiv_2208_05281.secondOrder_pmp_grad_eq_zero`,
  `Papers.arxiv_2208_05281.secondOrder_pmp_hamiltonian_min`: Pontryagin Minimum Principle
  first-order necessary conditions (`L284–286`).
* `Papers.arxiv_2208_05281.secondOrder_pmp_nonvacuity_witness`: explicit `N = 2, d = 2`
  consensus witness on `T S¹` jointly satisfying all hypotheses of the second-order PMP theorems.

## Source correspondence

* `optimal_consensus_HuPa.tex` (`arXiv:2208.05281`, Section 2.1):
  - Eq. `(2.8)`, `(2.9)`: via `SecondOrderAdjoint`
    and `SecondOrderVariation`.
  - Unnumbered optimality condition (L284–286): `secondOrder_pmp_grad_eq_zero`,
    `secondOrder_pmp_hamiltonian_min`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Pontryagin Minimum Principle necessary optimality conditions (L284–286) -/

section SecondOrderPMPOptimality

/-- **Pontryagin Minimum Principle gradient vanishing condition (L284–286)**: if `(u*, x*, v*)`
minimizes `secondOrderCost T lam` over admissible controls on `[0, T]` (`m > 0`, `γ ≥ 0`, `T > 0`,
`λ > 0`, `N > 0`) and `(p*, q*)` solves the corrected backward adjoint system `(2.8)`, then
`secondOrderGrad` vanishes a.e. on `[0, T]`, equivalently
`u_i^*(t) = -(N / (2λ)) (q_i^*(t) - ⟪q_i^*(t), x_i^*(t)⟫ x_i^*(t))` a.e. on `[0, T]`. -/
theorem secondOrder_pmp_grad_eq_zero {N d : ℕ} {m γ κ T lam : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T) (hlam : 0 < lam) (hN : 0 < N)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsTangentConfig x₀ v₀)
    {u_star : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu_star : IsAdmissibleControl T u_star)
    {x_star v_star : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_star : IsSecondOrderSol m γ κ T x₀ v₀ u_star x_star v_star)
    {p_star q_star : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hpq_star : IsSecondOrderAdjointSol m γ κ T x_star v_star u_star p_star q_star)
    (hmin : ∀ (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
      (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleControl T u → IsSecondOrderSol m γ κ T x₀ v₀ u x v →
      secondOrderCost T lam x_star u_star ≤ secondOrderCost T lam x u) :
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ∀ i : Fin N, secondOrderGrad lam u_star x_star q_star i t = 0) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ∀ i : Fin N, u_star i t =
        -((N : ℝ) / (2 * lam)) • (q_star t i - ⟪q_star t i, x_star t i⟫_ℝ • x_star t i)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let g := secondOrderGrad lam u_star x_star q_star
  obtain ⟨hx_ac, _, _, _, _, _⟩ :=
    (isSecondOrderSol_iff m γ κ T x₀ v₀ u_star x_star v_star).mp hx_star
  obtain ⟨_, hq_ac, _, _, _⟩ :=
    (isSecondOrderAdjointSol_iff m γ κ T x_star v_star u_star p_star q_star).mp hpq_star
  have hx_cont : ContinuousOn x_star (Icc 0 T) := by
    have h := hx_ac.continuousOn; rwa [uIcc_of_le hT.le] at h
  have hq_cont : ContinuousOn q_star (Icc 0 T) := by
    have h := hq_ac.continuousOn; rwa [uIcc_of_le hT.le] at h
  have hg_adm : IsAdmissibleControl T g := by
    refine (isAdmissibleControl_iff T g).mpr fun i ↦ ?_
    have hmem_proj := memLp_two_of_continuousOn
      (((continuous_apply i).comp_continuousOn hq_cont).sub
        ((ContinuousOn.inner (𝕜 := ℝ)
          ((continuous_apply i).comp_continuousOn hq_cont)
          ((continuous_apply i).comp_continuousOn hx_cont)).smul
          ((continuous_apply i).comp_continuousOn hx_cont)))
    have hsum_mem := (((isAdmissibleControl_iff T u_star).mp hu_star i).const_smul
      ((2 * lam) / N)).add hmem_proj
    have heq_gi : g i = fun t ↦
        ((2 * lam) / N) • u_star i t +
          (q_star t i - ⟪q_star t i, x_star t i⟫_ℝ • x_star t i) := by
      funext t; exact secondOrderGrad_def lam u_star x_star q_star i t
    rw [heq_gi]; exact hsum_mem
  let u_eps : ℝ → Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun ε i t ↦ u_star i t + ε • g i t
  have hu_eps_adm : ∀ ε : ℝ, IsAdmissibleControl T (u_eps ε) := fun ε ↦
    (isAdmissibleControl_iff T _).mpr fun i ↦
      ((isAdmissibleControl_iff T u_star).mp hu_star i).add
        (((isAdmissibleControl_iff T g).mp hg_adm i).const_smul ε)
  have hex_uniq := fun ε : ℝ ↦
    secondOrder_existsUnique_global (m := m) (γ := γ) (κ := κ) hm hγ hT hinit (hu_eps_adm ε)
  let x_eps : ℝ → ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun ε ↦ Classical.choose (hex_uniq ε)
  let v_eps : ℝ → ℝ → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun ε ↦ Classical.choose (Classical.choose_spec (hex_uniq ε))
  have hx_eps_sol : ∀ ε : ℝ, IsSecondOrderSol m γ κ T x₀ v₀ (u_eps ε) (x_eps ε) (v_eps ε) :=
    fun ε ↦ (Classical.choose_spec (Classical.choose_spec (hex_uniq ε))).1
  have hderiv := secondOrderCost_hasDerivAt_perturbation (lam := lam) hm hγ hT hinit
    hu_star hg_adm hx_star hpq_star x_eps v_eps hx_eps_sol
  let φ : ℝ → ℝ := fun ε ↦ secondOrderCost T lam (x_eps ε) (u_eps ε)
  have hu0 : u_eps 0 = u_star := by ext i t; simp [u_eps]
  have hφ0 : φ 0 = secondOrderCost T lam x_star u_star := by
    dsimp only [φ]
    have huniq0 := (Classical.choose_spec (Classical.choose_spec (hex_uniq 0))).2.2.2
      x_star v_star (hu0 ▸ hx_star)
    rw [secondOrderCost_def, secondOrderCost_def, hu0]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht
    rw [huniq0.1 ht]
  have hloc_min : IsLocalMin φ 0 := Filter.Eventually.of_forall fun ε ↦ by
    rw [hφ0]; exact hmin (u_eps ε) (x_eps ε) (v_eps ε) (hu_eps_adm ε) (hx_eps_sol ε)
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
  rw [secondOrderGrad_def] at hgi
  have hsc : ((2 * lam) / (N : ℝ)) • u_star i t =
      -(q_star t i - ⟪q_star t i, x_star t i⟫_ℝ • x_star t i) :=
    eq_neg_of_add_eq_zero_left hgi
  calc u_star i t
    _ = (((N : ℝ) / (2 * lam)) * ((2 * lam) / (N : ℝ))) • u_star i t := by
        have hc : ((N : ℝ) / (2 * lam)) * ((2 * lam) / (N : ℝ)) = 1 := by
          field_simp [hlam.ne', hNpos.ne']
        rw [hc, one_smul]
    _ = ((N : ℝ) / (2 * lam)) • (((2 * lam) / (N : ℝ)) • u_star i t) := (smul_smul _ _ _).symm
    _ = ((N : ℝ) / (2 * lam)) • -(q_star t i - ⟪q_star t i, x_star t i⟫_ℝ • x_star t i) := by
        rw [hsc]
    _ = -((N : ℝ) / (2 * lam)) • (q_star t i - ⟪q_star t i, x_star t i⟫_ℝ • x_star t i) := by
        rw [smul_neg, neg_smul]

/-- **Pointwise Hamiltonian minimization (L284–286)**: when `u*(t)` satisfies the PMP stationarity
relation `u_i^*(t) = -(N / (2λ)) (q_i^*(t) - ⟪q_i^*(t), x_i^*(t)⟫ x_i^*(t))` (`N > 0`, `λ > 0`)
and `x*(t)` lies on the sphere, `u*(t)` minimizes the control Hamiltonian
`∑_j (⟪q_j^*(t), v̇_j(x*(t), v*(t), w)⟫ + (λ/N) ‖w_j‖²)` over all `w ∈ (ℝ^d)^N`, with strict
inequality whenever `w ≠ u*(t)`. -/
theorem secondOrder_pmp_hamiltonian_min {N d : ℕ} {m γ κ lam t : ℝ}
    (hN : 0 < N) (hlam : 0 < lam)
    {x_star v_star q_star : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {u_star : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_sphere : IsOnSphereConfig (x_star t))
    (hu_stat : ∀ i : Fin N, u_star i t =
      -((N : ℝ) / (2 * lam)) • (q_star t i - ⟪q_star t i, x_star t i⟫_ℝ • x_star t i))
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin N,
        (⟪q_star t j, secondOrderVelRHS m γ κ u_star t (x_star t) (v_star t) j⟫_ℝ +
          (lam / N) * ‖u_star j t‖ ^ 2) ≤
      ∑ j : Fin N,
        (⟪q_star t j, secondOrderVelRHS m γ κ (fun i _ ↦ w i) t (x_star t) (v_star t) j⟫_ℝ +
          (lam / N) * ‖w j‖ ^ 2)) ∧
    (w ≠ (fun i ↦ u_star i t) →
      ∑ j : Fin N,
        (⟪q_star t j, secondOrderVelRHS m γ κ u_star t (x_star t) (v_star t) j⟫_ℝ +
          (lam / N) * ‖u_star j t‖ ^ 2) <
      ∑ j : Fin N,
        (⟪q_star t j, secondOrderVelRHS m γ κ (fun i _ ↦ w i) t (x_star t) (v_star t) j⟫_ℝ +
          (lam / N) * ‖w j‖ ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff_j : ∀ j : Fin N,
      (⟪q_star t j, secondOrderVelRHS m γ κ (fun i _ ↦ w i) t (x_star t) (v_star t) j⟫_ℝ +
          (lam / N) * ‖w j‖ ^ 2) -
        (⟪q_star t j, secondOrderVelRHS m γ κ u_star t (x_star t) (v_star t) j⟫_ℝ +
          (lam / N) * ‖u_star j t‖ ^ 2) =
      (lam / N) * ‖w j - u_star j t‖ ^ 2 := by
    intro j
    have hnorm1 : ‖x_star t j‖ = 1 := (isOnSphereConfig_iff _).mp hx_sphere j
    rw [secondOrderVelRHS_apply, secondOrderVelRHS_apply]
    simp only [hnorm1, one_pow, div_one]
    have hlin :
        ⟪q_star t j,
          -(‖v_star t j‖ ^ 2) • x_star t j - (γ / m) • v_star t j +
            (κ / (m * N)) • ∑ k : Fin N, (x_star t k - ⟪x_star t j, x_star t k⟫_ℝ • x_star t j) +
            (w j - ⟪w j, x_star t j⟫_ℝ • x_star t j)⟫_ℝ -
        ⟪q_star t j,
          -(‖v_star t j‖ ^ 2) • x_star t j - (γ / m) • v_star t j +
            (κ / (m * N)) • ∑ k : Fin N, (x_star t k - ⟪x_star t j, x_star t k⟫_ℝ • x_star t j) +
            (u_star j t - ⟪u_star j t, x_star t j⟫_ℝ • x_star t j)⟫_ℝ =
        ⟪q_star t j - ⟪q_star t j, x_star t j⟫_ℝ • x_star t j, w j - u_star j t⟫_ℝ := by
      simp only [inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, conj_trivial]
      rw [real_inner_comm (x_star t j) (w j), real_inner_comm (x_star t j) (u_star j t)]
      ring
    have hq_eq : q_star t j - ⟪q_star t j, x_star t j⟫_ℝ • x_star t j =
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
    calc _ = ⟪q_star t j - ⟪q_star t j, x_star t j⟫_ℝ • x_star t j, w j - u_star j t⟫_ℝ +
            (lam / N) * (‖w j‖ ^ 2 - ‖u_star j t‖ ^ 2) := by linarith [hlin]
      _ = -((2 * lam) / (N : ℝ)) * ⟪u_star j t, w j - u_star j t⟫_ℝ +
            (lam / N) * (‖w j‖ ^ 2 - ‖u_star j t‖ ^ 2) := by
          rw [hq_eq, neg_smul, inner_neg_left, inner_smul_left, conj_trivial]; ring
      _ = (lam / N) * (‖w j‖ ^ 2 - 2 * ⟪u_star j t, w j⟫_ℝ + ‖u_star j t‖ ^ 2) := by
          rw [hinner_sub]; ring
      _ = (lam / N) * ‖w j - u_star j t‖ ^ 2 := by rw [hnorm_sq]
  have hdiff_sum :
      (∑ j : Fin N,
          (⟪q_star t j, secondOrderVelRHS m γ κ (fun i _ ↦ w i) t (x_star t) (v_star t) j⟫_ℝ +
            (lam / N) * ‖w j‖ ^ 2)) -
        (∑ j : Fin N,
          (⟪q_star t j, secondOrderVelRHS m γ κ u_star t (x_star t) (v_star t) j⟫_ℝ +
            (lam / N) * ‖u_star j t‖ ^ 2)) =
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

end SecondOrderPMPOptimality

/-! ### Non-vacuity witness on `T S¹` for second-order PMP conditions -/

section NonVacuity

/-- Concrete consensus witness on `T S¹` (`N = 2, d = 2`, `m = γ = κ = T = λ = 1`) jointly
satisfying `IsTangentConfig`, `IsAdmissibleControl`, `IsSecondOrderSol`,
`IsSecondOrderAdjointSol`, global cost minimality (`secondOrderCost = 0`), and the conclusions of
`secondOrder_pmp_grad_eq_zero` and `secondOrder_pmp_hamiltonian_min`. -/
theorem secondOrder_pmp_nonvacuity_witness :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let u_star : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let x_star : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀
    let v_star : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
    let p_star : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let q_star : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    IsTangentConfig x₀ v₀ ∧
      IsAdmissibleControl 1 u_star ∧
      IsSecondOrderSol 1 1 1 1 x₀ v₀ u_star x_star v_star ∧
      IsSecondOrderAdjointSol 1 1 1 1 x_star v_star u_star p_star q_star ∧
      (∀ (u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
        (x v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleControl 1 u → IsSecondOrderSol 1 1 1 1 x₀ v₀ u x v →
        secondOrderCost 1 1 x_star u_star ≤ secondOrderCost 1 1 x u) ∧
      IsOnSphereConfig (x_star 0) ∧
      (∀ i : Fin 2, u_star i 0 =
        -((2 : ℝ) / (2 * 1)) • (q_star 0 i - ⟪q_star 0 i, x_star 0 i⟫_ℝ • x_star 0 i)) := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have htan : IsTangentConfig (fun (_ : Fin 2) ↦ e₀) (fun _ ↦ 0) :=
    (isTangentConfig_iff _ _).mpr fun _ ↦ ⟨by simp [e₀], inner_zero_right _⟩
  have hadm : IsAdmissibleControl 1 (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
    (isAdmissibleControl_iff _ _).mpr fun _ ↦ MemLp.zero
  have hx_sol : IsSecondOrderSol (N := 2) (d := 2) 1 1 1 1 (fun _ ↦ e₀) (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ e₀) (fun _ _ ↦ 0) := by
    refine (isSecondOrderSol_iff 1 1 1 1 _ _ _ _ _).mpr ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
    · exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    · exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    · intro _ _ _; simp [e₀]
    · filter_upwards with t
      refine ⟨hasDerivAt_const t _, ?_⟩
      have hrhs : secondOrderVelRHS (N := 2) 1 1 1
          (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) t (fun _ ↦ e₀) (fun _ ↦ 0) = 0 := by
        funext i
        rw [secondOrderVelRHS_apply]
        simp [e₀]
      rw [hrhs]
      exact hasDerivAt_const t _
  have hpq_sol : IsSecondOrderAdjointSol (N := 2) (d := 2) 1 1 1 1 (fun _ _ ↦ e₀) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    refine (isSecondOrderAdjointSol_iff 1 1 1 1 _ _ _ _ _).mpr ⟨?_, ?_, rfl, rfl, ?_⟩
    · exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    · exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    · filter_upwards with t
      have hp_rhs : -secondOrderAdjointNegPosRHS (N := 2) 1 1 (fun _ _ ↦ e₀) (fun _ _ ↦ 0)
          (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) t (fun _ ↦ 0) = 0 := by
        funext i
        rw [Pi.neg_apply, secondOrderAdjointNegPosRHS_def]
        have hmean : meanPos (fun _ : Fin 2 ↦ e₀) = e₀ := by ext k; simp [meanPos_apply]
        simp [hmean]
      have hq_rhs : -secondOrderAdjointNegVelRHS (N := 2) 1 1 (fun _ _ ↦ e₀) (fun _ _ ↦ 0) t
          (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
        funext i
        rw [Pi.neg_apply, secondOrderAdjointNegVelRHS_def]
        simp
      rw [hp_rhs, hq_rhs]
      exact ⟨hasDerivAt_const t _, hasDerivAt_const t _⟩
  have hcost0 : secondOrderCost (N := 2) (d := 2) 1 1 (fun _ _ ↦ e₀) (fun _ _ ↦ 0) = 0 := by
    have hmean : meanPos (fun _ : Fin 2 ↦ e₀) = e₀ := by ext k; simp [meanPos_apply]
    simp [secondOrderCost_def, hmean]
  have hsphere : IsOnSphereConfig (fun _ : Fin 2 ↦ e₀) :=
    (isOnSphereConfig_iff _).mpr fun _ ↦ by simp [e₀]
  refine ⟨htan, hadm, hx_sol, hpq_sol, fun u x _ _ _ ↦ ?_, hsphere, fun _ ↦ by simp⟩
  rw [hcost0]
  exact secondOrderCost_nonneg zero_le_one zero_le_one x u

end NonVacuity

end Papers.arxiv_2208_05281
