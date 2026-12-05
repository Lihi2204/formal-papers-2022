module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.FormalSolutions

/-!
# Non-Vacuity Witness and Coalescence Counterexample for Formal Dubrovin Solutions

This module formalizes Section 5.5 (`prop:formal`, Remark 5.5) of `arXiv:2203.13142v1`:
1. Non-vacuity witness at the special point `λ̂₀ = (z, 0, 1)` (`‖e^1‖ > 1`), verifying simple
   critical points, simple discrete eigenvalues, and simple continuous eigenvalues on `S¹`.
2. Explicit coalescence counterexample `λ̂ = (z + z²/4, 0, log(-1/13))` in `M₀` where `u_1 = u_{-1}`
   and `du_1`, `du_{-1}` are linearly independent generalized eigenvectors of `𝒰`.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §5 (`sec:formalsolutions`, `prop:formal`,
  Remark 5.5).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real ENNReal

/-! ### §5.5 Non-vacuity witness at `λ̂₀ = (z, 0, 1)` and coalescence counterexample in `M₀` -/

theorem one_lt_norm_exp_one : 1 < ‖Complex.exp (1 : ℂ)‖ := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, Complex.norm_exp_ofReal]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Non-vacuity witness for Proposition 5.1: at `λ̂₀ = (z, 0, 1)` (`‖e^1‖ > 1`), all critical points
are simple (`SimpleCritPts`), both discrete eigenvalues `u_± = ∓ 2 i e^{1/2}` satisfy
`IsSimpleDiscreteEigenvalue`, and every `p ∈ S¹` satisfies `IsSimpleContinuousEigenvalue`. -/
theorem specialPoint_satisfies_formal_hypotheses :
    let pt := specialPoint 0 1 one_lt_norm_exp_one.ne'
    SimpleCritPts pt ∧
      (∀ z ∈ lambdaCritSet pt, IsSimpleDiscreteEigenvalue pt (critValU pt z)) ∧
      (∀ z ∈ barLambdaCritSet pt, IsSimpleDiscreteEigenvalue pt (critValBarU pt z)) ∧
      (∀ p ∈ unitCircle, IsSimpleContinuousEigenvalue pt p) := by
  let pt := specialPoint 0 1 one_lt_norm_exp_one.ne'
  have hp0_proj : projLe 0 coordZ = 0 := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projLe, laurentCoeff_coordZ, map_zero]
    split_ifs <;> first | omega | rfl
  have hp1_proj : projGe 1 coordZ = coordZ := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projGe, laurentCoeff_coordZ]
    split_ifs <;> first | omega | rfl
  have hlam : wCoordLambda pt.toWCoordPoint = coordZ - Complex.exp 1 • coordZInv := by
    rw [wCoordLambda_def]; dsimp only [pt]
    rw [specialPoint_w, specialPoint_v, specialPoint_u, hp0_proj]; simp
  have hblam : wCoordBarLambda pt.toWCoordPoint = Complex.exp 1 • coordZInv := by
    rw [wCoordBarLambda_def]; dsimp only [pt]
    rw [specialPoint_w, specialPoint_v, specialPoint_u, hp1_proj]; simp
  have hlam_eq : evalLambda pt = fun z : ℂ ↦ z - Complex.exp 1 * z⁻¹ := funext fun z ↦ by
    rw [evalLambda_def, evalSimplePoleDInftyFun_def, evalPoleD0Fun_def]
    have hinv : invCompCircle (wCoordLambda pt.toWCoordPoint) =
        coordZInv - Complex.exp 1 • coordZ := evalCircle_ext fun w hw ↦ by
      rw [evalCircle_invCompCircle _ hw, hlam]
      simp [hw, inv_mem_unitCircle_iff.mpr hw]
    have hcoeff0 : laurentCoeff 0 (coordZ * invCompCircle (wCoordLambda pt.toWCoordPoint)) = 1 := by
      rw [hinv, mul_sub, mul_smul_comm, coordZ_mul_coordZInv, map_sub, map_smul,
        laurentCoeff_one, laurentCoeff_coordZ_mul, show (0 : ℤ) - 1 = -1 by omega,
        laurentCoeff_coordZ]; simp
    have hcoeff1 : laurentCoeff 1 (coordZ * invCompCircle (wCoordLambda pt.toWCoordPoint)) = 0 := by
      rw [hinv, mul_sub, mul_smul_comm, coordZ_mul_coordZInv, map_sub, map_smul,
        laurentCoeff_one, laurentCoeff_coordZ_mul, show (1 : ℤ) - 1 = 0 by omega,
        laurentCoeff_coordZ]; simp
    have hcoeff2 : laurentCoeff 2 (coordZ * invCompCircle (wCoordLambda pt.toWCoordPoint)) =
        -Complex.exp 1 := by
      rw [hinv, mul_sub, mul_smul_comm, coordZ_mul_coordZInv, map_sub, map_smul,
        laurentCoeff_one, laurentCoeff_coordZ_mul, show (2 : ℤ) - 1 = 1 by omega,
        laurentCoeff_coordZ]; simp
    have hcoeff_ge3 : ∀ k : ℕ,
        laurentCoeff ↑(k + 3) (coordZ * invCompCircle (wCoordLambda pt.toWCoordPoint)) = 0 :=
      fun k ↦ by
        rw [hinv, mul_sub, mul_smul_comm, coordZ_mul_coordZInv, map_sub, map_smul,
          laurentCoeff_one, laurentCoeff_coordZ_mul, show ((k + 3 : ℕ) : ℤ) - 1 = k + 2 by omega,
          laurentCoeff_coordZ]
        simp [show (k : ℤ) + 3 ≠ 0 by omega, show (k + 2 : ℤ) ≠ 1 by omega]
    rw [laurentPosPart_def, inv_inv, tsum_eq_sum (s := ({0, 2} : Finset ℕ)) (fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rcases n with _ | _ | _ | m
      · exact absurd rfl hn.1
      · rw [Nat.cast_one, hcoeff1, smul_zero]
      · exact absurd rfl hn.2
      · rw [hcoeff_ge3 m, smul_zero])]
    rw [Finset.sum_pair (by decide)]
    simp only [sub_zero, pow_zero, smul_eq_mul, Nat.cast_zero, Nat.cast_ofNat]
    rw [hcoeff0, hcoeff2]
    by_cases hz0 : z = 0
    · subst hz0; simp
    · simp only [sq, inv_mul_eq_div]
      field_simp [hz0]; ring
  have hbarlam_eq : evalBarLambda pt = fun z : ℂ ↦ Complex.exp 1 * z⁻¹ := funext fun z ↦ by
    rw [evalBarLambda_def, evalPoleD0Fun_def]
    have hcoeff0 : laurentCoeff 0 (coordZ * wCoordBarLambda pt.toWCoordPoint) = Complex.exp 1 := by
      rw [hblam, mul_smul_comm, coordZ_mul_coordZInv, map_smul, laurentCoeff_one]; simp
    have hcoeff_ge1 : ∀ k : ℕ,
        laurentCoeff ↑(k + 1) (coordZ * wCoordBarLambda pt.toWCoordPoint) = 0 := fun k ↦ by
      rw [hblam, mul_smul_comm, coordZ_mul_coordZInv, map_smul, laurentCoeff_one,
        ite_eq_right_iff.mpr (by intro h; omega), smul_zero]
    rw [laurentPosPart_def, tsum_eq_sum (s := ({0} : Finset ℕ)) (fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      rcases n with _ | m
      · exact absurd rfl hn
      · rw [hcoeff_ge1 m, smul_zero])]
    rw [Finset.sum_singleton]
    simp only [sub_zero, pow_zero, smul_eq_mul, Nat.cast_zero]
    rw [hcoeff0]; ring
  have hdlam : ∀ z : ℂ, z ≠ 0 → deriv (evalLambda pt) z = 1 + Complex.exp 1 * z⁻¹ ^ 2 :=
    fun z hz0 ↦ by
      have hd : HasDerivAt (fun ζ : ℂ ↦ ζ - Complex.exp 1 * ζ⁻¹)
          (1 - Complex.exp 1 * -(z ^ 2)⁻¹) z :=
        (hasDerivAt_id z).sub ((hasDerivAt_inv hz0).const_mul (Complex.exp 1))
      rw [hlam_eq, hd.deriv]; field_simp [hz0]; ring
  have hd2lam : ∀ z : ℂ, z ≠ 0 →
      deriv (deriv (evalLambda pt)) z = -2 * Complex.exp 1 * z⁻¹ ^ 3 := fun z hz0 ↦ by
    have hd : HasDerivAt (fun ζ : ℂ ↦ 1 + Complex.exp 1 * ζ⁻¹ ^ 2)
        (0 + Complex.exp 1 * (2 * z⁻¹ ^ 1 * -(z ^ 2)⁻¹)) z :=
      (hasDerivAt_const z 1).add (((hasDerivAt_inv hz0).pow 2).const_mul (Complex.exp 1))
    have hagree : deriv (evalLambda pt) =ᶠ[𝓝 z] fun ζ : ℂ ↦ 1 + Complex.exp 1 * ζ⁻¹ ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with ζ hζ0
      exact hdlam ζ hζ0
    rw [hagree.deriv_eq, hd.deriv]; field_simp [hz0]; ring
  have hdbarlam : ∀ z : ℂ, z ≠ 0 → deriv (evalBarLambda pt) z = -Complex.exp 1 * z⁻¹ ^ 2 :=
    fun z hz0 ↦ by
      have hd : HasDerivAt (fun ζ : ℂ ↦ Complex.exp 1 * ζ⁻¹)
          (Complex.exp 1 * -(z ^ 2)⁻¹) z :=
        (hasDerivAt_inv hz0).const_mul (Complex.exp 1)
      rw [hbarlam_eq, hd.deriv]; field_simp [hz0]
  have hbar_empty : ∀ z : ℂ, z ∉ barLambdaCritSet pt := fun z hz ↦ by
    have hz0 : z ≠ 0 := (mem_barLambdaCritSet_iff.mp hz).1
    have hcrit := (mem_barLambdaCritSet_iff.mp hz).2.2
    rw [hdbarlam z hz0] at hcrit
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero 1))
      (pow_ne_zero 2 (inv_ne_zero hz0)) hcrit
  have hlam_sq : ∀ z ∈ lambdaCritSet pt, z ^ 2 = -Complex.exp 1 ∧ critValU pt z = -2 * z := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h; have h1 := (mem_lambdaCritSet_iff.mp hz).1; rw [h] at h1; norm_num at h1
    have hcrit := (mem_lambdaCritSet_iff.mp hz).2
    rw [hdlam z hz0] at hcrit
    have hsq : z ^ 2 = -Complex.exp 1 := by
      have hm := congrArg (· * z ^ 2) hcrit
      rw [add_mul, one_mul, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz0), mul_one,
        zero_mul] at hm
      exact eq_neg_of_add_eq_zero_left hm
    refine ⟨hsq, ?_⟩
    rw [critValU_apply, hlam_eq, ← neg_eq_iff_eq_neg.mpr hsq]
    field_simp [hz0]; ring
  have hcont_eq : ∀ p ∈ unitCircle, continuousU pt p = 2 * Complex.exp 1 * p⁻¹ := fun p hp ↦ by
    have hp0 := ne_zero_of_mem_unitCircle hp
    rw [continuousU_eq_continuousUCircle pt p, continuousUCircle_def, wCoordSigma_def,
      todaSigma_def, todaLambda_wCoordToManifold, todaW_wCoordToManifold]
    have hw : pt.w = coordZ := specialPoint_w 0 1 one_lt_norm_exp_one.ne'
    rw [hw, hlam, map_sub, derivCircle_coordZ, derivCircle.map_smul, derivCircle_coordZInv,
      smul_neg, sub_neg_eq_add, divCircle_one]
    simp only [evalCircle_sub, evalCircle_mul, evalCircle_add, evalCircle_one hp, evalCircle_smul,
      evalCircle_pow _ _ hp, evalCircle_coordZ hp, evalCircle_coordZInv hp]
    field_simp [hp0]; ring
  have hcont_ne_disc : ∀ p ∈ unitCircle, ∀ z ∈ lambdaCritSet pt,
      continuousU pt p ≠ critValU pt z := fun p hp z hz heq ↦ by
    obtain ⟨hsq, hu⟩ := hlam_sq z hz
    rw [hcont_eq p hp, hu] at heq
    have hnorm1 : ‖2 * Complex.exp 1 * p⁻¹‖ ^ 2 = 4 * ‖Complex.exp (1 : ℂ)‖ ^ 2 := by
      simp only [norm_mul, norm_inv, mem_unitCircle_iff.mp hp, inv_one, mul_one,
        Complex.norm_ofNat]
      ring
    have hnorm2 : ‖-2 * z‖ ^ 2 = 4 * ‖Complex.exp (1 : ℂ)‖ := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat]
      calc (2 * ‖z‖) ^ 2 = 4 * ‖z ^ 2‖ := by rw [norm_pow]; ring
        _ = 4 * ‖Complex.exp (1 : ℂ)‖ := by rw [hsq, norm_neg]
    have hsq_eq : ‖Complex.exp (1 : ℂ)‖ ^ 2 = ‖Complex.exp (1 : ℂ)‖ := by
      have hn := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) heq
      rw [hnorm1, hnorm2] at hn; linarith
    have hexp_ne : ‖Complex.exp (1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero 1)
    have h1 : ‖Complex.exp (1 : ℂ)‖ = 1 :=
      mul_right_cancel₀ hexp_ne (by linear_combination hsq_eq)
    exact one_lt_norm_exp_one.ne' h1
  have hsim : SimpleCritPts pt := simpleCritPts_iff.mpr
    ⟨fun z hz ↦ by
      have hz0 : z ≠ 0 := by
        intro h; have h1 := (mem_lambdaCritSet_iff.mp hz).1; rw [h] at h1; norm_num at h1
      rw [hd2lam z hz0]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (Complex.exp_ne_zero 1))
        (pow_ne_zero 3 (inv_ne_zero hz0)),
    fun z hz ↦ absurd hz (hbar_empty z)⟩
  refine ⟨hsim,
    fun z hz ↦ (isSimpleDiscreteEigenvalue_iff pt (critValU pt z)).mpr
      ⟨fun p hp ↦ hcont_ne_disc p hp z hz,
      fun z₁ hz₁ z₂ hz₂ h1 h2 ↦ by
        obtain ⟨_, hu1⟩ := hlam_sq z₁ hz₁
        obtain ⟨_, hu2⟩ := hlam_sq z₂ hz₂
        rw [hu1] at h1; rw [hu2] at h2
        exact mul_left_cancel₀ (neg_ne_zero.mpr two_ne_zero) (h1.trans h2.symm),
      fun w hw ↦ absurd hw (hbar_empty w),
      fun _ _ w hw ↦ absurd hw (hbar_empty w)⟩,
    fun z hz ↦ absurd hz (hbar_empty z),
    fun p hp ↦ (isSimpleContinuousEigenvalue_iff pt p).mpr
      ⟨hp, fun ⟨z, hz, hzeq⟩ ↦ hcont_ne_disc p hp z hz hzeq.symm,
      fun ⟨z, hz, _⟩ ↦ absurd hz (hbar_empty z),
      fun q hq hqp ↦ by
        rw [hcont_eq q hq, hcont_eq p hp] at hqp
        have hc : 2 * Complex.exp (1 : ℂ) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.exp_ne_zero 1)
        exact inv_injective (mul_left_cancel₀ hc hqp)⟩⟩

/-- Explicit coordinate triple `(z + z²/4, 0, log(-1/13))` in `M₀` exhibiting coalescence of
continuous eigenvalues `u_1 = u_{-1} = -4/13` on `S¹`. -/
def coalescenceCounterexampleWCoord : WCoordPoint :=
  ⟨coordZ + (1 / 4 : ℂ) • coordZ ^ 2, 0, Complex.log (-1 / 13 : ℂ)⟩

private lemma exp_coalescence_u :
    Complex.exp coalescenceCounterexampleWCoord.u = (-1 / 13 : ℂ) :=
  Complex.exp_log (by norm_num)

private lemma projLe_coalescence_w : projLe 0 coalescenceCounterexampleWCoord.w = 0 :=
  laurentCoeff_ext fun k ↦ by
    have hp2 : coordZ ^ 2 = coordZPow 2 := (coordZPow_natCast 2).symm
    rw [laurentCoeff_projLe, map_zero]
    split_ifs with hk
    · rw [coalescenceCounterexampleWCoord, hp2]
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega]
    · rfl

private lemma projGe_coalescence_w :
    projGe 1 coalescenceCounterexampleWCoord.w = coalescenceCounterexampleWCoord.w := by
  have h := projGe_add_projLe_sub_one 1 coalescenceCounterexampleWCoord.w
  rw [sub_self, projLe_coalescence_w, add_zero] at h
  exact h

private lemma wCoordLambda_coalescence :
    wCoordLambda coalescenceCounterexampleWCoord = coordZ + (1 / 13 : ℂ) • coordZInv := by
  rw [wCoordLambda_def, projLe_coalescence_w, exp_coalescence_u]
  dsimp only [coalescenceCounterexampleWCoord]
  rw [zero_add, map_zero, sub_zero, show (-1 / 13 : ℂ) = -(1 / 13 : ℂ) by norm_num, neg_smul,
    sub_neg_eq_add]

private lemma wCoordBarLambda_coalescence :
    wCoordBarLambda coalescenceCounterexampleWCoord =
      (1 / 4 : ℂ) • coordZ ^ 2 - (1 / 13 : ℂ) • coordZInv := by
  rw [wCoordBarLambda_def, projGe_coalescence_w, exp_coalescence_u]
  simp only [coalescenceCounterexampleWCoord, map_zero, add_zero]; norm_num; abel

private lemma deriv_coalescence_w :
    derivCircle coalescenceCounterexampleWCoord.w = 1 + (1 / 2 : ℂ) • coordZ := by
  have h2 : derivCircle (coordZ ^ 2) = (2 : ℂ) • coordZ := by
    rw [← coordZPow_natCast 2, derivCircle_coordZPow]; simp
  rw [coalescenceCounterexampleWCoord, map_add, derivCircle_coordZ, derivCircle.map_smul, h2,
    smul_smul]
  norm_num

private lemma deriv_coalescence_lam :
    derivCircle (wCoordLambda coalescenceCounterexampleWCoord) =
      1 - (1 / 13 : ℂ) • coordZInv ^ 2 := by
  rw [wCoordLambda_coalescence, map_add, derivCircle_coordZ, derivCircle.map_smul,
    derivCircle_coordZInv, smul_neg, ← sub_eq_add_neg]

private lemma deriv2_coalescence_lam :
    derivCircle (derivCircle (wCoordLambda coalescenceCounterexampleWCoord)) =
      (2 / 13 : ℂ) • coordZInv ^ 3 := by
  have hp2 : coordZInv ^ 2 = coordZPow (-2) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_pow _ _ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  have hp3 : coordZInv ^ 3 = coordZPow (-3) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_pow _ _ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [deriv_coalescence_lam, map_sub, derivCircle.map_one_eq_zero, zero_sub,
    derivCircle.map_smul, hp2, derivCircle_coordZPow, smul_smul, show (-2 - 1 : ℤ) = -3 by rfl,
    ← hp3, ← neg_smul]
  congr 1; norm_num

private lemma deriv_coalescence_barLam :
    derivCircle (wCoordBarLambda coalescenceCounterexampleWCoord) =
      (1 / 2 : ℂ) • coordZ + (1 / 13 : ℂ) • coordZInv ^ 2 := by
  have h2 : derivCircle (coordZ ^ 2) = (2 : ℂ) • coordZ := by
    rw [← coordZPow_natCast 2, derivCircle_coordZPow]; simp
  rw [wCoordBarLambda_coalescence, map_sub, derivCircle.map_smul, derivCircle.map_smul, h2,
    derivCircle_coordZInv, smul_smul, smul_neg, sub_neg_eq_add]
  norm_num

private lemma deriv2_coalescence_barLam :
    derivCircle (derivCircle (wCoordBarLambda coalescenceCounterexampleWCoord)) =
      algebraMap ℂ HolomorphicCircle (1 / 2 : ℂ) - (2 / 13 : ℂ) • coordZInv ^ 3 := by
  have hp2 : coordZInv ^ 2 = coordZPow (-2) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_pow _ _ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  have hp3 : coordZInv ^ 3 = coordZPow (-3) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_pow _ _ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [deriv_coalescence_barLam, map_add, derivCircle.map_smul, derivCircle.map_smul,
    derivCircle_coordZ, hp2, derivCircle_coordZPow, smul_smul, show (-2 - 1 : ℤ) = -3 by rfl,
    ← hp3, ← Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  congr 2; rw [← neg_smul]; congr 1; norm_num

private lemma norm_sub_ne_zero_of_lt_coal {a b : ℂ} (h : ‖b‖ < ‖a‖) : a + b ≠ 0 := by
  intro heq
  have h1 : ‖a‖ = ‖b‖ := by
    have : a = -b := eq_neg_of_add_eq_zero_left heq
    rw [this, norm_neg]
  linarith

private lemma isInM0_coalescence :
    IsInM0 (wCoordToManifold coalescenceCounterexampleWCoord) := by
  have hT1 : CondT1 (wCoordToManifold coalescenceCounterexampleWCoord) := by
    rw [condT1_iff, todaBarLambda_wCoordToManifold, laurentCoeff_neg_one_wCoordBarLambda,
      exp_coalescence_u]
    norm_num
  have hT2 : CondT2 (wCoordToManifold coalescenceCounterexampleWCoord) :=
    condT2_iff.mpr fun z hz ↦ by
    rw [todaW_wCoordToManifold, deriv_coalescence_w]
    simp only [evalCircle_add, evalCircle_one hz, evalCircle_smul, evalCircle_coordZ hz]
    have hlt : ‖(1 / 2 : ℂ) * z‖ < ‖(1 : ℂ)‖ := by
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, mem_unitCircle_iff.mp hz,
        mul_one]
      norm_num
    exact norm_sub_ne_zero_of_lt_coal hlt
  have hT3 : CondT3 (wCoordToManifold coalescenceCounterexampleWCoord) := by
    rw [condT3_iff]
    refine ⟨fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · rw [todaW_wCoordToManifold, coalescenceCounterexampleWCoord] at heq
      simp only [evalCircle_add, evalCircle_coordZ hz₁, evalCircle_coordZ hz₂,
        evalCircle_smul, evalCircle_pow _ _ hz₁, evalCircle_pow _ _ hz₂] at heq
      have hfac : (z₁ - z₂) * (1 + (1 / 4 : ℂ) * (z₁ + z₂)) = 0 := by linear_combination heq
      have hlt : ‖(1 / 4 : ℂ) * (z₁ + z₂)‖ < ‖(1 : ℂ)‖ := by
        have h1 : ‖z₁ + z₂‖ ≤ 2 := by
          have := norm_add_le z₁ z₂
          rw [mem_unitCircle_iff.mp hz₁, mem_unitCircle_iff.mp hz₂] at this; linarith
        simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (norm_sub_ne_zero_of_lt_coal hlt))
    · rw [todaW_wCoordToManifold, coalescenceCounterexampleWCoord]
      simp only [evalCircle_add, evalCircle_coordZ hz, evalCircle_smul, evalCircle_pow _ _ hz]
      rw [show z + (1 / 4 : ℂ) * z ^ 2 = z * (1 + (1 / 4 : ℂ) * z) by ring]
      have hlt : ‖(1 / 4 : ℂ) * z‖ < ‖(1 : ℂ)‖ := by
        simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, mem_unitCircle_iff.mp hz,
          mul_one]
        norm_num
      exact mul_ne_zero (ne_zero_of_mem_unitCircle hz) (norm_sub_ne_zero_of_lt_coal hlt)
    · let W : ℂ → ℂ := fun z ↦ z + (1 / 4 : ℂ) * z ^ 2
      let G : ℂ → ℂ := fun z ↦ 1 + (1 / 4 : ℂ) * z
      let q : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) / G z
      have hG_ne : ∀ z ∈ closedUnitDisc, G z ≠ 0 := fun z hz ↦ by
        have hlt : ‖(1 / 4 : ℂ) * z‖ < ‖(1 : ℂ)‖ := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          linarith [mem_closedUnitDisc_iff.mp hz]
        exact norm_sub_ne_zero_of_lt_coal hlt
      have hW_eq : evalCircle (todaW (wCoordToManifold coalescenceCounterexampleWCoord)) ∘
          circleMap 0 1 = fun θ ↦ W (circleMap 0 1 θ) := funext fun θ ↦ by
        have hS := circleMap_mem_unitCircle θ
        simp only [Function.comp_apply, todaW_wCoordToManifold, coalescenceCounterexampleWCoord,
          evalCircle_add, evalCircle_coordZ hS, evalCircle_smul, evalCircle_pow _ _ hS, W]
      have hdW : ∀ z : ℂ, HasDerivAt W (1 + (1 / 2 : ℂ) * z) z := fun z ↦ by
        have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ + (1 / 4 : ℂ) * ζ ^ 2)
            (1 + (1 / 4 : ℂ) * (2 * z ^ 1)) z :=
          (hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul _)
        have h1' : HasDerivAt W (1 + (1 / 4 : ℂ) * (2 * z ^ 1)) z := h1
        rw [show 1 + (1 / 4 : ℂ) * (2 * z ^ 1) = 1 + (1 / 2 : ℂ) * z by ring] at h1'
        exact h1'
      have hdcomp : ∀ θ : ℝ, HasDerivAt (fun t ↦ W (circleMap 0 1 t))
          ((1 + (1 / 2 : ℂ) * circleMap 0 1 θ) * deriv (circleMap 0 1) θ) θ := fun θ ↦ by
        have h := (hdW (circleMap 0 1 θ)).scomp θ (hasDerivAt_circleMap 0 1 θ)
        rw [← deriv_circleMap 0 1 θ, smul_eq_mul, mul_comm] at h
        exact h
      have havoid : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), W (circleMap 0 1 θ) ≠ 0 := fun θ _ ↦ by
        have hS := circleMap_mem_unitCircle θ
        dsimp only [W]
        rw [show circleMap 0 1 θ + (1 / 4 : ℂ) * circleMap 0 1 θ ^ 2 =
            circleMap 0 1 θ * G (circleMap 0 1 θ) by dsimp [G]; ring]
        exact mul_ne_zero (ne_zero_of_mem_unitCircle hS)
          (hG_ne _ (unitCircle_subset_closedUnitDisc hS))
      have hcontW : Continuous (fun θ : ℝ ↦ W (circleMap 0 1 θ)) := by dsimp only [W]; fun_prop
      have hcontD : Continuous (fun θ : ℝ ↦ deriv (fun t ↦ W (circleMap 0 1 t)) θ) := by
        have hdeq : (fun θ : ℝ ↦ deriv (fun t ↦ W (circleMap 0 1 t)) θ) =
            fun θ ↦ (1 + (1 / 2 : ℂ) * circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I) :=
          funext fun θ ↦ by rw [(hdcomp θ).deriv, deriv_circleMap]
        rw [hdeq]; fun_prop
      have hint := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
        hcontW.continuousOn havoid (hcontD.intervalIntegrable _ _)
      rw [hW_eq, TauCeti.Contour.windingNumber_eq_integral_of_avoidance
        hcontW.continuousOn havoid hint]
      have hq_an : AnalyticOnNhd ℂ q closedUnitDisc :=
        analyticOnNhd_const.div (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id))
          hG_ne
      let qC : HolomorphicCircle := ofFunCircle q (hq_an.mono unitCircle_subset_closedUnitDisc)
      have hq_mem : qC ∈ holomorphicD0Submodule := by
        have h := (holomorphicD0AlgEquiv (holomorphicGerms.ofFun q hq_an)).2
        rwa [← Subalgebra.mem_toSubmodule, holomorphicD0AlgEquiv_apply_coe,
          holomorphicGerms.restrict_ofFun, ← ofFunCircle_def] at h
      have hcirc : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (W (circleMap 0 1 θ) - 0)⁻¹ * deriv (fun t ↦ W (circleMap 0 1 t)) θ) =
          ∮ z in C(0, 1), z ^ (-(-1 : ℤ) - 1) * evalCircle (coordZInv + qC) z := by
        rw [circleIntegral]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hS := circleMap_mem_unitCircle θ
        have hz0 := ne_zero_of_mem_unitCircle hS
        have hG0 := hG_ne _ (unitCircle_subset_closedUnitDisc hS)
        have hG4 : 4 + circleMap 0 1 θ ≠ 0 := by
          intro h; exact hG0 (by dsimp [G]; linear_combination (1 / 4 : ℂ) * h)
        rw [(hdcomp θ).deriv, sub_zero, show -(-1 : ℤ) - 1 = 0 by omega, zpow_zero, one_mul,
          evalCircle_add, evalCircle_coordZInv hS, evalCircle_ofFunCircle _ _ hS, smul_eq_mul]
        dsimp only [W, q, G] at hG0 ⊢
        rw [show circleMap 0 1 θ + 1 / 4 * circleMap 0 1 θ ^ 2 =
            circleMap 0 1 θ * (1 + 1 / 4 * circleMap 0 1 θ) by ring]
        field_simp [hz0, hG0, hG4]; ring
      rw [hcirc, ← laurentCoeff_def (-1) (coordZInv + qC), map_add, laurentCoeff_coordZInv,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        (mem_holomorphicD0Submodule_iff.mp hq_mem) (-1) (by omega), add_zero]
  have hT4 : CondT4 (wCoordToManifold coalescenceCounterexampleWCoord) :=
      condT4_iff.mpr fun z hz ↦ by
    rw [derivCircle_todaSigma _ hT2,
      evalCircle_divCircle _ (isNonvanishingOnCircle_iff.mpr fun w hw ↦ by
        rw [evalCircle_pow _ _ hw]; exact pow_ne_zero 2 (condT2_iff.mp hT2 w hw)) hz,
      div_ne_zero_iff]
    refine ⟨?_, by rw [evalCircle_pow _ _ hz]; exact pow_ne_zero 2 (condT2_iff.mp hT2 z hz)⟩
    rw [todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold, deriv2_coalescence_lam,
      deriv_coalescence_lam, deriv2_coalescence_barLam, deriv_coalescence_barLam]
    simp only [evalCircle_sub, evalCircle_mul, evalCircle_add, evalCircle_one hz, evalCircle_smul,
      evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz,
      evalCircle_algebraMap _ hz]
    have hzn : ‖z‖ = 1 := mem_unitCircle_iff.mp hz
    have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hzn, inv_one]
    have hrew : (2 / 13 : ℂ) * z⁻¹ ^ 3 * ((1 / 2 : ℂ) * z + (1 / 13 : ℂ) * z⁻¹ ^ 2) -
        (1 - (1 / 13 : ℂ) * z⁻¹ ^ 2) * (1 / 2 - (2 / 13 : ℂ) * z⁻¹ ^ 3) =
        -(1 / 2 : ℂ) + ((3 / 26 : ℂ) * z⁻¹ ^ 2 + (2 / 13 : ℂ) * z⁻¹ ^ 3) := by
      have hzz : z⁻¹ ^ 3 * z = z⁻¹ ^ 2 := by
        calc z⁻¹ ^ 3 * z = z⁻¹ ^ 2 * (z⁻¹ * z) := by ring
          _ = z⁻¹ ^ 2 := by rw [inv_mul_cancel₀ (ne_zero_of_mem_unitCircle hz), mul_one]
      calc
        (2 / 13 : ℂ) * z⁻¹ ^ 3 * ((1 / 2 : ℂ) * z + (1 / 13 : ℂ) * z⁻¹ ^ 2) -
            (1 - (1 / 13 : ℂ) * z⁻¹ ^ 2) * (1 / 2 - (2 / 13 : ℂ) * z⁻¹ ^ 3)
          = -(1 / 2 : ℂ) + (1 / 26 : ℂ) * z⁻¹ ^ 2 + (2 / 13 : ℂ) * z⁻¹ ^ 3 +
              (1 / 13 : ℂ) * (z⁻¹ ^ 3 * z) := by ring
        _ = -(1 / 2 : ℂ) + ((3 / 26 : ℂ) * z⁻¹ ^ 2 + (2 / 13 : ℂ) * z⁻¹ ^ 3) := by
            rw [hzz]; ring
    have hlt : ‖(3 / 26 : ℂ) * z⁻¹ ^ 2 + (2 / 13 : ℂ) * z⁻¹ ^ 3‖ < ‖-(1 / 2 : ℂ)‖ := by
      have h1 := norm_add_le ((3 / 26 : ℂ) * z⁻¹ ^ 2) ((2 / 13 : ℂ) * z⁻¹ ^ 3)
      simp only [norm_mul, norm_neg, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzi,
        one_pow, mul_one] at h1 ⊢
      linarith
    exact hrew ▸ norm_sub_ne_zero_of_lt_coal hlt
  have hT5 : CondT5 (wCoordToManifold coalescenceCounterexampleWCoord) :=
      condT5_iff.mpr fun z hz ↦ by
    have hzn : ‖z‖ = 1 := mem_unitCircle_iff.mp hz
    have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hzn, inv_one]
    rw [todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold, deriv_coalescence_lam,
      deriv_coalescence_barLam]
    simp only [evalCircle_sub, evalCircle_add, evalCircle_one hz, evalCircle_smul,
      evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz]
    refine ⟨?_, ?_⟩
    · have hlt : ‖-((1 / 13 : ℂ) * z⁻¹ ^ 2)‖ < ‖(1 : ℂ)‖ := by
        simp only [norm_neg, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzi,
          one_pow, mul_one]
        norm_num
      simpa [sub_eq_add_neg] using norm_sub_ne_zero_of_lt_coal hlt
    · have hlt : ‖(1 / 13 : ℂ) * z⁻¹ ^ 2‖ < ‖(1 / 2 : ℂ) * z‖ := by
        simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzn, hzi, one_pow,
          mul_one]
        norm_num
      exact norm_sub_ne_zero_of_lt_coal hlt
  exact isInM0_iff.mpr ⟨hT1, hT2, hT3, hT4, hT5⟩

/-- Verified element of `WCoordM0` exhibiting continuous eigenvalue coalescence `u_1 = u_{-1}` on
`S¹`. -/
def coalescenceCounterexamplePt : WCoordM0 :=
  ⟨coalescenceCounterexampleWCoord, isInM0_coalescence⟩

/-- At `coalescenceCounterexamplePt`, the continuous canonical coordinates at `1` and `-1` coalesce:
`u_1 = u_{-1} = -4 / 13`. -/
theorem coalescenceCounterexamplePt_continuousU_one_eq_neg_one :
    continuousU coalescenceCounterexamplePt 1 =
      continuousU coalescenceCounterexamplePt (-1) := by
  have hnonv : IsNonvanishingOnCircle (derivCircle coalescenceCounterexampleWCoord.w) :=
    derivW_nonvanishing coalescenceCounterexamplePt
  have heval : ∀ p : ℂ, p ∈ unitCircle →
      continuousU coalescenceCounterexamplePt p =
        ((1 - (1 / 13 : ℂ) * p⁻¹ ^ 2) / (1 + (1 / 2 : ℂ) * p)) *
          (p + (1 / 4 : ℂ) * p ^ 2) - (p + (1 / 13 : ℂ) * p⁻¹) := fun p hp ↦ by
    rw [continuousU_eq_continuousUCircle, continuousUCircle_def, wCoordSigma_def, todaSigma_def,
      todaLambda_wCoordToManifold, todaW_wCoordToManifold]
    change evalCircle (divCircle (derivCircle (wCoordLambda coalescenceCounterexampleWCoord))
      (derivCircle coalescenceCounterexampleWCoord.w) * coalescenceCounterexampleWCoord.w -
      wCoordLambda coalescenceCounterexampleWCoord) p = _
    rw [evalCircle_sub, evalCircle_mul, evalCircle_divCircle _ hnonv hp,
      deriv_coalescence_lam, deriv_coalescence_w, wCoordLambda_coalescence]
    simp only [coalescenceCounterexampleWCoord, evalCircle_sub, evalCircle_add, evalCircle_one hp,
      evalCircle_smul, evalCircle_pow _ _ hp, evalCircle_coordZ hp, evalCircle_coordZInv hp]
  have h1 : (1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr norm_one
  have hm1 : (-1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr (by simp)
  rw [heval 1 h1, heval (-1) hm1]
  norm_num

/-- Counterexample on `M₀` for unguarded Proposition 5.1(3): when `u_1 = u_{-1}`,
`IsSimpleContinuousEigenvalue pt 1` fails, both `du_1` and `du_{-1}` solve the zeroth-order
formal Dubrovin equation at `μ = u_1`, and they are `ℂ`-linearly independent (so `im(u_1 - 𝒰)`
has codimension `≥ 2` and `du_1` is not the unique normalized zeroth-order functional). -/
theorem coalescence_counterexample_prop5_1 :
    let pt := coalescenceCounterexamplePt
    let h1 : (1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr norm_one
    let hm1 : (-1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr (by simp)
    ¬ IsSimpleContinuousEigenvalue pt 1 ∧
      (∀ X : TodaWTangent,
        duContinuous pt h1
          (((continuousU pt 1 • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) =
          0) ∧
      (∀ X : TodaWTangent,
        duContinuous pt hm1
          (((continuousU pt 1 • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) =
          0) ∧
      (∀ a b : ℂ, a • duContinuous pt h1 + b • duContinuous pt hm1 = 0 → a = 0 ∧ b = 0) := by
  let pt := coalescenceCounterexamplePt
  let h1 : (1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr norm_one
  let hm1 : (-1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr (by simp)
  have hcoal := coalescenceCounterexamplePt_continuousU_one_eq_neg_one
  refine ⟨fun hsimp ↦ by
      have heq := ((isSimpleContinuousEigenvalue_iff pt 1).mp hsimp).2.2.2 (-1) hm1 hcoal.symm
      norm_num at heq,
    fun X ↦ by
      rw [duContinuous_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, smul_eq_mul, dCanonicalCoord_opU pt h1 X, sub_self],
    fun X ↦ by
      rw [duContinuous_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, smul_eq_mul, dCanonicalCoord_opU pt hm1 X, hcoal, sub_self],
    fun a b hab ↦ ?_⟩
  have hv := LinearMap.congr_fun hab (0, 1, 0)
  have hu := LinearMap.congr_fun hab (0, 0, 1)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    duContinuous_apply, dCanonicalCoord_apply, evalCircle_zero, mul_zero, map_zero, zero_add,
    add_zero, mul_one] at hv hu
  have hexpu : Complex.exp pt.u = (-1 / 13 : ℂ) := exp_coalescence_u
  rw [hexpu] at hu
  have ha : a = 0 := by linear_combination (1 / 2 : ℂ) * hv - (13 / 2 : ℂ) * hu
  have hb : b = 0 := by linear_combination hv - ha
  exact ⟨ha, hb⟩

end Papers.arxiv_2203_13142
