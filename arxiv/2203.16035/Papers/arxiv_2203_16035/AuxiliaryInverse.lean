module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.BubbleStability

import Mathlib.Analysis.Normed.Module.Basic

/-!
# Bounded Right Inverse of Auxiliary Projection

This module formalizes Lemma 4.2 of Lina Zhao and Eric Chung, "Constraint energy minimizing
generalized multiscale finite element method for convection diffusion equation"
(`arXiv:2203.16035`), constructing a mesh-size-independent bounded right inverse of the global
auxiliary projection `π : L²(Ω) → V_aux` via local bubble-stabilized coercive Galerkin Gram systems.

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.rightInverseConst`: uniform stability constant
  `D ≥ 1` independent of mesh size `H` and coarse block index `i`.
* `LocalSpectralSystem.exists_rightInverse_globalProj`: Lemma 4.2 constructing `v ∈ H¹₀(Ω)` with
  `π(v) = π(v_aux)`,
  `‖v‖_a² ≤ D ‖π(v_aux)‖_s²`, and support preserved inside `supp(π(v_aux))`.

## Source correspondence

* `paper2.tex`:
  * Section 4, Lemma 4.2:
    `LocalSpectralSystem.rightInverseConst`,
    `LocalSpectralSystem.exists_rightInverse_globalProj`.

## Formalization Notes

* `paper2.tex:381` (proof of Lemma 4.2): omits the `1/2` exponent on `max_{1 ≤ j ≤ l_i} λ_j^{(i)}`
  in `‖v_aux‖_{a(K_i)} ≤ (max_j λ_j^{(i)})^{1/2} ‖v_aux‖_{s(K_i)}`; formalized using the exact
  quadratic bound `a_i(v_aux, v_aux) ≤ (max_j λ_j^{(i)}) s_i(v_aux, v_aux)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

/-- `s_i`-orthonormalized local eigenfunction in `V(K_i)`:
`φ̂_j^{(i)} = s_i(φ_j^{(i)}, φ_j^{(i)})^{-1/2} φ_j^{(i)}`. -/
private def orthonormalEigenfun (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
    TauCeti.W1p volume (G.cell i) 2 :=
  (Real.sqrt (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)))⁻¹ • S.eigenfun i j

/-- Zero-extended `s_i`-orthonormalized local eigenfunction in `L²(Ω)`. -/
private def orthonormalEigenfunL2 (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
    Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
  (Real.sqrt (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)))⁻¹ • S.eigenfunL2 i j

private def unitVec {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j' : Fin n ↦ if j' = j then (1 : ℝ) else 0)

private theorem unitVec_apply {n : ℕ} (j j' : Fin n) :
    unitVec j j' = if j' = j then (1 : ℝ) else 0 := rfl

private theorem norm_unitVec {n : ℕ} (j : Fin n) : ‖unitVec j‖ = 1 := by
  have hsq : ‖unitVec j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
    · simp [unitVec_apply]
    · intro j' _ hj'
      simp [unitVec_apply, hj']
    · intro hm
      exact absurd (Finset.mem_univ j) hm
  nlinarith [norm_nonneg (unitVec j)]

/-- Linear combination `∑ j, q_j φ_j ∈ H¹(K_i)` for `q ∈ ℝ^n`. -/
private def linCombCell {i : Fin G.numCoarse} {n : ℕ}
    (φ : Fin n → TauCeti.W1p volume (G.cell i) 2)
    (q : EuclideanSpace ℝ (Fin n)) : TauCeti.W1p volume (G.cell i) 2 :=
  ∑ j : Fin n, q j • φ j

/-- Linear combination `∑ j, q_j φ_j ∈ L²(Ω)` for `q ∈ ℝ^n`. -/
private def linComb {n : ℕ}
    (φ : Fin n → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (q : EuclideanSpace ℝ (Fin n)) : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
  ∑ j : Fin n, q j • φ j

private theorem linComb_unitVec {n : ℕ}
    (φ : Fin n → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) (j : Fin n) :
    linComb φ (unitVec j) = φ j := by
  rw [linComb, Finset.sum_eq_single j]
  · simp [unitVec_apply]
  · intro j' _ hj'
    simp [unitVec_apply, hj']
  · intro hm
    exact absurd (Finset.mem_univ j) hm

private theorem auxVec_eq_sum_eigenfun (i : Fin G.numCoarse)
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) :
    linCombCell (S.orthonormalEigenfun i) q =
      ∑ j : Fin (S.numModes i),
        (q j * (Real.sqrt (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)))⁻¹) •
          S.eigenfun i j := by
  rw [linCombCell]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [orthonormalEigenfun, mul_smul]

private theorem auxVecL2_eq_sum_eigenfunL2 (i : Fin G.numCoarse)
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) :
    linComb (S.orthonormalEigenfunL2 i) q =
      ∑ j : Fin (S.numModes i),
        (q j * (Real.sqrt (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)))⁻¹) •
          S.eigenfunL2 i j := by
  rw [linComb]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [orthonormalEigenfunL2, mul_smul]

private theorem localSBilin_auxVec_self (i : Fin G.numCoarse)
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) :
    S.localSBilin i (linComb (S.orthonormalEigenfunL2 i) q)
      (linComb (S.orthonormalEigenfunL2 i) q) = ‖q‖ ^ 2 := by
  rw [S.auxVecL2_eq_sum_eigenfunL2, S.localSBilin_sum_eigenfun, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos : 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
    rw [S.localSBilin_eigenfunL2_eigenfunL2]
    simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
  rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hpos.le, mul_assoc,
    inv_mul_cancel₀ hpos.ne', mul_one]

private theorem localProj_ae_eq_zero_of_notMem_cell
    (i : Fin G.numCoarse) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      x ∉ (G.cell i : Set Domain2D) → S.localProj i u x = 0 := by
  rw [S.localProj_def]
  induction (Finset.univ : Finset (Fin (S.numModes i))) using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D))] with x hx _
    rw [Finset.sum_empty, hx, Pi.zero_apply]
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add
      ((S.localSBilin i u (S.eigenfunL2 i a) /
        S.localSBilin i (S.eigenfunL2 i a) (S.eigenfunL2 i a)) •
        S.eigenfunL2 i a)
      (∑ j ∈ s, (S.localSBilin i u (S.eigenfunL2 i j) /
        S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)) • S.eigenfunL2 i j),
      Lp.coeFn_smul (S.localSBilin i u (S.eigenfunL2 i a) /
        S.localSBilin i (S.eigenfunL2 i a) (S.eigenfunL2 i a))
        (S.eigenfunL2 i a),
      S.eigenfunL2_ae_eq_zero_of_notMem i a, ih] with x hadd hsmul hsupp hih hxnot
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
      hsupp hxnot, mul_zero, zero_add, hih hxnot]

private theorem sNorm_auxVec (i : Fin G.numCoarse)
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) :
    S.sNorm (linComb (S.orthonormalEigenfunL2 i) q) = ‖q‖ := by
  rw [S.sNorm_def, S.globalSBilin_def, Finset.sum_eq_single i]
  · rw [S.localSBilin_auxVec_self, Real.sqrt_sq (norm_nonneg q)]
  · intro m _ hmi
    rw [S.localSBilin_def]
    refine integral_eq_zero_of_ae ?_
    have hdisj : Disjoint (G.cell m : Set Domain2D) (G.cell i : Set Domain2D) :=
      G.hcell_disjoint hmi
    have hval0 : ∀ᵐ x ∂volume.restrict (G.cell m),
        linComb (S.orthonormalEigenfunL2 i) q x = 0 := by
      rw [linComb]
      induction (Finset.univ : Finset (Fin (S.numModes i))) using Finset.induction_on with
      | empty =>
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
        rw [Finset.sum_empty, hx, Pi.zero_apply]
      | @insert a s ha ih =>
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (Lp.coeFn_add (q a • S.orthonormalEigenfunL2 i a)
            (∑ j ∈ s, q j • S.orthonormalEigenfunL2 i j)),
          ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
            (Lp.coeFn_smul (q a) (S.orthonormalEigenfunL2 i a)),
          ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
            (Lp.coeFn_smul (Real.sqrt (S.localSBilin i (S.eigenfunL2 i a) (S.eigenfunL2 i a)))⁻¹
              (S.eigenfunL2 i a)),
          ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
            (S.eigenfunL2_ae_eq_zero_of_notMem i a),
          ae_restrict_mem (G.cell m).isOpen.measurableSet, ih] with
          x hadd hsmul1 hsmul2 hsupp hxm hih
        have hxnot : x ∉ (G.cell i : Set Domain2D) := Set.disjoint_left.mp hdisj hxm
        rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsmul1, Pi.smul_apply, smul_eq_mul,
          orthonormalEigenfunL2, hsmul2, Pi.smul_apply, smul_eq_mul,
          hsupp hxnot, mul_zero, mul_zero, zero_add, hih]
    filter_upwards [hval0] with x hx
    simp only [hx, mul_zero, Pi.zero_apply]
  · intro hm
    exact absurd (Finset.mem_univ i) hm

private theorem sNorm_localProj_eq_sqrt_localSBilin (i : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.sNorm (S.localProj i u) =
      Real.sqrt (S.localSBilin i (S.localProj i u) (S.localProj i u)) := by
  rw [S.sNorm_def, S.globalSBilin_def, Finset.sum_eq_single i]
  · intro m _ hmi
    rw [S.localSBilin_def]
    refine integral_eq_zero_of_ae ?_
    have hdisj := G.hcell_disjoint hmi
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
        (S.localProj_ae_eq_zero_of_notMem_cell i u)] with x hxm hx0
    simp only [hx0 (Set.disjoint_left.mp hdisj hxm), mul_zero, Pi.zero_apply]
  · intro hm
    exact absurd (Finset.mem_univ i) hm

private theorem sNorm_le_mul_norm_of_h10 (w : H10 P.Omega) :
    S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) ≤
      Real.sqrt (G.meshSize ^ (-2 : ℝ) * max P.kappa1 0 * max P.beta1 0 ^ 2) * ‖w‖ := by
  have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
  let C0 : ℝ := G.meshSize ^ (-2 : ℝ) * max P.kappa1 0 * max P.beta1 0 ^ 2
  have hC0_nonneg : 0 ≤ C0 := by dsimp only [C0]; positivity
  let nw : ℝ := ‖(w : TauCeti.W1p volume P.Omega 2)‖
  have hnw_eq : ‖w‖ = nw := Submodule.norm_coe w
  rw [hnw_eq]
  have hsq : S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
      (Real.sqrt C0 * nw) ^ 2 := by
    rw [S.sNorm_sq, S.globalSBilin_eq_integral, mul_pow, Real.sq_sqrt hC0_nonneg]
    have hval_sq : (∫ x in P.Omega, TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2) ≤
        nw ^ 2 := by
      rw [TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
      have hjet := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (w : TauCeti.W1p volume P.Omega 2)
      have hg := sq_nonneg ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume P.Omega 2)‖
      dsimp only [nw]
      linarith
    have hmem : Integrable (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x *
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x)
        (volume.restrict (P.Omega : Set Domain2D)) := by
      have hcoeff : AEStronglyMeasurable
          (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2)
          (volume.restrict (P.Omega : Set Domain2D)) :=
        (aestronglyMeasurable_const.mul P.hkappa_meas).mul (P.hbeta_meas.norm.pow 2)
      have hmul :=
        (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))).integrable_sq.bdd_mul
          (c := C0) hcoeff (by
        filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
        have hk := P.hkappa_bounds x hxO
        have hb := P.hbeta_bounds x hxO
        have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [C0]
        gcongr
        · exact le_trans hk.2 (le_max_left _ _)
        · exact le_trans hb.2 (le_max_left _ _))
      refine hmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.mul_apply]
      ring
    have hint_le :
        (∫ x in P.Omega, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x) ≤
        C0 * ∫ x in P.Omega, TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae hmem
        (((Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))).integrable_sq).const_mul
          C0) ?_
      filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
      have hk := P.hkappa_bounds x hxO
      have hb := P.hbeta_bounds x hxO
      have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
      have hcoeff : G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 ≤ C0 := by
        dsimp only [C0]
        gcongr
        · exact le_trans hk.2 (le_max_left _ _)
        · exact le_trans hb.2 (le_max_left _ _)
      calc
        G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x =
            (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2) *
              TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2 := by ring
        _ ≤ C0 * TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    exact le_trans hint_le (mul_le_mul_of_nonneg_left hval_sq hC0_nonneg)
  rw [← Real.sqrt_sq (S.sNorm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
    (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform coercivity constant `c_0 > 0` for the local bubble-weighted Gram operator
on `ℝ^{l_i}` (Lemma 4.2). -/
private def localBubbleCoerciveConst : ℝ :=
  P.kappa0 / (max P.kappa1 1 * S.bubbleInfSupConst)

private theorem localBubbleCoerciveConst_pos : 0 < S.localBubbleCoerciveConst := by
  dsimp only [localBubbleCoerciveConst]
  have hk1 : 0 < max P.kappa1 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcpi : 0 < S.bubbleInfSupConst := lt_of_lt_of_le zero_lt_one S.hbubbleInfSup_ge_one
  exact div_pos P.kappa0_pos (mul_pos hk1 hcpi)

/-- Unified stability constant `D ≥ 1` governing Lemma 4.2 (`‖v‖_a² ≤ D ‖π(v_aux)‖_s²`) and
Lemma 4.3 (`4(1 + C_χ² β₀⁻²) ≤ D`, `2 C_χ β₀⁻¹ ≤ D^{1/2}`). -/
def rightInverseConst : ℝ :=
  max 1 (max
    (2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
      S.localBubbleCoerciveConst⁻¹ ^ 2)
    (max (4 * (1 + G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)))
      (4 * G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ))))

theorem rightInverseConst_def :
    S.rightInverseConst =
      max 1 (max
        (2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          (P.kappa0 / (max P.kappa1 1 * S.bubbleInfSupConst))⁻¹ ^ 2)
        (max (4 * (1 + G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)))
          (4 * G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)))) := by
  dsimp only [rightInverseConst, localBubbleCoerciveConst]

theorem one_le_rightInverseConst : 1 ≤ S.rightInverseConst :=
  le_max_left _ _

theorem rightInverseConst_pos : 0 < S.rightInverseConst :=
  lt_of_lt_of_le zero_lt_one S.one_le_rightInverseConst

theorem four_mul_cutoff_le_rightInverseConst :
    4 * (1 + G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) ≤ S.rightInverseConst :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (fun x ↦ f a x + ∑ j ∈ s, f j x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert ha] using h1

private theorem sq_sum_abs_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ j ∈ s, |f j|) ^ 2 ≤ s.card * ∑ j ∈ s, f j ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      Finset.sum_insert ha]
    have hcross : 2 * |f a| * ∑ j ∈ s, |f j| ≤
        (s.card : ℝ) * f a ^ 2 + ∑ j ∈ s, f j ^ 2 := by
      have hsum : (∑ j ∈ s, 2 * |f a| * |f j|) ≤
          ∑ j ∈ s, (f a ^ 2 + f j ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h := sq_nonneg (|f a| - |f j|)
        have h1 : |f a| ^ 2 = f a ^ 2 := sq_abs (f a)
        have h2 : |f j| ^ 2 = f j ^ 2 := sq_abs (f j)
        nlinarith [h, h1, h2]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      have hcross_eq : 2 * |f a| * ∑ j ∈ s, |f j| ≤
          (s.card : ℝ) * f a ^ 2 + ∑ j ∈ s, f j ^ 2 := by
        simpa only [mul_assoc] using hsum
      exact hcross_eq
    have halg : (|f a| + ∑ j ∈ s, |f j|) ^ 2 =
        f a ^ 2 + 2 * |f a| * ∑ j ∈ s, |f j| + (∑ j ∈ s, |f j|) ^ 2 := by
      rw [add_sq, sq_abs]
    linarith [halg, hcross, ih]

private theorem continuous_of_linear_bound {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E → F) (hsub : ∀ x y, f x - f y = f (x - y)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C * ‖x‖) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  rw [dist_eq_norm, hsub]
  calc
    ‖f (y - x)‖ ≤ C * ‖y - x‖ := hbound (y - x)
    _ ≤ (C + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private theorem abs_localSBilin_linComb_le (i : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) :
    |S.localSBilin i u (linComb (S.orthonormalEigenfunL2 i) q)| ≤
      S.sNorm u * ‖q‖ := by
  have hcs := S.abs_globalSBilin_le_sNorm u (linComb (S.orthonormalEigenfunL2 i) q)
  have hglob : S.globalSBilin u (linComb (S.orthonormalEigenfunL2 i) q) =
      S.localSBilin i u (linComb (S.orthonormalEigenfunL2 i) q) := by
    rw [S.globalSBilin_def, Finset.sum_eq_single i]
    · intro m _ hmi
      rw [S.localSBilin_def]
      refine integral_eq_zero_of_ae ?_
      have hdisj : Disjoint (G.cell m : Set Domain2D) (G.cell i : Set Domain2D) :=
        G.hcell_disjoint hmi
      have hval0 : ∀ᵐ x ∂volume.restrict (G.cell m),
          linComb (S.orthonormalEigenfunL2 i) q x = 0 := by
        rw [linComb]
        induction (Finset.univ : Finset (Fin (S.numModes i))) using Finset.induction_on with
        | empty =>
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
            (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
          rw [Finset.sum_empty, hx, Pi.zero_apply]
        | @insert a s ha ih =>
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
            (Lp.coeFn_add (q a • S.orthonormalEigenfunL2 i a)
              (∑ j ∈ s, q j • S.orthonormalEigenfunL2 i j)),
            ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
              (Lp.coeFn_smul (q a) (S.orthonormalEigenfunL2 i a)),
            ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
              (Lp.coeFn_smul (Real.sqrt (S.localSBilin i (S.eigenfunL2 i a) (S.eigenfunL2 i a)))⁻¹
                (S.eigenfunL2 i a)),
            ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
              (S.eigenfunL2_ae_eq_zero_of_notMem i a),
            ae_restrict_mem (G.cell m).isOpen.measurableSet, ih] with
            x hadd hsmul1 hsmul2 hsupp hxm hih
          have hxnot : x ∉ (G.cell i : Set Domain2D) := Set.disjoint_left.mp hdisj hxm
          rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsmul1, Pi.smul_apply, smul_eq_mul,
            orthonormalEigenfunL2, hsmul2, Pi.smul_apply, smul_eq_mul,
            hsupp hxnot, mul_zero, mul_zero, zero_add, hih]
      filter_upwards [hval0] with x hx
      simp only [hx, mul_zero, Pi.zero_apply]
    · intro hm
      exact absurd (Finset.mem_univ i) hm
  rw [← hglob, ← S.sNorm_auxVec i q]
  exact hcs

private theorem abs_localSBilin_orthonormalEigenfun_le (i : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) (j : Fin (S.numModes i)) :
    |S.localSBilin i u (S.orthonormalEigenfunL2 i j)| ≤ S.sNorm u := by
  have h := S.abs_localSBilin_linComb_le i u (unitVec j)
  rw [linComb_unitVec, norm_unitVec, mul_one] at h
  exact h

private theorem localSBilin_linComb_eq_sum (i : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) :
    S.localSBilin i u (linComb (S.orthonormalEigenfunL2 i) q) =
      ∑ j : Fin (S.numModes i), S.localSBilin i u (S.orthonormalEigenfunL2 i j) * q j := by
  rw [linComb, S.localSBilin_comm]
  have hsum : ∀ s : Finset (Fin (S.numModes i)),
      S.localSBilin i (∑ j ∈ s, q j • S.orthonormalEigenfunL2 i j) u =
      ∑ j ∈ s, S.localSBilin i u (S.orthonormalEigenfunL2 i j) * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, S.localSBilin_comm, S.localSBilin_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
      simp only [hx, Pi.zero_apply, mul_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, S.localSBilin_add_left,
        S.localSBilin_smul_left, S.localSBilin_comm i (S.orthonormalEigenfunL2 i a), ih]
      ring
  exact hsum Finset.univ

private def dualOfBasis {n : ℕ} (f : Fin n → ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n)) where
  toFun q := ∑ j : Fin n, f j * q j
  map_add' q₁ q₂ := by
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r q := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  cont :=
    continuous_finset_sum_real Finset.univ _ fun j _ ↦
      continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp continuous_id)

private theorem dualOfBasis_apply {n : ℕ} (f : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    dualOfBasis f q = ∑ j : Fin n, f j * q j := rfl

private theorem norm_dualOfBasis_le {n : ℕ} (f : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ j, |f j| ≤ C) :
    ‖dualOfBasis f‖ ≤ Real.sqrt n * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hC) fun q ↦ ?_
  rw [dualOfBasis_apply]
  have h1 : |∑ j : Fin n, f j * q j| ≤ ∑ j : Fin n, |f j| * |q j| :=
    le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
  have h2 : (∑ j : Fin n, |f j| * |q j|) ≤ C * ∑ j : Fin n, |q j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hf j) (abs_nonneg _)
  have hcs : (∑ j : Fin n, |q j|) ≤ Real.sqrt n * ‖q‖ := by
    have hsq : (∑ j : Fin n, |q j|) ^ 2 ≤ (Real.sqrt n * ‖q‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
      have h := sq_sum_abs_le (Finset.univ : Finset (Fin n)) (fun j ↦ q j)
      simpa only [Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs, sq_abs] using h
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ abs_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  calc
    |∑ j : Fin n, f j * q j| ≤ ∑ j : Fin n, |f j| * |q j| := h1
    _ ≤ C * ∑ j : Fin n, |q j| := h2
    _ ≤ C * (Real.sqrt n * ‖q‖) := mul_le_mul_of_nonneg_left hcs hC
    _ = Real.sqrt n * C * ‖q‖ := by ring

section BubbleGramRightInverse

private theorem linCombCell_add {i : Fin G.numCoarse} {n : ℕ}
    (φ : Fin n → TauCeti.W1p volume (G.cell i) 2)
    (q₁ q₂ : EuclideanSpace ℝ (Fin n)) :
    linCombCell φ (q₁ + q₂) = linCombCell φ q₁ + linCombCell φ q₂ := by
  simp only [linCombCell, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

private theorem linCombCell_smul {i : Fin G.numCoarse} {n : ℕ}
    (φ : Fin n → TauCeti.W1p volume (G.cell i) 2)
    (c : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    linCombCell φ (c • q) = c • linCombCell φ q := by
  simp only [linCombCell, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem orthonormalEigenfun_value_ae_eq (i : Fin G.numCoarse)
    (k : Fin (S.numModes i)) :
    (fun x ↦ TauCeti.W1p.value (S.orthonormalEigenfun i k) x) =ᵐ[volume.restrict (G.cell i)]
      fun x ↦ (S.orthonormalEigenfunL2 i k : Domain2D → ℝ) x := by
  let c : ℝ := (Real.sqrt (S.localSBilin i (S.eigenfunL2 i k) (S.eigenfunL2 i k)))⁻¹
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value (S.eigenfun i k)),
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
      (Lp.coeFn_smul c (S.eigenfunL2 i k)),
    S.coeFn_eigenfunL2_restrict i k] with x hs1 hs2 heq
  change TauCeti.W1p.value (c • S.eigenfun i k) x = (c • S.eigenfunL2 i k :
    Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) x
  rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, hs1, hs2,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, heq]

private theorem linCombCell_value_ae_eq_linComb (i : Fin G.numCoarse)
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) :
    (fun x ↦ TauCeti.W1p.value (linCombCell (S.orthonormalEigenfun i) q) x) =ᵐ[
      volume.restrict (G.cell i)]
      fun x ↦ (linComb (S.orthonormalEigenfunL2 i) q : Domain2D → ℝ) x := by
  rw [linCombCell, linComb]
  induction (Finset.univ : Finset (Fin (S.numModes i))) using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (G.cell i : Set Domain2D)),
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x h1 h2
    rw [Finset.sum_empty, Finset.sum_empty, ← TauCeti.W1p.valueL_apply, map_zero, h1, h2]
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (q a • TauCeti.W1p.value (S.orthonormalEigenfun i a))
      (TauCeti.W1p.value (∑ j ∈ s, q j • S.orthonormalEigenfun i j)),
      Lp.coeFn_smul (q a) (TauCeti.W1p.value (S.orthonormalEigenfun i a)),
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
        (Lp.coeFn_add (q a • S.orthonormalEigenfunL2 i a)
          (∑ j ∈ s, q j • S.orthonormalEigenfunL2 i j)),
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
        (Lp.coeFn_smul (q a) (S.orthonormalEigenfunL2 i a)),
      orthonormalEigenfun_value_ae_eq S i a, ih] with x ha1 hs1 ha2 hs2 heqa hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← TauCeti.W1p.valueL_apply, map_add,
      map_smul, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, ha1, Pi.add_apply,
      hs1, Pi.smul_apply, smul_eq_mul, ha2, Pi.add_apply, hs2, Pi.smul_apply, smul_eq_mul,
      heqa, hih]

private theorem value_bubbleMul_add_ae (i : Fin G.numCoarse)
    (u₁ u₂ : TauCeti.W1p volume (G.cell i) 2) :
    ∀ᵐ x ∂volume.restrict (G.cell i),
      TauCeti.W1p.value ((S.bubbleMul i (u₁ + u₂) : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x =
      TauCeti.W1p.value ((S.bubbleMul i u₁ : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x +
      TauCeti.W1p.value ((S.bubbleMul i u₂ : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
      (S.value_bubbleMul_ae i (u₁ + u₂)),
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) (S.value_bubbleMul_ae i u₁),
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) (S.value_bubbleMul_ae i u₂),
    ae_restrict_mem (G.cell i).isOpen.measurableSet,
    Lp.coeFn_add (TauCeti.W1p.value u₁) (TauCeti.W1p.value u₂)] with
    x h12 h1 h2 hxi hadd
  rw [h12, h1, h2, Set.indicator_of_mem hxi, Set.indicator_of_mem hxi,
    Set.indicator_of_mem hxi, ← TauCeti.W1p.valueL_apply, map_add,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hadd, Pi.add_apply]
  ring

private theorem value_bubbleMul_smul_ae (i : Fin G.numCoarse)
    (c : ℝ) (u : TauCeti.W1p volume (G.cell i) 2) :
    ∀ᵐ x ∂volume.restrict (G.cell i),
      TauCeti.W1p.value ((S.bubbleMul i (c • u) : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x =
      c * TauCeti.W1p.value ((S.bubbleMul i u : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
      (S.value_bubbleMul_ae i (c • u)),
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) (S.value_bubbleMul_ae i u),
    ae_restrict_mem (G.cell i).isOpen.measurableSet,
    Lp.coeFn_smul c (TauCeti.W1p.value u)] with
    x hc1 h1 hxi hsmul
  rw [hc1, h1, Set.indicator_of_mem hxi, Set.indicator_of_mem hxi,
    ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
    hsmul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem localSBilin_bubbleMul_comm (i : Fin G.numCoarse)
    (u w : TauCeti.W1p volume (G.cell i) 2)
    (uL2 wL2 : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (hu : (fun x ↦ TauCeti.W1p.value u x) =ᵐ[volume.restrict (G.cell i)]
      fun x ↦ (uL2 : Domain2D → ℝ) x)
    (hw : (fun x ↦ TauCeti.W1p.value w x) =ᵐ[volume.restrict (G.cell i)]
      fun x ↦ (wL2 : Domain2D → ℝ) x) :
    S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        wL2 =
      S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i w : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        uL2 := by
  rw [S.localSBilin_def, S.localSBilin_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet,
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) (S.value_bubbleMul_ae i u),
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) (S.value_bubbleMul_ae i w),
    hu, hw] with x hxi hbu hbw hux hwx
  rw [hbu, hbw, Set.indicator_of_mem hxi, Set.indicator_of_mem hxi, hux, hwx]
  ring

private def bubbleGramEntry (i : Fin G.numCoarse)
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) (k : Fin (S.numModes i)) : ℝ :=
  S.localSBilin i
    (TauCeti.W1p.value ((S.bubbleMul i (linCombCell (S.orthonormalEigenfun i) q) :
      H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
    (S.orthonormalEigenfunL2 i k)

private theorem bubbleGramEntry_add (i : Fin G.numCoarse)
    (q₁ q₂ : EuclideanSpace ℝ (Fin (S.numModes i))) (k : Fin (S.numModes i)) :
    bubbleGramEntry S i (q₁ + q₂) k =
      bubbleGramEntry S i q₁ k + bubbleGramEntry S i q₂ k := by
  have harg :
      S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i (linCombCell (S.orthonormalEigenfun i) (q₁ + q₂)) :
          H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        (S.orthonormalEigenfunL2 i k) =
      S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i
          (linCombCell (S.orthonormalEigenfun i) q₁ +
            linCombCell (S.orthonormalEigenfun i) q₂) :
            H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        (S.orthonormalEigenfunL2 i k) :=
    congrArg (fun u ↦ S.localSBilin i
      (TauCeti.W1p.value ((S.bubbleMul i u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
      (S.orthonormalEigenfunL2 i k))
      (linCombCell_add (S.orthonormalEigenfun i) q₁ q₂)
  dsimp only [bubbleGramEntry]
  rw [harg, S.localSBilin_def, S.localSBilin_def, S.localSBilin_def,
    ← integral_add (integrable_localSBilin (P := P) (G := G) i _ _)
      (integrable_localSBilin (P := P) (G := G) i _ _)]
  refine integral_congr_ae ?_
  filter_upwards [value_bubbleMul_add_ae S i _ _] with x hx
  rw [hx]
  ring

private theorem bubbleGramEntry_smul (i : Fin G.numCoarse)
    (c : ℝ) (q : EuclideanSpace ℝ (Fin (S.numModes i))) (k : Fin (S.numModes i)) :
    bubbleGramEntry S i (c • q) k = c * bubbleGramEntry S i q k := by
  have harg :
      S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i (linCombCell (S.orthonormalEigenfun i) (c • q)) :
          H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        (S.orthonormalEigenfunL2 i k) =
      S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i
          (c • linCombCell (S.orthonormalEigenfun i) q) : H10 P.Omega) :
            TauCeti.W1p volume P.Omega 2))
        (S.orthonormalEigenfunL2 i k) :=
    congrArg (fun u ↦ S.localSBilin i
      (TauCeti.W1p.value ((S.bubbleMul i u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
      (S.orthonormalEigenfunL2 i k))
      (linCombCell_smul (S.orthonormalEigenfun i) c q)
  dsimp only [bubbleGramEntry]
  rw [harg, S.localSBilin_def, S.localSBilin_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [value_bubbleMul_smul_ae S i c _] with x hx
  rw [hx]
  ring

private theorem bubbleGramEntry_sub (i : Fin G.numCoarse)
    (q₁ q₂ : EuclideanSpace ℝ (Fin (S.numModes i))) (k : Fin (S.numModes i)) :
    bubbleGramEntry S i (q₁ - q₂) k =
      bubbleGramEntry S i q₁ k - bubbleGramEntry S i q₂ k := by
  have h1 : bubbleGramEntry S i (q₁ + (-1 : ℝ) • q₂) k =
      bubbleGramEntry S i q₁ k + (-1 : ℝ) * bubbleGramEntry S i q₂ k := by
    rw [bubbleGramEntry_add, bubbleGramEntry_smul]
  have hq : q₁ - q₂ = q₁ + (-1 : ℝ) • q₂ := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hq, h1]
  ring

private theorem abs_bubbleGramEntry_le (i : Fin G.numCoarse)
    (q : EuclideanSpace ℝ (Fin (S.numModes i))) (k : Fin (S.numModes i)) :
    |bubbleGramEntry S i q k| ≤
      S.sNorm (TauCeti.W1p.value ((S.bubbleMul i (S.orthonormalEigenfun i k) : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2)) * ‖q‖ := by
  dsimp only [bubbleGramEntry]
  rw [localSBilin_bubbleMul_comm S i _ _ _ _
    (linCombCell_value_ae_eq_linComb S i q) (orthonormalEigenfun_value_ae_eq S i k)]
  exact S.abs_localSBilin_linComb_le i
    (TauCeti.W1p.value ((S.bubbleMul i (S.orthonormalEigenfun i k) : H10 P.Omega) :
      TauCeti.W1p volume P.Omega 2)) q

/-- Bubble-weighted Gram bilinear form `m_i(q, r) = s_i(B_i(∑ q_j φ̂_j^{(i)}), ∑ r_k φ̂_k^{(i)})`
on `ℝ^{l_i}` (Lemma 4.2). -/
private def bubbleGramBilin (i : Fin G.numCoarse) :
    EuclideanSpace ℝ (Fin (S.numModes i)) →L[ℝ]
      EuclideanSpace ℝ (Fin (S.numModes i)) →L[ℝ] ℝ where
  toFun q := dualOfBasis fun k ↦ bubbleGramEntry S i q k
  map_add' q₁ q₂ := by
    ext r
    simp only [add_apply, dualOfBasis_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bubbleGramEntry_add, add_mul]
  map_smul' c q := by
    ext r
    simp only [RingHom.id_apply, smul_apply, dualOfBasis_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bubbleGramEntry_smul]
    ring
  cont := by
    let C0 : ℝ := ∑ k : Fin (S.numModes i),
      S.sNorm (TauCeti.W1p.value ((S.bubbleMul i (S.orthonormalEigenfun i k) : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2))
    have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun k _ ↦ S.sNorm_nonneg _
    let φ : EuclideanSpace ℝ (Fin (S.numModes i)) →
        StrongDual ℝ (EuclideanSpace ℝ (Fin (S.numModes i))) :=
      fun q ↦ dualOfBasis fun k ↦ bubbleGramEntry S i q k
    refine continuous_of_linear_bound φ (fun q₁ q₂ ↦ ?_) (Real.sqrt (S.numModes i) * C0)
      (mul_nonneg (Real.sqrt_nonneg _) hC0) (fun q ↦ ?_)
    · ext r
      simp only [φ, sub_apply, dualOfBasis_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [bubbleGramEntry_sub, sub_mul]
    · have h1 := norm_dualOfBasis_le (fun k ↦ bubbleGramEntry S i q k)
        (C0 * ‖q‖) (mul_nonneg hC0 (norm_nonneg _)) (fun k ↦ by
          have hk_le : S.sNorm
              (TauCeti.W1p.value ((S.bubbleMul i (S.orthonormalEigenfun i k) : H10 P.Omega) :
                TauCeti.W1p volume P.Omega 2)) ≤ C0 :=
            Finset.single_le_sum
              (f := fun m ↦ S.sNorm
                (TauCeti.W1p.value ((S.bubbleMul i (S.orthonormalEigenfun i m) : H10 P.Omega) :
                  TauCeti.W1p volume P.Omega 2)))
              (fun m _ ↦ S.sNorm_nonneg _) (Finset.mem_univ k)
          exact (abs_bubbleGramEntry_le S i q k).trans
            (mul_le_mul_of_nonneg_right hk_le (norm_nonneg q)))
      calc
        ‖φ q‖ ≤ Real.sqrt (S.numModes i) * (C0 * ‖q‖) := h1
        _ = Real.sqrt (S.numModes i) * C0 * ‖q‖ := by ring

private theorem bubbleGramBilin_apply (i : Fin G.numCoarse)
    (q r : EuclideanSpace ℝ (Fin (S.numModes i))) :
    bubbleGramBilin S i q r =
      S.localSBilin i
        (TauCeti.W1p.value ((S.bubbleMul i (linCombCell (S.orthonormalEigenfun i) q) :
          H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        (linComb (S.orthonormalEigenfunL2 i) r) := by
  simp only [bubbleGramBilin, bubbleGramEntry, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, dualOfBasis_apply, ← S.localSBilin_linComb_eq_sum]

private theorem isCoercive_bubbleGramBilin (i : Fin G.numCoarse) :
    IsCoercive (bubbleGramBilin S i) := by
  refine ⟨S.localBubbleCoerciveConst, S.localBubbleCoerciveConst_pos, fun q ↦ ?_⟩
  rw [bubbleGramBilin_apply]
  have hge := S.localSBilin_bubbleMul_ge i (fun j ↦
    q j * (Real.sqrt (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)))⁻¹)
  rw [← S.auxVec_eq_sum_eigenfun i q, ← S.auxVecL2_eq_sum_eigenfunL2 i q,
    S.localSBilin_auxVec_self i q] at hge
  simpa only [localBubbleCoerciveConst, sq, mul_assoc] using hge

private theorem localSBilin_eigenfun_eq_of_orthonormal (i : Fin G.numCoarse)
    (j : Fin (S.numModes i)) (w z : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (h : S.localSBilin i w (S.orthonormalEigenfunL2 i j) =
      S.localSBilin i z (S.orthonormalEigenfunL2 i j)) :
    S.localSBilin i w (S.eigenfunL2 i j) = S.localSBilin i z (S.eigenfunL2 i j) := by
  have hpos : 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
    rw [S.localSBilin_eigenfunL2_eigenfunL2]
    simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
  have hsqrt_ne : Real.sqrt (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  rw [orthonormalEigenfunL2, S.localSBilin_comm, S.localSBilin_smul_left,
    S.localSBilin_comm i (S.eigenfunL2 i j), S.localSBilin_comm i z,
    S.localSBilin_smul_left, S.localSBilin_comm i (S.eigenfunL2 i j),
    inv_mul_eq_iff_eq_mul₀ hsqrt_ne, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul,
    S.localSBilin_comm i (S.eigenfunL2 i j), S.localSBilin_comm i (S.eigenfunL2 i j)] at h
  exact h

private theorem localSBilin_localProj_eigenfun (i : Fin G.numCoarse)
    (v_aux : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) (j : Fin (S.numModes i)) :
    S.localSBilin i (S.localProj i v_aux) (S.eigenfunL2 i j) =
      S.localSBilin i v_aux (S.eigenfunL2 i j) := by
  rw [S.localProj_def]
  have hsum : ∀ s : Finset (Fin (S.numModes i)),
      S.localSBilin i
        (∑ r ∈ s,
          (S.localSBilin i v_aux (S.eigenfunL2 i r) /
            S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i r)) • S.eigenfunL2 i r)
        (S.eigenfunL2 i j) =
      ∑ r ∈ s,
        (S.localSBilin i v_aux (S.eigenfunL2 i r) /
          S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i r)) *
          S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, S.localSBilin_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
      rw [hx, Pi.zero_apply, mul_zero, zero_mul]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, S.localSBilin_add_left, S.localSBilin_smul_left, ih,
        Finset.sum_insert ha]
  rw [hsum, Finset.sum_eq_single j]
  · have hpos : 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
    exact div_mul_cancel₀ _ hpos.ne'
  · intro r _ hrj
    have horth : S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i j) = 0 := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      exact S.heigenfun_orth i hrj
    rw [horth, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ j) hm

/-- Single-block bubble-stabilized right inverse on `V_0(K_i)` (Lemma 4.2). -/
private theorem exists_local_rightInverse (i : Fin G.numCoarse)
    (v_aux : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    ∃ vi : P.zeroTraceSubmodule (G.cell i),
      S.localProj i (TauCeti.W1p.value ((vi.1 : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2)) = S.localProj i v_aux ∧
      P.diffBilin vi.1 vi.1 ≤
        S.rightInverseConst *
          S.localSBilin i (S.localProj i v_aux) (S.localProj i v_aux) ∧
      (S.localProj i v_aux = 0 → vi = 0) := by
  let g_i : StrongDual ℝ (EuclideanSpace ℝ (Fin (S.numModes i))) :=
    dualOfBasis
      (fun j ↦ S.localSBilin i (S.localProj i v_aux) (S.orthonormalEigenfunL2 i j))
  let hcoer := isCoercive_bubbleGramBilin S i
  let q_i : EuclideanSpace ℝ (Fin (S.numModes i)) := hcoer.solutionOfFunctional g_i
  let vi : P.zeroTraceSubmodule (G.cell i) :=
    ⟨S.bubbleMul i (linCombCell (S.orthonormalEigenfun i) q_i),
      S.bubbleMul_mem_zeroTraceSubmodule i (linCombCell (S.orthonormalEigenfun i) q_i)⟩
  have henergy : P.diffBilin vi.1 vi.1 ≤
      S.rightInverseConst *
        S.localSBilin i (S.localProj i v_aux) (S.localProj i v_aux) := by
    have hg_norm : ‖g_i‖ ≤ S.sNorm (S.localProj i v_aux) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (S.sNorm_nonneg _) fun q ↦ ?_
      rw [dualOfBasis_apply, ← S.localSBilin_linComb_eq_sum]
      exact S.abs_localSBilin_linComb_le i (S.localProj i v_aux) q
    have hq_norm : ‖q_i‖ ≤ S.localBubbleCoerciveConst⁻¹ * S.sNorm (S.localProj i v_aux) := by
      have h1 := hcoer.norm_solutionOfFunctional_le S.localBubbleCoerciveConst_pos (fun q ↦ by
        rw [bubbleGramBilin_apply]
        have hge := S.localSBilin_bubbleMul_ge i (fun j ↦
          q j * (Real.sqrt (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)))⁻¹)
        rw [← S.auxVec_eq_sum_eigenfun i q, ← S.auxVecL2_eq_sum_eigenfunL2 i q,
          S.localSBilin_auxVec_self i q] at hge
        exact hge) g_i
      calc
        ‖q_i‖ ≤ ‖g_i‖ / S.localBubbleCoerciveConst := h1
        _ = S.localBubbleCoerciveConst⁻¹ * ‖g_i‖ := by rw [div_eq_inv_mul]
        _ ≤ S.localBubbleCoerciveConst⁻¹ * S.sNorm (S.localProj i v_aux) :=
            mul_le_mul_of_nonneg_left hg_norm (inv_nonneg.mpr S.localBubbleCoerciveConst_pos.le)
    have hdiff_vi : P.diffBilin vi.1 vi.1 ≤
        2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) * ‖q_i‖ ^ 2 := by
      dsimp only [vi]
      have hdiff := S.diffBilin_bubbleMul_le i (fun j ↦
        q_i j * (Real.sqrt (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)))⁻¹)
      rw [← S.auxVec_eq_sum_eigenfun i q_i, ← S.auxVecL2_eq_sum_eigenfunL2 i q_i,
        S.localSBilin_auxVec_self i q_i] at hdiff
      exact hdiff
    have hpref_nonneg :
        0 ≤ 2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) := by
      have := S.maxLocalEigenval_nonneg
      have := S.hbubbleGrad_pos.le
      have : 0 ≤ P.beta0 ^ (-2 : ℝ) := Real.rpow_nonneg P.beta0_pos.le _
      positivity
    have hsq_q : ‖q_i‖ ^ 2 ≤
        S.localBubbleCoerciveConst⁻¹ ^ 2 *
          S.localSBilin i (S.localProj i v_aux) (S.localProj i v_aux) := by
      calc
        ‖q_i‖ ^ 2 ≤ (S.localBubbleCoerciveConst⁻¹ * S.sNorm (S.localProj i v_aux)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hq_norm 2
        _ = S.localBubbleCoerciveConst⁻¹ ^ 2 * S.sNorm (S.localProj i v_aux) ^ 2 := by ring
        _ = S.localBubbleCoerciveConst⁻¹ ^ 2 *
              S.localSBilin i (S.localProj i v_aux) (S.localProj i v_aux) := by
            rw [S.sNorm_localProj_eq_sqrt_localSBilin,
              Real.sq_sqrt (S.localSBilin_self_nonneg i _)]
    have hconst_le :
        2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          S.localBubbleCoerciveConst⁻¹ ^ 2 ≤ S.rightInverseConst :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    calc
      P.diffBilin vi.1 vi.1 ≤
          2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) * ‖q_i‖ ^ 2 :=
        hdiff_vi
      _ ≤ 2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            (S.localBubbleCoerciveConst⁻¹ ^ 2 *
              S.localSBilin i (S.localProj i v_aux) (S.localProj i v_aux)) :=
          mul_le_mul_of_nonneg_left hsq_q hpref_nonneg
      _ = (2 * (S.maxLocalEigenval + S.bubbleGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            S.localBubbleCoerciveConst⁻¹ ^ 2) *
            S.localSBilin i (S.localProj i v_aux) (S.localProj i v_aux) := by ring
      _ ≤ S.rightInverseConst *
            S.localSBilin i (S.localProj i v_aux) (S.localProj i v_aux) :=
          mul_le_mul_of_nonneg_right hconst_le (S.localSBilin_self_nonneg i _)
  refine ⟨vi, ?_, henergy, ?_⟩
  · rw [S.localProj_def, S.localProj_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcon := hcoer.apply_solutionOfFunctional_eq g_i (unitVec j)
    have hg_single : g_i (unitVec j) =
        S.localSBilin i (S.localProj i v_aux) (S.orthonormalEigenfunL2 i j) := by
      rw [dualOfBasis_apply, Finset.sum_eq_single j]
      · simp [unitVec_apply]
      · intro j' _ hj'
        simp [unitVec_apply, hj']
      · intro hm
        exact absurd (Finset.mem_univ j) hm
    have hb_single : bubbleGramBilin S i q_i (unitVec j) =
        bubbleGramEntry S i q_i j := by
      simp only [bubbleGramBilin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, dualOfBasis_apply]
      rw [Finset.sum_eq_single j]
      · simp [unitVec_apply]
      · intro j' _ hj'
        simp [unitVec_apply, hj']
      · intro hm
        exact absurd (Finset.mem_univ j) hm
    have hb_entry : bubbleGramEntry S i q_i j =
        S.localSBilin i
          (TauCeti.W1p.value ((vi.1 : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
          (S.orthonormalEigenfunL2 i j) := by
      dsimp only [bubbleGramEntry, vi]
    have hb_eq :
        S.localSBilin i
          (TauCeti.W1p.value ((vi.1 : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
          (S.orthonormalEigenfunL2 i j) =
        S.localSBilin i (S.localProj i v_aux) (S.orthonormalEigenfunL2 i j) :=
      hb_entry.symm.trans (hb_single.symm.trans (hcon.trans hg_single))
    have hfinal := localSBilin_eigenfun_eq_of_orthonormal S i j
      (TauCeti.W1p.value ((vi.1 : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
      (S.localProj i v_aux) hb_eq
    rw [hfinal, localSBilin_localProj_eigenfun S i v_aux j]
  · intro h0
    have hs0 : S.localSBilin i (S.localProj i v_aux) (S.localProj i v_aux) = 0 := by
      rw [h0, S.localSBilin_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
      simp only [hx, Pi.zero_apply, mul_zero]
    have ha_le0 : P.diffBilin vi.1 vi.1 ≤ 0 := by
      simpa only [hs0, mul_zero] using henergy
    have hcoer_vi := P.coercive_const_mul_norm_sq_le_diffBilin vi.1
    have hc_pos : 0 < P.kappa0 / (1 + P.poincareConst ^ 2) :=
      div_pos P.kappa0_pos (by positivity)
    have hsq0 : ‖vi.1‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hcoer_vi.trans ha_le0) hc_pos
    have hnorm0 : ‖(vi.1 : TauCeti.W1p volume P.Omega 2)‖ = 0 := by
      have hv0 : ‖vi.1‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      simpa only [Submodule.norm_coe] using hv0
    exact Subtype.ext (Subtype.ext (norm_eq_zero.mp hnorm0))

end BubbleGramRightInverse

private theorem localProj_eq_of_ae_eq_on_cell (m : Fin G.numCoarse)
    (u w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (h : ∀ᵐ x ∂volume.restrict (G.cell m), u x = w x) :
    S.localProj m u = S.localProj m w := by
  rw [S.localProj_def, S.localProj_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnum : S.localSBilin m u (S.eigenfunL2 m j) =
      S.localSBilin m w (S.eigenfunL2 m j) := by
    rw [S.localSBilin_def, S.localSBilin_def]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  rw [hnum]

private theorem gradient_ae_eq_on_cell_of_value_ae_eq (m : Fin G.numCoarse)
    (u w : TauCeti.W1p volume P.Omega 2)
    (hval : ∀ᵐ x ∂volume.restrict (G.cell m), TauCeti.W1p.value u x = TauCeti.W1p.value w x) :
    ∀ᵐ x ∂volume.restrict (G.cell m), TauCeti.W1p.gradient u x = TauCeti.W1p.gradient w x := by
  have hdiff0 : ∀ᵐ x ∂volume.restrict (G.cell m), TauCeti.W1p.value (u - w) x = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (Lp.coeFn_sub (TauCeti.W1p.value u) (TauCeti.W1p.value w)), hval] with x hsub hvx
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, hsub, Pi.sub_apply, hvx, sub_self]
  have hg0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m) hdiff0
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
    (Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient w)), hg0] with x hsub hgx
  rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply, hsub, Pi.sub_apply] at hgx
  exact sub_eq_zero.mp hgx

/-- **Lemma 4.2**: bounded right inverse of `π`. For any `v_aux ∈ L²(Ω)`,
there exists `v ∈ H¹₀(Ω)` such that `π(v) = π(v_aux)` (hence `π(v) = v_aux` when `v_aux ∈ V_aux`),
`‖v‖_a² ≤ D ‖π(v_aux)‖_s² ≤ D ‖v_aux‖_s²`, and `v` vanishes a.e. on every coarse block `K_i`
where `π_i(v_aux) = 0` (so `supp(v) ⊆ supp(v_aux)`). -/
theorem exists_rightInverse_globalProj
    (v_aux : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    ∃ v : H10 P.Omega,
      S.globalProj (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) = S.globalProj v_aux ∧
      P.energyNorm v ^ 2 ≤
        S.rightInverseConst * S.sNorm (S.globalProj v_aux) ^ 2 ∧
      ∀ i : Fin G.numCoarse, S.localProj i v_aux = 0 →
        ∀ᵐ x ∂volume.restrict (G.cell i),
          TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0 := by
  choose vi hvi_proj hvi_energy hvi_zero using fun i ↦ exists_local_rightInverse S i v_aux
  let ufn : Fin G.numCoarse → TauCeti.W1p volume P.Omega 2 :=
    fun i ↦ ((vi i).1 : TauCeti.W1p volume P.Omega 2)
  obtain ⟨v, hv_eq⟩ : ∃ v : H10 P.Omega,
      (v : TauCeti.W1p volume P.Omega 2) = ∑ i : Fin G.numCoarse, ufn i :=
    ⟨⟨∑ i : Fin G.numCoarse, ufn i, Submodule.sum_mem _ fun i _ ↦ (vi i).1.2⟩, rfl⟩
  have hv_cell_val : ∀ m : Fin G.numCoarse,
      ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x =
          TauCeti.W1p.value ((vi m).1 : TauCeti.W1p volume P.Omega 2) x := by
    intro m
    have hsum_ae := ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (TauCeti.W1p.value_finsetSum_ae (Finset.univ : Finset (Fin G.numCoarse)) ufn)
    have hother : ∀ i ∈ (Finset.univ : Finset (Fin G.numCoarse)), i ≠ m →
        ∀ᵐ x ∂volume.restrict (G.cell m),
          TauCeti.W1p.value (ufn i) x = 0 := by
      intro i _ him
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
        (ae_eq_zero_of_mem_zeroTraceSubmodule (vi i).2),
        ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hx hxm
      exact hx (Set.disjoint_left.mp (G.hcell_disjoint him.symm) hxm)
    have hall : ∀ᵐ x ∂volume.restrict (G.cell m),
        ∀ i ∈ (Finset.univ : Finset (Fin G.numCoarse)), i ≠ m →
          TauCeti.W1p.value (ufn i) x = 0 := by
      rw [Filter.eventually_all_finset]
      intro i hi
      exact Filter.eventually_imp_distrib_left.mpr fun him ↦ hother i hi him
    filter_upwards [hsum_ae, hall] with x hxs hxo
    have hval_eq : TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x =
        TauCeti.W1p.value (∑ i : Fin G.numCoarse, ufn i) x :=
      congrArg (fun z ↦ TauCeti.W1p.value z x) hv_eq
    have hsum_m : (∑ i : Fin G.numCoarse, TauCeti.W1p.value (ufn i) x) =
        TauCeti.W1p.value (ufn m) x :=
      Finset.sum_eq_single m (fun i hi him ↦ hxo i hi him)
        (fun hm ↦ absurd (Finset.mem_univ m) hm)
    exact hval_eq.trans (hxs.trans hsum_m)
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [S.globalProj_def, S.globalProj_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact (S.localProj_eq_of_ae_eq_on_cell m _ _ (hv_cell_val m)).trans (hvi_proj m)
  · rw [P.energyNorm_sq, P.diffBilin_eq_integral]
    have hint : Integrable (fun x ↦ P.kappa x *
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
          TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x))
        (volume.restrict (P.Omega : Set Domain2D)) := by
      have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand
        (v : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)
      refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
        ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
        TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        inner_zero_left, zero_mul, add_zero]
      ring
    rw [integral_eq_sum_cell (G := G) hint]
    have hcell_eq : ∀ m : Fin G.numCoarse,
        (∫ x in G.cell m, P.kappa x *
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
            TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x)) =
        P.diffBilin (vi m).1 (vi m).1 := by
      intro m
      rw [S.diffBilin_eq_localABilin_of_mem_zeroTraceSubmodule_cell m (vi m).2, S.localABilin_def]
      refine integral_congr_ae ?_
      filter_upwards [gradient_ae_eq_on_cell_of_value_ae_eq m _ _ (hv_cell_val m)] with x hx
      simp only [hx]
    have hsum_cells : (∑ m : Fin G.numCoarse, ∫ x in G.cell m, P.kappa x *
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
          TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x)) ≤
        S.rightInverseConst *
          ∑ m : Fin G.numCoarse, S.localSBilin m (S.localProj m v_aux) (S.localProj m v_aux) := by
      rw [Finset.mul_sum (a := S.rightInverseConst)]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [hcell_eq m]
      exact hvi_energy m
    have hs_glob_eq :
        (∑ m : Fin G.numCoarse, S.localSBilin m (S.localProj m v_aux) (S.localProj m v_aux)) =
        S.sNorm (S.globalProj v_aux) ^ 2 := by
      simp only [S.sNorm_sq, S.globalSBilin_def, S.localSBilin_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine integral_congr_ae ?_
      have hproj_m : ∀ᵐ x ∂volume.restrict (G.cell m),
          (S.globalProj v_aux : Domain2D → ℝ) x =
            (S.localProj m v_aux : Domain2D → ℝ) x := by
        rw [S.globalProj_def]
        have hsum_ae : ∀ s : Finset (Fin G.numCoarse),
            (fun x ↦ (∑ r ∈ s, S.localProj r v_aux :
              Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) x) =ᵐ[
              volume.restrict (G.cell m : Set Domain2D)]
              fun x ↦ ∑ r ∈ s, (S.localProj r v_aux :
                Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) x := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
              (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
            rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
          | @insert a t ha ih =>
            filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
              (Lp.coeFn_add (S.localProj a v_aux) (∑ r ∈ t, S.localProj r v_aux)),
              ih] with x hadd hih
            rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]
        have hall : ∀ᵐ x ∂volume.restrict (G.cell m),
            ∀ r ∈ (Finset.univ : Finset (Fin G.numCoarse)), r ≠ m →
              (S.localProj r v_aux : Domain2D → ℝ) x = 0 := by
          rw [Filter.eventually_all_finset]
          intro r _
          refine Filter.eventually_imp_distrib_left.mpr fun hrm ↦ ?_
          filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
            ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
              (S.localProj_ae_eq_zero_of_notMem_cell r v_aux)] with x hxm hx0
          exact hx0 (Set.disjoint_left.mp (G.hcell_disjoint hrm.symm) hxm)
        filter_upwards [hsum_ae Finset.univ, hall] with x hxs hxo
        rw [hxs, Finset.sum_eq_single m]
        · intro r hr hrm
          exact hxo r hr hrm
        · intro hm
          exact absurd (Finset.mem_univ m) hm
      filter_upwards [hproj_m] with x hx
      rw [hx]
    rw [← hs_glob_eq]
    exact hsum_cells
  · intro i hi0
    have h0 : ((vi i).1 : TauCeti.W1p volume P.Omega 2) = 0 :=
      congrArg (fun z : P.zeroTraceSubmodule (G.cell i) ↦ (z.1 : TauCeti.W1p volume P.Omega 2))
        (hvi_zero i hi0)
    filter_upwards [hv_cell_val i, ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hvx hz
    rw [hvx, h0, ← TauCeti.W1p.valueL_apply, map_zero, hz, Pi.zero_apply]

end LocalSpectralSystem

end Papers.arxiv_2203_16035
