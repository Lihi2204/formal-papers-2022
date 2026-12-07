module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sribalaji C. Anand, André M. H. Teixeira,
   "Risk-averse controller design against data injection attacks on actuators for uncertain
   control systems", arXiv:2203.00055, https://arxiv.org/abs/2203.00055, DOI:
   https://doi.org/10.23919/ACC53348.2022.9867257. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00055.ClosedLoop
public import Papers.arxiv_2203_00055.EmpiricalRisk
public import Papers.arxiv_2203_00055.ToeplitzOOG

import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Block-Bidiagonal Inverse, Strong Convexity of the Impact Proxy, and Closed-Loop Bridge

Formalization of Section IV (part 2) and Appendix Theorem 4.2 of Anand and Teixeira (ACC 2022,
`arXiv:2203.00055`), together with the end-to-end bridge connecting closed-loop trajectories
(`ClosedLoop.lean`), Toeplitz rollout bounds (`ToeplitzOOG.lean`), and the empirical CVaR scenario
program and exact Beta shortfall law (`EmpiricalRisk.lean`).

## Main declarations

* `toeplitzFxaInv`, `toeplitzFxa_mul_toeplitzFxaInv`, `toeplitzFxaInv_eq_inv`: explicit
  block-bidiagonal inverse of $F_{xa}(K, \delta)$ (Eq. (35)).
* `kappaMat_inv_eq`, `kappaMat_inv_affine`: affine representation
  $\kappa^{-1}(K) = \kappa^{-1}(0) + \mathcal{L}(K)$ in the feedback gain $K$.
* `kyFanSum_toEuclideanLin_convexOn`, `frobenius_norm_sq_strongConvexOn`,
  `impactProxy_strongConvexOn`, `impactProxy_strictConvexOn`, `impactProxy_convexOn`:
  $(2\eta)$-strong convexity of the impact proxy $\bar{q}(K, \delta)$ (Theorem 4.2).
* `oogPrimal_eq_stackedOOG`, `oogPrimal_le_impactProxy_bound`, `detOOGPrimal_eq_stackedOOG`,
  `detOOGPrimal_le_impactProxy_bound`, `existsUnique_epigraph_minimizer_impactProxy`,
  `finrank_controllerGain`, `continuous_impactProxy_deltaA`,
  `measurable_impactProxy_of_measurable_deltaA`: end-to-end bounds on closed-loop primal OOG for
  all uncertainties $\delta \in \Omega$, unique existence of $K_N^*$, and trivial constancy-based
  continuity/measurability in $\Delta A(\delta)$.
* `kappaMat_inv_independent_of_deltaA`, `impactProxy_independent_of_deltaA`,
  `oogPrimal_independent_of_delta`, `remark_1_impactProxy_has_atom`,
  `not_hasNoSimultaneousSampleTie_impactProxy`,
  `refutation_theorem_5_2_impactProxy_prob_shortfall_eq_one`,
  `refutation_theorem_5_2_impactProxy_not_hasLaw_beta`,
  `refutation_theorem_5_2_impactProxy_prob_shortfall_le_lt_integral`: exact $\Delta A$-cancellation
  under Section II's closed-loop dynamics (`Ae = A - L * C`) and resulting refutation of Remark 1,
  Ramponi–Campi condition `(b)`, and Theorem 5.2 instantiated on `UncertainPlant` and
  `impactProxy`.
* `impactProxySec4_strongConvexOn`, `continuous_impactProxySec4_deltaA`,
  `measurable_impactProxySec4_of_measurable_deltaA`, `theorem_5_1_impactProxy_hasLaw_beta`,
  `theorem_5_1_impactProxy_prob_shortfall_le`,
  `theorem_5_1_impactProxy_prob_shortfall_le_eq_binomial_tail`: Section IV literal
  $A_{e,j} = A + \Delta A - L C$ impact proxy (`impactProxySec4`) and Theorem 5.2 Beta-law
  instantiation.

## Source correspondence

* `5_design_problem.tex` (lines 60–78): Theorem 4.2,
  relaxed convex design problem Eq. (23), and Remark 1.
* `4_Empirical_risk.tex` (lines 7–44): $d = n_x^2$ and Theorem 5.2 instantiated on `impactProxy`.
* `proof.tex` (lines 39–73): block-bidiagonal inverse
  Eq. (35), affineness of $\kappa^{-1}$, proof of Theorem 4.2, and proof of Theorem 5.2
  via Appendix Theorem A.2.

## Formalization Notes

See `README.md#formalization-notes` and `README.md#refuted-key-results` for the repaired
Lemma 4.1 bound (`oogPrimal_le_impactProxy_bound` and `detOOGPrimal_le_impactProxy_bound`), the
Section II vs Section IV observer error matrix repair (`Ae = A - L * C` enabling
`oogPrimal_eq_stackedOOG` for all $\delta \in \Omega$), the explicit `IsInvertibleCJ` hypothesis,
the proof that Section II's closed-loop model with invertible `B, C, C_J` forces `oogPrimal`,
`κ⁻¹`, and `impactProxy` to be constant in `ΔA` (refuting Remark 1 and Theorem 5.2 on
`UncertainPlant` + `impactProxy`), and the non-vacuous Section IV literal `impactProxySec4`
instantiation in `theorem_5_1_impactProxy_*` (while `EmpiricalRisk.lean` retains the sound
general Ramponi–Campi Beta-law results `appendix_thm_A1_*` and `theorem_5_1_strongConvex_*`).
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2203_00055

/-! ### 1. Block-bidiagonal inverse of `toeplitzFxa` and formula for `κ⁻¹` -/

section BlockBidiagonalInverse

variable {n_x : ℕ}

/-- Explicit block lower-bidiagonal inverse of `toeplitzFxa A ΔA B C K N_h` (Eq. (35)). -/
def toeplitzFxaInv (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if t.val = s.val then B⁻¹ i j
    else if t.val = s.val + 1 then (-(B⁻¹ * Ax A ΔA B C K)) i j
    else 0

/-- Entrywise formula for `toeplitzFxaInv`. -/
@[simp, grind =]
theorem toeplitzFxaInv_apply (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (t s : Fin N_h) (i j : Fin n_x) :
    toeplitzFxaInv A ΔA B C K N_h (t, i) (s, j) =
      if t.val = s.val then B⁻¹ i j
      else if t.val = s.val + 1 then (-(B⁻¹ * Ax A ΔA B C K)) i j
      else 0 := by rfl

private theorem inv_mul_self_of_isUnit_det {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M hM

private theorem self_mul_inv_of_isUnit_det {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M hM

/-- Right-inverse identity `F_{xa}(K, δ) * F_{xa}^{-1}(K, δ) = 1` when `B` is invertible. -/
theorem toeplitzFxa_mul_toeplitzFxaInv (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) :
    toeplitzFxa A ΔA B C K N_h * toeplitzFxaInv A ΔA B C K N_h = 1 := by
  set Mx := Ax A ΔA B C K
  have hBB : B * B⁻¹ = 1 := self_mul_inv_of_isUnit_det hB
  ext ⟨t, i⟩ ⟨s, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hts : t.val < s.val
  · have hone : (1 : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (t, i) (s, j) = 0 := by
      simp [show t ≠ s by intro h; subst h; omega]
    rw [hone]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hut : u.val ≤ t.val
    · have hu1 : u.val ≠ s.val := by omega
      have hu2 : u.val ≠ s.val + 1 := by omega
      simp [toeplitzFxaInv_apply, hu1, hu2]
    · simp [toeplitzFxa_apply, hut]
  · by_cases heq : t.val = s.val
    · have hts_eq : t = s := Fin.ext heq
      subst s
      have hone : (1 : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (t, i) (t, j) =
          (1 : Matrix (Fin n_x) (Fin n_x) ℝ) i j := by simp [Matrix.one_apply]
      rw [hone, Finset.sum_eq_single t]
      · simp [toeplitzFxa_apply, toeplitzFxaInv_apply, ← Matrix.mul_apply, hBB]
      · intro u _ hut
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hu_ne : u.val ≠ t.val := Fin.val_ne_of_ne hut
        by_cases hut_le : u.val ≤ t.val
        · simp [toeplitzFxaInv_apply, hu_ne, show u.val ≠ t.val + 1 by omega]
        · simp [toeplitzFxa_apply, hut_le]
      · simp
    · have hlt : s.val < t.val := by omega
      have hs1_lt : s.val + 1 < N_h := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) t.isLt
      let s1 : Fin N_h := ⟨s.val + 1, hs1_lt⟩
      have hs_ne_s1 : s ≠ s1 := by intro h; have := congrArg Fin.val h; dsimp [s1] at this; omega
      have hone : (1 : Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ) (t, i) (s, j) = 0 := by
        simp [show t ≠ s by intro h; subst h; omega]
      rw [hone, ← Finset.sum_subset (Finset.subset_univ ({s, s1} : Finset (Fin N_h)))]
      · rw [Finset.sum_pair hs_ne_s1]
        have hterm1 : ∑ k : Fin n_x,
            toeplitzFxa A ΔA B C K N_h (t, i) (s, k) *
              toeplitzFxaInv A ΔA B C K N_h (s, k) (s, j) =
            (Mx ^ (t.val - s.val)) i j := by
          have hmat : (Mx ^ (t.val - s.val) * B) * B⁻¹ = Mx ^ (t.val - s.val) := by
            rw [Matrix.mul_assoc, hBB, Matrix.mul_one]
          simp [toeplitzFxa_apply, toeplitzFxaInv_apply, hlt.le, Mx, ← Matrix.mul_apply, hmat]
        have hterm2 : ∑ k : Fin n_x,
            toeplitzFxa A ΔA B C K N_h (t, i) (s1, k) *
              toeplitzFxaInv A ΔA B C K N_h (s1, k) (s, j) =
            -(Mx ^ (t.val - s.val)) i j := by
          have hs1_le : s1.val ≤ t.val := Nat.succ_le_of_lt hlt
          have hpow : Mx ^ (t.val - (s.val + 1)) * Mx = Mx ^ (t.val - s.val) := by
            rw [← pow_succ, show t.val - (s.val + 1) + 1 = t.val - s.val by omega]
          have hmat : (Mx ^ (t.val - (s.val + 1)) * B) * (-(B⁻¹ * Mx)) =
              -(Mx ^ (t.val - s.val)) := by
            rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc _ B B⁻¹, hBB,
              Matrix.mul_one, hpow]
          simp only [toeplitzFxa_apply, toeplitzFxaInv_apply, s1, hs1_le, ↓reduceIte,
            Nat.succ_ne_self, ← Matrix.mul_apply, Mx]
          rw [hmat, Matrix.neg_apply]
        rw [hterm1, hterm2, add_neg_cancel]
      · intro u _ hnu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnu
        have hu1 : u.val ≠ s.val := fun h ↦ hnu.1 (Fin.ext h)
        have hu2 : u.val ≠ s.val + 1 := fun h ↦ hnu.2 (Fin.ext h)
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [toeplitzFxaInv_apply, hu1, hu2]

/-- Invertibility of `toeplitzFxa` when `B` is invertible. -/
theorem isUnit_det_toeplitzFxa (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) : IsUnit (toeplitzFxa A ΔA B C K N_h).det := by
  rw [det_toeplitzFxa]; exact hB.pow N_h

/-- Invertibility of `toeplitzFp` when `B` and `C_J` are invertible. -/
theorem isUnit_det_toeplitzFp (A ΔA B C C_J K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hCJ : IsUnit C_J.det) :
    IsUnit (toeplitzFp A ΔA B C C_J K N_h).det := by
  rw [det_toeplitzFp, Matrix.det_mul]; exact (hCJ.mul hB).pow N_h

/-- The matrix inverse `(toeplitzFxa A ΔA B C K N_h)⁻¹` equals `toeplitzFxaInv A ΔA B C K N_h`. -/
theorem toeplitzFxaInv_eq_inv (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) :
    (toeplitzFxa A ΔA B C K N_h)⁻¹ = toeplitzFxaInv A ΔA B C K N_h := by
  let _ : Invertible (toeplitzFxa A ΔA B C K N_h) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_det_toeplitzFxa A ΔA B C K N_h hB)
  exact Matrix.inv_eq_right_inv (toeplitzFxa_mul_toeplitzFxaInv A ΔA B C K N_h hB)

/-- Explicit formula for `κ⁻¹ = ((1 ⊗ C)(F_{ea} F_{xa}^{-1} + F_{ex}))(1 ⊗ C_J⁻¹)`. -/
theorem kappaMat_inv_eq (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    (kappaMat A ΔA B C C_J K L N_h)⁻¹ =
      (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
        (toeplitzFea A B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
          toeplitzFex A ΔA C L N_h) *
        ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) := by
  have hFr : IsUnit (toeplitzFr A ΔA B C K L N_h).det :=
    isUnit_det_toeplitzFr A ΔA B C K L N_h hB hC
  have hFp : IsUnit (toeplitzFp A ΔA B C C_J K N_h).det :=
    isUnit_det_toeplitzFp A ΔA B C C_J K N_h hB hCJ
  have hκ : IsUnit (kappaMat A ΔA B C C_J K L N_h).det := by
    rw [kappaMat_def, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hFp.mul hFr.inv
  let _ : Invertible (kappaMat A ΔA B C C_J K L N_h) := Matrix.invertibleOfIsUnitDet _ hκ
  refine Matrix.inv_eq_right_inv ?_
  have hCJ_inv : ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J) *
      ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, mul_one, self_mul_inv_of_isUnit_det hCJ,
      Matrix.one_kronecker_one]
  have hFxa_inv : toeplitzFxa A ΔA B C K N_h * toeplitzFxaInv A ΔA B C K N_h = 1 :=
    toeplitzFxa_mul_toeplitzFxaInv A ΔA B C K N_h hB
  calc kappaMat A ΔA B C C_J K L N_h *
        ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
          (toeplitzFea A B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
            toeplitzFex A ΔA C L N_h) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹))
      = toeplitzFp A ΔA B C C_J K N_h *
          ((toeplitzFr A ΔA B C K L N_h)⁻¹ * ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
            (toeplitzFea A B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
              toeplitzFex A ΔA C L N_h))) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) := by
        rw [kappaMat_def]; simp only [Matrix.mul_assoc]
    _ = toeplitzFp A ΔA B C C_J K N_h *
          ((toeplitzFr A ΔA B C K L N_h)⁻¹ *
            (toeplitzFr A ΔA B C K L N_h * toeplitzFxaInv A ΔA B C K N_h)) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) := by
        congr 2
        rw [toeplitzFr_def, Matrix.mul_assoc ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C),
          Matrix.add_mul, Matrix.mul_assoc (toeplitzFex _ _ _ _ _), hFxa_inv, Matrix.mul_one]
    _ = ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J) *
          (toeplitzFxa A ΔA B C K N_h * toeplitzFxaInv A ΔA B C K N_h) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) := by
        rw [← Matrix.mul_assoc (toeplitzFr A ΔA B C K L N_h)⁻¹,
          Matrix.nonsing_inv_mul _ hFr, Matrix.one_mul, toeplitzFp_def]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hFxa_inv, Matrix.mul_one, hCJ_inv]

/-- Linear increment of `toeplitzFxaInv` in the controller gain `K`. -/
def toeplitzFxaInvLinear (B C : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin n_x) (Fin n_x) ℝ →ₗ[ℝ]
      Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ where
  toFun K := Matrix.of fun (t, i) (s, j) ↦
    if t.val = s.val + 1 then (-(B⁻¹ * (B * K * C))) i j else 0
  map_add' K₁ K₂ := by
    ext ⟨t, i⟩ ⟨s, j⟩
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp [Matrix.mul_add, Matrix.add_mul, add_comm]
  map_smul' r K := by
    ext ⟨t, i⟩ ⟨s, j⟩
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Affine decomposition `F_{xa}^{-1}(K) = F_{xa}^{-1}(0) + toeplitzFxaInvLinear B C N_h K`. -/
theorem toeplitzFxaInv_eq_add_linear (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    toeplitzFxaInv A ΔA B C K N_h =
      toeplitzFxaInv A ΔA B C 0 N_h + toeplitzFxaInvLinear B C N_h K := by
  ext ⟨t, i⟩ ⟨s, j⟩
  simp only [toeplitzFxaInv_apply, toeplitzFxaInvLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.add_apply, Matrix.of_apply]
  rw [A_x_def, A_x_def]
  by_cases h1 : t.val = s.val
  · simp [h1]
  · by_cases h2 : t.val = s.val + 1
    · have hmat : -(B⁻¹ * (A + ΔA + B * K * C)) =
          -(B⁻¹ * (A + ΔA + B * 0 * C)) + -(B⁻¹ * (B * K * C)) := by
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_add, neg_add_rev,
          add_comm]
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2,
        hmat, Matrix.add_apply]
    · simp [h1, h2]

/-- Linear part of `K ↦ (kappaMat A ΔA B C C_J K L N_h)⁻¹`. -/
def kappaMatInvLinear (A B C C_J L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin n_x) (Fin n_x) ℝ →ₗ[ℝ]
      Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ where
  toFun K :=
    (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
      (toeplitzFea A B C L N_h * toeplitzFxaInvLinear B C N_h K) *
      ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹)
  map_add' K₁ K₂ := by
    rw [map_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r K := by
    simp only [map_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- Affineness of `K ↦ (kappaMat A ΔA B C C_J K L N_h)⁻¹`:
`κ⁻¹(K) = κ⁻¹(0) + kappaMatInvLinear A B C C_J L N_h K`. -/
theorem kappaMat_inv_affine (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    (kappaMat A ΔA B C C_J K L N_h)⁻¹ =
      (kappaMat A ΔA B C C_J 0 L N_h)⁻¹ + kappaMatInvLinear A B C C_J L N_h K := by
  rw [kappaMat_inv_eq A ΔA B C C_J K L N_h hB hC hCJ,
    kappaMat_inv_eq A ΔA B C C_J 0 L N_h hB hC hCJ,
    toeplitzFxaInv_eq_add_linear]
  simp only [kappaMatInvLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, Matrix.add_mul]
  abel

end BlockBidiagonalInverse

/-! ### 2. Convexity of Ky Fan sums and strong convexity of `impactProxy` -/

section ImpactProxyConvexity

open scoped Matrix.Norms.Frobenius

/-- The Ky Fan `k`-sum of a real linear map is convex on `Set.univ`. -/
theorem kyFanSum_toEuclideanLin_convexOn {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ConvexOn ℝ (Set.univ : Set (Matrix ι ι ℝ))
      (fun M ↦ (Matrix.toEuclideanLin M).kyFanSum k) := by
  refine ⟨convex_univ, fun M₁ _ M₂ _ a b ha hb _ ↦ ?_⟩
  have hlin : Matrix.toEuclideanLin (a • M₁ + b • M₂) =
      a • Matrix.toEuclideanLin M₁ + b • Matrix.toEuclideanLin M₂ := by
    rw [map_add, map_smul, map_smul]
  dsimp only
  rw [hlin]
  refine (LinearMap.kyFanSum_add_le _ _ k).trans ?_
  rw [LinearMap.kyFanSum_smul, LinearMap.kyFanSum_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, smul_eq_mul, smul_eq_mul]

/-- Precomposing a convex function on `Set.univ` with an affine map `x ↦ c₀ + L x` preserves
convexity. -/
theorem convexOn_comp_affine {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {g : F → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (c₀ : F) (L : E →ₗ[ℝ] F) :
    ConvexOn ℝ Set.univ (fun x ↦ g (c₀ + L x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : c₀ + L (a • x + b • y) = a • (c₀ + L x) + b • (c₀ + L y) := by
    calc c₀ + L (a • x + b • y) = (a + b) • c₀ + (a • L x + b • L y) := by
          rw [hab, one_smul, map_add, map_smul, map_smul]
      _ = a • (c₀ + L x) + b • (c₀ + L y) := by
          rw [add_smul, smul_add, smul_add]; abel
  dsimp only
  rw [haff]
  exact hg.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- The Ky Fan `(n_x * N_h - 1)`-sum of `κ⁻¹(K)` is convex in `K`. -/
theorem kyFanSum_kappaMat_inv_convexOn {n_x : ℕ}
    (A ΔA B C C_J L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    ConvexOn ℝ Set.univ
      (fun K ↦ (Matrix.toEuclideanLin (kappaMat A ΔA B C C_J K L N_h)⁻¹).kyFanSum
        (n_x * N_h - 1)) := by
  have heq : (fun K ↦ (Matrix.toEuclideanLin (kappaMat A ΔA B C C_J K L N_h)⁻¹).kyFanSum
      (n_x * N_h - 1)) =
      fun K ↦ (Matrix.toEuclideanLin
        ((kappaMat A ΔA B C C_J 0 L N_h)⁻¹ + kappaMatInvLinear A B C C_J L N_h K)).kyFanSum
          (n_x * N_h - 1) :=
    funext fun K ↦ by rw [kappaMat_inv_affine A ΔA B C C_J K L N_h hB hC hCJ]
  rw [heq]
  exact convexOn_comp_affine (kyFanSum_toEuclideanLin_convexOn (n_x * N_h - 1))
    (kappaMat A ΔA B C C_J 0 L N_h)⁻¹ (kappaMatInvLinear A B C C_J L N_h)

/-- In any real inner product space, `x ↦ η * ‖x‖ ^ 2` is `(2 * η)`-strongly convex. -/
theorem innerProductSpace_const_mul_norm_sq_strongConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (η : ℝ) :
    StrongConvexOn Set.univ (2 * η) (fun x : E ↦ η * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm_comb : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    have ha_eq : a = 1 - b := by linarith
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]
    generalize ‖x‖ = nx, ‖y‖ = ny, inner ℝ x y = ip
    subst a
    ring
  have hmul : η * ‖a • x + b • y‖ ^ 2 =
      η * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2) :=
    congrArg (η * ·) hnorm_comb
  have hhalf : η * (a * b * ‖x - y‖ ^ 2) = a * b * (2 * η / 2 * ‖x - y‖ ^ 2) := by ring
  simp only [smul_eq_mul]
  linarith

/-- With the Frobenius norm, `K ↦ η * ‖K‖ ^ 2` is `(2 * η)`-strongly convex. -/
theorem frobenius_norm_sq_strongConvexOn {n_x : ℕ} (η : ℝ) :
    StrongConvexOn (Set.univ : Set (Matrix (Fin n_x) (Fin n_x) ℝ)) (2 * η)
      (fun K ↦ η * ‖K‖ ^ 2) := by
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  have hinner : ⟪a • K₁, b • K₂⟫_ℝ = a * (b * ⟪K₁, K₂⟫_ℝ) := by
    simp only [Matrix.frobenius_inner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hnorm_comb : ‖a • K₁ + b • K₂‖ ^ 2 =
      a * ‖K₁‖ ^ 2 + b * ‖K₂‖ ^ 2 - a * b * ‖K₁ - K₂‖ ^ 2 := by
    have ha_eq : a = 1 - b := by linarith
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, hinner]
    generalize ‖K₁‖ = n1, ‖K₂‖ = n2, inner ℝ K₁ K₂ = ip
    subst a
    ring
  have hmul : η * ‖a • K₁ + b • K₂‖ ^ 2 =
      η * (a * ‖K₁‖ ^ 2 + b * ‖K₂‖ ^ 2 - a * b * ‖K₁ - K₂‖ ^ 2) :=
    congrArg (η * ·) hnorm_comb
  have hhalf : η * (a * b * ‖K₁ - K₂‖ ^ 2) = a * b * (2 * η / 2 * ‖K₁ - K₂‖ ^ 2) := by ring
  simp only [smul_eq_mul]
  linarith

/-- **Theorem 4.2**: For invertible `B, C, C_J`, the impact proxy
`K ↦ impactProxy η A ΔA B C C_J K L N_h` is `(2 * η)`-strongly convex on `Set.univ`. -/
theorem impactProxy_strongConvexOn {n_x : ℕ} (η : ℝ)
    (A ΔA B C C_J L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    StrongConvexOn Set.univ (2 * η) (fun K ↦ impactProxy η A ΔA B C C_J K L N_h) := by
  have h1 := frobenius_norm_sq_strongConvexOn (n_x := n_x) η
  have h2 := kyFanSum_kappaMat_inv_convexOn A ΔA B C C_J L N_h hB hC hCJ
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  have h1' := h1.2 (Set.mem_univ K₁) (Set.mem_univ K₂) ha hb hab
  have h2' := h2.2 (Set.mem_univ K₁) (Set.mem_univ K₂) ha hb hab
  simp only [impactProxy_def, smul_eq_mul] at h1' h2' ⊢
  linarith

/-- For `0 < η`, `K ↦ impactProxy η A ΔA B C C_J K L N_h` is strictly convex on `Set.univ`. -/
theorem impactProxy_strictConvexOn {n_x : ℕ} {η : ℝ} (hη : 0 < η)
    (A ΔA B C C_J L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    StrictConvexOn ℝ Set.univ (fun K ↦ impactProxy η A ΔA B C C_J K L N_h) :=
  (impactProxy_strongConvexOn η A ΔA B C C_J L N_h hB hC hCJ).strictConvexOn (by positivity)

/-- For `0 ≤ η`, `K ↦ impactProxy η A ΔA B C C_J K L N_h` is convex on `Set.univ`. -/
theorem impactProxy_convexOn {n_x : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (A ΔA B C C_J L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    ConvexOn ℝ Set.univ (fun K ↦ impactProxy η A ΔA B C C_J K L N_h) :=
  (impactProxy_strongConvexOn η A ΔA B C C_J L N_h hB hC hCJ).convexOn
    (fun r ↦ mul_nonneg (div_nonneg (mul_nonneg zero_le_two hη) zero_le_two) (sq_nonneg r))

end ImpactProxyConvexity

/-! ### 3. End-to-end bridge between closed-loop OOG, impact proxy, and empirical CVaR -/

section EndToEndBridge

variable {n_x : ℕ} {Ω : Type*}

private theorem clTraj_zero_eq_rollout (sys : UncertainPlant n_x Ω) (δ : Ω)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) (a_vec : Fin N_h × Fin n_x → ℝ) :
    let a : ℕ → Fin n_x → ℝ := fun k i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0
    ∀ k : ℕ,
      Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k =
        Sum.elim (rolloutXp sys.A (sys.ΔA δ) sys.B sys.C K a_vec k)
          (rolloutErr sys.A (sys.ΔA δ) sys.B sys.C K sys.L a_vec k) := by
  intro a k
  induction k with
  | zero =>
    ext (i | i) <;> simp [Matrix.controlTrajectory_zero, rolloutXp_zero, rolloutErr_zero]
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ih, clA_def, clB_def, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec, rolloutXp_succ, rolloutErr_succ]
    ext (i | i)
    · simp [A_x_def, plantMatrix_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, add_assoc, a]
    · simp [A_e_def, add_comm, add_assoc, a]

/-- At any uncertainty `δ : Ω`, the closed-loop primal OOG `oogPrimal` equals the
Toeplitz `stackedOOG`. -/
theorem oogPrimal_eq_stackedOOG (sys : UncertainPlant n_x Ω) (N_h : ℕ) (ε_r : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) :
    oogPrimal sys N_h ε_r K δ =
      stackedOOG (toeplitzFp sys.A (sys.ΔA δ) sys.B sys.C sys.CJ K N_h)
        (toeplitzFr sys.A (sys.ΔA δ) sys.B sys.C K sys.L N_h) ε_r := by
  rw [oogPrimal_def, stackedOOG_def]
  congr 1
  ext val
  constructor
  · rintro ⟨a, ha_res, rfl⟩
    let a_vec : Fin N_h × Fin n_x → ℝ := fun p ↦ a p.1.val p.2
    have hcongr : ∀ k < N_h,
        (fun i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0) = a k := fun k hk ↦ by
      ext i; simp [a_vec, hk]
    have htraj : ∀ k ≤ N_h,
        Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k =
          Sum.elim (rolloutXp sys.A (sys.ΔA δ) sys.B sys.C K a_vec k)
            (rolloutErr sys.A (sys.ΔA δ) sys.B sys.C K sys.L a_vec k) := by
      intro k hk
      rw [Matrix.controlTrajectory_congr
        (v := fun m i ↦ if hm : m < N_h then a_vec (⟨m, hm⟩, i) else 0)
        (fun j hj ↦ (hcongr j (lt_of_lt_of_le hj hk)).symm)]
      exact clTraj_zero_eq_rollout sys δ K N_h a_vec k
    have hroll := toeplitz_rollout_eq sys.A (sys.ΔA δ) sys.B sys.C sys.CJ K sys.L a_vec
    have hFp_eq : horizonEnergy N_h (clPerfOut sys K δ a) =
        vecSqNorm (toeplitzFp sys.A (sys.ΔA δ) sys.B sys.C sys.CJ K N_h *ᵥ a_vec) := by
      rw [horizonEnergy_eq_tail_of_zero_init (clPerfOut_zero sys K δ a), vecSqNorm_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have ht := htraj (t.val + 1) (Nat.succ_le_of_lt t.isLt)
      have hp : clPerfOut sys K δ a (t.val + 1) =
          sys.CJ *ᵥ rolloutXp sys.A (sys.ΔA δ) sys.B sys.C K a_vec (t.val + 1) := by
        rw [clPerfOut_def, ht, clCp_def, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
          add_zero]
      rw [hp, congrFun (hroll t).2.2.1 i]
    have hFr_eq : horizonEnergy N_h (clResidueOut sys K δ a) =
        vecSqNorm (toeplitzFr sys.A (sys.ΔA δ) sys.B sys.C K sys.L N_h *ᵥ a_vec) := by
      rw [horizonEnergy_eq_tail_of_zero_init (clResidueOut_zero sys K δ a), vecSqNorm_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have ht := htraj (t.val + 1) (Nat.succ_le_of_lt t.isLt)
      have hr : clResidueOut sys K δ a (t.val + 1) =
          sys.C *ᵥ rolloutErr sys.A (sys.ΔA δ) sys.B sys.C K sys.L a_vec (t.val + 1) := by
        rw [clResidueOut_def, ht, clCr_def, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
          zero_add]
      rw [hr, congrFun (hroll t).2.2.2 i]
    exact ⟨a_vec, hFr_eq ▸ ha_res, hFp_eq⟩
  · rintro ⟨a_vec, ha_res, rfl⟩
    let a : ℕ → Fin n_x → ℝ := fun k i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0
    have htraj := clTraj_zero_eq_rollout sys δ K N_h a_vec
    have hroll := toeplitz_rollout_eq sys.A (sys.ΔA δ) sys.B sys.C sys.CJ K sys.L a_vec
    have hFp_eq : horizonEnergy N_h (clPerfOut sys K δ a) =
        vecSqNorm (toeplitzFp sys.A (sys.ΔA δ) sys.B sys.C sys.CJ K N_h *ᵥ a_vec) := by
      rw [horizonEnergy_eq_tail_of_zero_init (clPerfOut_zero sys K δ a), vecSqNorm_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : clPerfOut sys K δ a (t.val + 1) =
          sys.CJ *ᵥ rolloutXp sys.A (sys.ΔA δ) sys.B sys.C K a_vec (t.val + 1) := by
        rw [clPerfOut_def, htraj (t.val + 1), clCp_def, Matrix.fromCols_mulVec_sumElim,
          Matrix.zero_mulVec, add_zero]
      rw [hp, congrFun (hroll t).2.2.1 i]
    have hFr_eq : horizonEnergy N_h (clResidueOut sys K δ a) =
        vecSqNorm (toeplitzFr sys.A (sys.ΔA δ) sys.B sys.C K sys.L N_h *ᵥ a_vec) := by
      rw [horizonEnergy_eq_tail_of_zero_init (clResidueOut_zero sys K δ a), vecSqNorm_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hr : clResidueOut sys K δ a (t.val + 1) =
          sys.C *ᵥ rolloutErr sys.A (sys.ΔA δ) sys.B sys.C K sys.L a_vec (t.val + 1) := by
        rw [clResidueOut_def, htraj (t.val + 1), clCr_def, Matrix.fromCols_mulVec_sumElim,
          Matrix.zero_mulVec, zero_add]
      rw [hr, congrFun (hroll t).2.2.2 i]
    exact ⟨a, hFr_eq.symm ▸ ha_res, hFp_eq.symm⟩

/-- At nominal uncertainty `sys.zeroΩ`, the closed-loop primal OOG `detOOGPrimal` equals the
Toeplitz `stackedOOG`. -/
theorem detOOGPrimal_eq_stackedOOG (sys : UncertainPlant n_x Ω) (N_h : ℕ) (ε_r : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) :
    detOOGPrimal sys N_h ε_r K =
      stackedOOG (toeplitzFp sys.A 0 sys.B sys.C sys.CJ K N_h)
        (toeplitzFr sys.A 0 sys.B sys.C K sys.L N_h) ε_r := by
  rw [detOOGPrimal_def, oogPrimal_eq_stackedOOG, sys.ΔA_zero]

/-- **Repaired Lemma 4.1 (`5_design_problem.tex` lines 48–54)**: for every uncertainty `δ : Ω`,
the closed-loop primal OOG `oogPrimal sys N_h ε_r K δ` is upper-bounded in terms of the convex
`impactProxy`. -/
theorem oogPrimal_le_impactProxy_bound (sys : UncertainPlant n_x Ω)
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys) (N_h : ℕ)
    (hdim : 2 ≤ n_x * N_h) {ε_r η : ℝ} (hε : 0 ≤ ε_r) (hη : 0 ≤ η)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) :
    oogPrimal sys N_h ε_r K δ ≤
      ε_r * (|((sys.CJ * sys.C⁻¹).det) ^ N_h| / ((n_x * N_h - 1 : ℝ) ^ (n_x * N_h - 1))) ^ 2 *
        (impactProxy η sys.A (sys.ΔA δ) sys.B sys.C sys.CJ K sys.L N_h) ^
          (2 * (n_x * N_h - 1)) := by
  rw [oogPrimal_eq_stackedOOG]
  exact stackedOOG_le_impactProxy_bound η ε_r sys.A (sys.ΔA δ) sys.B sys.C sys.CJ K sys.L N_h
    hdim hε hη (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2
    (isInvertibleCJ_iff.mp hCJ)

/-- Nominal specialization of `oogPrimal_le_impactProxy_bound` at `sys.zeroΩ` (`detOOGPrimal`). -/
theorem detOOGPrimal_le_impactProxy_bound (sys : UncertainPlant n_x Ω)
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys) (N_h : ℕ)
    (hdim : 2 ≤ n_x * N_h) {ε_r η : ℝ} (hε : 0 ≤ ε_r) (hη : 0 ≤ η)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) :
    detOOGPrimal sys N_h ε_r K ≤
      ε_r * (|((sys.CJ * sys.C⁻¹).det) ^ N_h| / ((n_x * N_h - 1 : ℝ) ^ (n_x * N_h - 1))) ^ 2 *
        (impactProxy η sys.A 0 sys.B sys.C sys.CJ K sys.L N_h) ^ (2 * (n_x * N_h - 1)) := by
  rw [detOOGPrimal_def]
  simpa only [sys.ΔA_zero] using
    oogPrimal_le_impactProxy_bound sys hBC hCJ N_h hdim hε hη K sys.zeroΩ

/-- **Condition `(a)` of Appendix Theorem A.2**: For an `UncertainPlant` with
invertible `B, C, C_J` and positive regularization weight `0 < η`, the empirical CVaR epigraph
design problem Eq. (25) instantiated with `impactProxy` admits a unique optimal
solution `(K_N^*, y_N^*)` for every sample tuple `δ : Fin N → Ω` and `1 ≤ m ≤ N`. -/
theorem existsUnique_epigraph_minimizer_impactProxy (sys : UncertainPlant n_x Ω)
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys) (N_h : ℕ)
    {η : ℝ} (hη : 0 < η) {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (δ : Fin N → Ω) :
    (let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h
    ∃! p : Matrix (Fin n_x) (Fin n_x) ℝ × ℝ,
      EpigraphFeasible qBar δ m p.1 p.2 ∧
        IsMinOn (fun q : Matrix (Fin n_x) (Fin n_x) ℝ × ℝ ↦ q.2)
          { q : Matrix (Fin n_x) (Fin n_x) ℝ × ℝ | EpigraphFeasible qBar δ m q.1 q.2 } p) := by
  open scoped Matrix.Norms.Frobenius in
  exact existsUnique_epigraph_minimizer hm1 hmN (by positivity : 0 < 2 * η)
    (fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) δ
    fun i ↦ impactProxy_strongConvexOn η sys.A (sys.ΔA (δ i)) sys.B sys.C sys.CJ sys.L N_h
      (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2 (isInvertibleCJ_iff.mp hCJ)

/-- Dimension of the square controller design space `Matrix (Fin n_x) (Fin n_x) ℝ` is `d = n_x^2`
(`4_Empirical_risk.tex` line 8). -/
theorem finrank_controllerGain (n_x : ℕ) :
    Module.finrank ℝ (Matrix (Fin n_x) (Fin n_x) ℝ) = n_x ^ 2 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

private theorem toeplitzFea_mul_toeplitzFxaInv_add_toeplitzFex_eq
    (A ΔA B C K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) (hB : IsUnit B.det)
    (t s : Fin N_h) (i j : Fin n_x) :
    (toeplitzFea A B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
        toeplitzFex A ΔA C L N_h) (t, i) (s, j) =
      if t.val = s.val then (1 : Matrix (Fin n_x) (Fin n_x) ℝ) i j
      else if s.val < t.val then
        ((Ae A C L) ^ (t.val - s.val) -
          (Ae A C L) ^ (t.val - 1 - s.val) * (A + B * K * C)) i j
      else 0 := by
  have hBB : B * B⁻¹ = 1 := self_mul_inv_of_isUnit_det hB
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hts : t.val < s.val
  · have hne : t.val ≠ s.val := by omega
    have hnlt : ¬ s.val < t.val := by omega
    simp only [hne, ↓reduceIte, hnlt, toeplitzFex_apply, add_zero]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hut : u.val ≤ t.val
    · have hu1 : u.val ≠ s.val := by omega
      have hu2 : u.val ≠ s.val + 1 := by omega
      simp [toeplitzFxaInv_apply, hu1, hu2]
    · simp [toeplitzFea_apply, hut]
  · by_cases heq : t.val = s.val
    · have hts_eq : t = s := Fin.ext heq
      subst s
      simp only [↓reduceIte, toeplitzFex_apply, lt_self_iff_false, add_zero]
      rw [Finset.sum_eq_single t]
      · simp [toeplitzFea_apply, toeplitzFxaInv_apply, ← Matrix.mul_apply, hBB]
      · intro u _ hut
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hu_ne : u.val ≠ t.val := Fin.val_ne_of_ne hut
        by_cases hut_le : u.val ≤ t.val
        · simp [toeplitzFxaInv_apply, hu_ne, show u.val ≠ t.val + 1 by omega]
        · simp [toeplitzFea_apply, hut_le]
      · simp
    · have hlt : s.val < t.val := by omega
      have hs1_lt : s.val + 1 < N_h := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) t.isLt
      let s1 : Fin N_h := ⟨s.val + 1, hs1_lt⟩
      have hs_ne_s1 : s ≠ s1 := by
        intro h; have := congrArg Fin.val h; dsimp [s1] at this; omega
      simp only [heq, ↓reduceIte, hlt]
      rw [← Finset.sum_subset (Finset.subset_univ ({s, s1} : Finset (Fin N_h)))]
      · rw [Finset.sum_pair hs_ne_s1]
        have hterm1 : ∑ k : Fin n_x,
            toeplitzFea A B C L N_h (t, i) (s, k) *
              toeplitzFxaInv A ΔA B C K N_h (s, k) (s, j) =
            ((Ae A C L) ^ (t.val - s.val)) i j := by
          have hmat : (Ae A C L ^ (t.val - s.val) * B) * B⁻¹ = Ae A C L ^ (t.val - s.val) := by
            rw [Matrix.mul_assoc, hBB, Matrix.mul_one]
          simp [toeplitzFea_apply, toeplitzFxaInv_apply, hlt.le, ← Matrix.mul_apply, hmat]
        have hterm2 : ∑ k : Fin n_x,
            toeplitzFea A B C L N_h (t, i) (s1, k) *
              toeplitzFxaInv A ΔA B C K N_h (s1, k) (s, j) =
            -((Ae A C L) ^ (t.val - 1 - s.val) * Ax A ΔA B C K) i j := by
          have hs1_le : s1.val ≤ t.val := Nat.succ_le_of_lt hlt
          have hsub : t.val - (s.val + 1) = t.val - 1 - s.val := by omega
          have hmat : (Ae A C L ^ (t.val - (s.val + 1)) * B) * (-(B⁻¹ * Ax A ΔA B C K)) =
              -(Ae A C L ^ (t.val - 1 - s.val) * Ax A ΔA B C K) := by
            rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc _ B B⁻¹, hBB,
              Matrix.mul_one, hsub]
          simp only [toeplitzFea_apply, toeplitzFxaInv_apply, s1, hs1_le, ↓reduceIte,
            Nat.succ_ne_self, ← Matrix.mul_apply]
          rw [hmat, Matrix.neg_apply]
        have hterm3 : toeplitzFex A ΔA C L N_h (t, i) (s, j) =
            ((Ae A C L) ^ (t.val - 1 - s.val) * ΔA) i j := by
          simp [toeplitzFex_apply, hlt]
        rw [hterm1, hterm2, hterm3, A_x_def]
        have hmat_id : (Ae A C L) ^ (t.val - s.val) +
            -((Ae A C L) ^ (t.val - 1 - s.val) * (A + ΔA + B * K * C)) +
            (Ae A C L) ^ (t.val - 1 - s.val) * ΔA =
            (Ae A C L) ^ (t.val - s.val) -
              (Ae A C L) ^ (t.val - 1 - s.val) * (A + B * K * C) := by
          rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, sub_eq_add_neg]
          abel
        simpa [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply] using
          congrFun (congrFun hmat_id i) j
      · intro u _ hnu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnu
        have hu1 : u.val ≠ s.val := fun h ↦ hnu.1 (Fin.ext h)
        have hu2 : u.val ≠ s.val + 1 := fun h ↦ hnu.2 (Fin.ext h)
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [toeplitzFxaInv_apply, hu1, hu2]

/-- **Exact `ΔA`-cancellation in `κ⁻¹`**: under Section II's observer error transition matrix
`Ae = A - L * C` and invertible `B, C, C_J`, `(kappaMat A ΔA B C C_J K L N_h)⁻¹` is identically
independent of `ΔA`. -/
theorem kappaMat_inv_independent_of_deltaA
    (A ΔA₁ ΔA₂ B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    (kappaMat A ΔA₁ B C C_J K L N_h)⁻¹ = (kappaMat A ΔA₂ B C C_J K L N_h)⁻¹ := by
  rw [kappaMat_inv_eq A ΔA₁ B C C_J K L N_h hB hC hCJ,
    kappaMat_inv_eq A ΔA₂ B C C_J K L N_h hB hC hCJ]
  have hmid :
      toeplitzFea A B C L N_h * toeplitzFxaInv A ΔA₁ B C K N_h + toeplitzFex A ΔA₁ C L N_h =
        toeplitzFea A B C L N_h * toeplitzFxaInv A ΔA₂ B C K N_h +
          toeplitzFex A ΔA₂ C L N_h := by
    ext ⟨t, i⟩ ⟨s, j⟩
    rw [toeplitzFea_mul_toeplitzFxaInv_add_toeplitzFex_eq A ΔA₁ B C K L N_h hB t s i j,
      toeplitzFea_mul_toeplitzFxaInv_add_toeplitzFex_eq A ΔA₂ B C K L N_h hB t s i j]
  rw [hmid]

/-- **Exact `ΔA`-invariance of `impactProxy`**: under Section II's observer error transition matrix
`Ae = A - L * C` and invertible `B, C, C_J`, `impactProxy η A ΔA B C C_J K L N_h` is identically
constant in `ΔA`. -/
theorem impactProxy_independent_of_deltaA (η : ℝ)
    (A ΔA₁ ΔA₂ B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    impactProxy η A ΔA₁ B C C_J K L N_h = impactProxy η A ΔA₂ B C C_J K L N_h := by
  simp only [impactProxy_def,
    kappaMat_inv_independent_of_deltaA A ΔA₁ ΔA₂ B C C_J K L N_h hB hC hCJ]

/-- For invertible `B, C, C_J`, the impact proxy `ΔA ↦ impactProxy η A ΔA B C C_J K L N_h` is
continuous in `ΔA` trivially because it is constant in `ΔA` (`impactProxy_independent_of_deltaA`).
-/
theorem continuous_impactProxy_deltaA (η : ℝ)
    (A B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      impactProxy η A ΔA B C C_J K L N_h := by
  have heq : (fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ impactProxy η A ΔA B C C_J K L N_h) =
      fun _ ↦ impactProxy η A 0 B C C_J K L N_h :=
    funext fun ΔA ↦ impactProxy_independent_of_deltaA η A ΔA 0 B C C_J K L N_h hB hC hCJ
  rw [heq]
  exact continuous_const

/-- For invertible `B, C, C_J`, `ω ↦ impactProxy η sys.A (sys.ΔA ω) ...` is measurable
(trivially, even without measurability of `sys.ΔA`, because it is constant in `ω`). -/
theorem measurable_impactProxy_of_measurable_deltaA [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (_hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j) (η : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Measurable fun ω : Ω ↦
      impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h := by
  have heq : (fun ω : Ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) =
      fun _ ↦ impactProxy η sys.A 0 sys.B sys.C sys.CJ K sys.L N_h :=
    funext fun ω ↦ impactProxy_independent_of_deltaA η sys.A (sys.ΔA ω) 0 sys.B sys.C sys.CJ K
      sys.L N_h (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2
      (isInvertibleCJ_iff.mp hCJ)
  rw [heq]
  exact measurable_const

/-! ### 4. Section II closed-loop `δ`-invariance and refutation of Remark 1 and Theorem 5.2 -/

private lemma controlTrajectory_clA_shift (sys : UncertainPlant n_x Ω)
    (hB : IsUnit sys.B.det) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ₁ δ₂ : Ω)
    (a : ℕ → Fin n_x → ℝ) :
    let x₁ : ℕ → Fin n_x → ℝ :=
      fun k i ↦ Matrix.controlTrajectory (clA sys δ₁ K) (clB sys) 0 a k (Sum.inl i)
    let a' : ℕ → Fin n_x → ℝ :=
      fun k ↦ a k + sys.B⁻¹ *ᵥ ((sys.ΔA δ₁ - sys.ΔA δ₂) *ᵥ x₁ k)
    ∀ k : ℕ,
      Matrix.controlTrajectory (clA sys δ₂ K) (clB sys) 0 a' k =
        Matrix.controlTrajectory (clA sys δ₁ K) (clB sys) 0 a k := by
  intro x₁ a' k
  have hBB : sys.B * sys.B⁻¹ = 1 := self_mul_inv_of_isUnit_det hB
  induction k with
  | zero => simp [Matrix.controlTrajectory_zero]
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, ih]
    set z := Matrix.controlTrajectory (clA sys δ₁ K) (clB sys) 0 a k
    have hz_eq : z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) := by
      ext (i | i) <;> rfl
    have hshift : sys.B *ᵥ a' k = sys.B *ᵥ a k + (sys.ΔA δ₁ - sys.ΔA δ₂) *ᵥ x₁ k := by
      dsimp [a']
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
    rw [hz_eq, clA_def, clA_def, clB_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, hshift]
    ext (i | i)
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Matrix.zero_mulVec, add_zero,
        plantMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        x₁, z]
      ring
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, x₁, z]
      ring

/-- **Fundamental `δ`-invariance of Section II's primal OOG**: under Section II's closed-loop
dynamics (`clA`, `clB`, `clCp`, `clCr`) and invertible `B` (`IsUnit sys.B.det`, without requiring
invertibility of `C` or `C_J`), `oogPrimal sys N_h ε_r K δ` is identically independent of `δ : Ω`.
An adversary knowing `ΔA` shifts `a'[k] = a[k] + B⁻¹ *ᵥ ((ΔA δ₁ - ΔA δ₂) *ᵥ x_p[k])` to
reproduce the exact same `(x_p, e, y_p, y_r)` trajectory at `δ₂` as `a` does at `δ₁`. -/
theorem oogPrimal_independent_of_delta (sys : UncertainPlant n_x Ω)
    (hB : IsUnit sys.B.det) (N_h : ℕ) (ε_r : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ₁ δ₂ : Ω) :
    oogPrimal sys N_h ε_r K δ₁ = oogPrimal sys N_h ε_r K δ₂ := by
  have hsub : ∀ d₁ d₂ : Ω,
      { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
        horizonEnergy N_h (clResidueOut sys K d₁ a) ≤ ε_r ∧
          val = horizonEnergy N_h (clPerfOut sys K d₁ a) } ⊆
      { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
        horizonEnergy N_h (clResidueOut sys K d₂ a) ≤ ε_r ∧
          val = horizonEnergy N_h (clPerfOut sys K d₂ a) } := by
    intro d₁ d₂ val ⟨a, ha_res, hval⟩
    let x₁ : ℕ → Fin n_x → ℝ :=
      fun k i ↦ Matrix.controlTrajectory (clA sys d₁ K) (clB sys) 0 a k (Sum.inl i)
    let a' : ℕ → Fin n_x → ℝ :=
      fun k ↦ a k + sys.B⁻¹ *ᵥ ((sys.ΔA d₁ - sys.ΔA d₂) *ᵥ x₁ k)
    have htraj : ∀ k : ℕ,
        Matrix.controlTrajectory (clA sys d₂ K) (clB sys) 0 a' k =
          Matrix.controlTrajectory (clA sys d₁ K) (clB sys) 0 a k :=
      controlTrajectory_clA_shift sys hB K d₁ d₂ a
    have hperf : clPerfOut sys K d₂ a' = clPerfOut sys K d₁ a := by
      ext k i; rw [clPerfOut_def, clPerfOut_def, htraj k]
    have hres : clResidueOut sys K d₂ a' = clResidueOut sys K d₁ a := by
      ext k i; rw [clResidueOut_def, clResidueOut_def, htraj k]
    exact ⟨a', hres ▸ ha_res, hval.trans (congrArg (horizonEnergy N_h) hperf.symm)⟩
  rw [oogPrimal_def, oogPrimal_def,
    Set.Subset.antisymm (hsub δ₁ δ₂) (hsub δ₂ δ₁)]

/-- **Refutation of Remark 1 (`5_design_problem.tex` lines 76–78)**: for every `UncertainPlant` with
invertible `B, C, C_J` and every probability measure `P` on `Ω`, `ω ↦ impactProxy ...` is constant,
so its pushforward under `P` is a Dirac point mass and never satisfies Remark 1's no-point-mass
assumption `NullSingletonClass` for any controller `K`. -/
theorem remark_1_impactProxy_has_atom [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (η : ℝ) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    ¬ MeasureTheory.NullSingletonClass
      (P.map (fun ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h)) := by
  intro hno
  let c : ℝ := impactProxy η sys.A 0 sys.B sys.C sys.CJ K sys.L N_h
  have heq : (fun ω : Ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) =
      fun _ ↦ c :=
    funext fun ω ↦ impactProxy_independent_of_deltaA η sys.A (sys.ΔA ω) 0 sys.B sys.C sys.CJ K
      sys.L N_h (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2
      (isInvertibleCJ_iff.mp hCJ)
  have hzero : (P.map (fun _ : Ω ↦ c)) {c} = 0 := by
    rw [← heq]
    exact MeasureTheory.measure_singleton c
  rw [MeasureTheory.Measure.map_const, MeasureTheory.measure_univ, one_smul,
    MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton c)] at hzero
  exact one_ne_zero hzero

/-- **Refutation of Ramponi–Campi condition `(b)` (`proof.tex` lines 64, 72) on `UncertainPlant`
and `impactProxy`**: for every `UncertainPlant` with invertible `B, C, C_J` and every probability
measure `P` on `Ω`, every `(d + 2)`-sample tuple ties simultaneously at every controller `K`,
falsifying `ChanceConstrained.HasNoSimultaneousSampleTie` for every `d : ℕ`. -/
theorem not_hasNoSimultaneousSampleTie_impactProxy [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (η : ℝ) (N_h d : ℕ) :
    ¬ ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ
      (fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) d := by
  intro htie
  rw [ChanceConstrained.hasNoSimultaneousSampleTie_iff, MeasureTheory.ae_iff] at htie
  let c : ℝ := impactProxy η sys.A 0 sys.B sys.C sys.CJ 0 sys.L N_h
  have huniv : { D' : Fin (d + 2) → Ω |
      ¬ ¬ ∃ K ∈ (Set.univ : Set (Matrix (Fin n_x) (Fin n_x) ℝ)), ∃ l : ℝ,
        ∀ i : Fin (d + 2),
          impactProxy η sys.A (sys.ΔA (D' i)) sys.B sys.C sys.CJ K sys.L N_h = l } =
      Set.univ := by
    ext D'
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_univ, true_and, iff_true]
    refine ⟨0, c, fun i ↦ ?_⟩
    exact impactProxy_independent_of_deltaA η sys.A (sys.ΔA (D' i)) 0 sys.B sys.C sys.CJ 0 sys.L
      N_h (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2
      (isInvertibleCJ_iff.mp hCJ)
  rw [huniv, MeasureTheory.measure_univ] at htie
  exact one_ne_zero htie

/-- For every `UncertainPlant` with invertible `B, C, C_J`, every probability measure `P` on `Ω`,
and every `1 ≤ m`, `m + n_x ^ 2 ≤ N`, the out-of-sample `probOfShortfall` at `K_N^*` is
identically `1` for every sample tuple `D : Fin N → Ω`. -/
theorem refutation_theorem_5_2_impactProxy_prob_shortfall_eq_one [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (N_h : ℕ) (η : ℝ) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N)
    (D : Fin N → Ω) :
    (let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h
    probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
      (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) = 1) := by
  intro qBar
  let Kstar := ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D
  let c : ℝ := impactProxy η sys.A 0 sys.B sys.C sys.CJ Kstar sys.L N_h
  have hconst : ∀ ω : Ω, qBar Kstar ω = c := fun ω ↦
    impactProxy_independent_of_deltaA η sys.A (sys.ΔA ω) 0 sys.B sys.C sys.CJ Kstar sys.L N_h
      (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2 (isInvertibleCJ_iff.mp hCJ)
  have hfun : (fun i : Fin N ↦ qBar Kstar (D i)) = fun _ ↦ c := funext fun i ↦ hconst (D i)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i : Fin N ↦ qBar Kstar (D i))
  have hthresh : TauCeti.decSort (fun i : Fin N ↦ qBar Kstar (D i))
      ⟨m + n_x ^ 2 - 1, by omega⟩ = c := by
    rw [hσ]; exact hconst (D (σ ⟨m + n_x ^ 2 - 1, by omega⟩))
  rw [probOfShortfall_apply, hthresh]
  have huniv : { ω : Ω | c ≤ qBar Kstar ω } = Set.univ := by
    ext ω; simp [hconst ω]
  rw [huniv, MeasureTheory.probReal_univ]

/-- **Refutation of Theorem 5.2 (`4_Empirical_risk.tex` lines 35–41) on `UncertainPlant`
and `impactProxy`**: for every `UncertainPlant` with invertible `B, C, C_J`, every probability
measure `P` on `Ω`, and every `1 ≤ m`, `m + n_x ^ 2 ≤ N`, the out-of-sample `probOfShortfall` at
`K_N^*` is identically `1` and therefore does **not** have `Beta(m + n_x^2, N + 1 - m - n_x^2)`
law under `P^N`. -/
theorem refutation_theorem_5_2_impactProxy_not_hasLaw_beta [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (N_h : ℕ) (η : ℝ) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N) :
    (let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h
    ¬ ProbabilityTheory.HasLaw
      (fun D : Fin N → Ω ↦
        probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D))
      (ProbabilityTheory.betaMeasure ((m + n_x ^ 2 : ℕ) : ℝ) ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ))
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ P)) := by
  intro qBar hlaw
  have hprob_half :
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
        { D : Fin N → Ω |
          probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
            (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ (1 / 2 : ℝ) } =
        (ProbabilityTheory.betaMeasure ((m + n_x ^ 2 : ℕ) : ℝ)
          ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ)).real (Set.Iic (1 / 2 : ℝ)) :=
    hlaw.measureReal_eq (p := fun u : ℝ ↦ u ≤ 1 / 2) measurableSet_Iic
  have hempty :
      { D : Fin N → Ω |
        probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ (1 / 2 : ℝ) } = ∅ := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [refutation_theorem_5_2_impactProxy_prob_shortfall_eq_one sys P hBC hCJ N_h η hm1 hN D]
    norm_num
  have hlhs :
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
        { D : Fin N → Ω |
          probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
            (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ (1 / 2 : ℝ) } = 0 := by
    rw [hempty, MeasureTheory.measureReal_empty]
  have ha : (0 : ℝ) < ((m + n_x ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : (0 : ℝ) < ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrhs :
      0 < (ProbabilityTheory.betaMeasure ((m + n_x ^ 2 : ℕ) : ℝ)
        ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ)).real (Set.Iic (1 / 2 : ℝ)) := by
    rw [TauCeti.Probability.measureReal_Iic_betaMeasure ha hb,
      TauCeti.regularizedIncompleteBeta_pos_iff ha hb]
    norm_num
  linarith [hlhs.symm.trans hprob_half]

/-- **Refutation of Theorem 5.2's Beta integral certificate (`4_Empirical_risk.tex`
lines 35–41)**: for every `UncertainPlant` with invertible `B, C, C_J`, every probability measure
`P` on `Ω`, every `1 ≤ m`, `m + n_x ^ 2 ≤ N`, and every `ε ∈ (0, 1)`, the actual `P^N`-probability
`P^N { PS(K_N^*) ≤ ε }` is `0`, strictly smaller than the positive Beta Euler Gamma integral. -/
theorem refutation_theorem_5_2_impactProxy_prob_shortfall_le_lt_integral [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (N_h : ℕ) (η : ℝ) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h
    (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ω |
        probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } = 0 ∧
      0 < ∫ p in (0 : ℝ)..ε,
        (Real.Gamma ((N + 1 : ℕ) : ℝ) /
          (Real.Gamma ((m + n_x ^ 2 : ℕ) : ℝ) *
            Real.Gamma ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ))) *
          p ^ (m + n_x ^ 2 - 1) * (1 - p) ^ (N - m - n_x ^ 2)) := by
  intro qBar
  refine ⟨?_, ?_⟩
  · have hempty :
        { D : Fin N → Ω |
          probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
            (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } = ∅ := by
      ext D
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [refutation_theorem_5_2_impactProxy_prob_shortfall_eq_one sys P hBC hCJ N_h η hm1 hN D]
      linarith
    rw [hempty, MeasureTheory.measureReal_empty]
  · rw [← betaConfidence_eq_integral (by omega) hN hε0.le hε1.le, betaConfidence_apply]
    have ha : (0 : ℝ) < ((m + n_x ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : (0 : ℝ) < ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [TauCeti.Probability.cdf_betaMeasure_eq ha hb ε,
      TauCeti.regularizedIncompleteBeta_pos_iff ha hb]
    exact hε0

end EndToEndBridge

/-! ### 5. Section IV literal observer-error proxy (`A_{e,j} = A + ΔA - L C`) and Theorem 5.2 -/

section Sec4LiteralProxy

variable {n_x : ℕ} {Ω : Type*}

/-- Explicit formula for `(kappaMatSec4 A ΔA B C C_J K L N_h)⁻¹`. -/
theorem kappaMatSec4_inv_eq (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    (kappaMatSec4 A ΔA B C C_J K L N_h)⁻¹ =
      (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
        (toeplitzFea (A + ΔA) B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
          toeplitzFex (A + ΔA) ΔA C L N_h) *
        ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) := by
  have hFr : IsUnit (toeplitzFrSec4 A ΔA B C K L N_h).det :=
    isUnit_det_toeplitzFrSec4 A ΔA B C K L N_h hB hC
  have hFp : IsUnit (toeplitzFp A ΔA B C C_J K N_h).det :=
    isUnit_det_toeplitzFp A ΔA B C C_J K N_h hB hCJ
  have hκ : IsUnit (kappaMatSec4 A ΔA B C C_J K L N_h).det := by
    rw [kappaMatSec4_def, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hFp.mul hFr.inv
  let _ : Invertible (kappaMatSec4 A ΔA B C C_J K L N_h) := Matrix.invertibleOfIsUnitDet _ hκ
  refine Matrix.inv_eq_right_inv ?_
  have hCJ_inv : ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J) *
      ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, mul_one, self_mul_inv_of_isUnit_det hCJ,
      Matrix.one_kronecker_one]
  have hFxa_inv : toeplitzFxa A ΔA B C K N_h * toeplitzFxaInv A ΔA B C K N_h = 1 :=
    toeplitzFxa_mul_toeplitzFxaInv A ΔA B C K N_h hB
  calc kappaMatSec4 A ΔA B C C_J K L N_h *
        ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
          (toeplitzFea (A + ΔA) B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
            toeplitzFex (A + ΔA) ΔA C L N_h) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹))
      = toeplitzFp A ΔA B C C_J K N_h *
          ((toeplitzFrSec4 A ΔA B C K L N_h)⁻¹ * ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
            (toeplitzFea (A + ΔA) B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
              toeplitzFex (A + ΔA) ΔA C L N_h))) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) := by
        rw [kappaMatSec4_def]; simp only [Matrix.mul_assoc]
    _ = toeplitzFp A ΔA B C C_J K N_h *
          ((toeplitzFrSec4 A ΔA B C K L N_h)⁻¹ *
            (toeplitzFrSec4 A ΔA B C K L N_h * toeplitzFxaInv A ΔA B C K N_h)) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) := by
        congr 2
        rw [toeplitzFrSec4_def, Matrix.mul_assoc ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C),
          Matrix.add_mul, Matrix.mul_assoc (toeplitzFex _ _ _ _ _), hFxa_inv, Matrix.mul_one]
    _ = ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J) *
          (toeplitzFxa A ΔA B C K N_h * toeplitzFxaInv A ΔA B C K N_h) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) := by
        rw [← Matrix.mul_assoc (toeplitzFrSec4 A ΔA B C K L N_h)⁻¹,
          Matrix.nonsing_inv_mul _ hFr, Matrix.one_mul, toeplitzFp_def]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hFxa_inv, Matrix.mul_one, hCJ_inv]

/-- Affineness of `K ↦ (kappaMatSec4 A ΔA B C C_J K L N_h)⁻¹`. -/
theorem kappaMatSec4_inv_affine (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    (kappaMatSec4 A ΔA B C C_J K L N_h)⁻¹ =
      (kappaMatSec4 A ΔA B C C_J 0 L N_h)⁻¹ +
        kappaMatInvLinear (A + ΔA) B C C_J L N_h K := by
  rw [kappaMatSec4_inv_eq A ΔA B C C_J K L N_h hB hC hCJ,
    kappaMatSec4_inv_eq A ΔA B C C_J 0 L N_h hB hC hCJ,
    toeplitzFxaInv_eq_add_linear]
  simp only [kappaMatInvLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, Matrix.add_mul]
  abel

/-- The Ky Fan `(n_x * N_h - 1)`-sum of `(kappaMatSec4 ...)⁻¹` is convex in `K`. -/
theorem kyFanSum_kappaMatSec4_inv_convexOn
    (A ΔA B C C_J L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    ConvexOn ℝ Set.univ
      (fun K ↦ (Matrix.toEuclideanLin (kappaMatSec4 A ΔA B C C_J K L N_h)⁻¹).kyFanSum
        (n_x * N_h - 1)) := by
  have heq : (fun K ↦ (Matrix.toEuclideanLin (kappaMatSec4 A ΔA B C C_J K L N_h)⁻¹).kyFanSum
      (n_x * N_h - 1)) =
      fun K ↦ (Matrix.toEuclideanLin
        ((kappaMatSec4 A ΔA B C C_J 0 L N_h)⁻¹ +
          kappaMatInvLinear (A + ΔA) B C C_J L N_h K)).kyFanSum (n_x * N_h - 1) :=
    funext fun K ↦ by rw [kappaMatSec4_inv_affine A ΔA B C C_J K L N_h hB hC hCJ]
  rw [heq]
  exact convexOn_comp_affine (kyFanSum_toEuclideanLin_convexOn (n_x * N_h - 1))
    (kappaMatSec4 A ΔA B C C_J 0 L N_h)⁻¹ (kappaMatInvLinear (A + ΔA) B C C_J L N_h)

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 4.2 (Section IV literal observer-error proxy)**: for invertible `B, C, C_J`,
`K ↦ impactProxySec4 η A ΔA B C C_J K L N_h` is `(2 * η)`-strongly convex on `Set.univ`. -/
theorem impactProxySec4_strongConvexOn (η : ℝ)
    (A ΔA B C C_J L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    StrongConvexOn Set.univ (2 * η)
      (fun K ↦ impactProxySec4 η A ΔA B C C_J K L N_h) := by
  have h1 := frobenius_norm_sq_strongConvexOn (n_x := n_x) η
  have h2 := kyFanSum_kappaMatSec4_inv_convexOn A ΔA B C C_J L N_h hB hC hCJ
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  have h1' := h1.2 (Set.mem_univ K₁) (Set.mem_univ K₂) ha hb hab
  have h2' := h2.2 (Set.mem_univ K₁) (Set.mem_univ K₂) ha hb hab
  simp only [impactProxySec4_def, smul_eq_mul] at h1' h2' ⊢
  linarith

private lemma continuous_kyFanSum_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous fun M : Matrix ι ι ℝ ↦ (Matrix.toEuclideanLin M).kyFanSum k := by
  have hconv : ConvexOn ℝ (Set.univ : Set (ι → ι → ℝ))
      (fun f ↦ (Matrix.toEuclideanLin (Matrix.of f)).kyFanSum k) :=
    kyFanSum_toEuclideanLin_convexOn k
  exact hconv.locallyLipschitz.continuous

/-- For invertible `B, C, C_J`, `ΔA ↦ impactProxySec4 η A ΔA B C C_J K L N_h` is continuous in
`ΔA`. -/
theorem continuous_impactProxySec4_deltaA (η : ℝ)
    (A B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      impactProxySec4 η A ΔA B C C_J K L N_h := by
  have heq : (fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ impactProxySec4 η A ΔA B C C_J K L N_h) =
      fun ΔA ↦ η * (Matrix.frobeniusNormedAddCommGroup.norm K) ^ 2 +
        (Matrix.toEuclideanLin
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
            (toeplitzFea (A + ΔA) B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
              toeplitzFex (A + ΔA) ΔA C L N_h) *
            ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹))).kyFanSum (n_x * N_h - 1) := by
    funext ΔA
    rw [impactProxySec4_def, kappaMatSec4_inv_eq A ΔA B C C_J K L N_h hB hC hCJ]
  rw [heq]
  have hAe : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ Ae (A + ΔA) C L := by
    simp_rw [A_e_def]
    exact (continuous_const.add continuous_id).sub continuous_const
  have hAx : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ Ax A ΔA B C K := by
    simp_rw [A_x_def]
    exact (continuous_const.add continuous_id).add continuous_const
  have hFea : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      toeplitzFea (A + ΔA) B C L N_h := by
    refine continuous_matrix fun p q ↦ ?_
    simp_rw [show ∀ ΔA : Matrix (Fin n_x) (Fin n_x) ℝ,
        toeplitzFea (A + ΔA) B C L N_h p q =
          if q.1.val ≤ p.1.val then ((Ae (A + ΔA) C L) ^ (p.1.val - q.1.val) * B) p.2 q.2
          else 0
      from fun ΔA ↦ toeplitzFea_apply (A + ΔA) B C L N_h p.1 q.1 p.2 q.2]
    split_ifs
    · exact ((hAe.pow (p.1.val - q.1.val)).matrix_mul continuous_const).matrix_elem p.2 q.2
    · exact continuous_const
  have hFxaInv : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      toeplitzFxaInv A ΔA B C K N_h := by
    refine continuous_matrix fun p q ↦ ?_
    simp_rw [show ∀ ΔA : Matrix (Fin n_x) (Fin n_x) ℝ,
        toeplitzFxaInv A ΔA B C K N_h p q =
          if p.1.val = q.1.val then B⁻¹ p.2 q.2
          else if p.1.val = q.1.val + 1 then (-(B⁻¹ * Ax A ΔA B C K)) p.2 q.2
          else 0
      from fun ΔA ↦ toeplitzFxaInv_apply A ΔA B C K N_h p.1 q.1 p.2 q.2]
    split_ifs
    · exact continuous_const
    · exact ((continuous_const.matrix_mul hAx).neg).matrix_elem p.2 q.2
    · exact continuous_const
  have hFex : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      toeplitzFex (A + ΔA) ΔA C L N_h := by
    refine continuous_matrix fun p q ↦ ?_
    simp_rw [show ∀ ΔA : Matrix (Fin n_x) (Fin n_x) ℝ,
        toeplitzFex (A + ΔA) ΔA C L N_h p q =
          if q.1.val < p.1.val then ((Ae (A + ΔA) C L) ^ (p.1.val - 1 - q.1.val) * ΔA) p.2 q.2
          else 0
      from fun ΔA ↦ toeplitzFex_apply (A + ΔA) ΔA C L N_h p.1 q.1 p.2 q.2]
    split_ifs
    · exact ((hAe.pow (p.1.val - 1 - q.1.val)).matrix_mul continuous_id).matrix_elem p.2 q.2
    · exact continuous_const
  have hκInv : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
        (toeplitzFea (A + ΔA) B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
          toeplitzFex (A + ΔA) ΔA C L N_h) *
        ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) :=
    (continuous_const.matrix_mul ((hFea.matrix_mul hFxaInv).add hFex)).matrix_mul continuous_const
  exact continuous_const.add ((continuous_kyFanSum_toEuclideanLin (n_x * N_h - 1)).comp hκInv)

/-- If every entry `ω ↦ sys.ΔA ω i j` is measurable and `B, C, C_J` are invertible, then
`ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) ...` is measurable. -/
theorem measurable_impactProxySec4_of_measurable_deltaA [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j) (η : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Measurable fun ω : Ω ↦
      impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h := by
  have hcont_pi : Continuous fun f : Fin n_x → Fin n_x → ℝ ↦
      impactProxySec4 η sys.A (Matrix.of f) sys.B sys.C sys.CJ K sys.L N_h :=
    continuous_impactProxySec4_deltaA η sys.A sys.B sys.C sys.CJ K sys.L N_h
      (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2 (isInvertibleCJ_iff.mp hCJ)
  have hmeas_pi : Measurable fun ω : Ω ↦ fun i j : Fin n_x ↦ sys.ΔA ω i j :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hΔA i j
  exact hcont_pi.measurable.comp hmeas_pi

/-- **Theorem 5.2 (`4_Empirical_risk.tex` lines 35–41, Beta law form on Section IV's literal
`impactProxySec4` with `A_{e,j} = A + ΔA - L C`)**: for an `UncertainPlant` with invertible
`B, C, C_J`, entrywise-measurable uncertainty `sys.ΔA`, positive regularization `0 < η`, design
dimension `d = n_x ^ 2`, `1 ≤ m`, and `m + n_x ^ 2 ≤ N`, assuming `impactProxySec4` is atomless
for each `K` and satisfies `ChanceConstrained.HasNoSimultaneousSampleTie` on `(n_x ^ 2 + 2)`-tuples
(jointly non-vacuous as witnessed in `secIV_impactProxy_joint_nonvacuity`), the out-of-sample
Probability of Shortfall at `K_N^*` has exact `Beta(m + n_x^2, N + 1 - m - n_x^2)` law. (Under
Section II's true `Ae = A - L C`, `impactProxy` is constant in `ΔA` and Theorem 5.2 is refuted by
`refutation_theorem_5_2_impactProxy_not_hasLaw_beta`.) -/
theorem theorem_5_1_impactProxy_hasLaw_beta [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j)
    (N_h : ℕ) {η : ℝ} (hη : 0 < η) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N)
    (hq_noAtoms : ∀ K : Matrix (Fin n_x) (Fin n_x) ℝ,
      MeasureTheory.NullSingletonClass
        (P.map (fun ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h)))
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ
      (fun K ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) (n_x ^ 2)) :
    let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h
    ProbabilityTheory.HasLaw
      (fun D : Fin N → Ω ↦
        probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D))
      (ProbabilityTheory.betaMeasure ((m + n_x ^ 2 : ℕ) : ℝ) ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ))
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ P) := by
  open scoped Matrix.Norms.Frobenius in
  exact theorem_5_1_strongConvex_hasLaw_beta P (by positivity : 0 < 2 * η)
    (fun ω ↦ impactProxySec4_strongConvexOn η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ sys.L N_h
      (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2 (isInvertibleCJ_iff.mp hCJ))
    (fun K ↦ measurable_impactProxySec4_of_measurable_deltaA sys hBC hCJ hΔA η K N_h)
    hq_noAtoms hm1 hN htie

/-- **Theorem 5.2 (`4_Empirical_risk.tex` lines 35–41, Euler Gamma integral form on Section IV's
literal `impactProxySec4`)**: for `ε ∈ [0, 1]`, the `P^N`-probability that the out-of-sample
Probability of Shortfall `PS(K_N^*)` is at most `ε` equals the `Beta(m + n_x^2, N + 1 - m - n_x^2)`
Euler Gamma integral (`4_Empirical_risk.tex` lines 35–41). -/
theorem theorem_5_1_impactProxy_prob_shortfall_le [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j)
    (N_h : ℕ) {η : ℝ} (hη : 0 < η) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N)
    (hq_noAtoms : ∀ K : Matrix (Fin n_x) (Fin n_x) ℝ,
      MeasureTheory.NullSingletonClass
        (P.map (fun ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h)))
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ
      (fun K ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) (n_x ^ 2))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h
    (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ω |
        probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } =
      ∫ p in (0 : ℝ)..ε,
        (Real.Gamma ((N + 1 : ℕ) : ℝ) /
          (Real.Gamma ((m + n_x ^ 2 : ℕ) : ℝ) *
            Real.Gamma ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ))) *
          p ^ (m + n_x ^ 2 - 1) * (1 - p) ^ (N - m - n_x ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  exact theorem_5_1_strongConvex_prob_shortfall_le_eq_integral P (by positivity : 0 < 2 * η)
    (fun ω ↦ impactProxySec4_strongConvexOn η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ sys.L N_h
      (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2 (isInvertibleCJ_iff.mp hCJ))
    (fun K ↦ measurable_impactProxySec4_of_measurable_deltaA sys hBC hCJ hΔA η K N_h)
    hq_noAtoms hm1 hN htie hε0 hε1

/-- **Theorem 5.2 (`4_Empirical_risk.tex` lines 35–41, binomial upper-tail form on Section IV's
literal `impactProxySec4`)**: for `ε : unitInterval`, `P^N { PS(K_N^*) ≤ ε }` equals the binomial
upper-tail sum over `k ∈ [m + n_x^2, N]`. -/
theorem theorem_5_1_impactProxy_prob_shortfall_le_eq_binomial_tail [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j)
    (N_h : ℕ) {η : ℝ} (hη : 0 < η) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N)
    (hq_noAtoms : ∀ K : Matrix (Fin n_x) (Fin n_x) ℝ,
      MeasureTheory.NullSingletonClass
        (P.map (fun ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h)))
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ
      (fun K ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) (n_x ^ 2))
    (ε : unitInterval) :
    let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h
    (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ω |
        probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ (ε : ℝ) } =
      ∑ k ∈ Finset.Icc (m + n_x ^ 2) N,
        (N.choose k : ℝ) * (ε : ℝ) ^ k * (1 - (ε : ℝ)) ^ (N - k) := by
  open scoped Matrix.Norms.Frobenius in
  have hq_strong : ∀ ω : Ω, StrongConvexOn Set.univ (2 * η)
      (fun K ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) :=
    fun ω ↦ impactProxySec4_strongConvexOn η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ sys.L N_h
      (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2 (isInvertibleCJ_iff.mp hCJ)
  have hq_conv : ∀ ω : Ω, ConvexOn ℝ Set.univ
      (fun K ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) := fun ω ↦
    (hq_strong ω).convexOn (fun r ↦ mul_nonneg (div_nonneg (by positivity) zero_le_two)
      (sq_nonneg r))
  have hq_cont : ∀ ω : Ω, Continuous
      (fun K ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) := fun ω ↦
    (hq_conv ω).locallyLipschitz.continuous
  have huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(MeasureTheory.Measure.pi fun _ : Fin k ↦ P),
      ∃ K_star, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ
        (fun K ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h)
          m D' K_star :=
    fun k hk ↦ Filter.Eventually.of_forall fun D' ↦
      exists_isEmpiricalCVaRUniqueMinimizer_of_strongConvexOn hm1 hk (by positivity)
        (fun K ω ↦ impactProxySec4 η sys.A (sys.ΔA ω) sys.B sys.C sys.CJ K sys.L N_h) D'
        (fun i ↦ hq_strong (D' i))
  exact appendix_thm_A1_prob_shortfall_le_eq_binomial_tail P hq_conv hq_cont
    (fun K ↦ measurable_impactProxySec4_of_measurable_deltaA sys hBC hCJ hΔA η K N_h)
    hq_noAtoms hm1 hN huniq htie ε

end Sec4LiteralProxy

end Papers.arxiv_2203_00055
