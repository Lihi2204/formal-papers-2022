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
  block-bidiagonal inverse of $F_{xa}(K, \delta)$ (`\eqref{kinverse}`).
* `kappaMat_inv_eq`, `kappaMat_inv_affine`: affine representation
  $\kappa^{-1}(K) = \kappa^{-1}(0) + \mathcal{L}(K)$ in the feedback gain $K$.
* `kyFanSum_toEuclideanLin_convexOn`, `frobenius_norm_sq_strongConvexOn`,
  `impactProxy_strongConvexOn`, `impactProxy_strictConvexOn`, `impactProxy_convexOn`:
  $(2\eta)$-strong convexity of the impact proxy $\bar{q}(K, \delta)$ (Theorem 4.2, ).
* `detOOGPrimal_eq_stackedOOG`, `detOOGPrimal_le_impactProxy_bound`,
  `existsUnique_epigraph_minimizer_impactProxy`, `finrank_controllerGain`,
  `continuous_impactProxy_deltaA`, `measurable_impactProxy_of_measurable_deltaA`,
  `theorem_5_1_impactProxy_hasLaw_beta`, `theorem_5_1_impactProxy_prob_shortfall_le`,
  `theorem_5_1_impactProxy_prob_shortfall_le_eq_binomial_tail`: end-to-end bounds on deterministic
  primal OOG, unique existence of $K_N^*$, measurability in $\Delta A(\delta)$, and Theorem 5.1
  instantiated on `UncertainPlant` and `impactProxy`.

## Source correspondence

* `5_design_problem.tex` (lines 60–75): Theorem 4.2
  and relaxed convex design problem `\eqref{problem_2}`.
* `4_Empirical_risk.tex` (lines 7–44): $d = n_x^2$ and Theorem 5.1 instantiated on `impactProxy`.
* `proof.tex` (lines 39–73): block-bidiagonal inverse
  `\eqref{kinverse}`, affineness of $\kappa^{-1}$, proof of Theorem 4.2, and proof of Theorem 5.1
  via Appendix Theorem A.1.

## Formalization Notes

See `README.md#formalization-notes` items 1, 2, 4, and 5 for the repaired Lemma 4.1 bound
(`detOOGPrimal_le_impactProxy_bound`), the Section II vs Section IV observer error matrix
comparison (`detOOGPrimal_eq_stackedOOG`), and the retained `(d + 2)`-tuple non-tie hypothesis
in `theorem_5_1_impactProxy_hasLaw_beta` / `theorem_5_1_impactProxy_prob_shortfall_le`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2203_00055

/-! ### 1. Block-bidiagonal inverse of `toeplitzFxa` and formula for `κ⁻¹` -/

section BlockBidiagonalInverse

variable {n_x : ℕ}

/-- Explicit block lower-bidiagonal inverse of `toeplitzFxa A ΔA B C K N_h` (`\eqref{kinverse}`). -/
def toeplitzFxaInv (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if t.val = s.val then B⁻¹ i j
    else if t.val = s.val + 1 then (-(B⁻¹ * A_x A ΔA B C K)) i j
    else 0

/-- Entrywise formula for `toeplitzFxaInv`. -/
@[simp, grind =]
theorem toeplitzFxaInv_apply (A ΔA B C K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (t s : Fin N_h) (i j : Fin n_x) :
    toeplitzFxaInv A ΔA B C K N_h (t, i) (s, j) =
      if t.val = s.val then B⁻¹ i j
      else if t.val = s.val + 1 then (-(B⁻¹ * A_x A ΔA B C K)) i j
      else 0 := rfl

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
  set Ax := A_x A ΔA B C K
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
            (Ax ^ (t.val - s.val)) i j := by
          have hmat : (Ax ^ (t.val - s.val) * B) * B⁻¹ = Ax ^ (t.val - s.val) := by
            rw [Matrix.mul_assoc, hBB, Matrix.mul_one]
          simp [toeplitzFxa_apply, toeplitzFxaInv_apply, hlt.le, Ax, ← Matrix.mul_apply, hmat]
        have hterm2 : ∑ k : Fin n_x,
            toeplitzFxa A ΔA B C K N_h (t, i) (s1, k) *
              toeplitzFxaInv A ΔA B C K N_h (s1, k) (s, j) =
            -(Ax ^ (t.val - s.val)) i j := by
          have hs1_le : s1.val ≤ t.val := Nat.succ_le_of_lt hlt
          have hpow : Ax ^ (t.val - (s.val + 1)) * Ax = Ax ^ (t.val - s.val) := by
            rw [← pow_succ, show t.val - (s.val + 1) + 1 = t.val - s.val by omega]
          have hmat : (Ax ^ (t.val - (s.val + 1)) * B) * (-(B⁻¹ * Ax)) =
              -(Ax ^ (t.val - s.val)) := by
            rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc _ B B⁻¹, hBB,
              Matrix.mul_one, hpow]
          simp only [toeplitzFxa_apply, toeplitzFxaInv_apply, s1, hs1_le, ↓reduceIte,
            Nat.succ_ne_self, ← Matrix.mul_apply, Ax]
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
        (toeplitzFea A ΔA B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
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
          (toeplitzFea A ΔA B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
            toeplitzFex A ΔA C L N_h) *
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹))
      = toeplitzFp A ΔA B C C_J K N_h *
          ((toeplitzFr A ΔA B C K L N_h)⁻¹ * ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
            (toeplitzFea A ΔA B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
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
def kappaMatInvLinear (A ΔA B C C_J L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Matrix (Fin n_x) (Fin n_x) ℝ →ₗ[ℝ]
      Matrix (Fin N_h × Fin n_x) (Fin N_h × Fin n_x) ℝ where
  toFun K :=
    (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
      (toeplitzFea A ΔA B C L N_h * toeplitzFxaInvLinear B C N_h K) *
      ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹)
  map_add' K₁ K₂ := by
    rw [map_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r K := by
    simp only [map_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- Affineness of `K ↦ (kappaMat A ΔA B C C_J K L N_h)⁻¹`:
`κ⁻¹(K) = κ⁻¹(0) + kappaMatInvLinear A ΔA B C C_J L N_h K`. -/
theorem kappaMat_inv_affine (A ΔA B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    (kappaMat A ΔA B C C_J K L N_h)⁻¹ =
      (kappaMat A ΔA B C C_J 0 L N_h)⁻¹ + kappaMatInvLinear A ΔA B C C_J L N_h K := by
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
        ((kappaMat A ΔA B C C_J 0 L N_h)⁻¹ + kappaMatInvLinear A ΔA B C C_J L N_h K)).kyFanSum
          (n_x * N_h - 1) :=
    funext fun K ↦ by rw [kappaMat_inv_affine A ΔA B C C_J K L N_h hB hC hCJ]
  rw [heq]
  exact convexOn_comp_affine (kyFanSum_toEuclideanLin_convexOn (n_x * N_h - 1))
    (kappaMat A ΔA B C C_J 0 L N_h)⁻¹ (kappaMatInvLinear A ΔA B C C_J L N_h)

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

private theorem clTraj_zero_eq_rollout_at_zero (sys : UncertainPlant n_x Ω)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) (a_vec : Fin N_h × Fin n_x → ℝ) :
    let a : ℕ → Fin n_x → ℝ := fun k i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0
    ∀ k : ℕ,
      Matrix.controlTrajectory (clA sys sys.zeroΩ K) (clB sys) 0 a k =
        Sum.elim (rolloutXp sys.A 0 sys.B sys.C K a_vec k)
          (rolloutErr sys.A 0 sys.B sys.C K sys.L a_vec k) := by
  intro a k
  induction k with
  | zero =>
    ext (i | i) <;> rfl
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ih, clA_def, clB_def, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec, rolloutXp_succ, rolloutErr_succ]
    ext (i | i)
    · simp [A_x_def, plantMatrix_zero sys, sys.ΔA_zero, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        add_assoc, a]
    · simp [A_e_def, sys.ΔA_zero, a]

/-- At nominal uncertainty `sys.zeroΩ`, the closed-loop primal OOG `detOOGPrimal` equals the
Toeplitz `stackedOOG`. -/
theorem detOOGPrimal_eq_stackedOOG (sys : UncertainPlant n_x Ω) (N_h : ℕ) (ε_r : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) :
    detOOGPrimal sys N_h ε_r K =
      stackedOOG (toeplitzFp sys.A 0 sys.B sys.C sys.C_J K N_h)
        (toeplitzFr sys.A 0 sys.B sys.C K sys.L N_h) ε_r := by
  rw [detOOGPrimal_def, oogPrimal_def, stackedOOG_def]
  congr 1
  ext val
  constructor
  · rintro ⟨a, ha_res, rfl⟩
    let a_vec : Fin N_h × Fin n_x → ℝ := fun p ↦ a p.1.val p.2
    have hcongr : ∀ k < N_h,
        (fun i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0) = a k := fun k hk ↦ by
      ext i; simp [a_vec, hk]
    have htraj : ∀ k ≤ N_h,
        Matrix.controlTrajectory (clA sys sys.zeroΩ K) (clB sys) 0 a k =
          Sum.elim (rolloutXp sys.A 0 sys.B sys.C K a_vec k)
            (rolloutErr sys.A 0 sys.B sys.C K sys.L a_vec k) := by
      intro k hk
      rw [Matrix.controlTrajectory_congr
        (v := fun m i ↦ if hm : m < N_h then a_vec (⟨m, hm⟩, i) else 0)
        (fun j hj ↦ (hcongr j (lt_of_lt_of_le hj hk)).symm)]
      exact clTraj_zero_eq_rollout_at_zero sys K N_h a_vec k
    have hroll := toeplitz_rollout_eq sys.A 0 sys.B sys.C sys.C_J K sys.L a_vec
    have hFp_eq : horizonEnergy N_h (clPerfOut sys K sys.zeroΩ a) =
        vecSqNorm (toeplitzFp sys.A 0 sys.B sys.C sys.C_J K N_h *ᵥ a_vec) := by
      rw [horizonEnergy_eq_tail_of_zero_init (clPerfOut_zero sys K sys.zeroΩ a), vecSqNorm_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have ht := htraj (t.val + 1) (Nat.succ_le_of_lt t.isLt)
      have hp : clPerfOut sys K sys.zeroΩ a (t.val + 1) =
          sys.C_J *ᵥ rolloutXp sys.A 0 sys.B sys.C K a_vec (t.val + 1) := by
        rw [clPerfOut_def, ht, clCp_def, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
          add_zero]
      rw [hp, congrFun (hroll t).2.2.1 i]
    have hFr_eq : horizonEnergy N_h (clResidueOut sys K sys.zeroΩ a) =
        vecSqNorm (toeplitzFr sys.A 0 sys.B sys.C K sys.L N_h *ᵥ a_vec) := by
      rw [horizonEnergy_eq_tail_of_zero_init (clResidueOut_zero sys K sys.zeroΩ a), vecSqNorm_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have ht := htraj (t.val + 1) (Nat.succ_le_of_lt t.isLt)
      have hr : clResidueOut sys K sys.zeroΩ a (t.val + 1) =
          sys.C *ᵥ rolloutErr sys.A 0 sys.B sys.C K sys.L a_vec (t.val + 1) := by
        rw [clResidueOut_def, ht, clCr_def, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
          zero_add]
      rw [hr, congrFun (hroll t).2.2.2 i]
    exact ⟨a_vec, hFr_eq ▸ ha_res, hFp_eq⟩
  · rintro ⟨a_vec, ha_res, rfl⟩
    let a : ℕ → Fin n_x → ℝ := fun k i ↦ if hk : k < N_h then a_vec (⟨k, hk⟩, i) else 0
    have htraj := clTraj_zero_eq_rollout_at_zero sys K N_h a_vec
    have hroll := toeplitz_rollout_eq sys.A 0 sys.B sys.C sys.C_J K sys.L a_vec
    have hFp_eq : horizonEnergy N_h (clPerfOut sys K sys.zeroΩ a) =
        vecSqNorm (toeplitzFp sys.A 0 sys.B sys.C sys.C_J K N_h *ᵥ a_vec) := by
      rw [horizonEnergy_eq_tail_of_zero_init (clPerfOut_zero sys K sys.zeroΩ a), vecSqNorm_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : clPerfOut sys K sys.zeroΩ a (t.val + 1) =
          sys.C_J *ᵥ rolloutXp sys.A 0 sys.B sys.C K a_vec (t.val + 1) := by
        rw [clPerfOut_def, htraj (t.val + 1), clCp_def, Matrix.fromCols_mulVec_sumElim,
          Matrix.zero_mulVec, add_zero]
      rw [hp, congrFun (hroll t).2.2.1 i]
    have hFr_eq : horizonEnergy N_h (clResidueOut sys K sys.zeroΩ a) =
        vecSqNorm (toeplitzFr sys.A 0 sys.B sys.C K sys.L N_h *ᵥ a_vec) := by
      rw [horizonEnergy_eq_tail_of_zero_init (clResidueOut_zero sys K sys.zeroΩ a), vecSqNorm_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hr : clResidueOut sys K sys.zeroΩ a (t.val + 1) =
          sys.C *ᵥ rolloutErr sys.A 0 sys.B sys.C K sys.L a_vec (t.val + 1) := by
        rw [clResidueOut_def, htraj (t.val + 1), clCr_def, Matrix.fromCols_mulVec_sumElim,
          Matrix.zero_mulVec, zero_add]
      rw [hr, congrFun (hroll t).2.2.2 i]
    exact ⟨a, hFr_eq.symm ▸ ha_res, hFp_eq.symm⟩

/-- Upper bound on the deterministic closed-loop primal OOG `detOOGPrimal` in terms of the convex
`impactProxy`. -/
theorem detOOGPrimal_le_impactProxy_bound (sys : UncertainPlant n_x Ω)
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys) (N_h : ℕ)
    (hdim : 2 ≤ n_x * N_h) {ε_r η : ℝ} (hε : 0 ≤ ε_r) (hη : 0 ≤ η)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) :
    detOOGPrimal sys N_h ε_r K ≤
      ε_r * (|((sys.C_J * sys.C⁻¹).det) ^ N_h| / ((n_x * N_h - 1 : ℝ) ^ (n_x * N_h - 1))) ^ 2 *
        (impactProxy η sys.A 0 sys.B sys.C sys.C_J K sys.L N_h) ^ (2 * (n_x * N_h - 1)) := by
  rw [detOOGPrimal_eq_stackedOOG]
  exact stackedOOG_le_impactProxy_bound η ε_r sys.A 0 sys.B sys.C sys.C_J K sys.L N_h
    hdim hε hη hBC.1 hBC.2 hCJ

/-- **Condition `(a)` of Appendix Theorem A.1**: For an `UncertainPlant` with
invertible `B, C, C_J` and positive regularization weight `0 < η`, the empirical CVaR epigraph
design problem `\eqref{sample_final}` instantiated with `impactProxy` admits a unique optimal
solution `(K_N^*, y_N^*)` for every sample tuple `δ : Fin N → Ω` and `1 ≤ m ≤ N`. -/
theorem existsUnique_epigraph_minimizer_impactProxy (sys : UncertainPlant n_x Ω)
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys) (N_h : ℕ)
    {η : ℝ} (hη : 0 < η) {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (δ : Fin N → Ω) :
    let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h
    ∃! p : Matrix (Fin n_x) (Fin n_x) ℝ × ℝ,
      EpigraphFeasible qBar δ m p.1 p.2 ∧
        IsMinOn (fun q : Matrix (Fin n_x) (Fin n_x) ℝ × ℝ ↦ q.2)
          { q : Matrix (Fin n_x) (Fin n_x) ℝ × ℝ | EpigraphFeasible qBar δ m q.1 q.2 } p := by
  open scoped Matrix.Norms.Frobenius in
  exact existsUnique_epigraph_minimizer hm1 hmN (by positivity : 0 < 2 * η)
    (fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) δ
    fun i ↦ impactProxy_strongConvexOn η sys.A (sys.ΔA (δ i)) sys.B sys.C sys.C_J sys.L N_h
      hBC.1 hBC.2 hCJ

/-- Dimension of the square controller design space `Matrix (Fin n_x) (Fin n_x) ℝ` is `d = n_x^2`
(`4_Empirical_risk.tex` line 8). -/
theorem finrank_controllerGain (n_x : ℕ) :
    Module.finrank ℝ (Matrix (Fin n_x) (Fin n_x) ℝ) = n_x ^ 2 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

private lemma continuous_kyFanSum_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous fun M : Matrix ι ι ℝ ↦ (Matrix.toEuclideanLin M).kyFanSum k := by
  have hconv : ConvexOn ℝ (Set.univ : Set (ι → ι → ℝ))
      (fun f ↦ (Matrix.toEuclideanLin (Matrix.of f)).kyFanSum k) :=
    kyFanSum_toEuclideanLin_convexOn k
  have hcont_pi : Continuous fun f : ι → ι → ℝ ↦ (Matrix.toEuclideanLin (Matrix.of f)).kyFanSum k :=
    hconv.locallyLipschitz.continuous
  exact hcont_pi

/-- For invertible `B, C, C_J`, the impact proxy `ΔA ↦ impactProxy η A ΔA B C C_J K L N_h` is
continuous in the perturbation matrix `ΔA` (with the product topology on matrices). -/
theorem continuous_impactProxy_deltaA (η : ℝ)
    (A B C C_J K L : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (hCJ : IsUnit C_J.det) :
    Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      impactProxy η A ΔA B C C_J K L N_h := by
  have heq : (fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ impactProxy η A ΔA B C C_J K L N_h) =
      fun ΔA ↦ η * (Matrix.frobeniusNormedAddCommGroup.norm K) ^ 2 +
        (Matrix.toEuclideanLin
          ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
            (toeplitzFea A ΔA B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
              toeplitzFex A ΔA C L N_h) *
            ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹))).kyFanSum (n_x * N_h - 1) := by
    funext ΔA
    rw [impactProxy_def, kappaMat_inv_eq A ΔA B C C_J K L N_h hB hC hCJ]
  rw [heq]
  have hAe : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ A_e A ΔA C L := by
    change Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ A + ΔA - L * C
    exact (continuous_const.add continuous_id).sub continuous_const
  have hAx : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ A_x A ΔA B C K := by
    change Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ A + ΔA + B * K * C
    exact (continuous_const.add continuous_id).add continuous_const
  have hFea : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ toeplitzFea A ΔA B C L N_h := by
    refine continuous_matrix fun p q ↦ ?_
    change Continuous fun ΔA ↦
      if q.1.val ≤ p.1.val then ((A_e A ΔA C L) ^ (p.1.val - q.1.val) * B) p.2 q.2 else 0
    split_ifs
    · exact ((hAe.pow (p.1.val - q.1.val)).matrix_mul continuous_const).matrix_elem p.2 q.2
    · exact continuous_const
  have hFxaInv : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      toeplitzFxaInv A ΔA B C K N_h := by
    refine continuous_matrix fun p q ↦ ?_
    change Continuous fun ΔA ↦
      if p.1.val = q.1.val then B⁻¹ p.2 q.2
      else if p.1.val = q.1.val + 1 then (-(B⁻¹ * A_x A ΔA B C K)) p.2 q.2
      else 0
    split_ifs
    · exact continuous_const
    · exact ((continuous_const.matrix_mul hAx).neg).matrix_elem p.2 q.2
    · exact continuous_const
  have hFex : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦ toeplitzFex A ΔA C L N_h := by
    refine continuous_matrix fun p q ↦ ?_
    change Continuous fun ΔA ↦
      if q.1.val < p.1.val then ((A_e A ΔA C L) ^ (p.1.val - 1 - q.1.val) * ΔA) p.2 q.2 else 0
    split_ifs
    · exact ((hAe.pow (p.1.val - 1 - q.1.val)).matrix_mul continuous_id).matrix_elem p.2 q.2
    · exact continuous_const
  have hκInv : Continuous fun ΔA : Matrix (Fin n_x) (Fin n_x) ℝ ↦
      (1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C *
        (toeplitzFea A ΔA B C L N_h * toeplitzFxaInv A ΔA B C K N_h +
          toeplitzFex A ΔA C L N_h) *
        ((1 : Matrix (Fin N_h) (Fin N_h) ℝ) ⊗ₖ C_J⁻¹) :=
    (continuous_const.matrix_mul ((hFea.matrix_mul hFxaInv).add hFex)).matrix_mul continuous_const
  exact continuous_const.add ((continuous_kyFanSum_toEuclideanLin (n_x * N_h - 1)).comp hκInv)

/-- If every entry `ω ↦ sys.ΔA ω i j` is measurable and `B, C, C_J` are invertible, then
`ω ↦ impactProxy η sys.A (sys.ΔA ω) ...` is measurable. -/
theorem measurable_impactProxy_of_measurable_deltaA [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j) (η : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (N_h : ℕ) :
    Measurable fun ω : Ω ↦
      impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h := by
  have hcont_pi : Continuous fun f : Fin n_x → Fin n_x → ℝ ↦
      impactProxy η sys.A (Matrix.of f) sys.B sys.C sys.C_J K sys.L N_h :=
    continuous_impactProxy_deltaA η sys.A sys.B sys.C sys.C_J K sys.L N_h hBC.1 hBC.2 hCJ
  have hmeas_pi : Measurable fun ω : Ω ↦ fun i j : Fin n_x ↦ sys.ΔA ω i j :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hΔA i j
  exact hcont_pi.measurable.comp hmeas_pi

/-- **Theorem 5.1 (, instantiated on `UncertainPlant` and `impactProxy`, Beta law
form)**: for an `UncertainPlant` with invertible `B, C, C_J`, entrywise-measurable uncertainty
`sys.ΔA`, positive regularization `0 < η`, design dimension `d = n_x ^ 2`, `1 ≤ m`, and
`m + n_x ^ 2 ≤ N`, assuming the impact proxy law is atomless for each `K` and satisfies the
Ramponi–Campi non-tie condition on `(n_x ^ 2 + 2)`-tuples, the out-of-sample Probability of
Shortfall at the unique optimal empirical controller `K_N^*` has exact
`Beta(m + n_x^2, N + 1 - m - n_x^2)` law. -/
theorem theorem_5_1_impactProxy_hasLaw_beta [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j)
    (N_h : ℕ) {η : ℝ} (hη : 0 < η) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N)
    (hq_noAtoms : ∀ K : Matrix (Fin n_x) (Fin n_x) ℝ,
      MeasureTheory.NullSingletonClass
        (P.map (fun ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h)))
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ
      (fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) (n_x ^ 2)) :
    let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h
    ProbabilityTheory.HasLaw
      (fun D : Fin N → Ω ↦
        probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D))
      (ProbabilityTheory.betaMeasure ((m + n_x ^ 2 : ℕ) : ℝ) ((N + 1 - m - n_x ^ 2 : ℕ) : ℝ))
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ P) := by
  open scoped Matrix.Norms.Frobenius in
  exact theorem_5_1_strongConvex_hasLaw_beta P (by positivity : 0 < 2 * η)
    (fun ω ↦ impactProxy_strongConvexOn η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J sys.L N_h
      hBC.1 hBC.2 hCJ)
    (fun K ↦ measurable_impactProxy_of_measurable_deltaA sys hBC hCJ hΔA η K N_h)
    hq_noAtoms hm1 hN htie

/-- **Theorem 5.1 (, instantiated on `UncertainPlant` and `impactProxy`, Euler
Gamma integral form)**: for `ε ∈ [0, 1]`, the `P^N`-probability that the out-of-sample
Probability of Shortfall `PS(K_N^*)` is at most `ε` equals the `Beta(m + n_x^2, N + 1 - m - n_x^2)`
Euler Gamma integral (`4_Empirical_risk.tex` eq. (16)). -/
theorem theorem_5_1_impactProxy_prob_shortfall_le [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j)
    (N_h : ℕ) {η : ℝ} (hη : 0 < η) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N)
    (hq_noAtoms : ∀ K : Matrix (Fin n_x) (Fin n_x) ℝ,
      MeasureTheory.NullSingletonClass
        (P.map (fun ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h)))
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ
      (fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) (n_x ^ 2))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h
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
    (fun ω ↦ impactProxy_strongConvexOn η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J sys.L N_h
      hBC.1 hBC.2 hCJ)
    (fun K ↦ measurable_impactProxy_of_measurable_deltaA sys hBC hCJ hΔA η K N_h)
    hq_noAtoms hm1 hN htie hε0 hε1

/-- **Theorem 5.1 (, instantiated on `UncertainPlant` and `impactProxy`, binomial
upper-tail form)**: for `ε : unitInterval`, `P^N { PS(K_N^*) ≤ ε }` equals the binomial upper-tail
sum over `k ∈ [m + n_x^2, N]`. -/
theorem theorem_5_1_impactProxy_prob_shortfall_le_eq_binomial_tail [MeasurableSpace Ω]
    (sys : UncertainPlant n_x Ω) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (hBC : IsInvertibleBC sys) (hCJ : IsInvertibleCJ sys)
    (hΔA : ∀ i j : Fin n_x, Measurable fun ω : Ω ↦ sys.ΔA ω i j)
    (N_h : ℕ) {η : ℝ} (hη : 0 < η) {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + n_x ^ 2 ≤ N)
    (hq_noAtoms : ∀ K : Matrix (Fin n_x) (Fin n_x) ℝ,
      MeasureTheory.NullSingletonClass
        (P.map (fun ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h)))
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ
      (fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) (n_x ^ 2))
    (ε : unitInterval) :
    let qBar : Matrix (Fin n_x) (Fin n_x) ℝ → Ω → ℝ :=
      fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h
    (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ω |
        probOfShortfall P qBar m (n_x ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ (ε : ℝ) } =
      ∑ k ∈ Finset.Icc (m + n_x ^ 2) N,
        (N.choose k : ℝ) * (ε : ℝ) ^ k * (1 - (ε : ℝ)) ^ (N - k) := by
  open scoped Matrix.Norms.Frobenius in
  have hq_strong : ∀ ω : Ω, StrongConvexOn Set.univ (2 * η)
      (fun K ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) :=
    fun ω ↦ impactProxy_strongConvexOn η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J sys.L N_h
      hBC.1 hBC.2 hCJ
  have hq_conv : ∀ ω : Ω, ConvexOn ℝ Set.univ
      (fun K ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) := fun ω ↦
    (hq_strong ω).convexOn (fun r ↦ mul_nonneg (div_nonneg (by positivity) zero_le_two)
      (sq_nonneg r))
  have hq_cont : ∀ ω : Ω, Continuous
      (fun K ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) := fun ω ↦
    (hq_conv ω).locallyLipschitz.continuous
  have huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(MeasureTheory.Measure.pi fun _ : Fin k ↦ P),
      ∃ K_star, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ
        (fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) m D' K_star :=
    fun k hk ↦ Filter.Eventually.of_forall fun D' ↦
      exists_isEmpiricalCVaRUniqueMinimizer_of_strongConvexOn hm1 hk (by positivity)
        (fun K ω ↦ impactProxy η sys.A (sys.ΔA ω) sys.B sys.C sys.C_J K sys.L N_h) D'
        (fun i ↦ hq_strong (D' i))
  exact appendix_thm_A1_prob_shortfall_le_eq_binomial_tail P hq_conv hq_cont
    (fun K ↦ measurable_impactProxy_of_measurable_deltaA sys hBC hCJ hΔA η K N_h)
    hq_noAtoms hm1 hN huniq htie ε

end EndToEndBridge

end Papers.arxiv_2203_00055
