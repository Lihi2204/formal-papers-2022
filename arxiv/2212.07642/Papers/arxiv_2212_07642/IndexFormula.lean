module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Baranzini, Ivan Beschastnyi, "Morse
   index and determinant of block Jacobi matrices via optimal control", arXiv:2212.07642v1,
   https://arxiv.org/abs/2212.07642. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2212_07642.Defs
public import Papers.arxiv_2212_07642.LagrangeMultiplier
public import Papers.arxiv_2212_07642.DeterminantFormula
public import Papers.arxiv_2212_07642.MaslovIndex

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Recursive Index Formula for LQR Systems and Block Jacobi Matrices (`arXiv:2212.07642v1`)

This module formalizes Lemmas 3--4, Theorem 1, the index part of Corollary 1, and Remark 1 of
Stefano Baranzini and Ivan Beschastnyi,
*Morse index and determinant of block Jacobi matrices via optimal control* (`arXiv:2212.07642v1`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_07642

open Matrix Finset

noncomputable section

private theorem polarBilin_symm {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : QuadraticForm ℝ X) (x y : X) :
    Q.polarBilin x y = Q.polarBilin y x :=
  (QuadraticMap.isSymm_polarBilin Q).eq x y

private theorem mem_orthogonal_polarBilin_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : QuadraticForm ℝ X) (V : Submodule ℝ X) (x : X) :
    x ∈ LinearMap.BilinForm.orthogonal Q.polarBilin V ↔ ∀ v ∈ V, Q.polarBilin v x = 0 := by
  rfl

private theorem radical_le_orthogonal_polarBilin {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : QuadraticForm ℝ X) (V : Submodule ℝ X) :
    Q.radical ≤ LinearMap.BilinForm.orthogonal Q.polarBilin V := by
  intro x hx v _
  rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker] at hx
  rw [polarBilin_symm, hx, LinearMap.zero_apply]

private theorem sigNeg_eq_zero_of_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] {Q : QuadraticForm ℝ X} (hQ : ∀ x, Q x = 0) :
    sigNeg Q = 0 :=
  (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mp (fun x ↦ by rw [hQ x])

/-! ### 4. Constrained filtration, orthogonal complements, and Lemma 3 -/

namespace LQRSystem

variable {n : ℕ}

private theorem IsSymmetricQ.apply {sys : LQRSystem n} (hQ : sys.IsSymmetricQ) (k : ℕ) :
    (sys.Q k).IsSymm := (sys.isSymmetricQ_iff.mp hQ) k

private theorem mulVec_fromBlocks_sum_elim {A B C D : Matrix (Fin n) (Fin n) ℝ}
    (v w : Fin n → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim v w =
      Sum.elim (A *ᵥ v + B *ᵥ w) (C *ᵥ v + D *ᵥ w) := by
  ext (i | i) <;> simp [fromBlocks, mulVec, dotProduct]

private theorem sum_elim_eq_iff {u₁ u₂ v₁ v₂ : Fin n → ℝ} :
    (Sum.elim u₁ v₁ : Fin n ⊕ Fin n → ℝ) = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- The subspace $V_{k-1}$ viewed inside $V_k$ via the natural inclusion $V_{k-1} \le V_k$. -/
def constrainedSubspaceIn (sys : LQRSystem n) (N k : ℕ) :
    Submodule ℝ (sys.constrainedSubspace N k) :=
  Submodule.comap (sys.constrainedSubspace N k).subtype (sys.constrainedSubspace N (k - 1))

@[simp]
theorem mem_constrainedSubspaceIn_iff (sys : LQRSystem n) (N k : ℕ)
    (u : sys.constrainedSubspace N k) :
    u ∈ sys.constrainedSubspaceIn N k ↔ u.1 ∈ sys.constrainedSubspace N (k - 1) := by rfl

/-- The $\mathcal{Q}_k$-orthogonal complement $V_{k-1}^\perp$ of $V_{k-1}$ inside $V_k$. -/
def orthoConstrainedSubspace (sys : LQRSystem n) (N k : ℕ) :
    Submodule ℝ (sys.constrainedSubspace N k) :=
  LinearMap.BilinForm.orthogonal (sys.restrictedQuad N 1 k).polarBilin
    (sys.constrainedSubspaceIn N k)

theorem polarBilin_restrictedQuad_apply {sys : LQRSystem n} (hQ : sys.IsSymmetricQ)
    (N : ℕ) (s : ℝ) (k : ℕ) (u v : sys.constrainedSubspace N k) :
    (sys.restrictedQuad N s k).polarBilin u v = 2 * sys.functionalBilin N s k u.1 v.1 := by
  have hquad : ∀ x : ControlSpace n N,
      sys.functionalQuad N s k x = sys.functionalBilin N s k x x := fun x ↦ by
    rw [functionalQuad_apply, functionalBilin_apply]
  change QuadraticMap.polar (sys.restrictedQuad N s k) u v = _
  rw [QuadraticMap.polar, restrictedQuad_apply, restrictedQuad_apply, restrictedQuad_apply,
    Submodule.coe_add, hquad, hquad, hquad]
  simp only [map_add, LinearMap.add_apply, (sys.isSymm_functionalBilin hQ N s k).eq v.1 u.1]
  ring

theorem mem_orthoConstrainedSubspace_iff {sys : LQRSystem n} (hQ : sys.IsSymmetricQ)
    {N k : ℕ} (u : sys.constrainedSubspace N k) :
    u ∈ sys.orthoConstrainedSubspace N k ↔
      ∀ v ∈ sys.constrainedSubspace N (k - 1), sys.functionalBilin N 1 k u.1 v = 0 := by
  rw [orthoConstrainedSubspace, mem_orthogonal_polarBilin_iff]
  constructor
  · intro hu v hv
    have hv_k : v ∈ sys.constrainedSubspace N k :=
      sys.constrainedSubspace_mono N (Nat.sub_le k 1) hv
    have h0 := hu ⟨v, hv_k⟩ hv
    rw [sys.polarBilin_restrictedQuad_apply hQ N 1 k,
      (sys.isSymm_functionalBilin hQ N 1 k).eq] at h0
    exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
  · intro hu v hv
    rw [sys.polarBilin_restrictedQuad_apply hQ N 1 k, (sys.isSymm_functionalBilin hQ N 1 k).eq,
      hu v.1 hv, mul_zero]

theorem functionalBilin_succ_eq_of_mem_constrainedSubspace (sys : LQRSystem n)
    {N k : ℕ} (s : ℝ) {u v : ControlSpace n N}
    (hv : v ∈ sys.constrainedSubspace N k) :
    sys.functionalBilin N s (k + 1) u v = sys.functionalBilin N s k u v := by
  obtain ⟨hv_filt, hv_ep⟩ := (sys.mem_constrainedSubspace_iff N k v).mp hv
  simp only [functionalBilin_apply]
  have hvk : controlAt v (k + 1) = 0 :=
    controlAt_eq_zero_of_mem_controlFiltration hv_filt (Nat.lt_succ_self k)
  have hctrl : ∑ i ∈ Finset.range (k + 1 + 1), dotProduct (controlAt u i) (controlAt v i) =
      ∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt v i) := by
    rw [Finset.sum_range_succ, hvk, dotProduct_zero, add_zero]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
  have hstate : ∑ i ∈ Finset.Icc 1 (k + 1),
      dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v) =
    ∑ i ∈ Finset.Icc 1 k,
      dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v) := by
    rw [hIcc, Finset.sum_insert hnotmem, hv_ep, mulVec_zero, dotProduct_zero, zero_add]
  rw [hctrl, hstate]

/-- The quadratic form $\mathcal{Q}_{k+1}$ restricted to $V_k \le V_{k+1}$ is isometric to
$\mathcal{Q}_k$ on $V_k$. -/
def restrictedQuadInIsometryEquiv (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ) :
    (sys.restrictedQuad N s k).IsometryEquiv
      ((sys.restrictedQuad N s (k + 1)).restrict (sys.constrainedSubspaceIn N (k + 1))) where
  toFun u := ⟨⟨u.1, sys.constrainedSubspace_mono N (Nat.le_succ k) u.2⟩, u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨u.1.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_app' u := by
    rw [QuadraticMap.restrict_apply, restrictedQuad_apply, restrictedQuad_apply,
      functionalQuad_apply, functionalQuad_apply]
    have h := sys.functionalBilin_succ_eq_of_mem_constrainedSubspace s (u := u.1) u.2
    simpa [functionalBilin_apply] using h

theorem finrank_constrainedSubspaceIn {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    {N k : ℕ} (hk : k + 1 ≤ N) :
    Module.finrank ℝ (sys.constrainedSubspaceIn N (k + 1)) = k * n := by
  rw [(sys.restrictedQuadInIsometryEquiv N 1 k).toLinearEquiv.symm.finrank_eq,
    sys.finrank_constrainedSubspace h (by omega : k ≤ N)]

/-- **Lemma 3 (Part 1a)**: $V_k \cap V_k^\perp \simeq_{\mathbb{R}} \ker(\mathcal{Q}_k)$. -/
def interOrthoEquivRadical {sys : LQRSystem n} (hQ : sys.IsSymmetricQ) (N k : ℕ) :
    ((sys.constrainedSubspaceIn N (k + 1) ⊓ sys.orthoConstrainedSubspace N (k + 1) :
      Submodule ℝ (sys.constrainedSubspace N (k + 1)))) ≃ₗ[ℝ]
    (sys.restrictedQuad N 1 k).radical where
  toFun u :=
    ⟨⟨u.1.1, u.2.1⟩, by
      rw [sys.mem_radical_restrictedQuad_iff hQ]
      intro v hv
      have hu := (sys.mem_orthoConstrainedSubspace_iff hQ u.1).mp u.2.2 v hv
      rwa [sys.functionalBilin_succ_eq_of_mem_constrainedSubspace 1 hv] at hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u :=
    let hu_mem : u.1.1 ∈ sys.constrainedSubspace N (k + 1) :=
      sys.constrainedSubspace_mono N (Nat.le_succ k) u.1.2
    ⟨⟨u.1.1, hu_mem⟩,
      ⟨u.1.2, (sys.mem_orthoConstrainedSubspace_iff hQ ⟨u.1.1, hu_mem⟩).mpr fun v hv ↦ by
        rw [Nat.add_sub_cancel] at hv
        rw [sys.functionalBilin_succ_eq_of_mem_constrainedSubspace 1 hv]
        exact (sys.mem_radical_restrictedQuad_iff hQ u.1).mp u.2 v hv⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem flow_mulVec_sum_elim_zero (sys : LQRSystem n) (s : ℝ) (k : ℕ) (lam0 : Fin n → ℝ) :
    sys.flow s k *ᵥ Sum.elim lam0 0 =
      Sum.elim (sys.flow1 s k *ᵥ lam0) (sys.flow3 s k *ᵥ lam0) := by
  rw [sys.flow_eq_fromBlocks s k, mulVec_fromBlocks_sum_elim]
  simp only [mulVec_zero, add_zero]

/-- Linear isomorphism $\ker \Phi_k^3(s) \simeq_{\mathbb{R}} \Phi_k(s)(\Pi) \cap \Pi$. -/
def kerFlow3EquivFlowVertical {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    LinearMap.ker (sys.flow3 s k).mulVecLin ≃ₗ[ℝ]
      (((verticalSubspace n).map (sys.flow s k).mulVecLin ⊓ verticalSubspace n :
        Submodule ℝ (Fin n ⊕ Fin n → ℝ))) :=
  let f : LinearMap.ker (sys.flow3 s k).mulVecLin →ₗ[ℝ]
      (((verticalSubspace n).map (sys.flow s k).mulVecLin ⊓ verticalSubspace n :
        Submodule ℝ (Fin n ⊕ Fin n → ℝ))) :=
    { toFun := fun lam0 ↦
        ⟨sys.flow s k *ᵥ Sum.elim lam0.1 0,
          ⟨⟨Sum.elim lam0.1 0, sum_elim_zero_mem_verticalSubspace lam0.1, rfl⟩, by
            rw [SetLike.mem_coe, mem_verticalSubspace_iff, sys.flow_mulVec_sum_elim_zero s k lam0.1]
            intro i
            have h0 : sys.flow3 s k *ᵥ lam0.1 = 0 := lam0.2
            simp [h0]⟩⟩
      map_add' := fun a b ↦ Subtype.ext (by
        have hsum : (Sum.elim (a.1 + b.1) 0 : Fin n ⊕ Fin n → ℝ) =
            Sum.elim a.1 0 + Sum.elim b.1 0 := by ext (i | i) <;> simp
        change sys.flow s k *ᵥ Sum.elim (a.1 + b.1) 0 =
          sys.flow s k *ᵥ Sum.elim a.1 0 + sys.flow s k *ᵥ Sum.elim b.1 0
        rw [hsum, mulVec_add])
      map_smul' := fun c a ↦ Subtype.ext (by
        have hsm : (Sum.elim (c • a.1) 0 : Fin n ⊕ Fin n → ℝ) =
            c • Sum.elim a.1 0 := by ext (i | i) <;> simp
        change sys.flow s k *ᵥ Sum.elim (c • a.1) 0 = c • (sys.flow s k *ᵥ Sum.elim a.1 0)
        rw [hsm, mulVec_smul]) }
  LinearEquiv.ofBijective f
    ⟨fun a b hab ↦ by
      have hdet : IsUnit (sys.flow s k).det :=
        SymplecticGroup.symplectic_det (sys.flow_mem_symplecticGroup h hQ s k)
      have h1 := congrArg ((sys.flow s k)⁻¹ *ᵥ ·) (congrArg Subtype.val hab)
      change (sys.flow s k)⁻¹ *ᵥ (sys.flow s k *ᵥ Sum.elim a.1 0) =
        (sys.flow s k)⁻¹ *ᵥ (sys.flow s k *ᵥ Sum.elim b.1 0) at h1
      simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at h1
      exact Subtype.ext (sum_elim_eq_iff.mp h1).1,
    fun ⟨p, ⟨⟨q, hq, hqp⟩, hpV⟩⟩ ↦ by
      rw [eq_sum_elim_zero_of_mem_verticalSubspace hq] at hqp
      let lam0 : Fin n → ℝ := fun i ↦ q (Sum.inl i)
      have hker : lam0 ∈ LinearMap.ker (sys.flow3 s k).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        ext i
        have hpi := mem_verticalSubspace_iff.mp hpV i
        rw [← hqp, mulVecLin_apply, sys.flow_mulVec_sum_elim_zero] at hpi
        exact hpi
      exact ⟨⟨lam0, hker⟩, Subtype.ext hqp⟩⟩

/-- **Lemma 3 (Part 1b)**: $V_k \cap V_k^\perp \simeq_{\mathbb{R}} \Phi_{k+1}(\Pi) \cap \Pi$. -/
def interOrthoEquivFlowVertical {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (hQ : sys.IsSymmetricQ) {N k : ℕ} (hk : k ≤ N) :
    ((sys.constrainedSubspaceIn N (k + 1) ⊓ sys.orthoConstrainedSubspace N (k + 1) :
      Submodule ℝ (sys.constrainedSubspace N (k + 1)))) ≃ₗ[ℝ]
    (((verticalSubspace n).map (sys.flow 1 (k + 1)).mulVecLin ⊓ verticalSubspace n :
      Submodule ℝ (Fin n ⊕ Fin n → ℝ))) :=
  (sys.interOrthoEquivRadical hQ N k).trans
    ((sys.kerFlow3EquivRadical h hQ 1 hk).symm.trans
      (sys.kerFlow3EquivFlowVertical h hQ 1 (k + 1)))

theorem finrank_interOrtho_eq_finrank_ker_flow3 {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N k : ℕ} (hk : k ≤ N) :
    Module.finrank ℝ
        (sys.constrainedSubspaceIn N (k + 1) ⊓ sys.orthoConstrainedSubspace N (k + 1) :
          Submodule ℝ (sys.constrainedSubspace N (k + 1))) =
      Module.finrank ℝ (LinearMap.ker (sys.flow3 1 (k + 1)).mulVecLin) := by
  rw [(sys.interOrthoEquivRadical hQ N k).finrank_eq,
    sys.finrank_radical_restrictedQuad_eq_finrank_ker_flow3 h hQ 1 hk]

/-- Transversality of $M_k(\Pi)$ and $M_k^{-1}(\Pi)$ with the vertical subspace $\Pi$ under
Assumption 1. -/
theorem stepMatrix_verticalSubspace_inf_eq_bot {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (s : ℝ) (k : ℕ) :
    (verticalSubspace n).map (sys.stepMatrix s k).mulVecLin ⊓ verticalSubspace n = ⊥ := by
  rw [eq_bot_iff]
  rintro p ⟨⟨q, hq, rfl⟩, hpV⟩
  rw [Submodule.mem_bot]
  have hq_eq := eq_sum_elim_zero_of_mem_verticalSubspace hq
  set lam : Fin n → ℝ := fun i ↦ q (Sum.inl i)
  have hbot : sys.Gamma k *ᵥ ((sys.propagator (k + 1) k)ᵀ *ᵥ lam) = 0 := by
    ext i
    have hi := mem_verticalSubspace_iff.mp hpV i
    rw [mulVecLin_apply, hq_eq, sys.stepMatrix_mulVec_sum_elim] at hi
    simpa [lam] using hi
  have h1 := congrArg (sys.GammaInv k *ᵥ ·) hbot
  rw [mulVec_zero, mulVec_mulVec, sys.GammaInv_mul_Gamma h k, one_mulVec] at h1
  have hP : (sys.propagator k (k + 1))ᵀ * (sys.propagator (k + 1) k)ᵀ = 1 := by
    rw [← transpose_mul, sys.propagator_mul_cancel h k (k + 1), transpose_one]
  have h2 := congrArg ((sys.propagator k (k + 1))ᵀ *ᵥ ·) h1
  rw [mulVec_zero, mulVec_mulVec, hP, one_mulVec] at h2
  rw [mulVecLin_apply, hq_eq]
  change sys.stepMatrix s k *ᵥ Sum.elim lam 0 = 0
  rw [h2, show (Sum.elim (0 : Fin n → ℝ) (0 : Fin n → ℝ)) = 0 by ext (i | i) <;> rfl, mulVec_zero]

theorem stepMatrix_inv_verticalSubspace_inf_eq_bot {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    (verticalSubspace n).map (sys.stepMatrix s k)⁻¹.mulVecLin ⊓ verticalSubspace n = ⊥ := by
  have hdet : IsUnit (sys.stepMatrix s k).det :=
    SymplecticGroup.symplectic_det (sys.stepMatrix_mem_symplecticGroup h hQ s k)
  rw [eq_bot_iff]
  rintro p ⟨⟨q, hq, rfl⟩, hpV⟩
  rw [Submodule.mem_bot]
  have hq_mem : q ∈ (verticalSubspace n).map (sys.stepMatrix s k).mulVecLin ⊓ verticalSubspace n :=
    ⟨⟨(sys.stepMatrix s k)⁻¹ *ᵥ q, hpV, by
        simp [mulVec_mulVec, mul_nonsing_inv _ hdet]⟩, hq⟩
  rw [sys.stepMatrix_verticalSubspace_inf_eq_bot h s k, Submodule.mem_bot] at hq_mem
  simp [hq_mem]

/-- **Lemma 3 (Part 2a)**: under Assumption 1,
$V_k \cap V_k^\perp \cap \ker(\mathcal{Q}_{k+1}) = \{0\}$. -/
theorem interOrtho_inf_radical_eq_bot {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N k : ℕ} (hk : k + 1 ≤ N) :
    sys.constrainedSubspaceIn N (k + 1) ⊓ sys.orthoConstrainedSubspace N (k + 1) ⊓
      (sys.restrictedQuad N 1 (k + 1)).radical = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨⟨huIn, _⟩, huRad⟩
  rw [Submodule.mem_bot]
  obtain ⟨lam0, hker, hEq⟩ := sys.exists_jacobiLiftControl_of_mem_radical h hQ 1 hk huRad
  have huIn' : u.1 ∈ sys.constrainedSubspace N k :=
    (sys.mem_constrainedSubspaceIn_iff N (k + 1) u).mp huIn
  have hu_last : controlAt u.1 (k + 1) = 0 :=
    controlAt_eq_zero_of_mem_controlFiltration
      ((sys.mem_constrainedSubspace_iff N k u.1).mp huIn').1 (Nat.lt_succ_self k)
  rw [← hEq, sys.controlAt_jacobiLiftControl_of_le 1 le_rfl hk lam0] at hu_last
  have hB : (sys.B (k + 1))⁻¹ᵀ * (sys.B (k + 1))ᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ (h.isUnit_det_B (k + 1)), transpose_one]
  have hlam1 : sys.flow1 1 (k + 2) *ᵥ lam0 = 0 := by
    have h1 := congrArg ((sys.B (k + 1))⁻¹ᵀ *ᵥ ·) hu_last
    rw [mulVec_mulVec, hB, one_mulVec, mulVec_zero] at h1
    exact h1
  have hflow3_0 : sys.flow3 1 (k + 2) *ᵥ lam0 = 0 := LinearMap.mem_ker.mp hker
  have hflow0 : sys.flow 1 (k + 2) *ᵥ Sum.elim lam0 0 = 0 := by
    rw [sys.flow_mulVec_sum_elim_zero, hlam1, hflow3_0]
    ext (i | i) <;> rfl
  have hdet : IsUnit (sys.flow 1 (k + 2)).det :=
    SymplecticGroup.symplectic_det (sys.flow_mem_symplecticGroup h hQ 1 (k + 2))
  have hlam0 : lam0 = 0 := by
    have h1 := congrArg ((sys.flow 1 (k + 2))⁻¹ *ᵥ ·) hflow0
    rw [mulVec_zero, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at h1
    exact funext fun i ↦ congrFun h1 (Sum.inl i)
  apply Subtype.ext
  rw [← hEq, hlam0, map_zero]
  rfl

/-- **Lemma 3 (Part 2b)**: linear equivalence
$V_k \cap V_k^\perp \cap \ker(\mathcal{Q}_{k+1}) \simeq_{\mathbb{R}}
\Phi_{k+1}(\Pi) \cap M_{k+1}^{-1}(\Pi) \cap \Pi$ (both trivial under Assumption 1). -/
def interOrthoRadicalEquivFlowStepVertical {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N k : ℕ} (hk : k + 1 ≤ N) :
    ((sys.constrainedSubspaceIn N (k + 1) ⊓ sys.orthoConstrainedSubspace N (k + 1) ⊓
      (sys.restrictedQuad N 1 (k + 1)).radical :
        Submodule ℝ (sys.constrainedSubspace N (k + 1)))) ≃ₗ[ℝ]
    (((verticalSubspace n).map (sys.flow 1 (k + 1)).mulVecLin ⊓
      (verticalSubspace n).map (sys.stepMatrix 1 (k + 1))⁻¹.mulVecLin ⊓
      verticalSubspace n : Submodule ℝ (Fin n ⊕ Fin n → ℝ))) where
  toFun _ := 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun _ := 0
  left_inv x := by
    apply Subtype.ext
    have hbot := sys.interOrtho_inf_radical_eq_bot h hQ hk
    have hx : x.1 ∈ (⊥ : Submodule ℝ (sys.constrainedSubspace N (k + 1))) := hbot ▸ x.2
    exact ((Submodule.mem_bot ℝ).mp hx).symm
  right_inv y := by
    apply Subtype.ext
    have hy : y.1 ∈ (verticalSubspace n).map (sys.stepMatrix 1 (k + 1))⁻¹.mulVecLin ⊓
        verticalSubspace n := ⟨y.2.1.2, y.2.2⟩
    rw [sys.stepMatrix_inv_verticalSubspace_inf_eq_bot h hQ 1 (k + 1), Submodule.mem_bot] at hy
    exact hy.symm

/-! ### 5. Explicit parametrization of $V_{k-1}^\perp$, Maslov form, and Lemma 4 -/

private theorem dotProduct_mulVec_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix κ ι ℝ) (x : ι → ℝ) :
    dotProduct (A *ᵥ x) (B *ᵥ x) = dotProduct x ((Aᵀ * B) *ᵥ x) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private theorem finrank_orthoConstrainedSubspace {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    Module.finrank ℝ (sys.orthoConstrainedSubspace N k) = n := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let Qk := sys.restrictedQuad N 1 (m + 1)
  let V := sys.constrainedSubspaceIn N (m + 1)
  let ψ : sys.constrainedSubspace N (m + 1) →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun u ↦
        { toFun := fun v ↦ Qk.polarBilin v.1 u
          map_add' := fun v w ↦ by simp
          map_smul' := fun c v ↦ by simp }
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun c u ↦ by ext v; simp }
  have hker_ψ : LinearMap.ker ψ = sys.orthoConstrainedSubspace N (m + 1) := by
    ext u
    simp only [LinearMap.mem_ker, orthoConstrainedSubspace, mem_orthogonal_polarBilin_iff,
      LinearMap.ext_iff, LinearMap.zero_apply, ψ, Qk, V]
    exact ⟨fun hu v hv ↦ hu ⟨v, hv⟩, fun hu ⟨v, hv⟩ ↦ hu v hv⟩
  let φ : V →ₗ[ℝ] Module.Dual ℝ (sys.constrainedSubspace N (m + 1)) :=
    { toFun := fun v ↦ Qk.polarBilin v.1
      map_add' := fun v w ↦ by simp
      map_smul' := fun c v ↦ by simp }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv_rad : v.1 ∈ Qk.radical := by
      rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]; exact hv
    have hv_orth : v.1 ∈ sys.orthoConstrainedSubspace N (m + 1) :=
      radical_le_orthogonal_polarBilin Qk V hv_rad
    have hv_mem : v.1 ∈ V ⊓ sys.orthoConstrainedSubspace N (m + 1) ⊓ Qk.radical :=
      ⟨⟨v.2, hv_orth⟩, hv_rad⟩
    rw [sys.interOrtho_inf_radical_eq_bot h hQ hkN, Submodule.mem_bot] at hv_mem
    exact Subtype.ext hv_mem
  have hψ_surj : Function.Surjective ψ := by
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range φ)
    let leftInv : Module.Dual ℝ (sys.constrainedSubspace N (m + 1)) →ₗ[ℝ] V :=
      (LinearEquiv.ofInjective φ hφ_inj).symm.toLinearMap.comp
        ((LinearMap.range φ).projectionOnto C hC)
    have hleftInv : ∀ v : V, leftInv (φ v) = v := fun v ↦ by
      change (LinearEquiv.ofInjective φ hφ_inj).symm
        ((LinearMap.range φ).projectionOnto C hC (φ v)) = v
      have hproj : (LinearMap.range φ).projectionOnto C hC (φ v) = ⟨φ v, ⟨v, rfl⟩⟩ :=
        Submodule.projectionOnto_apply_left hC ⟨φ v, ⟨v, rfl⟩⟩
      rw [hproj]
      exact (LinearEquiv.ofInjective φ hφ_inj).symm_apply_apply v
    intro f
    let g : Module.Dual ℝ (Module.Dual ℝ (sys.constrainedSubspace N (m + 1))) := f.comp leftInv
    let e := Module.evalEquiv ℝ (sys.constrainedSubspace N (m + 1))
    refine ⟨e.symm g, ?_⟩
    ext v
    change (e (e.symm g)) (φ v) = f v
    rw [e.apply_symm_apply]
    change f (leftInv (φ v)) = f v
    rw [hleftInv]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq, hker_ψ,
    sys.finrank_constrainedSubspaceIn h hkN, sys.finrank_constrainedSubspace h hkN] at hrn
  have : (m + 1) * n = m * n + n := by ring
  omega

/-- Explicit linear map $\mathbb{R}^n \to_{\mathbb{R}} \text{ControlSpace } n\; N$ sending
$\lambda_0$ to the control $u$ with $u_j = B_j^T \Phi_{j+1}^1 \lambda_0$ for $j < k$,
$u_k = -B_k^{-1} P_k^{k+1} \Phi_k^3 \lambda_0$, and $u_j = 0$ for $j > k$. -/
def orthoParamControl (sys : LQRSystem n) (N k : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] ControlSpace n N where
  toFun lam0 j :=
    if j.val < k then (sys.B j.val)ᵀ *ᵥ (sys.flow1 1 (j.val + 1) *ᵥ lam0)
    else if j.val = k then
      -(sys.B k)⁻¹ *ᵥ (sys.propagator k (k + 1) *ᵥ (sys.flow3 1 k *ᵥ lam0))
    else 0
  map_add' x y := by
    ext j i
    by_cases h1 : j.val < k
    · simp [h1, mulVec_add]
    · by_cases h2 : j.val = k <;> simp [h1, h2, mulVec_add]
  map_smul' c x := by
    ext j i
    by_cases h1 : j.val < k
    · simp [h1, mulVec_smul]
    · by_cases h2 : j.val = k <;> simp [h1, h2, mulVec_smul]

theorem controlAt_orthoParamControl_of_lt (sys : LQRSystem n) {N k j : ℕ}
    (hjk : j < k) (hkN : k ≤ N) (lam0 : Fin n → ℝ) :
    controlAt (sys.orthoParamControl N k lam0) j =
      (sys.B j)ᵀ *ᵥ (sys.flow1 1 (j + 1) *ᵥ lam0) := by
  simp [controlAt_of_lt _ (by omega : j < N + 1), orthoParamControl, hjk]

theorem controlAt_orthoParamControl_self (sys : LQRSystem n) {N k : ℕ}
    (hkN : k ≤ N) (lam0 : Fin n → ℝ) :
    controlAt (sys.orthoParamControl N k lam0) k =
      -(sys.B k)⁻¹ *ᵥ (sys.propagator k (k + 1) *ᵥ (sys.flow3 1 k *ᵥ lam0)) := by
  simp [controlAt_of_lt _ (by omega : k < N + 1), orthoParamControl]

theorem endpointMap_orthoParamControl (sys : LQRSystem n) (h : sys.InvertibilityAssumption)
    {N k i : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (hik : i ≤ k) (lam0 : Fin n → ℝ) :
    sys.endpointMap N i (sys.orthoParamControl N k lam0) = sys.flow3 1 i *ᵥ lam0 := by
  have hprefix : sys.endpointMap N i (sys.orthoParamControl N k lam0) =
      sys.endpointMap N i (sys.jacobiLiftControl N 1 (k - 1) lam0) := by
    simp only [endpointMap_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) hik
    rw [sys.controlAt_orthoParamControl_of_lt hjk hkN lam0,
      sys.controlAt_jacobiLiftControl_of_le 1 (by omega : j ≤ k - 1) (by omega : k - 1 ≤ N) lam0]
  rw [hprefix,
    sys.endpointMap_jacobiLiftControl h 1 (by omega : i ≤ k - 1 + 1) (by omega : k - 1 ≤ N) lam0]

theorem orthoParamControl_mem_constrainedSubspace {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (lam0 : Fin n → ℝ) :
    sys.orthoParamControl N k lam0 ∈ sys.constrainedSubspace N k := by
  rw [sys.mem_constrainedSubspace_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_controlFiltration_iff]
    intro j hj
    have h1 : ¬ j.val < k := by omega
    have h2 : j.val ≠ k := by omega
    simp [orthoParamControl, h1, h2]
  · rw [← LinearMap.mem_ker, sys.mem_ker_endpointMap_iff_eq_resolveControl h,
      sys.controlAt_orthoParamControl_self hkN lam0, resolveControl_apply,
      sys.endpointMap_orthoParamControl h hk1 hkN le_rfl lam0]

theorem orthoParamControl_mem_orthoConstrainedSubspace {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (lam0 : Fin n → ℝ) :
    (⟨sys.orthoParamControl N k lam0,
      sys.orthoParamControl_mem_constrainedSubspace h hk1 hkN lam0⟩ :
      sys.constrainedSubspace N k) ∈ sys.orthoConstrainedSubspace N k := by
  rw [sys.mem_orthoConstrainedSubspace_iff hQ]
  intro v hv
  have hk_eq : k = (k - 1) + 1 := by omega
  have hbilin1 : sys.functionalBilin N 1 k (sys.orthoParamControl N k lam0) v =
      sys.functionalBilin N 1 (k - 1) (sys.orthoParamControl N k lam0) v := by
    rw [show sys.functionalBilin N 1 k (sys.orthoParamControl N k lam0) v =
        sys.functionalBilin N 1 ((k - 1) + 1) (sys.orthoParamControl N k lam0) v by rw [← hk_eq]]
    exact sys.functionalBilin_succ_eq_of_mem_constrainedSubspace 1 hv
  have hbilin2 : sys.functionalBilin N 1 (k - 1) (sys.orthoParamControl N k lam0) v =
      sys.functionalBilin N 1 (k - 1) (sys.jacobiLiftControl N 1 (k - 1) lam0) v := by
    simp only [functionalBilin_apply]
    congr 2
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := by have := Finset.mem_range.mp hj; omega
      rw [sys.controlAt_orthoParamControl_of_lt hjk hkN lam0,
        sys.controlAt_jacobiLiftControl_of_le 1 (by omega : j ≤ k - 1) (by omega) lam0]
    · congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := by have := (Finset.mem_Icc.mp hi).2; omega
      rw [sys.endpointMap_orthoParamControl h hk1 hkN hik lam0,
        sys.endpointMap_jacobiLiftControl h 1 (by omega) (by omega) lam0]
  have h2 := sys.two_mul_functionalBilin_jacobiLiftControl h hQ 1 (by omega : k - 1 ≤ N) lam0 v
  rw [show k - 1 + 1 = k by omega] at h2
  have hv_ep : sys.endpointMap N k v = 0 := by
    have hmem := ((sys.mem_constrainedSubspace_iff N (k - 1) v).mp hv).2
    rwa [show k - 1 + 1 = k by omega] at hmem
  rw [hv_ep, dotProduct_zero] at h2
  rw [hbilin1, hbilin2]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The parametrization linear map $\mathbb{R}^n \to_{\mathbb{R}} V_{k-1}^\perp$. -/
def orthoParamMap {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (Fin n → ℝ) →ₗ[ℝ] sys.orthoConstrainedSubspace N k where
  toFun lam0 :=
    ⟨⟨sys.orthoParamControl N k lam0,
        sys.orthoParamControl_mem_constrainedSubspace h hk1 hkN lam0⟩,
      sys.orthoParamControl_mem_orthoConstrainedSubspace h hQ hk1 hkN lam0⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add (sys.orthoParamControl N k) x y))
  map_smul' c x := Subtype.ext (Subtype.ext (map_smul (sys.orthoParamControl N k) c x))

/-- Linear isomorphism $\mathbb{R}^n \simeq_{\mathbb{R}} V_{k-1}^\perp$. -/
def orthoParamEquiv {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (Fin n → ℝ) ≃ₗ[ℝ] sys.orthoConstrainedSubspace N k :=
  have hinj : Function.Injective (sys.orthoParamMap h hQ hk1 hkN) := by
    intro lam1 lam2 hEq
    have hctrl : sys.orthoParamControl N k (lam1 - lam2) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun z ↦ z.1.1) hEq
    have h0 := congrArg (fun u ↦ controlAt u 0) hctrl
    rw [sys.controlAt_orthoParamControl_of_lt (by omega : 0 < k) hkN (lam1 - lam2),
      controlAt_zero_control, sys.flow1_succ 1 0, flow1_zero, flow3_zero, Matrix.mul_one,
      Matrix.mul_zero, smul_zero, sub_zero] at h0
    have hB0 : (sys.B 0)⁻¹ᵀ * (sys.B 0)ᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv _ (h.isUnit_det_B 0), transpose_one]
    have hP0 : (sys.propagator 0 1)ᵀ * (sys.propagator 1 0)ᵀ = 1 := by
      rw [← transpose_mul, sys.propagator_mul_cancel h 0 1, transpose_one]
    have h1 := congrArg ((sys.B 0)⁻¹ᵀ *ᵥ ·) h0
    rw [mulVec_zero, mulVec_mulVec, hB0, one_mulVec] at h1
    have h2 := congrArg ((sys.propagator 0 1)ᵀ *ᵥ ·) h1
    rw [mulVec_zero, mulVec_mulVec, hP0, one_mulVec] at h2
    exact sub_eq_zero.mp h2
  have hfr : Module.finrank ℝ (Fin n → ℝ) =
      Module.finrank ℝ (sys.orthoConstrainedSubspace N k) := by
    rw [Module.finrank_fin_fun, sys.finrank_orthoConstrainedSubspace h hQ hk1 hkN]
  LinearEquiv.ofBijective (sys.orthoParamMap h hQ hk1 hkN)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-- Pulling back $2 \mathcal{Q}_k$ along `orthoParamMap` yields the quadratic form of
$\mathcal{Q}_k^\perp$. -/
theorem two_mul_restrictedQuad_orthoParamMap {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (lam0 : Fin n → ℝ) :
    2 * sys.restrictedQuad N 1 k (sys.orthoParamMap h hQ hk1 hkN lam0).1 =
      (sys.QPerpMatrix k).toQuadraticForm' lam0 := by
  let u := sys.orthoParamControl N k lam0
  let u' := sys.jacobiLiftControl N 1 (k - 1) lam0
  rw [restrictedQuad_apply, Matrix.toQuadraticForm'_apply]
  change 2 * sys.functionalQuad N 1 k u = dotProduct lam0 (sys.QPerpMatrix k *ᵥ lam0)
  have hctrl_split :
      ∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt u i) =
        (∑ i ∈ Finset.range k, dotProduct (controlAt u' i) (controlAt u' i)) +
          dotProduct (controlAt u k) (controlAt u k) := by
    rw [Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [sys.controlAt_orthoParamControl_of_lt hjk hkN lam0,
      sys.controlAt_jacobiLiftControl_of_le 1 (by omega : j ≤ k - 1) (by omega) lam0]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  have hstate_split :
      ∑ i ∈ Finset.Icc 1 k,
          dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i u) =
        (∑ i ∈ Finset.Icc 1 (k - 1),
          dotProduct (sys.endpointMap N i u') (sys.Q i *ᵥ sys.endpointMap N i u')) +
        dotProduct (sys.endpointMap N k u) (sys.Q k *ᵥ sys.endpointMap N k u) := by
    rw [hIcc, Finset.sum_insert hnotmem, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := by have := (Finset.mem_Icc.mp hi).2; omega
    rw [sys.endpointMap_orthoParamControl h hk1 hkN hik lam0,
      sys.endpointMap_jacobiLiftControl h 1 (by omega) (by omega) lam0]
  have h2_eq : 2 * sys.functionalQuad N 1 k u =
      2 * sys.functionalBilin N 1 (k - 1) u' u' +
        dotProduct (controlAt u k) (controlAt u k) -
        dotProduct (sys.endpointMap N k u) (sys.Q k *ᵥ sys.endpointMap N k u) := by
    rw [functionalQuad_apply, functionalBilin_apply, hctrl_split, hstate_split,
      show k - 1 + 1 = k by omega]
    ring
  rw [h2_eq]
  have hpref := sys.two_mul_functionalBilin_jacobiLiftControl h hQ 1 (by omega : k - 1 ≤ N) lam0 u'
  rw [show k - 1 + 1 = k by omega,
    sys.endpointMap_jacobiLiftControl h 1 (by omega) (by omega) lam0] at hpref
  have hterm1 : dotProduct (sys.flow1 1 k *ᵥ lam0) (sys.flow3 1 k *ᵥ lam0) =
      dotProduct lam0 (((sys.flow3 1 k)ᵀ * sys.flow1 1 k) *ᵥ lam0) := by
    rw [dotProduct_comm, dotProduct_mulVec_mulVec]
  have huk : dotProduct (controlAt u k) (controlAt u k) =
      dotProduct lam0 (((sys.flow3 1 k)ᵀ *
        ((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1)) *
        sys.flow3 1 k) *ᵥ lam0) := by
    rw [sys.controlAt_orthoParamControl_self hkN lam0, neg_mulVec, dotProduct_neg, neg_dotProduct,
      neg_neg, mulVec_mulVec, mulVec_mulVec, dotProduct_mulVec_mulVec]
    congr 2
    simp only [transpose_mul, GammaInv_def, Matrix.mul_assoc]
  have hQk : dotProduct (sys.endpointMap N k u) (sys.Q k *ᵥ sys.endpointMap N k u) =
      dotProduct lam0 (((sys.flow3 1 k)ᵀ * sys.Q k * sys.flow3 1 k) *ᵥ lam0) := by
    rw [sys.endpointMap_orthoParamControl h hk1 hkN le_rfl lam0, mulVec_mulVec,
      dotProduct_mulVec_mulVec, Matrix.mul_assoc]
  rw [hpref, hterm1, huk, hQk, QPerpMatrix_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mulVec, Matrix.sub_mulVec,
    dotProduct_add, dotProduct_sub]
  ring

/-- The negative inertia index of $\mathcal{Q}_k|_{V_{k-1}^\perp}$ equals that of the $n \times n$
matrix $\mathcal{Q}_k^\perp$. -/
theorem sigNeg_restrict_orthoConstrainedSubspace_eq_QPerpMatrix {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    sigNeg ((sys.restrictedQuad N 1 k).restrict (sys.orthoConstrainedSubspace N k)) =
      sigNeg (sys.QPerpMatrix k).toQuadraticForm' := by
  have heq : ((sys.QPerpMatrix k).toQuadraticForm').IsometryEquiv
      ((2 : ℝ) • ((sys.restrictedQuad N 1 k).restrict (sys.orthoConstrainedSubspace N k))) :=
    { toLinearEquiv := sys.orthoParamEquiv h hQ hk1 hkN
      map_app' := fun lam0 ↦ by
        rw [smul_apply, QuadraticMap.restrict_apply, smul_eq_mul]
        exact sys.two_mul_restrictedQuad_orthoParamMap h hQ hk1 hkN lam0 }
  rw [← QuadraticForm.sigNeg_smul_of_pos _ (by norm_num : (0 : ℝ) < 2),
    ← QuadraticMap.Equivalent.sigNeg_eq ⟨heq⟩]

/-- Explicit block formula for $M_k^{-1}$ at $s = 1$. -/
theorem stepMatrix_inv_eq_fromBlocks {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (k : ℕ) :
    (sys.stepMatrix 1 k)⁻¹ =
      Matrix.fromBlocks
        ((sys.propagator k (k + 1))ᵀ - sys.Q k * sys.propagator (k + 1) k * sys.Gamma k)
        (sys.Q k * sys.propagator (k + 1) k)
        (-(sys.propagator (k + 1) k * sys.Gamma k))
        (sys.propagator (k + 1) k) := by
  apply inv_eq_left_inv
  rw [sys.stepMatrix_def]
  have h1 : Matrix.fromBlocks
        ((sys.propagator k (k + 1))ᵀ - sys.Q k * sys.propagator (k + 1) k * sys.Gamma k)
        (sys.Q k * sys.propagator (k + 1) k)
        (-(sys.propagator (k + 1) k * sys.Gamma k))
        (sys.propagator (k + 1) k) =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (sys.Q k) 0 1 *
        Matrix.fromBlocks (sys.propagator k (k + 1))ᵀ 0
          (-(sys.propagator (k + 1) k * sys.Gamma k)) (sys.propagator (k + 1) k) := by
    rw [fromBlocks_multiply]
    congr 1 <;> simp [sub_eq_add_neg, Matrix.mul_assoc]
  rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc
    (Matrix.fromBlocks (sys.propagator k (k + 1))ᵀ 0 _ _)]
  have hL : Matrix.fromBlocks (sys.propagator k (k + 1))ᵀ 0
        (-(sys.propagator (k + 1) k * sys.Gamma k)) (sys.propagator (k + 1) k) *
      Matrix.fromBlocks (sys.propagator (k + 1) k)ᵀ 0
        (sys.Gamma k * (sys.propagator (k + 1) k)ᵀ) (sys.propagator k (k + 1)) = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    have hP1 : (sys.propagator k (k + 1))ᵀ * (sys.propagator (k + 1) k)ᵀ = 1 := by
      rw [← transpose_mul, sys.propagator_mul_cancel h k (k + 1), transpose_one]
    have hP2 : sys.propagator (k + 1) k * sys.propagator k (k + 1) = 1 :=
      sys.propagator_mul_cancel h k (k + 1)
    congr 1
    · rw [Matrix.zero_mul, add_zero, hP1]
    · simp
    · simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_eq_zero]
    · rw [Matrix.mul_zero, zero_add, hP2]
  rw [hL, Matrix.one_mul, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> simp

theorem stepMatrix_inv_mem_symplecticGroup {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    (sys.stepMatrix s k)⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  let M : Matrix.symplecticGroup (Fin n) ℝ :=
    ⟨sys.stepMatrix s k, sys.stepMatrix_mem_symplecticGroup h hQ s k⟩
  have hinv : (M⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 = (sys.stepMatrix s k)⁻¹ :=
    SymplecticGroup.coe_inv' M
  rw [← hinv]
  exact M⁻¹.2

theorem isLagrangian_flow_verticalSubspace {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    IsLagrangianSubspace ((verticalSubspace n).map (sys.flow s k).mulVecLin) :=
  isLagrangian_map_symplectic (sys.flow_mem_symplecticGroup h hQ s k)
    (isLagrangian_verticalSubspace n)

theorem isLagrangian_stepMatrix_inv_verticalSubspace {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    IsLagrangianSubspace ((verticalSubspace n).map (sys.stepMatrix s k)⁻¹.mulVecLin) :=
  isLagrangian_map_symplectic (sys.stepMatrix_inv_mem_symplecticGroup h hQ s k)
    (isLagrangian_verticalSubspace n)

/-- The Maslov form $m(\Phi_k(\Pi), M_k^{-1}(\Pi), \Pi)$ has the same negative inertia index as
the matrix $\mathcal{Q}_k^\perp$. -/
theorem sigNeg_maslovForm_eq_QPerpMatrix {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (k : ℕ) :
    sigNeg (maslovForm
      ((verticalSubspace n).map (sys.flow 1 k).mulVecLin)
      ((verticalSubspace n).map (sys.stepMatrix 1 k)⁻¹.mulVecLin)
      (verticalSubspace n)
      (sys.isLagrangian_flow_verticalSubspace h hQ 1 k)
      (sys.isLagrangian_stepMatrix_inv_verticalSubspace h hQ 1 k)
      (isLagrangian_verticalSubspace n)) =
      sigNeg (sys.QPerpMatrix k).toQuadraticForm' := by
  let Λ₁ := (verticalSubspace n).map (sys.flow 1 k).mulVecLin
  let Λ₂ := (verticalSubspace n).map (sys.stepMatrix 1 k)⁻¹.mulVecLin
  let Λ₃ := verticalSubspace n
  have h₁ := sys.isLagrangian_flow_verticalSubspace h hQ 1 k
  have h₂ := sys.isLagrangian_stepMatrix_inv_verticalSubspace h hQ 1 k
  have h₃ := isLagrangian_verticalSubspace n
  have hMinv_elim : ∀ w : Fin n → ℝ,
      (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim w 0 =
        Sum.elim
          (((sys.propagator k (k + 1))ᵀ - sys.Q k * sys.propagator (k + 1) k * sys.Gamma k) *ᵥ w)
          (-(sys.propagator (k + 1) k * sys.Gamma k) *ᵥ w) := fun w ↦ by
    rw [sys.stepMatrix_inv_eq_fromBlocks h k, mulVec_fromBlocks_sum_elim]
    simp only [mulVec_zero, add_zero]
  let wMap : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (-(sys.GammaInv k * sys.propagator k (k + 1) * sys.flow3 1 k)).mulVecLin
  have hMinv_wMap : ∀ lam0 : Fin n → ℝ,
      (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap lam0) 0 =
        Sum.elim
          (-(((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1) -
              sys.Q k) * sys.flow3 1 k) *ᵥ lam0)
          (sys.flow3 1 k *ᵥ lam0) := fun lam0 ↦ by
    rw [hMinv_elim]
    have hbot : -(sys.propagator (k + 1) k * sys.Gamma k) *ᵥ (wMap lam0) =
        sys.flow3 1 k *ᵥ lam0 := by
      simp only [wMap, mulVecLin_apply, Matrix.neg_mul, neg_mulVec, mulVec_neg, neg_neg,
        mulVec_mulVec]
      have hG : sys.propagator (k + 1) k * sys.Gamma k *
          (sys.GammaInv k * sys.propagator k (k + 1) * sys.flow3 1 k) = sys.flow3 1 k := by
        calc sys.propagator (k + 1) k * sys.Gamma k *
              (sys.GammaInv k * sys.propagator k (k + 1) * sys.flow3 1 k)
            = sys.propagator (k + 1) k * (sys.Gamma k * sys.GammaInv k) *
                sys.propagator k (k + 1) * sys.flow3 1 k := by simp only [Matrix.mul_assoc]
          _ = sys.propagator (k + 1) k * sys.propagator k (k + 1) * sys.flow3 1 k := by
              rw [sys.Gamma_mul_GammaInv h k, Matrix.mul_one]
          _ = sys.flow3 1 k := by rw [sys.propagator_mul_cancel h k (k + 1), Matrix.one_mul]
      rw [hG]
    have htop : ((sys.propagator k (k + 1))ᵀ - sys.Q k * sys.propagator (k + 1) k * sys.Gamma k) *ᵥ
          (wMap lam0) =
        -(((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1) - sys.Q k) *
          sys.flow3 1 k) *ᵥ lam0 := by
      simp only [wMap, mulVecLin_apply, mulVec_mulVec]
      congr 1
      calc ((sys.propagator k (k + 1))ᵀ - sys.Q k * sys.propagator (k + 1) k * sys.Gamma k) *
            -(sys.GammaInv k * sys.propagator k (k + 1) * sys.flow3 1 k)
          = -((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1) *
              sys.flow3 1 k) +
            sys.Q k * (sys.propagator (k + 1) k * (sys.Gamma k * sys.GammaInv k) *
              sys.propagator k (k + 1)) * sys.flow3 1 k := by
            rw [Matrix.mul_neg, Matrix.sub_mul, neg_sub, sub_eq_add_neg, add_comm]
            simp only [Matrix.mul_assoc]
        _ = -((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1) *
              sys.flow3 1 k) + sys.Q k * sys.flow3 1 k := by
            rw [sys.Gamma_mul_GammaInv h k, Matrix.mul_one, sys.propagator_mul_cancel h k (k + 1),
              Matrix.mul_one]
        _ = -(((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1) -
              sys.Q k) * sys.flow3 1 k) := by
            rw [Matrix.sub_mul, neg_sub, sub_eq_add_neg, add_comm]
    rw [htop, hbot]
  let f : (Fin n → ℝ) →ₗ[ℝ] ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) :=
    { toFun := fun lam0 ↦
        ⟨(sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap lam0) 0, by
          refine ⟨Submodule.mem_sup.mpr ⟨sys.flow 1 k *ᵥ Sum.elim lam0 0,
              ⟨Sum.elim lam0 0, sum_elim_zero_mem_verticalSubspace lam0, rfl⟩,
              Sum.elim (-(((sys.propagator k (k + 1))ᵀ * sys.GammaInv k *
                  sys.propagator k (k + 1) - sys.Q k) * sys.flow3 1 k) *ᵥ lam0 -
                sys.flow1 1 k *ᵥ lam0) 0,
              sum_elim_zero_mem_verticalSubspace _, ?_⟩,
            ⟨Sum.elim (wMap lam0) 0, sum_elim_zero_mem_verticalSubspace _, rfl⟩⟩
          rw [sys.flow_mulVec_sum_elim_zero, hMinv_wMap]
          ext (i | i) <;> simp⟩
      map_add' := fun a b ↦ Subtype.ext (by
        have hsum : (Sum.elim (wMap (a + b)) 0 : Fin n ⊕ Fin n → ℝ) =
            Sum.elim (wMap a) 0 + Sum.elim (wMap b) 0 := by
          ext (i | i) <;> simp [map_add]
        change (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap (a + b)) 0 =
          (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap a) 0 +
            (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap b) 0
        rw [hsum, mulVec_add])
      map_smul' := fun c a ↦ Subtype.ext (by
        have hsm : (Sum.elim (wMap (c • a)) 0 : Fin n ⊕ Fin n → ℝ) =
            c • Sum.elim (wMap a) 0 := by
          ext (i | i) <;> simp [map_smul]
        change (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap (c • a)) 0 =
          c • ((sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap a) 0)
        rw [hsm, mulVec_smul]) }
  have hsurj : Function.Surjective f := by
    rintro ⟨p, ⟨hp13, ⟨q₂, hq₂, hq₂p⟩⟩⟩
    rcases Submodule.mem_sup.mp hp13 with ⟨_, ⟨q₁, hq₁, rfl⟩, p₃, hp₃, hp_sum⟩
    rw [eq_sum_elim_zero_of_mem_verticalSubspace hq₁,
      eq_sum_elim_zero_of_mem_verticalSubspace hp₃] at hp_sum
    rw [eq_sum_elim_zero_of_mem_verticalSubspace hq₂] at hq₂p
    let lam0 : Fin n → ℝ := fun i ↦ q₁ (Sum.inl i)
    let w : Fin n → ℝ := fun i ↦ q₂ (Sum.inl i)
    have hbot : -(sys.propagator (k + 1) k * sys.Gamma k) *ᵥ w = sys.flow3 1 k *ᵥ lam0 := by
      ext i
      have h1 := congrFun (hp_sum.trans hq₂p.symm) (Sum.inr i)
      simp only [mulVecLin_apply, sys.flow_mulVec_sum_elim_zero, hMinv_elim] at h1
      simpa using h1.symm
    have hw : w = wMap lam0 := by
      have h1 := congrArg (-(sys.GammaInv k * sys.propagator k (k + 1)) *ᵥ ·) hbot
      simp only [Matrix.neg_mul, neg_mulVec, mulVec_neg, neg_neg, mulVec_mulVec] at h1
      have hcancel : sys.GammaInv k * sys.propagator k (k + 1) *
          (sys.propagator (k + 1) k * sys.Gamma k) = 1 := by
        calc sys.GammaInv k * sys.propagator k (k + 1) *
              (sys.propagator (k + 1) k * sys.Gamma k)
            = sys.GammaInv k * (sys.propagator k (k + 1) * sys.propagator (k + 1) k) *
                sys.Gamma k := by simp only [Matrix.mul_assoc]
          _ = sys.GammaInv k * sys.Gamma k := by
              rw [sys.propagator_mul_cancel h (k + 1) k, Matrix.mul_one]
          _ = 1 := sys.GammaInv_mul_Gamma h k
      rw [hcancel, one_mulVec] at h1
      simp only [wMap, mulVecLin_apply, neg_mulVec, Matrix.mul_assoc] at h1 ⊢
      exact h1
    refine ⟨lam0, Subtype.ext ?_⟩
    change (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap lam0) 0 = p
    rw [← hw]
    exact hq₂p
  have hcomp : ∀ lam0 : Fin n → ℝ,
      maslovForm Λ₁ Λ₂ Λ₃ h₁ h₂ h₃ (f lam0) = (sys.QPerpMatrix k).toQuadraticForm' lam0 := by
    intro lam0
    let nu := -(((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1) -
      sys.Q k) * sys.flow3 1 k) *ᵥ lam0 - sys.flow1 1 k *ᵥ lam0
    have hadd : sys.flow 1 k *ᵥ Sum.elim lam0 0 + Sum.elim nu 0 = (f lam0).1 := by
      change sys.flow 1 k *ᵥ Sum.elim lam0 0 + Sum.elim nu 0 =
        (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap lam0) 0
      rw [sys.flow_mulVec_sum_elim_zero, hMinv_wMap]
      ext (i | i) <;> simp [nu]
    rw [maslovForm_apply_of_add h₁ h₂ h₃
        ⟨Sum.elim lam0 0, sum_elim_zero_mem_verticalSubspace lam0, rfl⟩
        (sum_elim_zero_mem_verticalSubspace nu) hadd,
      mulVecLin_apply, sys.flow_mulVec_sum_elim_zero, stdSymplecticBilin_sum_elim,
      dotProduct_zero, zero_sub]
    simp only [nu, neg_mulVec, sub_dotProduct, neg_dotProduct, neg_sub,
      Matrix.toQuadraticForm'_apply, QPerpMatrix_def]
    rw [add_mulVec, dotProduct_add,
      dotProduct_comm (sys.flow1 1 k *ᵥ lam0) (sys.flow3 1 k *ᵥ lam0),
      dotProduct_mulVec_mulVec,
      dotProduct_comm _ (sys.flow3 1 k *ᵥ lam0),
      dotProduct_mulVec_mulVec]
    simp only [mul_assoc]
    ring
  have hker : LinearMap.ker f ≤ ((sys.QPerpMatrix k).toQuadraticForm').radical := by
    intro lam0 hlam0
    rw [LinearMap.mem_ker] at hlam0
    have hf0 : (f lam0).1 = 0 := congrArg Subtype.val hlam0
    change (sys.stepMatrix 1 k)⁻¹ *ᵥ Sum.elim (wMap lam0) 0 = 0 at hf0
    rw [hMinv_wMap] at hf0
    have hflow3_0 : sys.flow3 1 k *ᵥ lam0 = 0 :=
      funext fun i ↦ congrFun hf0 (Sum.inr i)
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
    apply LinearMap.ext
    intro z
    have hQsymm := sys.isSymm_QPerpMatrix h hQ k
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, LinearMap.zero_apply]
    simp only [Matrix.toQuadraticForm'_apply, mulVec_add, add_dotProduct, dotProduct_add]
    have hmul0 : sys.QPerpMatrix k *ᵥ lam0 = 0 := by
      rw [QPerpMatrix_def, add_mulVec, ← sys.flow1_transpose_mul_flow3 h hQ 1 k,
        ← mulVec_mulVec, hflow3_0, mulVec_zero, zero_add, ← mulVec_mulVec, hflow3_0, mulVec_zero]
    have hsymm_dot : dotProduct lam0 (sys.QPerpMatrix k *ᵥ z) =
        dotProduct (sys.QPerpMatrix k *ᵥ lam0) z := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQsymm.eq]
    rw [hsymm_dot, hmul0, zero_dotProduct, dotProduct_zero, dotProduct_zero]; ring
  have hlift := QuadraticForm.sigNeg_lift ((sys.QPerpMatrix k).toQuadraticForm')
    (LinearMap.ker f) hker
  let e : ((Fin n → ℝ) ⧸ LinearMap.ker f) ≃ₗ[ℝ]
      ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) :=
    LinearMap.quotKerEquivOfSurjective f hsurj
  have heq : (((sys.QPerpMatrix k).toQuadraticForm').lift (LinearMap.ker f) hker).IsometryEquiv
      (maslovForm Λ₁ Λ₂ Λ₃ h₁ h₂ h₃) :=
    { toLinearEquiv := e
      map_app' := fun q ↦ by
        obtain ⟨lam0, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact hcomp lam0 }
  rw [← QuadraticMap.Equivalent.sigNeg_eq ⟨heq⟩, hlift]

/-- **Lemma 4**: the negative inertia index of $\mathcal{Q}_k$ restricted to $V_{k-1}^\perp$
coincides with the negative inertia index of the Maslov form
$m(\Phi_k(\Pi), M_k^{-1}(\Pi), \Pi)$. -/
theorem sigNeg_restrict_orthoConstrainedSubspace_eq_maslovForm {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    sigNeg ((sys.restrictedQuad N 1 k).restrict (sys.orthoConstrainedSubspace N k)) =
      sigNeg (maslovForm
        ((verticalSubspace n).map (sys.flow 1 k).mulVecLin)
        ((verticalSubspace n).map (sys.stepMatrix 1 k)⁻¹.mulVecLin)
        (verticalSubspace n)
        (sys.isLagrangian_flow_verticalSubspace h hQ 1 k)
        (sys.isLagrangian_stepMatrix_inv_verticalSubspace h hQ 1 k)
        (isLagrangian_verticalSubspace n)) := by
  rw [sys.sigNeg_restrict_orthoConstrainedSubspace_eq_QPerpMatrix h hQ hk1 hkN,
    sys.sigNeg_maslovForm_eq_QPerpMatrix h hQ k]

/-! ### 6. Theorem 1, Corollary 1 (index part), and Remark 1 -/

/-- Recursive index formula for truncated horizons $0 \le m \le N$. -/
theorem sigNeg_restrictedQuad_eq_sum {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N m : ℕ} (hm : m ≤ N) :
    sigNeg (sys.restrictedQuad N 1 m) =
      ∑ k ∈ Finset.Icc 1 m,
        (sigNeg (sys.QPerpMatrix k).toQuadraticForm' +
          Module.finrank ℝ (LinearMap.ker (sys.flow3 1 k).mulVecLin)) := by
  induction m with
  | zero =>
    have hsub : Subsingleton (sys.constrainedSubspace N 0) := by
      rw [sys.constrainedSubspace_zero h N]; infer_instance
    have hzero : ∀ u : sys.constrainedSubspace N 0, sys.restrictedQuad N 1 0 u = 0 := fun u ↦ by
      rw [Subsingleton.elim u 0, map_zero]
    rw [sigNeg_eq_zero_of_eq_zero hzero]
    simp
  | succ m ih =>
    have hstep := sigNeg_eq_add_orthogonal (sys.restrictedQuad N 1 (m + 1))
      (sys.constrainedSubspaceIn N (m + 1))
    have h1 : sigNeg ((sys.restrictedQuad N 1 (m + 1)).restrict
        (sys.constrainedSubspaceIn N (m + 1))) = sigNeg (sys.restrictedQuad N 1 m) :=
      (QuadraticMap.Equivalent.sigNeg_eq ⟨sys.restrictedQuadInIsometryEquiv N 1 m⟩).symm
    have h2 : sigNeg ((sys.restrictedQuad N 1 (m + 1)).restrict
        (LinearMap.BilinForm.orthogonal (sys.restrictedQuad N 1 (m + 1)).polarBilin
          (sys.constrainedSubspaceIn N (m + 1)))) =
        sigNeg (sys.QPerpMatrix (m + 1)).toQuadraticForm' :=
      sys.sigNeg_restrict_orthoConstrainedSubspace_eq_QPerpMatrix h hQ (Nat.succ_pos m) hm
    let W := sys.constrainedSubspaceIn N (m + 1) ⊓
      LinearMap.BilinForm.orthogonal (sys.restrictedQuad N 1 (m + 1)).polarBilin
        (sys.constrainedSubspaceIn N (m + 1))
    have hbot : Submodule.comap W.subtype
        (W ⊓ (sys.restrictedQuad N 1 (m + 1)).radical) = ⊥ := by
      change Submodule.comap
          (sys.constrainedSubspaceIn N (m + 1) ⊓ sys.orthoConstrainedSubspace N (m + 1)).subtype
          (sys.constrainedSubspaceIn N (m + 1) ⊓ sys.orthoConstrainedSubspace N (m + 1) ⊓
            (sys.restrictedQuad N 1 (m + 1)).radical) = ⊥
      rw [sys.interOrtho_inf_radical_eq_bot h hQ hm, Submodule.comap_bot, Submodule.ker_subtype]
    have h3 : Module.finrank ℝ (W ⧸ Submodule.comap W.subtype
          (W ⊓ (sys.restrictedQuad N 1 (m + 1)).radical)) =
        Module.finrank ℝ (LinearMap.ker (sys.flow3 1 (m + 1)).mulVecLin) := by
      rw [hbot, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq]
      exact sys.finrank_interOrtho_eq_finrank_ker_flow3 h hQ (by omega : m ≤ N)
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hstep, h1, h2, h3, ih (by omega), hIcc, Finset.sum_insert hnotmem]
    omega

/-- **Theorem 1** (`\label{thm:index}`, equation `(6)`): the negative inertia index of the LQR
quadratic functional $\mathcal{J}$ restricted to solutions with $x_0 = x_{N+1} = 0$ equals
$$\sum_{k=1}^N \left(\mathrm{ind}^- \mathcal{Q}_k^\perp + \dim \ker \Phi_k^3\right).$$ -/
theorem thm_index {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (hQ : sys.IsSymmetricQ) (N : ℕ) :
    sigNeg (sys.restrictedQuad N 1 N) =
      ∑ k ∈ Finset.Icc 1 N,
        (sigNeg (sys.QPerpMatrix k).toQuadraticForm' +
          Module.finrank ℝ (LinearMap.ker (sys.flow3 1 k).mulVecLin)) :=
  sys.sigNeg_restrictedQuad_eq_sum h hQ le_rfl

/-- Equality of negative inertia indices between the constrained LQR functional
$\mathcal{J}_s|_{\ker E^{N+1}}$ and the associated block Jacobi matrix $\mathcal{I}_s$. -/
theorem sigNeg_restrictedQuad_eq_sigNeg_jacobiMatrix {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) (s : ℝ) :
    sigNeg (sys.restrictedQuad N s N) = sigNeg (sys.jacobiMatrix N s).toQuadraticForm' := by
  let e : sys.constrainedSubspace N N ≃ₗ[ℝ] (Fin N × Fin n → ℝ) :=
    { toFun := fun u ↦ sys.interiorStateMap N u.1
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp
      invFun := fun y ↦ ⟨sys.controlOfState N y, by
        rw [sys.mem_constrainedSubspace_iff, controlFiltration_top]
        exact ⟨Submodule.mem_top, sys.controlOfState_mem_ker h y⟩⟩
      left_inv := fun u ↦ Subtype.ext (sys.controlOfState_interiorStateMap h
        ((sys.mem_constrainedSubspace_iff N N u.1).mp u.2).2)
      right_inv := fun y ↦ sys.interiorStateMap_controlOfState h y }
  have hiso : ((2 : ℝ) • sys.restrictedQuad N s N).IsometryEquiv
      (sys.jacobiMatrix N s).toQuadraticForm' :=
    { toLinearEquiv := e
      map_app' := fun u ↦ by
        rw [smul_apply, smul_eq_mul, restrictedQuad_apply, Matrix.toQuadraticForm'_apply]
        have hu : sys.endpointMap N (N + 1) u.1 = 0 :=
          ((sys.mem_constrainedSubspace_iff N N u.1).mp u.2).2
        exact (sys.two_mul_functionalQuad_eq_jacobiMatrix_eval h s hu).symm }
  rw [← QuadraticForm.sigNeg_smul_of_pos _ (by norm_num : (0 : ℝ) < 2),
    QuadraticMap.Equivalent.sigNeg_eq ⟨hiso⟩]

/-- **Theorem 1 (matrix form)**: negative inertia index of the block Jacobi matrix $\mathcal{I}_1$
associated to an LQR system. -/
theorem sigNeg_jacobiMatrix_eq_sum {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (hQ : sys.IsSymmetricQ) (N : ℕ) :
    sigNeg (sys.jacobiMatrix N 1).toQuadraticForm' =
      ∑ k ∈ Finset.Icc 1 N,
        (sigNeg (sys.QPerpMatrix k).toQuadraticForm' +
          Module.finrank ℝ (LinearMap.ker (sys.flow3 1 k).mulVecLin)) := by
  rw [← sys.sigNeg_restrictedQuad_eq_sigNeg_jacobiMatrix h N 1, sys.thm_index h hQ N]

/-- Shifted LQR system replacing $Q_k$ by $Q_k + \lambda^* I_n$ (Remark 1). -/
def shiftQ (sys : LQRSystem n) (lam : ℝ) : LQRSystem n where
  A := sys.A
  B := sys.B
  Q k := sys.Q k + lam • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem shiftQ_invertibilityAssumption {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (lam : ℝ) :
    (sys.shiftQ lam).InvertibilityAssumption := by
  rw [invertibilityAssumption_iff]
  exact sys.invertibilityAssumption_iff.mp h

theorem shiftQ_isSymmetricQ {sys : LQRSystem n} (hQ : sys.IsSymmetricQ) (lam : ℝ) :
    (sys.shiftQ lam).IsSymmetricQ := by
  rw [isSymmetricQ_iff]
  intro k
  change (sys.Q k + lam • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
    sys.Q k + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [transpose_add, transpose_smul, transpose_one, (hQ.apply k).eq]

theorem jacobiMatrix_shiftQ (sys : LQRSystem n) (N : ℕ) (lam : ℝ) :
    (sys.shiftQ lam).jacobiMatrix N 1 =
      sys.jacobiMatrix N 1 - lam • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [jacobiMatrix_def, blockJacobiMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, Fin.ext_iff]
  by_cases hij : i.val = j.val
  · have hij' : i = j := Fin.ext hij
    subst hij'
    simp only [↓reduceIte, true_and, jacobiS_def, one_smul, Matrix.sub_apply, Matrix.add_apply]
    have hG : (sys.shiftQ lam).GammaInv i.val = sys.GammaInv i.val := by
      rw [GammaInv_def, GammaInv_def]; rfl
    have hG1 : (sys.shiftQ lam).GammaInv (i.val + 1) = sys.GammaInv (i.val + 1) := by
      rw [GammaInv_def, GammaInv_def]; rfl
    have hP : (sys.shiftQ lam).propagator (i.val + 1) (i.val + 2) =
        sys.propagator (i.val + 1) (i.val + 2) := by
      simp only [propagator_succ_right, shiftQ]
    have hQ' : (sys.shiftQ lam).Q (i.val + 1) = sys.Q (i.val + 1) + lam • 1 := rfl
    rw [hG, hG1, hP, hQ']
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
    ring
  · have hR : ∀ k : Fin N, (sys.shiftQ lam).jacobiR k = sys.jacobiR k := fun k ↦ by
      rw [jacobiR_def, jacobiR_def, GammaInv_def, GammaInv_def]
      simp only [propagator_succ_right, shiftQ]
    simp [hij, hR]

end LQRSystem

/-- **Corollary 1 (index formula)**: negative inertia index of a symmetric block Jacobi matrix
$\mathcal{I}$ with invertible superdiagonal blocks $R_k$. -/
theorem cor_index_blockJacobiMatrix {n N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ k : Fin N, (S k).IsSymm) (hR : ∀ k : Fin N, IsUnit (R k).det) :
    sigNeg (blockJacobiMatrix S R).toQuadraticForm' =
      ∑ k : Fin N,
        (sigNeg (((LQRSystem.ofBlockJacobi S R).flow3 1 (k.val + 1))ᵀ * (S k - 1) *
            (LQRSystem.ofBlockJacobi S R).flow3 1 (k.val + 1) +
          ((LQRSystem.ofBlockJacobi S R).flow3 1 (k.val + 1))ᵀ *
            (LQRSystem.ofBlockJacobi S R).flow1 1 (k.val + 1)).toQuadraticForm' +
          Module.finrank ℝ (LinearMap.ker
            ((LQRSystem.ofBlockJacobi S R).flow3 1 (k.val + 1)).mulVecLin)) := by
  let sys := LQRSystem.ofBlockJacobi S R
  have hinv := LQRSystem.invertibilityAssumption_ofBlockJacobi S R hR
  have hQ := LQRSystem.isSymmetricQ_ofBlockJacobi S R hS
  rw [← LQRSystem.jacobiMatrix_ofBlockJacobi S R, sys.sigNeg_jacobiMatrix_eq_sum hinv hQ N]
  refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb hab ↦ by
      simp only [Finset.mem_Icc] at ha hb
      have hval := congrArg Fin.val hab
      dsimp only at hval; omega)
    (fun k _ ↦ ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk
      have hsucc : k - 1 + 1 = k := by omega
      have hQperp := LQRSystem.QPerpMatrix_ofBlockJacobi_succ S R ⟨k - 1, by omega⟩
      dsimp only [sys]
      rw [hsucc] at hQperp ⊢
      rw [hQperp])

private theorem sigNeg_diagonal_toQuadraticForm' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) :
    sigNeg (Matrix.diagonal d).toQuadraticForm' =
      (Finset.univ.filter (fun i : ι ↦ d i < 0)).card := by
  let A : Submodule ℝ (ι → ℝ) :=
    { carrier := {x | ∀ i, ¬ d i < 0 → x i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {x y} hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun c {x} hx i hi ↦ by simp [hx i hi] }
  let B : Submodule ℝ (ι → ℝ) :=
    { carrier := {x | ∀ i, d i < 0 → x i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {x y} hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun c {x} hx i hi ↦ by simp [hx i hi] }
  have hAB : IsCompl A B := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxA, hxB⟩
      rw [Submodule.mem_bot]
      ext i
      by_cases hi : d i < 0
      · exact hxB i hi
      · exact hxA i hi
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr
        ⟨fun i ↦ if d i < 0 then x i else 0, fun i hi ↦ by simp [hi],
         fun i ↦ if d i < 0 then 0 else x i, fun i hi ↦ by simp [hi], ?_⟩
      ext i; by_cases hi : d i < 0 <;> simp [hi]
  have hdiag_eval : ∀ x : ι → ℝ,
      (Matrix.diagonal d).toQuadraticForm' x = ∑ i : ι, d i * (x i) ^ 2 := fun x ↦ by
    rw [Matrix.toQuadraticForm'_apply]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hA_neg : ((-(Matrix.diagonal d).toQuadraticForm').restrict A).PosDef := by
    intro x hx
    change 0 < -(Matrix.diagonal d).toQuadraticForm' x.1
    rw [hdiag_eval, ← Finset.sum_neg_distrib]
    have hx_ne : x.1 ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x.1 i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx_ne (funext hall)
    have hdi₀ : d i₀ < 0 := by
      by_contra hnot
      exact hi₀ (x.2 i₀ hnot)
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : d i < 0
      · have hsq : 0 ≤ (x.1 i) ^ 2 := sq_nonneg _
        nlinarith
      · rw [x.2 i hi]; norm_num
    · have hsq : 0 < (x.1 i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      nlinarith
  have hB_nonneg : ∀ x ∈ B, 0 ≤ (Matrix.diagonal d).toQuadraticForm' x := by
    intro x hx
    rw [hdiag_eval]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : d i < 0
    · rw [hx i hi]; norm_num
    · push Not at hi
      exact mul_nonneg hi (sq_nonneg _)
  rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _ hAB hA_neg hB_nonneg]
  let e : A ≃ₗ[ℝ] ({i : ι // d i < 0} → ℝ) :=
    { toFun := fun x i ↦ x.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨fun i ↦ if hi : d i < 0 then y ⟨i, hi⟩ else 0,
        fun i hi ↦ by simp [hi]⟩
      left_inv := fun x ↦ Subtype.ext (by
        ext i; by_cases hi : d i < 0
        · simp [hi]
        · simp [hi, x.2 i hi])
      right_inv := fun y ↦ by ext ⟨i, hi⟩; simp [hi] }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
    Module.finrank_self, mul_one, Finset.card_univ, Fintype.card_subtype]

/-- For any real symmetric matrix $M$ and $\lambda^* \in \mathbb{R}$, the negative inertia index of
$M - \lambda^* I$ equals the number of eigenvalues of $M$ strictly smaller than $\lambda^*$. -/
theorem sigNeg_sub_smul_one_eq_card_eigenvalues_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (lam : ℝ) :
    sigNeg (M - lam • (1 : Matrix ι ι ℝ)).toQuadraticForm' =
      (Finset.univ.filter (fun i : ι ↦ hM.eigenvalues i < lam)).card := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary.1
  have hU_mul : U * Uᵀ = 1 := by
    have hu : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
  have hU_unit : IsUnit U.det := by
    have hdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Uᵀ.det, hdet⟩
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have hs := hM.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
  have hshift : M - lam • (1 : Matrix ι ι ℝ) =
      U * Matrix.diagonal (fun i ↦ hM.eigenvalues i - lam) * Uᵀ := by
    have hdiag : Matrix.diagonal (fun i ↦ hM.eigenvalues i - lam) =
        Matrix.diagonal hM.eigenvalues - lam • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [hspec]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU_mul]
  rw [hshift, QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivCongr hU_unit _⟩,
    sigNeg_diagonal_toQuadraticForm']
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_lt_zero]

/-- A real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) : M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

/-- **Remark 1 (LQR form)**: shifting $Q_k \mapsto Q_k + \lambda^* I_n$ computes the number of
eigenvalues of the LQR block Jacobi matrix $\mathcal{I}$ strictly smaller than $\lambda^*$. -/
theorem LQRSystem.card_eigenvalues_lt_jacobiMatrix {n N : ℕ} {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (lam : ℝ) :
    (Finset.univ.filter (fun i : Fin N × Fin n ↦
      (isHermitian_of_isSymm (sys.isSymm_jacobiMatrix hQ N 1)).eigenvalues i < lam)).card =
      ∑ k ∈ Finset.Icc 1 N,
        (sigNeg ((sys.shiftQ lam).QPerpMatrix k).toQuadraticForm' +
          Module.finrank ℝ (LinearMap.ker ((sys.shiftQ lam).flow3 1 k).mulVecLin)) := by
  rw [← sigNeg_sub_smul_one_eq_card_eigenvalues_lt
      (isHermitian_of_isSymm (sys.isSymm_jacobiMatrix hQ N 1)) lam,
    ← sys.jacobiMatrix_shiftQ N lam,
    (sys.shiftQ lam).sigNeg_jacobiMatrix_eq_sum
      (sys.shiftQ_invertibilityAssumption h lam) (sys.shiftQ_isSymmetricQ hQ lam) N]

/-- **Remark 1 (Block Jacobi form)**: shifting $S_k \mapsto S_k - \lambda^* I_n$ computes the
number of eigenvalues of a symmetric block Jacobi matrix $\mathcal{I}$ strictly smaller than
$\lambda^*$. -/
theorem card_eigenvalues_lt_blockJacobiMatrix {n N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ k : Fin N, (S k).IsSymm) (hR : ∀ k : Fin N, IsUnit (R k).det) (lam : ℝ) :
    (Finset.univ.filter (fun i : Fin N × Fin n ↦
      (isHermitian_of_isSymm
        (isSymm_blockJacobiMatrix (R := R) hS)).eigenvalues i < lam)).card =
      ∑ k : Fin N,
        (sigNeg (((LQRSystem.ofBlockJacobi (fun j ↦ S j - lam • 1) R).flow3 1 (k.val + 1))ᵀ *
            (S k - lam • 1 - 1) *
            (LQRSystem.ofBlockJacobi (fun j ↦ S j - lam • 1) R).flow3 1 (k.val + 1) +
          ((LQRSystem.ofBlockJacobi (fun j ↦ S j - lam • 1) R).flow3 1 (k.val + 1))ᵀ *
            (LQRSystem.ofBlockJacobi (fun j ↦ S j - lam • 1) R).flow1 1
              (k.val + 1)).toQuadraticForm' +
          Module.finrank ℝ (LinearMap.ker
            ((LQRSystem.ofBlockJacobi (fun j ↦ S j - lam • 1) R).flow3 1
              (k.val + 1)).mulVecLin)) := by
  have hshift : blockJacobiMatrix S R - lam • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) =
      blockJacobiMatrix (fun j ↦ S j - lam • 1) R := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [blockJacobiMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Prod.mk.injEq, Fin.ext_iff]
    by_cases hij : i.val = j.val
    · simp [hij]
    · simp [hij]
  have hS' : ∀ k : Fin N, (S k - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := fun k ↦ by
    rw [IsSymm, transpose_sub, transpose_smul, transpose_one, (hS k).eq]
  rw [← sigNeg_sub_smul_one_eq_card_eigenvalues_lt
      (isHermitian_of_isSymm (isSymm_blockJacobiMatrix (R := R) hS)) lam,
    hshift, cor_index_blockJacobiMatrix (fun j ↦ S j - lam • 1) R hS' hR]

end

end Papers.arxiv_2212_07642
