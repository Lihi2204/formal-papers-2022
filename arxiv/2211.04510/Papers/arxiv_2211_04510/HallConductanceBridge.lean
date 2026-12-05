module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.RestrictedCommutator
public import Papers.arxiv_2211_04510.MajoranaConductance
public import Papers.arxiv_2211_04510.Section2BandTheory
public import Papers.arxiv_2211_04510.MajoranaDoubling
public import Papers.arxiv_2211_04510.ChernInsulatorWitness
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# End-to-End Hall Conductance and Chiral Central Charge Bridge

Connects the many-body Gaussian-state entanglement commutator formulas (`Section2BandTheory`,
`EntanglementConductance`, `MajoranaConductance`) with the large-disk restricted logarithmic
commutator limits (`RestrictedCommutator`) and the QWZ Chern insulator witness
(`ChernInsulatorWitness`):

- `thermalHall_gaussianState_majorana_commutator`: discharging `hcorr` in
  `thermalHall_majorana_commutator` via `gaussianState_majorana_twoPoint`.
- `diskSite`, `operatorTrace_embedFinsetMatrix_eq_trace`, `embedFinsetMatrix_restrictedLog_disk`:
  exact finite-matrix ↔ infinite-lattice trace isomorphism on `diskSite σ S R` via
  `Matrix.IsHermitian.cfc_mul_eq_mul_cfc`.
- `dimerProjector`, `dimerProjector_restrictedMatrix_eigenvalue`: concrete rank-1 dimer projector
  witnessing the non-vacuity of the `(0, 1)` spectrum condition in `logRestrictedProj_eq_tsum`.
- `electricHall_peschel_eq_logRestrictedProj`, `thermalHall_peschel_eq_logRestrictedProj`,
  `electricHall_from_restricted_single_log`, `thermalHall_from_restricted_double_log`,
  `qwz_electricHall_from_restricted_single_log`, `qwz_thermalHall_from_restricted_double_log`:
  exact finite-disk Peschel-to-`logRestrictedProj` bridges, unconditional iterated limits
  (Eqs. 2.5, 2.7, 3.7, 3.11), and QWZ instantiations.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate ENNReal NNReal InnerProductSpace lp Polynomial

namespace Papers.arxiv_2211_04510

/-! ### Section 1: Majorana Gaussian-State & Fidkowski Kernel Bridge -/

section MajoranaBridge

private lemma isHermitian_transpose {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Aᵀ.IsHermitian := by
  ext j k
  have h := congrArg (fun M : Matrix ι ι ℂ ↦ M k j) hA.eq
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

private lemma transpose_aeval_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p : ℂ[X]) : (Polynomial.aeval A p)ᵀ = Polynomial.aeval Aᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.transpose_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.transpose_smul, Matrix.transpose_pow]

private lemma cfc_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A)ᵀ = cfc f Aᵀ := by
  classical
  have hAT : Aᵀ.IsHermitian := isHermitian_transpose hA
  set s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ Aᵀ.finite_real_spectrum.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hA' : cfc f A = Polynomial.aeval A (q.map (algebraMap ℝ ℂ)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have hAT' : cfc f Aᵀ = Polynomial.aeval Aᵀ (q.map (algebraMap ℝ ℂ)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q Aᵀ hAT.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  rw [hA', hAT', transpose_aeval_matrix]

private lemma hermitianMatrixLog_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hermitianMatrixLog hA = cfc Real.log A := by
  have hd : Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hA.eigenvalues) =
      Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hermitianMatrixLog_def, hA.cfc_eq Real.log, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, hd]

private lemma hermitianMatrixLog_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : B = Aᵀ) :
    hermitianMatrixLog hB = (hermitianMatrixLog hA)ᵀ := by
  subst hAB; rw [hermitianMatrixLog_eq_cfc hA, hermitianMatrixLog_eq_cfc hB, cfc_transpose hA]

private lemma restrictedLog_oneSub_majoranaDouble {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set (ι ⊕ ι)) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) :
    let M := majoranaDoubleMatrix P
    let hMaj := majoranaDoubleMatrix_isHermitian hHerm
    restrictedLog Ω (1 - M) (Matrix.IsHermitian.sub Matrix.isHermitian_one hMaj) =
      (restrictedLog Ω M hMaj)ᵀ := by
  intro M hMaj
  have hχT : (spatialDiag Ω)ᵀ = spatialDiag Ω := by
    ext i j; simp only [Matrix.transpose_apply, spatialDiag_apply]; split_ifs <;> simp_all
  have hB : spatialDiag Ω * (1 - M) * spatialDiag Ω + (1 - spatialDiag Ω) =
      (spatialDiag Ω * M * spatialDiag Ω + (1 - spatialDiag Ω))ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, hχT, Matrix.mul_assoc, ← majoranaDoubleMatrix_particleHole P]
  rw [restrictedLog_def, restrictedLog_def]
  exact hermitianMatrixLog_transpose (restrictedExt_isHermitian Ω hMaj)
    (restrictedExt_isHermitian Ω (Matrix.IsHermitian.sub Matrix.isHermitian_one hMaj)) hB

private lemma I_smul_fidkowskiKernel_majoranaDouble {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set (ι ⊕ ι)) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) :
    let M := majoranaDoubleMatrix P
    let hMaj := majoranaDoubleMatrix_isHermitian hHerm
    Complex.I • fidkowskiKernel Ω M hMaj = peschelKernel Ω M hMaj := by
  intro M hMaj
  have hskew : (peschelKernel Ω M hMaj)ᵀ = -peschelKernel Ω M hMaj := by
    rw [peschelKernel_def, Matrix.transpose_sub, restrictedLog_oneSub_majoranaDouble Ω P hHerm,
      Matrix.transpose_transpose, neg_sub]
  rw [fidkowskiKernel_def, Matrix.transpose_smul, hskew, smul_neg, sub_neg_eq_add,
    ← two_smul ℂ, smul_smul, smul_smul, smul_smul]
  have hc : Complex.I * ((1 : ℂ) / 2) * 2 * (-Complex.I) = 1 := by
    calc Complex.I * ((1 : ℂ) / 2) * 2 * (-Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  rw [hc, one_smul]

/-- Gaussian-state reduction of the Majorana modular commutator expectation value
(Eq. 3.11), discharging `hcorr` in `thermalHall_majorana_commutator` directly via
`gaussianState_majorana_twoPoint`. -/
theorem thermalHall_gaussianState_majorana_commutator {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian)
    {A B C : Set (ι ⊕ ι)}
    [DecidablePred (· ∈ A ∪ B)] [DecidablePred (· ∈ B ∪ C)] [DecidablePred (· ∈ A ∪ B ∪ C)]
    {k_AB k_BC : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (hkAB_skew : k_ABᵀ = -k_AB)
    (hsuppAB_L : (1 - spatialDiag (A ∪ B)) * (Complex.I • k_AB) = 0)
    (hsuppAB_R : (Complex.I • k_AB) * (1 - spatialDiag (A ∪ B)) = 0)
    (hsuppBC_L : (1 - spatialDiag (B ∪ C)) * (Complex.I • k_BC) = 0)
    (hsuppBC_R : (Complex.I • k_BC) * (1 - spatialDiag (B ∪ C)) = 0) :
    let ψ := gaussianState hP hHerm
    let K_AB := majoranaQuadOp k_AB
    let K_BC := majoranaQuadOp k_BC
    let L_AB := Complex.I • k_AB
    let L_BC := Complex.I • k_BC
    let P_ABC := spatialDiag (A ∪ B ∪ C) * majoranaDoubleMatrix P * spatialDiag (A ∪ B ∪ C)
    (3 * Complex.I / Real.pi) * ⟪ψ, (K_AB ∘ₗ K_BC - K_BC ∘ₗ K_AB) ψ⟫_ℂ =
      (3 * Complex.I / (2 * Real.pi)) * (P_ABC * (L_AB * L_BC - L_BC * L_AB)).trace :=
  thermalHall_majorana_commutator hkAB_skew hsuppAB_L hsuppAB_R hsuppBC_L hsuppBC_R
    (gaussianState hP hHerm) (gaussianState_majorana_twoPoint hP hHerm)

end MajoranaBridge

/-! ### Section 2: Finite-Matrix ↔ Infinite-Lattice Trace Isomorphism & Dimer Witness -/

section DiskTraceBridge

/-- Finite lattice site index subtype for the disk `D_R = (diskTripartition S R).D_R`
paired with the orbital index `σ`. -/
abbrev diskSite (σ : Type*) [Fintype σ] (S : SectorPartition) (R : ℝ) : Type _ :=
  ↥((diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ))

theorem operatorTrace_embedFinsetMatrix_eq_trace {σ : Type*}
    (Ω : Finset (LatticeSite σ)) (M : Matrix Ω Ω ℂ) :
    (embedFinsetMatrix Ω M).operatorTrace = M.trace := by
  classical
  rw [embedFinsetMatrix_def, operatorTrace_sum_of_mem_traceClass _ _ fun j _ ↦ by
    rw [isTraceClassOp_def]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (ContinuousLinearMap.rankOne_mem_traceClass _ _)]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [operatorTrace_sum_of_mem_traceClass _ _ fun k _ ↦ by
    rw [isTraceClassOp_def]; exact Submodule.smul_mem _ _
      (ContinuousLinearMap.rankOne_mem_traceClass _ _)]
  have hterm (k : Ω) :
      (M j k • InnerProductSpace.rankOne ℂ (siteBasis j.1) (siteBasis k.1)).operatorTrace =
        if k.1 = j.1 then M j k else 0 := by
    rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
      inner_siteBasis]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.diag_apply]
  · intro k _ hkj
    have hne : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def diskIncludeMatrix {σ : Type*} [Fintype σ] [DecidableEq σ] {S : SectorPartition}
    {R : ℝ} {F : Finset (ℤ × ℤ)} :
    Matrix (diskSite σ S R) ↥(F ×ˢ (Finset.univ : Finset σ)) ℂ :=
  fun i j ↦ if i.1 = j.1 then 1 else 0

private lemma diskIncludeMatrix_conj_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : SectorPartition} {R : ℝ} {F : Finset (ℤ × ℤ)} (hFD : F ⊆ (diskTripartition S R).D_R) :
    (diskIncludeMatrix (σ := σ) (S := S) (R := R) (F := F))ᴴ *
      diskIncludeMatrix (σ := σ) (S := S) (R := R) (F := F) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diskIncludeMatrix, Matrix.one_apply]
  have hi : i.1 ∈ (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ) := by
    have := Finset.mem_product.mp i.2
    exact Finset.mem_product.mpr ⟨hFD this.1, this.2⟩
  rw [Finset.sum_eq_single ⟨i.1, hi⟩]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hne]
  · intro k _ hki
    have hne : k.1 ≠ i.1 := fun h ↦ hki (Subtype.ext h)
    simp [hne]
  · intro hni; exact absurd (Finset.mem_univ _) hni

private lemma diskIncludeMatrix_mul_conj {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : SectorPartition} {R : ℝ} {F : Finset (ℤ × ℤ)} :
    diskIncludeMatrix (σ := σ) (S := S) (R := R) (F := F) *
      (diskIncludeMatrix (σ := σ) (S := S) (R := R) (F := F))ᴴ =
      spatialDiag {x : diskSite σ S R | x.1.1 ∈ F} := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diskIncludeMatrix, spatialDiag_apply,
    Set.mem_ofPred_eq]
  by_cases hi : i.1.1 ∈ F
  · have hiF : i.1 ∈ F ×ˢ (Finset.univ : Finset σ) :=
      Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single ⟨i.1, hiF⟩]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · have hne : j.1 ≠ i.1 := fun h ↦ hij (Subtype.ext h.symm)
        simp [hij, hne]
    · intro k _ hki
      have hne : i.1 ≠ k.1 := fun h ↦ hki (Subtype.ext h.symm)
      simp [hne]
    · intro hni; exact absurd (Finset.mem_univ _) hni
  · have heq0 : ∀ k : ↥(F ×ˢ (Finset.univ : Finset σ)), i.1 ≠ k.1 := fun k h ↦
      hi (h ▸ (Finset.mem_product.mp k.2).1)
    have hsum0 : (∑ k : ↥(F ×ˢ (Finset.univ : Finset σ)),
        (if i.1 = k.1 then (1 : ℂ) else 0) * star (if j.1 = k.1 then (1 : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [heq0 k]
    rw [hsum0]; split_ifs <;> simp_all

private lemma embedFinsetMatrix_conj_diskInclude {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : SectorPartition} {R : ℝ} {F : Finset (ℤ × ℤ)} (hFD : F ⊆ (diskTripartition S R).D_R)
    (A : Matrix ↥(F ×ˢ (Finset.univ : Finset σ)) ↥(F ×ˢ (Finset.univ : Finset σ)) ℂ) :
    embedFinsetMatrix ((diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ))
      ((diskIncludeMatrix (σ := σ) (S := S) (R := R) (F := F)) * A *
        (diskIncludeMatrix (σ := σ) (S := S) (R := R) (F := F))ᴴ) =
      embedFinsetMatrix (F ×ˢ (Finset.univ : Finset σ)) A := by
  classical
  refine ext_clm_siteBasis fun i j ↦ ?_
  rw [inner_embedFinsetMatrix, inner_embedFinsetMatrix]
  let V : Matrix (diskSite σ S R) ↥(F ×ˢ (Finset.univ : Finset σ)) ℂ := diskIncludeMatrix
  have hVA : ∀ a b : diskSite σ S R,
      (V * A * Vᴴ) a b = if ha : a.1.1 ∈ F then
        (if hb : b.1.1 ∈ F then A ⟨a.1, Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩⟩
          ⟨b.1, Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩⟩ else 0) else 0 := fun a b ↦ by
    rw [Matrix.mul_apply]
    have hrow : ∀ x : ↥(F ×ˢ (Finset.univ : Finset σ)),
        (V * A) a x = if ha : a.1.1 ∈ F then
          A ⟨a.1, Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩⟩ x else 0 := fun x ↦ by
      rw [Matrix.mul_apply]
      by_cases ha : a.1.1 ∈ F
      · simp only [ha, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨a.1, Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩⟩]
        · simp [V, diskIncludeMatrix]
        · intro k _ hka; have hne : a.1 ≠ k.1 := fun h ↦ hka (Subtype.ext h.symm)
          simp [V, diskIncludeMatrix, hne]
        · intro hna; exact absurd (Finset.mem_univ _) hna
      · simp only [ha, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : a.1 ≠ k.1 := fun h ↦ ha (h ▸ (Finset.mem_product.mp k.2).1)
        simp [V, diskIncludeMatrix, hne]
    simp_rw [hrow, Matrix.conjTranspose_apply, V, diskIncludeMatrix]
    by_cases ha : a.1.1 ∈ F
    · simp only [ha, ↓reduceDIte]
      by_cases hb : b.1.1 ∈ F
      · simp only [hb, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨b.1, Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩⟩]
        · simp
        · intro k _ hkb; have hne : b.1 ≠ k.1 := fun h ↦ hkb (Subtype.ext h.symm)
          simp [hne]
        · intro hnb; exact absurd (Finset.mem_univ _) hnb
      · simp only [hb, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : b.1 ≠ k.1 := fun h ↦ hb (h ▸ (Finset.mem_product.mp k.2).1)
        simp [hne]
    · simp [ha]
  change (if hi : i ∈ (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ) then
      if hj : j ∈ (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ) then
        (V * A * Vᴴ) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) = _
  by_cases hi : i ∈ F ×ˢ (Finset.univ : Finset σ)
  · have hiF : i.1 ∈ F := (Finset.mem_product.mp hi).1
    have hiD : i ∈ (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ) :=
      Finset.mem_product.mpr ⟨hFD hiF, Finset.mem_univ _⟩
    by_cases hj : j ∈ F ×ˢ (Finset.univ : Finset σ)
    · have hjF : j.1 ∈ F := (Finset.mem_product.mp hj).1
      have hjD : j ∈ (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ) :=
        Finset.mem_product.mpr ⟨hFD hjF, Finset.mem_univ _⟩
      simp only [hi, hj, hiD, hjD, ↓reduceDIte, hVA, hiF, hjF]
    · have hjF : j.1 ∉ F := fun h ↦ hj (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      by_cases hjD : j ∈ (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ)
      · simp [hi, hj, hiD, hjD, hVA, hiF, hjF]
      · simp [hi, hj, hiD, hjD]
  · have hiF : i.1 ∉ F := fun h ↦ hi (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    by_cases hiD : i ∈ (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ)
    · by_cases hjD : j ∈ (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ)
      · simp [hi, hiD, hjD, hVA, hiF]
      · simp [hi, hiD, hjD]
    · simp [hi, hiD]

private lemma disk_intertwine_matrix {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) {S : SectorPartition} {R : ℝ} {F : Finset (ℤ × ℤ)}
    (hFD : F ⊆ (diskTripartition S R).D_R) :
    let Ω_D := (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ)
    let Ω_F : Set (diskSite σ S R) := {x | x.1.1 ∈ F}
    let V : Matrix (diskSite σ S R) ↥(F ×ˢ (Finset.univ : Finset σ)) ℂ := diskIncludeMatrix
    spatialDiag Ω_F * restrictedMatrix P Ω_D * spatialDiag Ω_F * V =
      V * restrictedMatrix P (F ×ˢ (Finset.univ : Finset σ)) := by
  classical
  intro Ω_D Ω_F V
  have hχDV : (spatialDiag Ω_F * restrictedMatrix P Ω_D) * V =
      V * restrictedMatrix P (F ×ˢ (Finset.univ : Finset σ)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hjD : j.1 ∈ Ω_D := Finset.mem_product.mpr
      ⟨hFD (Finset.mem_product.mp j.2).1, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single ⟨j.1, hjD⟩]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [spatialDiag_apply, ↓reduceIte, V, diskIncludeMatrix]
        by_cases hi : i ∈ Ω_F
        · have hiF : i.1 ∈ F ×ˢ (Finset.univ : Finset σ) :=
            Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩
          rw [Finset.sum_eq_single ⟨i.1, hiF⟩]
          · simp [hi, restrictedMatrix_apply]
          · intro k _ hki; have hne : i.1 ≠ k.1 := fun h ↦ hki (Subtype.ext h.symm)
            simp [hne]
          · intro hni; exact absurd (Finset.mem_univ _) hni
        · have hsum0 : (∑ k : ↥(F ×ˢ (Finset.univ : Finset σ)),
              (if i.1 = k.1 then (1 : ℂ) else 0) *
                restrictedMatrix P (F ×ˢ Finset.univ) k j) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have hne : i.1 ≠ k.1 := fun h ↦
                hi (show i.1.1 ∈ F from h ▸ (Finset.mem_product.mp k.2).1)
              simp [hne]
          rw [hsum0]; simp [hi]
      · intro k _ hki
        simp [spatialDiag_apply, hki.symm]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · intro k _ hkj; have hne : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
      simp [V, diskIncludeMatrix, hne]
    · intro hnj; exact absurd (Finset.mem_univ _) hnj
  have hχV : spatialDiag Ω_F * V = V := by
    dsimp only [V]
    rw [← diskIncludeMatrix_mul_conj (σ := σ) (S := S) (R := R) (F := F),
      Matrix.mul_assoc, diskIncludeMatrix_conj_mul hFD, Matrix.mul_one]
  rw [Matrix.mul_assoc _ _ V, hχV, hχDV]

private lemma restrictedLog_congr_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) {h1 h2 : DecidablePred (· ∈ Ω)}
    {A B : Matrix ι ι ℂ} {hA : A.IsHermitian} {hB : B.IsHermitian} (hAB : A = B) :
    @restrictedLog ι _ _ Ω h1 A hA = @restrictedLog ι _ _ Ω h2 B hB := by
  subst hAB; congr

private lemma spatialDiag_congr {ι : Type*} [DecidableEq ι]
    (Ω : Set ι) {h1 h2 : DecidablePred (· ∈ Ω)} :
    @spatialDiag ι _ Ω h1 = @spatialDiag ι _ Ω h2 := by
  congr

/-- Exact finite-disk identification for `restrictedLog` on `diskSite σ S R` embedded back into
`SingleParticleHilbert σ` (via `Matrix.IsHermitian.cfc_mul_eq_mul_cfc`): for `F ⊆ D_R`,
`embedFinsetMatrix (D_R ×ˢ univ) (restrictedLog {x | x.1.1 ∈ F} M_D hM_D) =
logRestrictedProj P (F ×ˢ univ)`. -/
theorem embedFinsetMatrix_restrictedLog_disk {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (S : SectorPartition) (R : ℝ) {F : Finset (ℤ × ℤ)}
    (hFD : F ⊆ (diskTripartition S R).D_R) :
    let Ω_D := (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ)
    let Ω_F : Set (diskSite σ S R) := {x | x.1.1 ∈ F}
    embedFinsetMatrix Ω_D (restrictedLog Ω_F (restrictedMatrix P Ω_D)
      (restrictedMatrix_isHermitian P Ω_D)) =
      logRestrictedProj P (F ×ˢ (Finset.univ : Finset σ)) := by
  classical
  intro Ω_D Ω_F
  let M_D := restrictedMatrix P Ω_D
  let hM_D := restrictedMatrix_isHermitian P Ω_D
  let M_F := restrictedMatrix P (F ×ˢ (Finset.univ : Finset σ))
  let hM_F := restrictedMatrix_isHermitian P (F ×ˢ (Finset.univ : Finset σ))
  let B := spatialDiag Ω_F * M_D * spatialDiag Ω_F + (1 - spatialDiag Ω_F)
  let hB := restrictedExt_isHermitian Ω_F hM_D
  let V : Matrix (diskSite σ S R) ↥(F ×ˢ (Finset.univ : Finset σ)) ℂ := diskIncludeMatrix
  have hBV : B * V = V * M_F := by
    have hV_mul : spatialDiag Ω_F * V = V := by
      dsimp only [V]
      rw [← diskIncludeMatrix_mul_conj (σ := σ) (S := S) (R := R) (F := F),
        Matrix.mul_assoc, diskIncludeMatrix_conj_mul hFD, Matrix.mul_one]
    have h1V : (1 - spatialDiag Ω_F) * V = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hV_mul, sub_self]
    dsimp only [B, M_D, M_F, V]
    rw [Matrix.add_mul, h1V, add_zero]
    exact disk_intertwine_matrix P hFD
  have hcfc : cfc Real.log B * V = V * cfc Real.log M_F := hB.cfc_mul_eq_mul_cfc hM_F hBV Real.log
  have hlog : restrictedLog Ω_F M_D hM_D = V * cfc Real.log M_F * Vᴴ := by
    have hsupp := restrictedLog_support_right Ω_F M_D hM_D
    rw [restrictedLog_def, hermitianMatrixLog_eq_cfc] at hsupp ⊢
    calc cfc Real.log B
        = cfc Real.log B * spatialDiag Ω_F := (support_right_eq hsupp).symm
      _ = cfc Real.log B * (V * Vᴴ) := by
            conv_lhs => rhs; rw [← diskIncludeMatrix_mul_conj (σ := σ) (S := S) (R := R) (F := F)]
      _ = (cfc Real.log B * V) * Vᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = V * cfc Real.log M_F * Vᴴ := by rw [hcfc]
  rw [hlog]; dsimp only [V, M_F]
  rw [embedFinsetMatrix_conj_diskInclude hFD, logRestrictedProj_def]

/-- Mirror finite-disk identification for `1 - restrictedMatrix P Ω_D` on `diskSite σ S R`:
`embedFinsetMatrix (D_R ×ˢ univ) (restrictedLog {x | x.1.1 ∈ F} (1 - M_D) _) =
logRestrictedProj (complementProjector P) (F ×ˢ univ)`. -/
theorem embedFinsetMatrix_restrictedLog_complement_disk {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (S : SectorPartition) (R : ℝ) {F : Finset (ℤ × ℤ)}
    (hFD : F ⊆ (diskTripartition S R).D_R) :
    let Ω_D := (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ)
    let Ω_F : Set (diskSite σ S R) := {x | x.1.1 ∈ F}
    embedFinsetMatrix Ω_D (restrictedLog Ω_F (1 - restrictedMatrix P Ω_D)
      (Matrix.IsHermitian.sub Matrix.isHermitian_one (restrictedMatrix_isHermitian P Ω_D))) =
      logRestrictedProj (complementProjector P) (F ×ˢ (Finset.univ : Finset σ)) := by
  classical
  have hcomp : ∀ (Q : GappedProjector σ) (Ω : Finset (LatticeSite σ)),
      restrictedMatrix (complementProjector Q) Ω = 1 - restrictedMatrix Q Ω := fun Q Ω ↦ by
    ext j k; rw [restrictedMatrix_apply, complementProjector_op, Matrix.sub_apply, Matrix.one_apply,
      restrictedMatrix_apply]
    change ⟪siteBasis j.1, siteBasis k.1 - Q.op (siteBasis k.1)⟫_ℂ = _
    rw [inner_sub_right, inner_siteBasis]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hjk1 : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
      simp [hjk, hjk1]
  have h := embedFinsetMatrix_restrictedLog_disk (complementProjector P) S R hFD
  dsimp only at h ⊢
  rw [restrictedLog_congr_matrix {x : diskSite σ S R | x.1.1 ∈ F} (hcomp P _).symm]
  exact h

private lemma embedFinsetMatrix_peschelKernel_disk {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (S : SectorPartition) (R : ℝ) {F : Finset (ℤ × ℤ)}
    (hFD : F ⊆ (diskTripartition S R).D_R) :
    let Ω_D := (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ)
    let Ω_F : Set (diskSite σ S R) := {x | x.1.1 ∈ F}
    embedFinsetMatrix Ω_D (@peschelKernel (diskSite σ S R) _ _ Ω_F (Classical.decPred _)
      (restrictedMatrix P Ω_D) (restrictedMatrix_isHermitian P Ω_D)) =
      logRestrictedProj (complementProjector P) (F ×ˢ (Finset.univ : Finset σ)) -
        logRestrictedProj P (F ×ˢ (Finset.univ : Finset σ)) := by
  classical
  intro Ω_D Ω_F
  rw [peschelKernel_def, embedFinsetMatrix_sub]
  have h1 := embedFinsetMatrix_restrictedLog_complement_disk P S R hFD
  have h2 := embedFinsetMatrix_restrictedLog_disk P S R hFD
  dsimp only at h1 h2
  rw [← h1, ← h2]
  congr 1
  · exact congrArg (embedFinsetMatrix Ω_D) (restrictedLog_congr_matrix Ω_F rfl)
  · exact congrArg (embedFinsetMatrix Ω_D) (restrictedLog_congr_matrix Ω_F rfl)

private lemma embedFinsetMatrix_restrictedProj_disk {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (S : SectorPartition) (R : ℝ) {F : Finset (ℤ × ℤ)}
    (hFD : F ⊆ (diskTripartition S R).D_R) :
    let Ω_D := (diskTripartition S R).D_R ×ˢ (Finset.univ : Finset σ)
    let Ω_F : Set (diskSite σ S R) := {x | x.1.1 ∈ F}
    embedFinsetMatrix Ω_D (@spatialDiag (diskSite σ S R) _ Ω_F (Classical.decPred _) *
        restrictedMatrix P Ω_D * @spatialDiag (diskSite σ S R) _ Ω_F (Classical.decPred _)) =
      restrictedProj P (F : Set (ℤ × ℤ)) := by
  classical
  intro Ω_D Ω_F
  let V : Matrix (diskSite σ S R) ↥(F ×ˢ (Finset.univ : Finset σ)) ℂ := diskIncludeMatrix
  have hχ_idem : spatialDiag Ω_F * spatialDiag Ω_F = spatialDiag Ω_F := by
    rw [spatialDiag_def, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
  have hmat : spatialDiag Ω_F * restrictedMatrix P Ω_D * spatialDiag Ω_F =
      V * restrictedMatrix P (F ×ˢ (Finset.univ : Finset σ)) * Vᴴ := by
    calc spatialDiag Ω_F * restrictedMatrix P Ω_D * spatialDiag Ω_F
        = spatialDiag Ω_F * restrictedMatrix P Ω_D * (spatialDiag Ω_F * spatialDiag Ω_F) := by
            conv_lhs => rhs; rw [← hχ_idem]
      _ = (spatialDiag Ω_F * restrictedMatrix P Ω_D * spatialDiag Ω_F) * (V * Vᴴ) := by
            rw [← Matrix.mul_assoc,
              ← diskIncludeMatrix_mul_conj (σ := σ) (S := S) (R := R) (F := F)]
      _ = (spatialDiag Ω_F * restrictedMatrix P Ω_D * spatialDiag Ω_F * V) * Vᴴ :=
            (Matrix.mul_assoc _ _ _).symm
      _ = V * restrictedMatrix P (F ×ˢ (Finset.univ : Finset σ)) * Vᴴ := by
            rw [disk_intertwine_matrix P hFD]
  have hsd : @spatialDiag (diskSite σ S R) _ Ω_F (Classical.decPred _) = spatialDiag Ω_F :=
    spatialDiag_congr Ω_F
  rw [hsd, hmat]; dsimp only [V]
  rw [embedFinsetMatrix_conj_diskInclude hFD, embedFinsetMatrix_restrictedMatrix]

private lemma embedFinsetMatrix_comm_trace_aux {σ : Type*} (Ω : Finset (LatticeSite σ))
    (A B C : Matrix Ω Ω ℂ) :
    (A * (B * C - C * B)).trace =
      (embedFinsetMatrix Ω A * (embedFinsetMatrix Ω B * embedFinsetMatrix Ω C -
        embedFinsetMatrix Ω C * embedFinsetMatrix Ω B)).operatorTrace := by
  rw [← operatorTrace_embedFinsetMatrix_eq_trace Ω, embedFinsetMatrix_mul,
    embedFinsetMatrix_sub, embedFinsetMatrix_mul, embedFinsetMatrix_mul]

/-! #### Non-vacuity witness for `logRestrictedProj_eq_tsum` -/

private def dimerVec : SingleParticleHilbert Unit :=
  ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • (siteBasis ((0, 0), ()) + siteBasis ((0, -1), ()))

private lemma dimerVec_inner_self : ⟪dimerVec, dimerVec⟫_ℂ = 1 := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h01 : (((0, 0), ()) : LatticeSite Unit) ≠ ((0, -1), ()) := by decide
  have h10 : (((0, -1), ()) : LatticeSite Unit) ≠ ((0, 0), ()) := by decide
  rw [dimerVec, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right, inner_siteBasis, inner_siteBasis, inner_siteBasis, inner_siteBasis]
  simp only [↓reduceIte, h01, h10, add_zero, zero_add]
  have hs : (starRingEnd ℂ) ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = (1 : ℂ) / (Real.sqrt 2 : ℂ) := by
    simp [Complex.conj_ofReal]
  rw [hs]; calc ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * (((1 : ℂ) / (Real.sqrt 2 : ℂ)) * (1 + 1))
      = (1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) * 2 := by ring
    _ = 1 := by rw [hsqrt2]; norm_num

/-- Concrete rank-1 nearest-neighbor dimer `GappedProjector Unit` onto
`(e_{(0,0)} + e_{(0,-1)}) / √2`. -/
def dimerProjector : GappedProjector Unit where
  op := InnerProductSpace.rankOne ℂ dimerVec dimerVec
  isIdempotent := by
    ext1 ψ; simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, inner_smul_right,
      dimerVec_inner_self, mul_comm, one_mul]
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro ψ φ; change ⟪InnerProductSpace.rankOne ℂ dimerVec dimerVec ψ, φ⟫_ℂ =
      ⟪ψ, InnerProductSpace.rankOne ℂ dimerVec dimerVec φ⟫_ℂ
    simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm]; ring
  decayConst := 2
  corrLength := 1
  decayConst_pos := by norm_num
  corrLength_pos := by norm_num
  decay := fun j k ↦ by
    have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcoeff : ∀ x : LatticeSite Unit,
        ‖⟪siteBasis x, dimerVec⟫_ℂ‖ =
          if x = ((0, 0), ()) ∨ x = ((0, -1), ()) then 1 / Real.sqrt 2 else 0 := fun x ↦ by
      rw [dimerVec, inner_smul_right, inner_add_right, inner_siteBasis, inner_siteBasis,
        norm_mul, Complex.norm_div, norm_one, Complex.norm_of_nonneg (Real.sqrt_nonneg 2)]
      rcases eq_or_ne x ((0, 0), ()) with rfl | hx0
      · simp
      · rcases eq_or_ne x ((0, -1), ()) with rfl | hx1
        · simp
        · simp [hx0, hx1]
    have hel : ‖⟪siteBasis j, InnerProductSpace.rankOne ℂ dimerVec dimerVec (siteBasis k)⟫_ℂ‖ =
        ‖⟪siteBasis j, dimerVec⟫_ℂ‖ * ‖⟪siteBasis k, dimerVec⟫_ℂ‖ := by
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, norm_mul,
        norm_inner_symm dimerVec (siteBasis k), mul_comm]
    rw [hel, hcoeff j, hcoeff k]
    by_cases hj : j = ((0, 0), ()) ∨ j = ((0, -1), ()) <;>
      by_cases hk : k = ((0, 0), ()) ∨ k = ((0, -1), ())
    · simp only [hj, hk, ↓reduceIte, div_one]
      have hd : latDist j.1 k.1 ≤ 1 := by
        rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
          simp [latDist_def]
      have hexp : Real.exp (-1) ≤ Real.exp (-latDist j.1 k.1) :=
        Real.exp_le_exp.mpr (by linarith)
      have he1 : (1 / 2 : ℝ) ≤ 2 * Real.exp (-1) := by
        have h12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          have : (1 / 4 : ℝ) ≤ (Real.exp (-1 / 2)) ^ 2 := by nlinarith
          rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num] at this
        linarith
      calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 ^ 2) := by ring
        _ = 1 / 2 := by rw [hsqrt2_sq]
        _ ≤ 2 * Real.exp (-1) := he1
        _ ≤ 2 * Real.exp (-latDist j.1 k.1) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    · simp only [hj, hk, ↓reduceIte, mul_zero]; positivity
    · simp only [hj, hk, ↓reduceIte, zero_mul]; positivity
    · simp only [hj, hk, ↓reduceIte, mul_zero]; positivity

/-- Non-vacuity witness for `logRestrictedProj_eq_tsum`: on `{((0, 0), ())}`, the restricted
matrix of `dimerProjector` has unique eigenvalue `1 / 2 ∈ (0, 1)`. -/
theorem dimerProjector_restrictedMatrix_eigenvalue :
    let Ω : Finset (LatticeSite Unit) := {((0, 0), ())}
    ∀ i : Ω, (restrictedMatrix_isHermitian dimerProjector Ω).eigenvalues i = 1 / 2 ∧
      0 < (restrictedMatrix_isHermitian dimerProjector Ω).eigenvalues i ∧
      (restrictedMatrix_isHermitian dimerProjector Ω).eigenvalues i < 1 := by
  intro Ω i
  have htr := (restrictedMatrix_isHermitian dimerProjector Ω).trace_eq_sum_eigenvalues
  have htr_val : (restrictedMatrix dimerProjector Ω).trace = (1 / 2 : ℂ) := by
    rw [Matrix.trace, Finset.sum_eq_single ⟨((0, 0), ()), Finset.mem_singleton_self _⟩]
    · simp only [Matrix.diag_apply, restrictedMatrix_apply, dimerProjector,
        InnerProductSpace.rankOne_apply, inner_smul_right, dimerVec, inner_add_right,
        inner_siteBasis, ↓reduceIte]
      have h01 : (((0, 0), ()) : LatticeSite Unit) ≠ ((0, -1), ()) := by decide
      have hs : (starRingEnd ℂ) ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = (1 : ℂ) / (Real.sqrt 2 : ℂ) := by
        simp [Complex.conj_ofReal]
      have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      simp only [h01, ↓reduceIte, add_zero, mul_one, inner_smul_left, inner_add_left,
        inner_siteBasis, h01.symm]
      rw [hs]
      calc (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
          1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
        _ = 1 / 2 := by rw [hsqrt2]
    · intro j _ hj; exfalso; exact hj (Subtype.ext (Finset.mem_singleton.mp j.2))
    · intro h; exact absurd (Finset.mem_univ _) h
  have huniq : ∀ j : Ω, j = i := fun j ↦ Subtype.ext
    ((Finset.mem_singleton.mp j.2).trans (Finset.mem_singleton.mp i.2).symm)
  rw [Finset.sum_eq_single i (fun j _ hj ↦ absurd (huniq j) hj)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at htr
  have hre : (1 / 2 : ℝ) = (restrictedMatrix_isHermitian dimerProjector Ω).eigenvalues i := by
    have hc : (1 / 2 : ℂ) = ((restrictedMatrix_isHermitian dimerProjector Ω).eigenvalues i : ℂ) :=
      htr_val.symm.trans htr
    exact Complex.ofReal_injective (by push_cast; exact hc)
  exact ⟨hre.symm, by linarith, by linarith⟩

end DiskTraceBridge

/-! ### Section 3: End-to-End Large-Disk Hall Conductance & QWZ Instantiations -/

section EndToEndHall

/-- **Unconditional iterated electric Hall conductance formula (Eqs. 2.5, 3.3, 3.7)**:
for any `P : GappedProjector σ` and `S : SectorPartition`, the single-particle commutator with
Mercator-truncated Peschel kernel
`k_trunc M R = mercatorTrunc M P_AB - mercatorTrunc M (I_AB - P_AB)`
converges as `R → ∞`, then `M → ∞`, to `realSpaceChern P S / (2 * Real.pi) =
electricHallConductance (realSpaceChern P S)`. -/
theorem electricHall_from_restricted_single_log {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    ∃ E : ℕ → ℂ,
      (∀ M : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition S R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
        let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
        let k_AB := mercatorTrunc M P_AB - mercatorTrunc M (I_AB - P_AB)
        (-Complex.I) * ((restrictedProj P ↑T.D_R) * (k_AB * P_BC - P_BC * k_AB)).operatorTrace)
        atTop (𝓝 (E M))) ∧
      Tendsto E atTop (𝓝 (electricHallConductance (realSpaceChern P S))) := by
  obtain ⟨⟨L_P, hL_P_R, hL_P_M⟩, ⟨L_Q, hL_Q_R, hL_Q_M⟩⟩ := restricted_single_log_trunc_tendsto P S
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h12 : (12 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [hpi, Complex.I_ne_zero]
  refine ⟨fun M ↦ (-Complex.I / (12 * Real.pi * Complex.I)) * (L_Q M - L_P M), fun M ↦ ?_, ?_⟩
  · have hrew : ∀ R : ℝ,
        let T := diskTripartition S R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
        let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
        let k_AB := mercatorTrunc M P_AB - mercatorTrunc M (I_AB - P_AB)
        (-Complex.I) * ((restrictedProj P ↑T.D_R) * (k_AB * P_BC - P_BC * k_AB)).operatorTrace =
        (-Complex.I / (12 * Real.pi * Complex.I)) *
          ((12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
            (mercatorTrunc M P_AB * P_BC - P_BC * mercatorTrunc M P_AB)).operatorTrace -
           (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
            (mercatorTrunc M (I_AB - P_AB) * P_BC -
              P_BC * mercatorTrunc M (I_AB - P_AB))).operatorTrace) := fun R ↦ by
      dsimp only
      set P_D := restrictedProj P ↑(diskTripartition S R).D_R
      set P_AB := restrictedProj P ↑((diskTripartition S R).A_R ∪ (diskTripartition S R).B_R)
      set I_AB := spatialProj ↑((diskTripartition S R).A_R ∪ (diskTripartition S R).B_R)
      set P_BC := restrictedProj P ↑((diskTripartition S R).B_R ∪ (diskTripartition S R).C_R)
      have hD_tc : IsTraceClassOp P_D := by
        dsimp only [P_D]; rw [restrictedProj_def]
        exact ((spatialProj_finset_mem_traceClass _).mul_right _).mul_right _
      have halg : P_D * ((mercatorTrunc M P_AB - mercatorTrunc M (I_AB - P_AB)) * P_BC -
            P_BC * (mercatorTrunc M P_AB - mercatorTrunc M (I_AB - P_AB))) =
          P_D * (mercatorTrunc M P_AB * P_BC - P_BC * mercatorTrunc M P_AB) -
            P_D * (mercatorTrunc M (I_AB - P_AB) * P_BC -
              P_BC * mercatorTrunc M (I_AB - P_AB)) := by
        simp only [sub_mul, mul_sub]; abel
      rw [halg, operatorTrace_sub (hD_tc.mul_right _) (hD_tc.mul_right _)]
      field_simp [h12]
    refine (tendsto_const_nhds.mul ((hL_Q_R M).sub (hL_P_R M))).congr fun R ↦ (hrew R).symm
  · have hlim :=
      (tendsto_const_nhds (x := -Complex.I / (12 * Real.pi * Complex.I))).mul (hL_Q_M.sub hL_P_M)
    have hval : (-Complex.I / (12 * Real.pi * Complex.I)) *
        (-3 * realSpaceChern P S - 3 * realSpaceChern P S) =
        electricHallConductance (realSpaceChern P S) := by
      rw [electricHallConductance_def]; field_simp [hpi, Complex.I_ne_zero]; ring
    rwa [hval] at hlim

/-- **Exact finite-disk Peschel-to-`logRestrictedProj` electric Hall trace identity (Eq. 3.7)**:
for any `P : GappedProjector σ`, `S : SectorPartition`, and disk radius `R : ℝ`, the finite-matrix
Peschel commutator trace `-i Tr(M_D [k_AB, P_BC])` on `diskSite σ S R` equals the infinite-lattice
`operatorTrace` of `-i P_{D_R} [ln(1 - P_{AB}) - ln(P_{AB}), P_{BC}]`. -/
theorem electricHall_peschel_eq_logRestrictedProj {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (S : SectorPartition) (R : ℝ) :
    let T := diskTripartition S R
    let M_D := restrictedMatrix P (T.D_R ×ˢ Finset.univ)
    let hM_D := restrictedMatrix_isHermitian P (T.D_R ×ˢ Finset.univ)
    let AB : Set (diskSite σ S R) := {x | x.1.1 ∈ T.A_R ∪ T.B_R}
    let BC : Set (diskSite σ S R) := {x | x.1.1 ∈ T.B_R ∪ T.C_R}
    let k_AB := @peschelKernel (diskSite σ S R) _ _ AB (Classical.decPred _) M_D hM_D
    let P_BC := @spatialDiag (diskSite σ S R) _ BC (Classical.decPred _) * M_D *
      @spatialDiag (diskSite σ S R) _ BC (Classical.decPred _)
    let Ω_AB := (T.A_R ∪ T.B_R) ×ˢ (Finset.univ : Finset σ)
    let P_BC_op := restrictedProj P ↑(T.B_R ∪ T.C_R)
    let k_AB_op := logRestrictedProj (complementProjector P) Ω_AB - logRestrictedProj P Ω_AB
    (-Complex.I) * (M_D * (k_AB * P_BC - P_BC * k_AB)).trace =
      (-Complex.I) * ((restrictedProj P ↑T.D_R) * (k_AB_op * P_BC_op -
        P_BC_op * k_AB_op)).operatorTrace := by
  classical
  dsimp only
  set T := diskTripartition S R; set Ω_D := T.D_R ×ˢ (Finset.univ : Finset σ)
  set M_D := restrictedMatrix P Ω_D; set hM_D := restrictedMatrix_isHermitian P Ω_D
  have hAB_sub : T.A_R ∪ T.B_R ⊆ T.D_R := T.union_eq_D_R ▸ Finset.subset_union_left
  have hBC_sub : T.B_R ∪ T.C_R ⊆ T.D_R := T.union_eq_D_R ▸ Finset.union_subset
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right
  have hM_eq : embedFinsetMatrix Ω_D M_D = restrictedProj P ↑T.D_R :=
    embedFinsetMatrix_restrictedMatrix P T.D_R
  have hPBC_eq : embedFinsetMatrix Ω_D
      (@spatialDiag (diskSite σ S R) _ {x | x.1.1 ∈ T.B_R ∪ T.C_R} (Classical.decPred _) *
        M_D * @spatialDiag (diskSite σ S R) _ {x | x.1.1 ∈ T.B_R ∪ T.C_R}
          (Classical.decPred _)) =
      restrictedProj P ↑(T.B_R ∪ T.C_R) := by
    dsimp only [M_D]; exact embedFinsetMatrix_restrictedProj_disk P S R hBC_sub
  have hk_eq : embedFinsetMatrix Ω_D
      (@peschelKernel (diskSite σ S R) _ _ {x | x.1.1 ∈ T.A_R ∪ T.B_R}
        (Classical.decPred _) M_D hM_D) =
      logRestrictedProj (complementProjector P) ((T.A_R ∪ T.B_R) ×ˢ Finset.univ) -
        logRestrictedProj P ((T.A_R ∪ T.B_R) ×ˢ Finset.univ) := by
    dsimp only [M_D, hM_D]; exact embedFinsetMatrix_peschelKernel_disk P S R hAB_sub
  set K_mat := @peschelKernel (diskSite σ S R) _ _ {x | x.1.1 ∈ T.A_R ∪ T.B_R}
    (Classical.decPred _) M_D hM_D
  set P_mat := @spatialDiag (diskSite σ S R) _ {x | x.1.1 ∈ T.B_R ∪ T.C_R}
    (Classical.decPred _) * M_D *
    @spatialDiag (diskSite σ S R) _ {x | x.1.1 ∈ T.B_R ∪ T.C_R} (Classical.decPred _)
  have hinner : embedFinsetMatrix Ω_D (M_D * (K_mat * P_mat - P_mat * K_mat)) =
      embedFinsetMatrix Ω_D M_D *
        (embedFinsetMatrix Ω_D K_mat * embedFinsetMatrix Ω_D P_mat -
          embedFinsetMatrix Ω_D P_mat * embedFinsetMatrix Ω_D K_mat) := by
    rw [embedFinsetMatrix_mul Ω_D M_D, embedFinsetMatrix_sub Ω_D,
      embedFinsetMatrix_mul Ω_D K_mat P_mat, embedFinsetMatrix_mul Ω_D P_mat K_mat]
  rw [← operatorTrace_embedFinsetMatrix_eq_trace Ω_D]
  congr 2
  dsimp only [T, M_D, K_mat, P_mat] at hinner hM_eq hPBC_eq hk_eq ⊢
  rw [hinner, hM_eq, hPBC_eq, hk_eq]

/-- **Unconditional iterated thermal Hall / chiral central charge formula (Eqs. 2.7, 3.3, 3.11)**:
for any `Q : GappedProjector σ` and `S : SectorPartition`, the double-logarithm Mercator
truncation commutator trace converges as `R → ∞`, then `M₁, M₂ → ∞`, to
`chiralCentralChargeMajorana (realSpaceChern Q S) = realSpaceChern Q S / 2`. -/
theorem thermalHall_from_restricted_double_log {σ : Type*} [Fintype σ]
    (Q : GappedProjector σ) (S : SectorPartition) :
    ∃ C : ℕ × ℕ → ℂ,
      (∀ M₁ M₂ : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition S R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj Q ↑(T.A_R ∪ T.B_R)
        let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj Q ↑(T.B_R ∪ T.C_R)
        let L_AB := mercatorTrunc M₁ P_AB - mercatorTrunc M₁ (I_AB - P_AB)
        let L_BC := mercatorTrunc M₂ P_BC - mercatorTrunc M₂ (I_BC - P_BC)
        (3 * Complex.I / (2 * Real.pi)) *
          ((restrictedProj Q ↑T.D_R) * (L_AB * L_BC - L_BC * L_AB)).operatorTrace)
        atTop (𝓝 (C (M₁, M₂)))) ∧
      Tendsto C (atTop ×ˢ atTop)
        (𝓝 (chiralCentralChargeMajorana (realSpaceChern Q S))) := by
  obtain ⟨⟨L11, h11R, h11M⟩, ⟨L10, h10R, h10M⟩, ⟨L01, h01R, h01M⟩, ⟨L00, h00R, h00M⟩⟩ :=
    restricted_double_log_trunc_tendsto Q S
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h12 : (12 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [hpi, Complex.I_ne_zero]
  let c : ℂ := (3 * Complex.I / (2 * Real.pi)) / (12 * Real.pi * Complex.I)
  refine ⟨fun M ↦ c * (L00 M - L10 M - L01 M + L11 M), fun M₁ M₂ ↦ ?_, ?_⟩
  · have hrew : ∀ R : ℝ,
        let T := diskTripartition S R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj Q ↑(T.A_R ∪ T.B_R)
        let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj Q ↑(T.B_R ∪ T.C_R)
        let L_AB := mercatorTrunc M₁ P_AB - mercatorTrunc M₁ (I_AB - P_AB)
        let L_BC := mercatorTrunc M₂ P_BC - mercatorTrunc M₂ (I_BC - P_BC)
        (3 * Complex.I / (2 * Real.pi)) *
          ((restrictedProj Q ↑T.D_R) * (L_AB * L_BC - L_BC * L_AB)).operatorTrace =
        c * ((12 * Real.pi * Complex.I) * ((restrictedProj Q ↑T.D_R) *
            (mercatorTrunc M₁ P_AB * mercatorTrunc M₂ P_BC -
              mercatorTrunc M₂ P_BC * mercatorTrunc M₁ P_AB)).operatorTrace -
          (12 * Real.pi * Complex.I) * ((restrictedProj Q ↑T.D_R) *
            (mercatorTrunc M₁ P_AB * mercatorTrunc M₂ (I_BC - P_BC) -
              mercatorTrunc M₂ (I_BC - P_BC) * mercatorTrunc M₁ P_AB)).operatorTrace -
          (12 * Real.pi * Complex.I) * ((restrictedProj Q ↑T.D_R) *
            (mercatorTrunc M₁ (I_AB - P_AB) * mercatorTrunc M₂ P_BC -
              mercatorTrunc M₂ P_BC * mercatorTrunc M₁ (I_AB - P_AB))).operatorTrace +
          (12 * Real.pi * Complex.I) * ((restrictedProj Q ↑T.D_R) *
            (mercatorTrunc M₁ (I_AB - P_AB) * mercatorTrunc M₂ (I_BC - P_BC) -
              mercatorTrunc M₂ (I_BC - P_BC) * mercatorTrunc M₁ (I_AB - P_AB))).operatorTrace) :=
      fun R ↦ by
        dsimp only
        set Q_D := restrictedProj Q ↑(diskTripartition S R).D_R
        set A₁ := mercatorTrunc M₁ (restrictedProj Q ↑((diskTripartition S R).A_R ∪
          (diskTripartition S R).B_R))
        set B₁ := mercatorTrunc M₁ (spatialProj ↑((diskTripartition S R).A_R ∪
          (diskTripartition S R).B_R) - restrictedProj Q ↑((diskTripartition S R).A_R ∪
          (diskTripartition S R).B_R))
        set A₂ := mercatorTrunc M₂ (restrictedProj Q ↑((diskTripartition S R).B_R ∪
          (diskTripartition S R).C_R))
        set B₂ := mercatorTrunc M₂ (spatialProj ↑((diskTripartition S R).B_R ∪
          (diskTripartition S R).C_R) - restrictedProj Q ↑((diskTripartition S R).B_R ∪
          (diskTripartition S R).C_R))
        have hD_tc : IsTraceClassOp Q_D := by
          dsimp only [Q_D]; rw [restrictedProj_def]
          exact ((spatialProj_finset_mem_traceClass _).mul_right _).mul_right _
        have halg : Q_D * ((A₁ - B₁) * (A₂ - B₂) - (A₂ - B₂) * (A₁ - B₁)) =
            Q_D * (A₁ * A₂ - A₂ * A₁) - Q_D * (A₁ * B₂ - B₂ * A₁) -
              Q_D * (B₁ * A₂ - A₂ * B₁) + Q_D * (B₁ * B₂ - B₂ * B₁) := by
          simp only [sub_mul, mul_sub]; abel
        rw [halg, operatorTrace_add (((hD_tc.mul_right _).sub (hD_tc.mul_right _)).sub
            (hD_tc.mul_right _)) (hD_tc.mul_right _),
          operatorTrace_sub ((hD_tc.mul_right _).sub (hD_tc.mul_right _)) (hD_tc.mul_right _),
          operatorTrace_sub (hD_tc.mul_right _) (hD_tc.mul_right _)]
        dsimp only [c]; field_simp [h12]
    refine ((tendsto_const_nhds (x := c)).mul
      ((((h00R M₁ M₂).sub (h10R M₁ M₂)).sub (h01R M₁ M₂)).add (h11R M₁ M₂))).congr
        fun R ↦ (hrew R).symm
  · have hlim := (tendsto_const_nhds (x := c)).mul (((h00M.sub h10M).sub h01M).add h11M)
    have hval : c * (Real.pi ^ 2 * realSpaceChern Q S - -(Real.pi ^ 2 * realSpaceChern Q S) -
        -(Real.pi ^ 2 * realSpaceChern Q S) + Real.pi ^ 2 * realSpaceChern Q S) =
        chiralCentralChargeMajorana (realSpaceChern Q S) := by
      dsimp only [c]; rw [chiralCentralChargeMajorana_def]
      field_simp [hpi, Complex.I_ne_zero]; ring
    rwa [hval] at hlim

/-- **Exact finite-disk Peschel-to-`logRestrictedProj` thermal Hall trace identity (Eq. 3.11)**:
for any `Q : GappedProjector σ`, `S : SectorPartition`, and disk radius `R : ℝ`, the finite-matrix
Peschel double-log commutator trace `(3i / (2π)) Tr(M_D [L_AB, L_BC])` on `diskSite σ S R` equals
the infinite-lattice `operatorTrace` of
`(3i / (2π)) Q_{D_R} [ln(1 - Q_{AB}) - ln(Q_{AB}), ln(1 - Q_{BC}) - ln(Q_{BC})]`. -/
theorem thermalHall_peschel_eq_logRestrictedProj {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : GappedProjector σ) (S : SectorPartition) (R : ℝ) :
    let T := diskTripartition S R
    let M_D := restrictedMatrix Q (T.D_R ×ˢ Finset.univ)
    let hM_D := restrictedMatrix_isHermitian Q (T.D_R ×ˢ Finset.univ)
    let AB : Set (diskSite σ S R) := {x | x.1.1 ∈ T.A_R ∪ T.B_R}
    let BC : Set (diskSite σ S R) := {x | x.1.1 ∈ T.B_R ∪ T.C_R}
    let L_AB := @peschelKernel (diskSite σ S R) _ _ AB (Classical.decPred _) M_D hM_D
    let L_BC := @peschelKernel (diskSite σ S R) _ _ BC (Classical.decPred _) M_D hM_D
    let Ω_AB := (T.A_R ∪ T.B_R) ×ˢ (Finset.univ : Finset σ)
    let Ω_BC := (T.B_R ∪ T.C_R) ×ˢ (Finset.univ : Finset σ)
    let L_AB_op := logRestrictedProj (complementProjector Q) Ω_AB - logRestrictedProj Q Ω_AB
    let L_BC_op := logRestrictedProj (complementProjector Q) Ω_BC - logRestrictedProj Q Ω_BC
    (3 * Complex.I / (2 * Real.pi)) * (M_D * (L_AB * L_BC - L_BC * L_AB)).trace =
      (3 * Complex.I / (2 * Real.pi)) *
        ((restrictedProj Q ↑T.D_R) * (L_AB_op * L_BC_op - L_BC_op * L_AB_op)).operatorTrace := by
  classical
  dsimp only
  set T := diskTripartition S R; set Ω_D := T.D_R ×ˢ (Finset.univ : Finset σ)
  set M_D := restrictedMatrix Q Ω_D; set hM_D := restrictedMatrix_isHermitian Q Ω_D
  have hAB_sub : T.A_R ∪ T.B_R ⊆ T.D_R := T.union_eq_D_R ▸ Finset.subset_union_left
  have hBC_sub : T.B_R ∪ T.C_R ⊆ T.D_R := T.union_eq_D_R ▸ Finset.union_subset
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right
  have hM_eq : embedFinsetMatrix Ω_D M_D = restrictedProj Q ↑T.D_R :=
    embedFinsetMatrix_restrictedMatrix Q T.D_R
  have hkAB : embedFinsetMatrix Ω_D (@peschelKernel (diskSite σ S R) _ _
      {x | x.1.1 ∈ T.A_R ∪ T.B_R} (Classical.decPred _) M_D hM_D) =
      logRestrictedProj (complementProjector Q) ((T.A_R ∪ T.B_R) ×ˢ Finset.univ) -
        logRestrictedProj Q ((T.A_R ∪ T.B_R) ×ˢ Finset.univ) := by
    dsimp only [M_D, hM_D]; exact embedFinsetMatrix_peschelKernel_disk Q S R hAB_sub
  have hkBC : embedFinsetMatrix Ω_D (@peschelKernel (diskSite σ S R) _ _
      {x | x.1.1 ∈ T.B_R ∪ T.C_R} (Classical.decPred _) M_D hM_D) =
      logRestrictedProj (complementProjector Q) ((T.B_R ∪ T.C_R) ×ˢ Finset.univ) -
        logRestrictedProj Q ((T.B_R ∪ T.C_R) ×ˢ Finset.univ) := by
    dsimp only [M_D, hM_D]; exact embedFinsetMatrix_peschelKernel_disk Q S R hBC_sub
  rw [← operatorTrace_embedFinsetMatrix_eq_trace Ω_D, embedFinsetMatrix_mul,
    embedFinsetMatrix_sub, embedFinsetMatrix_mul, embedFinsetMatrix_mul,
    hM_eq, hkAB, hkBC]

/-- **QWZ Chern insulator electric Hall conductance instantiation (Eqs. 2.5, 3.7)**:
the unconditional iterated single-logarithm commutator limit for `qwzProjector` converges to
`1 / (2 * Real.pi) =
  electricHallConductance (realSpaceChern qwzProjector standardKitaevPartition) ≠ 0`.
-/
theorem qwz_electricHall_from_restricted_single_log :
    ∃ E : ℕ → ℂ,
      (∀ M : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition standardKitaevPartition R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R)
        let P_AB := restrictedProj qwzProjector ↑(T.A_R ∪ T.B_R)
        let P_BC := restrictedProj qwzProjector ↑(T.B_R ∪ T.C_R)
        let k_AB := mercatorTrunc M P_AB - mercatorTrunc M (I_AB - P_AB)
        (-Complex.I) * ((restrictedProj qwzProjector ↑T.D_R) *
          (k_AB * P_BC - P_BC * k_AB)).operatorTrace)
        atTop (𝓝 (E M))) ∧
      Tendsto E atTop (𝓝 ((1 : ℂ) / (2 * Real.pi))) ∧
      electricHallConductance (realSpaceChern qwzProjector standardKitaevPartition) =
        (1 : ℂ) / (2 * Real.pi) ∧
      electricHallConductance (realSpaceChern qwzProjector standardKitaevPartition) ≠ 0 := by
  obtain ⟨E, hE_R, hE_M⟩ :=
    electricHall_from_restricted_single_log qwzProjector standardKitaevPartition
  have hval : electricHallConductance (realSpaceChern qwzProjector standardKitaevPartition) =
      (1 : ℂ) / (2 * Real.pi) := by
    rw [electricHallConductance_def, qwzProjector_chern_eq_one]
  have hne : electricHallConductance (realSpaceChern qwzProjector standardKitaevPartition) ≠ 0 := by
    rw [hval]; simp [Real.pi_ne_zero]
  exact ⟨E, hE_R, by simpa only [hval] using hE_M, hval, hne⟩

/-- **QWZ Chern insulator chiral central charge instantiation (Eqs. 2.7, 3.11)**:
the unconditional iterated double-logarithm commutator limit for `majoranaDoubleProjector
qwzProjector` converges to `1 = chiralCentralChargeMajorana (realSpaceChern
(majoranaDoubleProjector qwzProjector) standardKitaevPartition) ≠ 0`. -/
theorem qwz_thermalHall_from_restricted_double_log :
    ∃ C : ℕ × ℕ → ℂ,
      (∀ M₁ M₂ : ℕ, Tendsto (fun R : ℝ ↦
        let Q := majoranaDoubleProjector qwzProjector
        let T := diskTripartition standardKitaevPartition R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj Q ↑(T.A_R ∪ T.B_R)
        let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj Q ↑(T.B_R ∪ T.C_R)
        let L_AB := mercatorTrunc M₁ P_AB - mercatorTrunc M₁ (I_AB - P_AB)
        let L_BC := mercatorTrunc M₂ P_BC - mercatorTrunc M₂ (I_BC - P_BC)
        (3 * Complex.I / (2 * Real.pi)) *
          ((restrictedProj Q ↑T.D_R) * (L_AB * L_BC - L_BC * L_AB)).operatorTrace)
        atTop (𝓝 (C (M₁, M₂)))) ∧
      Tendsto C (atTop ×ˢ atTop) (𝓝 (1 : ℂ)) ∧
      chiralCentralChargeMajorana
        (realSpaceChern (majoranaDoubleProjector qwzProjector) standardKitaevPartition) = 1 ∧
      chiralCentralChargeMajorana
        (realSpaceChern (majoranaDoubleProjector qwzProjector) standardKitaevPartition) ≠ 0 := by
  obtain ⟨C, hC_R, hC_M⟩ :=
    thermalHall_from_restricted_double_log (majoranaDoubleProjector qwzProjector)
      standardKitaevPartition
  have hval : chiralCentralChargeMajorana
      (realSpaceChern (majoranaDoubleProjector qwzProjector) standardKitaevPartition) = 1 :=
    (majoranaDoubleProjector_centralCharge qwzProjector standardKitaevPartition).trans
      qwzProjector_chern_eq_one
  exact ⟨C, hC_R, by simpa only [hval] using hC_M, hval, by rw [hval]; exact one_ne_zero⟩

end EndToEndHall

end Papers.arxiv_2211_04510
