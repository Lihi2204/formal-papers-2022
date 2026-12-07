module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v2), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2212_06257.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous-Time Quantum Walks and Occupation Centrality

Formalization of continuous-time quantum walks (CTQWs), unitary `L²` norm conservation, bra-ket
orthonormality, infinite-time quantum occupation probability `π_j`, and Cesàro convergence of the
finite-horizon occupation average from Böttcher and Porter, *Complex networks with complex weights*
(`arXiv:2212.06257v2`).

## Main declarations

- `hasDerivAt_ctqwTrajectory`: CTQW Schrödinger equation `d|ψ⟩/dt = -i H_q |ψ⟩` (Eq. (4)).
- `normSq_ctqwTrajectory_eq`: unitary preservation of `∑ j, |ψ_j(t)|²` for Hermitian `H`.
- `euclideanSpace_single_inner`: standard basis bra-ket orthonormality `⟨i|j⟩ = δ_{ij}` (Eq. (6)).
- `quantumOccupationProb_nonneg`, `sum_quantumOccupationProb_eq`: nonnegativity and normalization
  `∑ j, π_j = ∑ k, |ψ₀_k|²` of infinite-time occupation probabilities (Eq. (5)).
- `exp_smul_mulVec_eigenvectorBasis`: spectral action `exp(-i t H) e_m = e^{-i t λ_m} e_m`.
- `tendsto_finiteTimeOccupation`: Cesàro limit `lim_{T → ∞} T⁻¹ ∫_0^T |⟨j|ψ(t)⟩|² dt = π_j`
  (Eq. (5)).

## Source correspondence

- `cplx-weights.tex`, Section II.A (lines 209–237, Eqs. (4)–(6)).

## Formalization Notes

None in this section; all results hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2212_06257

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

public section

section CTQWAndOccupation

variable {V : Type*}

private noncomputable abbrev matrixPiTopComplex (V : Type*) : TopologicalSpace (Matrix V V ℂ) :=
  inferInstance

section OperatorNormedComplex

attribute [local instance]
  Matrix.linftyOpNormedAddCommGroup
  Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

private noncomputable def matrixEntryCLMComplex [Fintype V] (i j : V) :
    Matrix V V ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c M ↦ by simp [Matrix.smul_apply] }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm M i j)

private noncomputable def matrixMulVecCLMComplex [Fintype V] (ψ₀ : V → ℂ) :
    Matrix V V ℂ →L[ℝ] (V → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ ψ₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N ψ₀
      map_smul' := fun c M ↦ by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
    ‖ψ₀‖ (fun M ↦ by simpa [mul_comm] using Matrix.linfty_opNorm_mulVec M ψ₀)

private lemma linftyOp_top_eq_pi_complex [Fintype V] :
    (Matrix.linftyOpNormedAddCommGroup (m := V) (n := V) (α := ℂ)).toUniformSpace.toTopologicalSpace
      = matrixPiTopComplex V := by
  classical
  let tL :=
    (Matrix.linftyOpNormedAddCommGroup (m := V) (n := V) (α := ℂ)).toUniformSpace.toTopologicalSpace
  have h1 : @Continuous (Matrix V V ℂ) (Matrix V V ℂ) tL (matrixPiTopComplex V) id := by
    change @Continuous (Matrix V V ℂ) (V → V → ℂ) tL Pi.topologicalSpace (fun M i j ↦ M i j)
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ (matrixEntryCLMComplex i j).continuous
  have h2 : @Continuous (Matrix V V ℂ) (Matrix V V ℂ) (matrixPiTopComplex V) tL id := by
    have hid : (id : Matrix V V ℂ → Matrix V V ℂ) = fun M ↦
        ∑ i : V, ∑ j : V,
          M i j • Matrix.of (fun r s ↦ if r = i ∧ s = j then (1 : ℂ) else 0) := by
      funext M; ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_and]
      simp
    rw [hid]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    have hij : @Continuous (Matrix V V ℂ) ℂ (matrixPiTopComplex V) inferInstance
        (fun M ↦ M i j) := by
      change @Continuous (V → V → ℂ) ℂ Pi.topologicalSpace inferInstance (fun M ↦ M i j)
      exact (continuous_apply j).comp (continuous_apply i)
    exact hij.smul continuous_const
  exact TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ h2.isOpen_preimage s hs, fun hs ↦ h1.isOpen_preimage s hs⟩

private lemma exp_top_congr_complex {R : Type*} [Ring R] {t₁ t₂ : TopologicalSpace R}
    (h₁ : @IsTopologicalRing R t₁ _) (h₂ : @IsTopologicalRing R t₂ _)
    (ht : t₁ = t₂) (A : R) :
    @NormedSpace.exp R _ t₁ h₁ A = @NormedSpace.exp R _ t₂ h₂ A := by
  subst ht; rfl

private lemma linftyOp_exp_eq_complex [Fintype V] [DecidableEq V] (A : Matrix V V ℂ) :
    @NormedSpace.exp (Matrix V V ℂ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance A =
      @NormedSpace.exp (Matrix V V ℂ) Matrix.instRing (matrixPiTopComplex V) inferInstance A :=
  exp_top_congr_complex _ _ linftyOp_top_eq_pi_complex A

private lemma hasDerivAt_matrixExp_entry_complex [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (k l : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (@NormedSpace.exp (Matrix V V ℂ)
        Matrix.instRing (matrixPiTopComplex V) inferInstance (s • A)) k l)
      ((A * @NormedSpace.exp (Matrix V V ℂ)
        Matrix.instRing (matrixPiTopComplex V) inferInstance (t • A)) k l) t := by
  have h := (matrixEntryCLMComplex k l).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)
  change HasDerivAt (fun s : ℝ ↦ (@NormedSpace.exp (Matrix V V ℂ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance
      (s • A)) k l)
    ((A * @NormedSpace.exp (Matrix V V ℂ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance
      (t • A)) k l) t at h
  simp_rw [linftyOp_exp_eq_complex] at h
  exact h

private lemma hasDerivAt_mulVec_exp_smul_complex [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (ψ₀ : V → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ @NormedSpace.exp (Matrix V V ℂ)
        Matrix.instRing (matrixPiTopComplex V) inferInstance (s • A) *ᵥ ψ₀)
      ((A * @NormedSpace.exp (Matrix V V ℂ)
        Matrix.instRing (matrixPiTopComplex V) inferInstance (t • A)) *ᵥ ψ₀) t := by
  have h := (matrixMulVecCLMComplex ψ₀).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)
  change HasDerivAt (fun s : ℝ ↦ @NormedSpace.exp (Matrix V V ℂ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance
      (s • A) *ᵥ ψ₀)
    ((A * @NormedSpace.exp (Matrix V V ℂ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance
      (t • A)) *ᵥ ψ₀) t at h
  simp_rw [linftyOp_exp_eq_complex] at h
  exact h

end OperatorNormedComplex

/-- The CTQW trajectory `|ψ(t)⟩ = exp(-i t H) |ψ₀⟩` solves `d|ψ⟩/dt = -i H |ψ⟩` (Eq. (4)). -/
theorem hasDerivAt_ctqwTrajectory [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (ψ₀ : V → ℂ) (t : ℝ) :
    HasDerivAt (ctqwTrajectory H ψ₀) (-Complex.I • (H *ᵥ ctqwTrajectory H ψ₀ t)) t := by
  have hsmul : ∀ (z : ℂ) (r : ℝ), r • (z • H) = (z * (r : ℂ)) • H := fun z r ↦ by
    ext i j; simp [Matrix.smul_apply, Complex.real_smul]; ring
  have hmul := hasDerivAt_mulVec_exp_smul_complex ((-Complex.I) • H) ψ₀ t
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • ((-Complex.I) • H)) *ᵥ ψ₀) =
      ctqwTrajectory H ψ₀ := by
    funext s
    rw [ctqwTrajectory_def, hsmul]
  have hderiv_val : ((-Complex.I) • H * NormedSpace.exp (t • ((-Complex.I) • H))) *ᵥ ψ₀ =
      -Complex.I • (H *ᵥ ctqwTrajectory H ψ₀ t) := by
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ctqwTrajectory_def, hsmul]
  rw [hfun, hderiv_val] at hmul
  exact hmul

/-- Action of the unitary propagator `exp(-i t H)` on an eigenvector `e_m` of a Hermitian matrix
`H`: `exp(-i t H) e_m = exp(-i t λ_m) e_m`. -/
theorem exp_smul_mulVec_eigenvectorBasis [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (m : V) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *ᵥ (fun k ↦ (hH.eigenvectorBasis m).ofLp k) =
      Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues m : ℂ)) •
        (fun k ↦ (hH.eigenvectorBasis m).ofLp k) := by
  have hsmul : ∀ (z : ℂ) (r : ℝ), r • (z • H) = (z * (r : ℂ)) • H := fun z r ↦ by
    ext i j; simp [Matrix.smul_apply, Complex.real_smul]; ring
  let e : V → ℂ := fun k ↦ (hH.eigenvectorBasis m).ofLp k
  let lam : ℂ := (hH.eigenvalues m : ℂ)
  have heig : H *ᵥ e = lam • e := by
    have hmul := hH.mulVec_eigenvectorBasis m
    ext k
    have hk := congrFun hmul k
    simpa [e, lam, Algebra.smul_def] using hk
  let g : ℝ → V → ℂ := fun s ↦
    NormedSpace.exp ((Complex.I * (s : ℂ)) • H) *ᵥ (Complex.exp (-Complex.I * (s : ℂ) * lam) • e)
  have hderiv_exp_entry : ∀ (k l : V) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((Complex.I * (r : ℂ)) • H) k l)
        (((Complex.I • H) * NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) k l) s := by
    intro k l s
    have h1 := hasDerivAt_matrixExp_entry_complex (Complex.I • H) k l s
    have hfun : (fun r : ℝ ↦ NormedSpace.exp (r • (Complex.I • H)) k l) =
        fun r : ℝ ↦ NormedSpace.exp ((Complex.I * (r : ℂ)) • H) k l := by
      funext r; rw [hsmul]
    have hval : ((Complex.I • H) * NormedSpace.exp (s • (Complex.I • H))) k l =
        ((Complex.I • H) * NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) k l := by
      rw [hsmul]
    rwa [hfun, hval] at h1
  have hderiv_vec : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ) * lam) • e)
        ((-Complex.I * lam) • (Complex.exp (-Complex.I * (s : ℂ) * lam) • e)) s := by
    intro s
    rw [hasDerivAt_pi]; intro k
    have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hc : HasDerivAt (fun r : ℝ ↦ -Complex.I * (r : ℂ) * lam) (-Complex.I * lam) s := by
      convert (hid.const_mul (-Complex.I)).mul_const lam using 1; ring
    have hexp := hc.cexp.mul_const (e k)
    convert hexp using 1; dsimp [Pi.smul_apply, smul_eq_mul]; ring
  have hderiv_g : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    rw [hasDerivAt_pi]; intro k
    have hsum : HasDerivAt (fun r : ℝ ↦ g r k)
        (∑ l : V, (((Complex.I • H) * NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) k l *
            (Complex.exp (-Complex.I * (s : ℂ) * lam) • e) l +
          NormedSpace.exp ((Complex.I * (s : ℂ)) • H) k l *
            ((-Complex.I * lam) • (Complex.exp (-Complex.I * (s : ℂ) * lam) • e)) l)) s := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ ?_
      exact (hderiv_exp_entry k l s).mul ((hasDerivAt_pi.mp (hderiv_vec s)) l)
    have hzero :
        (∑ l : V, (((Complex.I • H) * NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) k l *
            (Complex.exp (-Complex.I * (s : ℂ) * lam) • e) l +
          NormedSpace.exp ((Complex.I * (s : ℂ)) • H) k l *
            ((-Complex.I * lam) • (Complex.exp (-Complex.I * (s : ℂ) * lam) • e)) l)) = 0 := by
      have hcomm : Commute (Complex.I • H) (NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) :=
        ((Commute.refl H).smul_left _).smul_right _ |>.exp_right
      rw [Finset.sum_add_distrib, hcomm.eq]
      have hterm1 :
          ∑ l : V, (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * (Complex.I • H)) k l *
            (Complex.exp (-Complex.I * (s : ℂ) * lam) • e) l =
          (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) *ᵥ
            ((Complex.I • H) *ᵥ (Complex.exp (-Complex.I * (s : ℂ) * lam) • e))) k := by
        rw [Matrix.mulVec_mulVec]; rfl
      have hterm2 :
          ∑ l : V, NormedSpace.exp ((Complex.I * (s : ℂ)) • H) k l *
            ((-Complex.I * lam) • (Complex.exp (-Complex.I * (s : ℂ) * lam) • e)) l =
          (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) *ᵥ
            ((-Complex.I * lam) • (Complex.exp (-Complex.I * (s : ℂ) * lam) • e))) k := rfl
      rw [hterm1, hterm2, ← Pi.add_apply, ← Matrix.mulVec_add]
      have hvec : (Complex.I • H) *ᵥ (Complex.exp (-Complex.I * (s : ℂ) * lam) • e) +
          (-Complex.I * lam) • (Complex.exp (-Complex.I * (s : ℂ) * lam) • e) = 0 := by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, heig]
        ext r; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
      rw [hvec, Matrix.mulVec_zero, Pi.zero_apply]
    rwa [hzero] at hsum
  have hgconst : g t = g 0 :=
    is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv_g s).differentiableAt) (fun s ↦ (hderiv_g s).deriv) t 0
  have hg0 : g 0 = e := by simp [g]
  rw [hg0] at hgconst
  have hexp_mul :
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = 1 := by
    have hcomm : Commute ((-Complex.I * (t : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) :=
      ((Commute.refl H).smul_left _).smul_right _
    have hadd : (-Complex.I * (t : ℂ)) • H + (Complex.I * (t : ℂ)) • H = 0 := by
      rw [← add_smul, neg_mul, neg_add_cancel, zero_smul]
    exact (Matrix.exp_add_of_commute ((-Complex.I * (t : ℂ)) • H)
      ((Complex.I * (t : ℂ)) • H) hcomm).symm.trans (by rw [hadd, NormedSpace.exp_zero])
  calc
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *ᵥ e
      = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *ᵥ g t := by rw [hgconst]
    _ = (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
          NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) *ᵥ
          (Complex.exp (-Complex.I * (t : ℂ) * lam) • e) := by
        dsimp [g]; rw [Matrix.mulVec_mulVec]
    _ = (1 : Matrix V V ℂ) *ᵥ (Complex.exp (-Complex.I * (t : ℂ) * lam) • e) := by rw [hexp_mul]
    _ = Complex.exp (-Complex.I * (t : ℂ) * lam) • e := Matrix.one_mulVec _

/-- When `H` is Hermitian, CTQW evolution preserves the `L²` norm `∑ i, |ψ_i(t)|²`. -/
theorem normSq_ctqwTrajectory_eq [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (ψ₀ : V → ℂ) (t : ℝ) :
    ∑ i : V, Complex.normSq (ctqwTrajectory H ψ₀ t i) = ∑ i : V, Complex.normSq (ψ₀ i) := by
  rw [ctqwTrajectory_def]
  generalize hX : (-Complex.I * (t : ℂ)) • H = X
  generalize hU : NormedSpace.exp X = U
  have hXstar : Xᴴ = -X := by
    have hij : ∀ i j : V, star (H j i) = H i j := fun i j ↦ by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply, ← hX, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul, star_mul, star_neg,
      hij i j, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hUunitary : Uᴴ * U = 1 := by
    have hUconj : Uᴴ = NormedSpace.exp (-X) := by
      rw [← hU, ← hXstar]; exact (Matrix.exp_conjTranspose X).symm
    have hcomm : Commute (-X) X := (Commute.refl X).neg_left
    rw [hUconj, ← hU]
    exact (Matrix.exp_add_of_commute (-X) X hcomm).symm.trans (by
      rw [neg_add_cancel, NormedSpace.exp_zero])
  have hconj_mul : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z ↦ by
    rw [mul_comm]; exact (Complex.mul_conj z).symm
  have hcomplex : (∑ i : V, ((Complex.normSq ((U *ᵥ ψ₀) i) : ℝ) : ℂ)) =
      ∑ i : V, ((Complex.normSq (ψ₀ i) : ℝ) : ℂ) := by
    simp only [hconj_mul, Matrix.mulVec, dotProduct, star_sum, star_mul]
    calc
      ∑ i : V, (∑ j : V, star (ψ₀ j) * star (U i j)) * (∑ k : V, U i k * ψ₀ k)
        = ∑ j : V, ∑ k : V, star (ψ₀ j) * (∑ i : V, star (U i j) * U i k) * ψ₀ k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : V, ∑ k : V, star (ψ₀ j) * (Uᴴ * U) j k * ψ₀ k := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = ∑ j : V, ∑ k : V, star (ψ₀ j) * (1 : Matrix V V ℂ) j k * ψ₀ k := by rw [hUunitary]
      _ = ∑ j : V, star (ψ₀ j) * ψ₀ j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.one_apply]
  exact_mod_cast congrArg Complex.re hcomplex

/-- Orthonormality of the standard node basis `⟨i | j⟩ = δ_{ij}` in `EuclideanSpace ℂ V`
(Eq. (6)). -/
theorem euclideanSpace_single_inner [Fintype V] [DecidableEq V] (i j : V) :
    ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
      if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := V)) i j

/-- The infinite-time CTQW occupation probability `π_j` is nonnegative for every node `j`. -/
theorem quantumOccupationProb_nonneg [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (ψ₀ : V → ℂ) (j : V) :
    0 ≤ quantumOccupationProb hH ψ₀ j := by
  rw [quantumOccupationProb_def]
  let c : V → ℂ := fun m ↦ ∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k
  let e : V → V → ℂ := fun m j ↦ (hH.eigenvectorBasis m).ofLp j
  let u : V → ℂ := fun m ↦ c m * e m j
  have hterm :
      ∑ m : V, ∑ n : V,
        (if hH.eigenvalues m = hH.eigenvalues n then
          (c m * star (c n) * e m j * star (e n j)).re else 0) =
      ∑ m : V, ∑ n : V,
        (if hH.eigenvalues m = hH.eigenvalues n then (u m * star (u n)).re else 0) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hmn : hH.eigenvalues m = hH.eigenvalues n
    · simp only [hmn, ↓reduceIte]; congr 1
      dsimp [u]; rw [map_mul]; ring
    · simp [hmn]
  have hfiber :
      ∑ m : V, ∑ n : V,
        (if hH.eigenvalues m = hH.eigenvalues n then (u m * star (u n)).re else 0) =
      ∑ lam ∈ Finset.univ.image hH.eigenvalues,
        Complex.normSq (∑ m ∈ Finset.univ.filter (fun m ↦ hH.eigenvalues m = lam), u m) := by
    have hsplit :
        ∑ m : V, ∑ n : V,
          (if hH.eigenvalues m = hH.eigenvalues n then (u m * star (u n)).re else 0) =
        ∑ lam ∈ Finset.univ.image hH.eigenvalues,
          ∑ n ∈ Finset.univ.filter (fun n ↦ hH.eigenvalues n = lam),
            ∑ m ∈ Finset.univ.filter (fun m ↦ hH.eigenvalues m = lam),
              (u m * star (u n)).re := by
      have hite : ∀ (P : Prop) [Decidable P] (g : V → ℝ),
          (if P then ∑ m : V, g m else 0) = ∑ m : V, if P then g m else 0 := fun P _ g ↦ by
        split_ifs <;> simp
      simp only [Finset.sum_filter, hite]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmn : hH.eigenvalues m = hH.eigenvalues n
      · simp [hmn]
      · simp only [hmn, ↓reduceIte]; symm
        refine Finset.sum_eq_zero fun lam _ ↦ ?_
        by_cases h1 : hH.eigenvalues n = lam <;> by_cases h2 : hH.eigenvalues m = lam
        · exact absurd (h2.trans h1.symm) hmn
        · simp [h1, h2]
        · simp [h1]
        · simp [h1]
    rw [hsplit]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have hns : ((Complex.normSq
        (∑ m ∈ Finset.univ.filter (fun m ↦ hH.eigenvalues m = lam), u m) : ℝ) : ℂ) =
        ∑ n ∈ Finset.univ.filter (fun n ↦ hH.eigenvalues n = lam),
          ∑ m ∈ Finset.univ.filter (fun m ↦ hH.eigenvalues m = lam),
            u m * star (u n) := by
      rw [← Complex.mul_conj]
      simp only [starRingEnd_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
    have hre := congrArg Complex.re hns
    simpa [Complex.re_sum] using hre.symm
  change 0 ≤ ∑ m : V, ∑ n : V,
    (if hH.eigenvalues m = hH.eigenvalues n then
      (c m * star (c n) * e m j * star (e n j)).re else 0)
  rw [hterm, hfiber]
  exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- The infinite-time CTQW occupation probabilities sum to the initial state's squared norm
`∑ j, π_j = ∑ k, |ψ₀_k|²` (Eq. (5)). -/
theorem sum_quantumOccupationProb_eq [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (ψ₀ : V → ℂ) :
    ∑ j : V, quantumOccupationProb hH ψ₀ j = ∑ k : V, Complex.normSq (ψ₀ k) := by
  simp only [quantumOccupationProb_def]; rw [Finset.sum_comm]
  have hortho : ∀ m n : V,
      ∑ j : V, (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis n).ofLp j) =
        if m = n then 1 else 0 := by
    intro m n
    have hinner := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal n m
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, mul_comm, eq_comm] using hinner
  have hdiag :
      ∑ m : V, ∑ j : V, ∑ n : V,
        (if hH.eigenvalues m = hH.eigenvalues n then
          ((∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
            star (∑ k : V, star ((hH.eigenvectorBasis n).ofLp k) * ψ₀ k) *
            (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis n).ofLp j)).re
        else 0) =
      ∑ m : V, Complex.normSq (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm]
    have hinner : ∀ n : V,
        ∑ j : V,
          (if hH.eigenvalues m = hH.eigenvalues n then
            ((∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
              star (∑ k : V, star ((hH.eigenvectorBasis n).ofLp k) * ψ₀ k) *
              (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis n).ofLp j)).re
          else 0) =
        if m = n then
          Complex.normSq (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) else 0 := by
      intro n
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]; rw [← Complex.re_sum (s := Finset.univ)]
        have h1 :
            (∑ j : V,
              (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
                star (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
                (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis m).ofLp j)) =
            (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
              star (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
              ∑ j : V, (hH.eigenvectorBasis m).ofLp j *
                star ((hH.eigenvectorBasis m).ofLp j) := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        rw [h1, hortho m m]; simp only [↓reduceIte, mul_one]
        rw [Complex.star_def, Complex.mul_conj]
        exact Complex.ofReal_re _
      · simp only [hmn, ↓reduceIte]
        by_cases heig : hH.eigenvalues m = hH.eigenvalues n
        · simp only [heig, ↓reduceIte]; rw [← Complex.re_sum (s := Finset.univ)]
          have h0 :
              (∑ j : V,
                (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
                  star (∑ k : V, star ((hH.eigenvectorBasis n).ofLp k) * ψ₀ k) *
                  (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis n).ofLp j)) =
              (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
                star (∑ k : V, star ((hH.eigenvectorBasis n).ofLp k) * ψ₀ k) *
                ∑ j : V, (hH.eigenvectorBasis m).ofLp j *
                  star ((hH.eigenvectorBasis n).ofLp j) := by
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          rw [h0, hortho m n, ite_eq_right_iff.mpr fun h ↦ absurd h hmn, mul_zero,
            Complex.zero_re]
        · simp [heig]
    simp_rw [hinner]; simp
  rw [hdiag]
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 ψ₀
  have hparseval : ‖hH.eigenvectorBasis.repr v‖ ^ 2 = ‖v‖ ^ 2 :=
    congrArg (fun x : ℝ ↦ x ^ 2) (hH.eigenvectorBasis.repr.norm_map v)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hparseval
  have hrepr : ∀ m : V,
      ‖hH.eigenvectorBasis.repr v m‖ ^ 2 =
        Complex.normSq (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) := by
    intro m
    rw [hH.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Complex.normSq_eq_norm_sq]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp_rw [hrepr] at hparseval
  rw [hparseval]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.normSq_eq_norm_sq]

/-- Cesàro time-average convergence `lim_{T → ∞} T⁻¹ ∫_0^T |⟨j|ψ(t)⟩|² dt = π_j` of the CTQW
node occupation probability to `quantumOccupationProb` (Eq. (5)). -/
theorem tendsto_finiteTimeOccupation [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (ψ₀ : V → ℂ) (j : V) :
    Filter.Tendsto (finiteTimeOccupation H ψ₀ j) Filter.atTop
      (nhds (quantumOccupationProb hH ψ₀ j)) := by
  let c : V → ℂ := fun m ↦ ∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k
  let e : V → V → ℂ := fun m k ↦ (hH.eigenvectorBasis m).ofLp k
  have hψ₀ : ψ₀ = ∑ m : V, c m • e m := by
    let v : EuclideanSpace ℂ V := WithLp.toLp 2 ψ₀
    have hv := hH.eigenvectorBasis.sum_repr v
    ext k
    have hk := congrArg (fun w : EuclideanSpace ℂ V ↦ w.ofLp k) hv
    rw [WithLp.ofLp_sum] at hk
    change v.ofLp k = (∑ m : V, c m • e m) k
    rw [← hk]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [hH.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have htraj : ∀ t : ℝ,
      ctqwTrajectory H ψ₀ t j =
        ∑ m : V, c m * Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues m : ℂ)) * e m j := by
    intro t
    rw [ctqwTrajectory_def, hψ₀, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mulVec_smul, exp_smul_mulVec_eigenvectorBasis hH m t]
    simp only [Pi.smul_apply, smul_eq_mul]
    dsimp [e]
    ring
  let term : V → V → ℝ → ℝ := fun m n t ↦
    (c m * star (c n) * e m j * star (e n j) *
      Complex.exp (-Complex.I * ((hH.eigenvalues m - hH.eigenvalues n : ℝ) : ℂ) * (t : ℂ))).re
  have hnormSq : ∀ t : ℝ,
      Complex.normSq (ctqwTrajectory H ψ₀ t j) = ∑ m : V, ∑ n : V, term m n t := by
    intro t
    have hc : ((Complex.normSq (ctqwTrajectory H ψ₀ t j) : ℝ) : ℂ) =
        ∑ m : V, ∑ n : V,
          c m * star (c n) * e m j * star (e n j) *
            Complex.exp
              (-Complex.I * ((hH.eigenvalues m - hH.eigenvalues n : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.mul_conj, starRingEnd_apply, htraj t, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hexp :
          Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues m : ℂ)) *
            star (Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues n : ℂ))) =
          Complex.exp
            (-Complex.I * ((hH.eigenvalues m - hH.eigenvalues n : ℝ) : ℂ) * (t : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
          Complex.ofReal_sub]
        ring
      calc
        (c m * Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues m : ℂ)) * e m j) *
            star (c n * Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues n : ℂ)) * e n j)
          = c m * star (c n) * e m j * star (e n j) *
              (Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues m : ℂ)) *
                star (Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues n : ℂ)))) := by
            rw [star_mul, star_mul]; ring
        _ = c m * star (c n) * e m j * star (e n j) *
              Complex.exp
                (-Complex.I * ((hH.eigenvalues m - hH.eigenvalues n : ℝ) : ℂ) * (t : ℂ)) := by
            rw [hexp]
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    exact hre
  have hint_pair : ∀ (m n : V) (T : ℝ),
      IntervalIntegrable (term m n) MeasureTheory.volume 0 T := by
    intro m n T
    refine Continuous.intervalIntegrable ?_ 0 T
    unfold term
    fun_prop
  have hfun_eq : finiteTimeOccupation H ψ₀ j =
      fun T : ℝ ↦ ∑ m : V, ∑ n : V, T⁻¹ * ∫ t in (0 : ℝ)..T, term m n t := by
    funext T
    rw [finiteTimeOccupation_def]
    have h1 : (fun t ↦ Complex.normSq (ctqwTrajectory H ψ₀ t j)) =
        fun t ↦ ∑ m : V, ∑ n : V, term m n t := funext hnormSq
    have h3 : ∀ m : V, (fun t ↦ ∑ n : V, term m n t) = ∑ n : V, term m n := fun m ↦ by
      ext t; simp only [Finset.sum_apply]
    rw [h1, intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun m t ↦ ∑ n : V, term m n t) (fun m _ ↦ ?_)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (fun n _ ↦ hint_pair m n T), Finset.mul_sum]
    · rw [h3 m]
      exact IntervalIntegrable.sum Finset.univ fun n _ ↦ hint_pair m n T
  rw [hfun_eq, quantumOccupationProb_def]
  refine tendsto_finsetSum Finset.univ fun m _ ↦
    tendsto_finsetSum Finset.univ fun n _ ↦ ?_
  let a : ℂ := c m * star (c n) * e m j * star (e n j)
  by_cases hmn : hH.eigenvalues m = hH.eigenvalues n
  · simp only [hmn, ↓reduceIte]
    have hconst_term : term m n = fun _ : ℝ ↦ a.re := by
      funext t
      change (a * Complex.exp
        (-Complex.I * ((hH.eigenvalues m - hH.eigenvalues n : ℝ) : ℂ) * (t : ℂ))).re = a.re
      rw [hmn, sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hev : ∀ᶠ T : ℝ in Filter.atTop,
        T⁻¹ * ∫ t in (0 : ℝ)..T, term m n t = a.re := by
      filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with T hT
      rw [hconst_term, intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hT, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · simp only [hmn, ↓reduceIte]
    set ω : ℝ := hH.eigenvalues m - hH.eigenvalues n
    have hω : ω ≠ 0 := sub_ne_zero.mpr hmn
    set c₀ : ℂ := -Complex.I * (ω : ℂ)
    have hc₀ : c₀ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω)
    have hint_eval : ∀ T : ℝ,
        ∫ t in (0 : ℝ)..T, term m n t =
          (a * ((Complex.exp (c₀ * (T : ℂ)) - 1) / c₀)).re := by
      intro T
      have hre_comm : ∫ t in (0 : ℝ)..T, term m n t =
          (∫ t in (0 : ℝ)..T, a * Complex.exp (c₀ * (t : ℂ))).re := by
        have hintC : IntervalIntegrable (fun t : ℝ ↦ a * Complex.exp (c₀ * (t : ℂ)))
            MeasureTheory.volume 0 T := by
          refine Continuous.intervalIntegrable ?_ 0 T
          fun_prop
        simpa [term, a, c₀, ω] using (Complex.reCLM.intervalIntegral_comp_comm hintC)
      rw [hre_comm, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc₀]
      simp [Complex.ofReal_zero]
    have hbound : ∀ᶠ T : ℝ in Filter.atTop,
        ‖T⁻¹ * ∫ t in (0 : ℝ)..T, term m n t‖ ≤ (‖a‖ * (2 / ‖c₀‖)) * T⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      rw [hint_eval T, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT)]
      have hre_le : |(a * ((Complex.exp (c₀ * (T : ℂ)) - 1) / c₀)).re| ≤
          ‖a‖ * (2 / ‖c₀‖) := by
        calc
          |(a * ((Complex.exp (c₀ * (T : ℂ)) - 1) / c₀)).re|
            ≤ ‖a * ((Complex.exp (c₀ * (T : ℂ)) - 1) / c₀)‖ := Complex.abs_re_le_norm _
          _ = ‖a‖ * (‖Complex.exp (c₀ * (T : ℂ)) - 1‖ / ‖c₀‖) := by
              rw [norm_mul, norm_div]
          _ ≤ ‖a‖ * (2 / ‖c₀‖) := by
              gcongr
              have hunit : ‖Complex.exp (c₀ * (T : ℂ))‖ = 1 := by
                have harg : c₀ * (T : ℂ) = ((-(ω * T) : ℝ) : ℂ) * Complex.I := by
                  dsimp [c₀]; push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              calc
                ‖Complex.exp (c₀ * (T : ℂ)) - 1‖
                  ≤ ‖Complex.exp (c₀ * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 2 := by rw [hunit, norm_one]; norm_num
      calc
        T⁻¹ * |(a * ((Complex.exp (c₀ * (T : ℂ)) - 1) / c₀)).re|
          ≤ T⁻¹ * (‖a‖ * (2 / ‖c₀‖)) :=
            mul_le_mul_of_nonneg_left hre_le (inv_nonneg.mpr hT.le)
        _ = (‖a‖ * (2 / ‖c₀‖)) * T⁻¹ := mul_comm _ _
    have hlim0 : Filter.Tendsto (fun T : ℝ ↦ (‖a‖ * (2 / ‖c₀‖)) * T⁻¹) Filter.atTop (nhds 0) := by
      have hmul := (tendsto_const_nhds (x := ‖a‖ * (2 / ‖c₀‖))).mul tendsto_inv_atTop_zero
      rwa [mul_zero] at hmul
    exact squeeze_zero_norm' hbound hlim0

end CTQWAndOccupation

end

end Papers.arxiv_2212_06257
