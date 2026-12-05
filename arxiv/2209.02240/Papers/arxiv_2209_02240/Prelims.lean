module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyResolvent
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Preliminaries for `arXiv:2209.02240` (Section 2: Norms, Fidelity, Channels, Tripartite Petz Map)

Formalizes the quantum information preliminaries of Section 2 of Li Gao and Nengkun Yu,
*Sample optimal tomography of quantum Markov chains* (`arXiv:2209.02240`):

* Bridges between `schattenNorm 1`, `Matrix.traceNorm`, `schattenNorm 2`, and `hilbertSchmidtNorm`,
  together with the `ℓ₂`/`ℓ₁` comparison `‖A‖₂ ≤ ‖A‖₁ ≤ √d ‖A‖₂`, Cauchy–Schwarz for the
  Hilbert–Schmidt inner product, and unitary invariance.
* **Lemma 2.1** (`main.tex` L452–459): basic fidelity properties (`rootFidelity_nonneg`,
  `rootFidelity_comm`, `rootFidelity_self`, `rootFidelity_le_one`), Fuchs–van de Graaf relations
  between fidelity and trace distance, the sharp repair of the typographical inequality in L456
  (together with an explicit compiling counterexample `lemma_2_1_b_literal_counterexample` to the
  literal reversed sign), and the fidelity–affinity sandwich
  `F(ρ, σ)² ≤ Re Tr(ρ^{1/2} σ^{1/2}) ≤ F(ρ, σ)`.
* Data processing of trace distance, fidelity, and Umegaki relative entropy under arbitrary
  finite-dimensional `QuantumChannel`s, plus Kadison–Schwarz for unital CP adjoint maps.
* **Lemma 2.6** (`main.tex` L545–558): Complete positivity and trace preservation of the tripartite
  Petz map `tripartitePetzMap` as a `QuantumChannel` (`tripartitePetzChannel`) and its action on
  tripartite states.

Petz's equality theorem (**Lemma 2.5**, `Petz_1996`) is formalized in
`Papers.arxiv_2209_02240.PetzEquality`.
-/

public section

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder ENNReal Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_02240

/-! ### Schatten norm bridges, Cauchy–Schwarz, and `ℓ₁`/`ℓ₂` inequalities -/

section NormBridges

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Hilbert–Schmidt Cauchy–Schwarz inequality: `‖Tr(Aᴴ B)‖ ≤ ‖A‖₂ ‖B‖₂`. -/
theorem norm_trace_conjTranspose_mul_le_hilbertSchmidtNorm (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ hilbertSchmidtNorm A * hilbertSchmidtNorm B := by
  let _ : SeminormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusSeminormedAddCommGroup
  let _ : InnerProductSpace ℂ (Matrix m n ℂ) := Matrix.frobeniusInnerProductSpace
  have hinner : (Aᴴ * B).trace = ⟪A, B⟫_ℂ :=
    (Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B).symm
  rw [hinner, hilbertSchmidtNorm_eq_frobeniusNorm, hilbertSchmidtNorm_eq_frobeniusNorm]
  exact norm_inner_le_norm A B

/-- Real-part Hilbert–Schmidt Cauchy–Schwarz: `Re Tr(Aᴴ B) ≤ ‖A‖₂ ‖B‖₂`. -/
theorem re_trace_conjTranspose_mul_le_hilbertSchmidtNorm (A B : Matrix m n ℂ) :
    (Aᴴ * B).trace.re ≤ hilbertSchmidtNorm A * hilbertSchmidtNorm B :=
  (Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_le_hilbertSchmidtNorm A B)

/-- Left multiplication by an isometry preserves the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_isometry_mul {p : Type*} [Fintype p] [DecidableEq m]
    {V : Matrix p m ℂ} (hV : Vᴴ * V = 1) (A : Matrix m n ℂ) :
    hilbertSchmidtNorm (V * A) = hilbertSchmidtNorm A := by
  have hsq : hilbertSchmidtNorm (V * A) ^ 2 = hilbertSchmidtNorm A ^ 2 := by
    rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ V A, hV, Matrix.one_mul]
  nlinarith [hilbertSchmidtNorm_nonneg (V * A), hilbertSchmidtNorm_nonneg A]

/-- Right multiplication by a unitary matrix preserves the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_mul_unitary [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (A : Matrix m n ℂ) :
    hilbertSchmidtNorm (A * U) = hilbertSchmidtNorm A := by
  rw [← hilbertSchmidtNorm_conjTranspose, conjTranspose_mul]
  have hUh : Uᴴᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  rw [hilbertSchmidtNorm_isometry_mul hUh, hilbertSchmidtNorm_conjTranspose]

/-- Unitary conjugation preserves the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_conj_unitary [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ unitaryGroup m ℂ) (A : Matrix m m ℂ) :
    hilbertSchmidtNorm (Uᴴ * A * U) = hilbertSchmidtNorm A := by
  rw [hilbertSchmidtNorm_mul_unitary hU]
  have hUh : Uᴴᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  exact hilbertSchmidtNorm_isometry_mul hUh A

/-- Submultiplicativity of the Hilbert–Schmidt norm: `‖A B‖₂ ≤ ‖A‖₂ ‖B‖₂`. -/
theorem hilbertSchmidtNorm_mul_le {p : Type*} [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    hilbertSchmidtNorm (A * B) ≤ hilbertSchmidtNorm A * hilbertSchmidtNorm B := by
  have hsq :
      hilbertSchmidtNorm (A * B) ^ 2 ≤ (hilbertSchmidtNorm A * hilbertSchmidtNorm B) ^ 2 := by
    rw [hilbertSchmidtNorm_sq_eq_sum, mul_pow, hilbertSchmidtNorm_sq_eq_sum,
      hilbertSchmidtNorm_sq_eq_sum]
    have hrow : ∀ i : m, ∀ k : p,
        ‖(A * B) i k‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖B j k‖ ^ 2) := by
      intro i k
      calc ‖(A * B) i k‖ ^ 2
          = ‖∑ j : n, A i j * B j k‖ ^ 2 := by simp [Matrix.mul_apply]
        _ ≤ (∑ j : n, ‖A i j * B j k‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
        _ = (∑ j : n, ‖A i j‖ * ‖B j k‖) ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun j _ => norm_mul _ _
        _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖B j k‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    calc ∑ i : m, ∑ k : p, ‖(A * B) i k‖ ^ 2
        ≤ ∑ i : m, ∑ k : p, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖B j k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hrow i k
      _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * (∑ k : p, ∑ j : n, ‖B j k‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ∑ k : p, ‖B j k‖ ^ 2) := by
          rw [Finset.sum_comm (f := fun k j => ‖B j k‖ ^ 2)]
  have hnn : 0 ≤ hilbertSchmidtNorm A * hilbertSchmidtNorm B :=
    mul_nonneg (hilbertSchmidtNorm_nonneg A) (hilbertSchmidtNorm_nonneg B)
  nlinarith [hilbertSchmidtNorm_nonneg (A * B), hnn]

/-- The Schatten `2`-norm agrees with the Hilbert–Schmidt norm. -/
theorem schattenNorm_two_eq_hilbertSchmidtNorm [DecidableEq n]
    (A : Matrix m n ℂ) : schattenNorm 2 A = hilbertSchmidtNorm A := by
  classical
  have hsq : schattenNorm 2 A ^ 2 = hilbertSchmidtNorm A ^ 2 := by
    rw [schattenNorm_eq_schatten, TauCeti.UnitarilyInvariantSeminorm.schatten_two,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
        (EuclideanSpace.basisFun n ℂ) (EuclideanSpace.basisFun m ℂ),
      hilbertSchmidtNorm_sq_eq_sum, Finset.sum_comm (f := fun i j => ‖A i j‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hentry : ⟪EuclideanSpace.basisFun m ℂ i,
        Matrix.toEuclideanLin A (EuclideanSpace.basisFun n ℂ j)⟫_ℂ = A i j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        EuclideanSpace.basisFun_apply, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hentry]
  nlinarith [schattenNorm_nonneg 2 A, hilbertSchmidtNorm_nonneg A]

/-- The Schatten `1`-norm agrees with `Matrix.traceNorm`. -/
theorem schattenNorm_one_eq_traceNorm [DecidableEq n] (A : Matrix m n ℂ) :
    schattenNorm 1 A = A.traceNorm := by
  classical
  let B : Matrix n n ℂ := CFC.sqrt (Aᴴ * A)
  have hAA : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hBsq : B * B = Aᴴ * A := CFC.sqrt_mul_sqrt_self (Aᴴ * A) hAA.nonneg
  have hnorm : ∀ x : EuclideanSpace ℂ n,
      ‖Matrix.toEuclideanLin B x‖ = ‖Matrix.toEuclideanLin A x‖ := by
    intro x
    have hcompB : Matrix.toEuclideanLin Bᴴ (Matrix.toEuclideanLin B x) =
        Matrix.toEuclideanLin (Bᴴ * B) x := by
      ext k
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hcompA : Matrix.toEuclideanLin Aᴴ (Matrix.toEuclideanLin A x) =
        Matrix.toEuclideanLin (Aᴴ * A) x := by
      ext k
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have h1 : ((‖Matrix.toEuclideanLin B x‖ ^ 2 : ℝ) : ℂ) =
        ⟪x, Matrix.toEuclideanLin (Bᴴ * B) x⟫_ℂ := by
      calc ((‖Matrix.toEuclideanLin B x‖ ^ 2 : ℝ) : ℂ)
          = ⟪Matrix.toEuclideanLin B x, Matrix.toEuclideanLin B x⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
        _ = ⟪x, Matrix.toEuclideanLin (Bᴴ * B) x⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin, hcompB]
    have h2 : ((‖Matrix.toEuclideanLin A x‖ ^ 2 : ℝ) : ℂ) =
        ⟪x, Matrix.toEuclideanLin (Aᴴ * A) x⟫_ℂ := by
      calc ((‖Matrix.toEuclideanLin A x‖ ^ 2 : ℝ) : ℂ)
          = ⟪Matrix.toEuclideanLin A x, Matrix.toEuclideanLin A x⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
        _ = ⟪x, Matrix.toEuclideanLin (Aᴴ * A) x⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin, hcompA]
    rw [hB.isHermitian.eq, hBsq] at h1
    have hsq : ‖Matrix.toEuclideanLin B x‖ ^ 2 = ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
      have hc := h1.trans h2.symm
      exact_mod_cast hc
    nlinarith [norm_nonneg (Matrix.toEuclideanLin B x), norm_nonneg (Matrix.toEuclideanLin A x)]
  have hsv : (Matrix.toEuclideanLin A).singularValues =
      (Matrix.toEuclideanLin B).singularValues :=
    (LinearMap.singularValues_eq_of_norm_apply_eq hnorm).symm
  have hnuc : schattenNorm 1 A =
      ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)),
        (Matrix.toEuclideanLin B).singularValues i := by
    rw [schattenNorm_eq_schatten, TauCeti.UnitarilyInvariantSeminorm.schatten_one,
      TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, hsv,
      ← LinearMap.sum_fin_singularValues _ (fun s => s) rfl]
  rw [hnuc]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  let eB := hB.isHermitian.eigenvectorBasis
  let ev : n → ℝ := hB.isHermitian.eigenvalues
  let π0 : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let perm := Tuple.sort (fun k : Fin (Fintype.card n) => OrderDual.toDual (ev (π0 k)))
  let π : Fin (Fintype.card n) ≃ n := perm.trans π0
  have hanti : Antitone (fun k : Fin (Fintype.card n) => ev (π k)) := by
    intro a b hab
    exact Tuple.monotone_sort (fun k => OrderDual.toDual (ev (π0 k))) hab
  have hanti_sq : Antitone (fun k : Fin (Fintype.card n) => ev (π k) ^ 2) := by
    intro a b hab
    exact pow_le_pow_left₀ (hB.eigenvalues_nonneg _) (hanti hab) 2
  let eFin : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) := eB.reindex π.symm
  have heig : ∀ k : Fin (Fintype.card n),
      (LinearMap.adjoint (Matrix.toEuclideanLin B) ∘ₗ Matrix.toEuclideanLin B) (eFin k) =
        ((ev (π k) ^ 2 : ℝ) : ℂ) • eFin k := by
    intro k
    have hBe : Matrix.toEuclideanLin B (eB (π k)) = ((ev (π k) : ℝ) : ℂ) • eB (π k) := by
      have hv := hB.isHermitian.mulVec_eigenvectorBasis (π k)
      ext j
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, eB, ev] using congrFun hv j
    have hfin_k : eFin k = eB (π k) := by simp [eFin]
    rw [hfin_k, LinearMap.comp_apply, adjoint_toEuclideanLin, hB.isHermitian.eq, hBe, map_smul,
      hBe, smul_smul]
    push_cast
    ring_nf
  have hsv_k : ∀ k : Fin (Fintype.card n),
      (Matrix.toEuclideanLin B).singularValues k = ev (π k) := by
    intro k
    have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (Matrix.toEuclideanLin B) eFin hanti_sq heig k
    have hnn1 : 0 ≤ (Matrix.toEuclideanLin B).singularValues k :=
      LinearMap.singularValues_nonneg _ _
    have hnn2 : 0 ≤ ev (π k) := hB.eigenvalues_nonneg _
    nlinarith
  have hsum : ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)),
      (Matrix.toEuclideanLin B).singularValues i = ∑ i : n, ev i := by
    let eCast : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ≃ Fin (Fintype.card n) :=
      finCongr hfin
    calc ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)),
            (Matrix.toEuclideanLin B).singularValues i
        = ∑ k : Fin (Fintype.card n), (Matrix.toEuclideanLin B).singularValues k :=
          Fintype.sum_equiv eCast _ _ (fun i => by simp [eCast])
      _ = ∑ k : Fin (Fintype.card n), ev (π k) :=
          Finset.sum_congr rfl fun k _ => hsv_k k
      _ = ∑ i : n, ev i := Fintype.sum_equiv π _ _ (fun _ => rfl)
  rw [hsum]
  change ∑ i : n, hB.isHermitian.eigenvalues i = B.trace.re
  rw [hB.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

/-- Equation (L442, left): `‖A‖₂ ≤ ‖A‖₁` for every complex matrix `A`. -/
theorem hilbertSchmidtNorm_le_traceNorm [DecidableEq n] (A : Matrix m n ℂ) :
    hilbertSchmidtNorm A ≤ A.traceNorm := by
  classical
  rw [← schattenNorm_two_eq_hilbertSchmidtNorm, ← schattenNorm_one_eq_traceNorm]
  have hsq : schattenNorm 2 A ^ 2 ≤ schattenNorm 1 A ^ 2 := by
    rw [schattenNorm_eq_schatten, schattenNorm_eq_schatten,
      TauCeti.UnitarilyInvariantSeminorm.schatten_two,
      TauCeti.UnitarilyInvariantSeminorm.schatten_one,
      TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
      LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
      ← LinearMap.sum_fin_singularValues _ (fun s => s) rfl]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => LinearMap.singularValues_nonneg _ _
  nlinarith [schattenNorm_nonneg 2 A, schattenNorm_nonneg 1 A]

/-- Equation (L442, right): `‖A‖₁ ≤ √d ‖A‖₂` for any `d × d` complex matrix `A`. -/
theorem traceNorm_le_sqrt_card_mul_hilbertSchmidtNorm [DecidableEq n] (A : Matrix m n ℂ) :
    A.traceNorm ≤ Real.sqrt (Fintype.card n) * hilbertSchmidtNorm A := by
  classical
  rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_two_eq_hilbertSchmidtNorm,
    schattenNorm_eq_schatten, schattenNorm_eq_schatten,
    TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    TauCeti.UnitarilyInvariantSeminorm.schatten_two]
  have h1 :=
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply
      (Matrix.toEuclideanLin A)
  have hrank : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ Fintype.card n := by
    calc Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A))
        ≤ Module.finrank ℂ (EuclideanSpace ℂ n) := LinearMap.finrank_range_le _
      _ = Fintype.card n := finrank_euclideanSpace
  refine h1.trans ?_
  gcongr

end NormBridges

/-! ### Lemma 2.1: Fidelity and trace distance relations -/

section Lemma21

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fidelity `F(ρ, σ)` is nonnegative. -/
theorem rootFidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ rootFidelity ρ σ :=
  Matrix.traceNorm_nonneg _

/-- Fidelity is symmetric. -/
theorem rootFidelity_comm (ρ σ : Matrix ι ι ℂ) :
    rootFidelity ρ σ = rootFidelity σ ρ := by
  have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  unfold rootFidelity
  rw [← Matrix.traceNorm_conjTranspose, conjTranspose_mul, hρs, hσs]

/-- Fidelity of a density matrix with itself is `1`. -/
theorem rootFidelity_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    rootFidelity ρ ρ = 1 := by
  unfold rootFidelity
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
  unfold Matrix.traceNorm
  have hsq : CFC.sqrt (ρᴴ * ρ) = ρ := by
    rw [hρ.posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_self ρ hρ.posSemidef.nonneg
  rw [hsq, hρ.trace_eq_one, Complex.one_re]

/-- Fidelity of two density matrices is at most `1`. -/
theorem rootFidelity_le_one {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) : rootFidelity ρ σ ≤ 1 := by
  have hhs : ∀ {τ : Matrix ι ι ℂ}, IsDensityMatrix τ → hilbertSchmidtNorm (CFC.sqrt τ) = 1 := by
    intro τ hτ
    have hτs : (CFC.sqrt τ)ᴴ = CFC.sqrt τ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)).isHermitian.eq
    have hsq : hilbertSchmidtNorm (CFC.sqrt τ) ^ 2 = 1 := by
      rw [hilbertSchmidtNorm_sq, hτs, CFC.sqrt_mul_sqrt_self τ hτ.posSemidef.nonneg,
        hτ.trace_eq_one, Complex.one_re]
    nlinarith [hilbertSchmidtNorm_nonneg (CFC.sqrt τ)]
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (CFC.sqrt ρ * CFC.sqrt σ)
  rw [rootFidelity, ← hmax]
  have h1 : (Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ)).trace.re =
      ((CFC.sqrt ρ * U)ᴴ * CFC.sqrt σ).trace.re := by
    have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    rw [conjTranspose_mul, hρs, Matrix.mul_assoc]
  rw [h1]
  calc ((CFC.sqrt ρ * U)ᴴ * CFC.sqrt σ).trace.re
      ≤ hilbertSchmidtNorm (CFC.sqrt ρ * U) * hilbertSchmidtNorm (CFC.sqrt σ) :=
        re_trace_conjTranspose_mul_le_hilbertSchmidtNorm _ _
    _ = hilbertSchmidtNorm (CFC.sqrt ρ) * hilbertSchmidtNorm (CFC.sqrt σ) := by
        rw [hilbertSchmidtNorm_mul_unitary hU]
    _ = 1 := by rw [hhs hρ, hhs hσ, mul_one]

/-- **Lemma 2.1(a)** (`main.tex` L455): `F(ρ, σ) + ‖ρ - σ‖₁ / 2 ≥ 1`. -/
theorem lemma_2_1_a {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    1 ≤ rootFidelity ρ σ + (ρ - σ).traceNorm / 2 := by
  have h := one_sub_rootFidelity_le_traceDistance hρ hσ
  unfold traceDistance at h
  linarith

/-- **Lemma 2.1(b) (repaired)** (`main.tex` L456): `F²(ρ, σ) + ‖ρ - σ‖₁² / 4 ≤ 1`.
Note: the source preprint line 456 reverses the inequality sign to `≥ 1`; see
`lemma_2_1_b_literal_counterexample` and `README.md` (`## Formalization Notes`). -/
theorem lemma_2_1_b_repaired {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ ^ 2 + (ρ - σ).traceNorm ^ 2 / 4 ≤ 1 := by
  have h := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ
  have hnn : 0 ≤ traceDistance ρ σ := traceDistance_nonneg ρ σ
  have hsq : traceDistance ρ σ ^ 2 ≤ 1 - rootFidelity ρ σ ^ 2 := by
    have h1 : 0 ≤ 1 - rootFidelity ρ σ ^ 2 := by
      nlinarith [rootFidelity_nonneg ρ σ, rootFidelity_le_one hρ hσ]
    calc traceDistance ρ σ ^ 2
        ≤ Real.sqrt (1 - rootFidelity ρ σ ^ 2) ^ 2 := pow_le_pow_left₀ hnn h 2
      _ = 1 - rootFidelity ρ σ ^ 2 := Real.sq_sqrt h1
  unfold traceDistance at hsq
  linarith

/-- Counterexample disproving the literal typographical sign `F²(ρ, σ) + ‖ρ - σ‖₁² / 4 ≥ 1`
in Lemma 2.1 (`main.tex` L456), using `ρ = I₂ / 2` and `σ = |0⟩⟨0|` on `Fin 2`. -/
theorem lemma_2_1_b_literal_counterexample :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      rootFidelity ρ σ ^ 2 + (ρ - σ).traceNorm ^ 2 / 4 < 1 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]
  have hhalf_nn : (0 : ℂ) ≤ (1 / 2 : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have hρ_psd : ρ.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> exact hhalf_nn
  have hσ_psd : σ.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp
  have hρ : IsDensityMatrix ρ := ⟨hρ_psd, by simp [ρ, Matrix.trace]; norm_num⟩
  have hσ : IsDensityMatrix σ := ⟨hσ_psd, by simp [σ, Matrix.trace]⟩
  refine ⟨ρ, σ, hρ, hσ, ?_⟩
  have hsqrt_diag : ∀ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) →
      CFC.sqrt (Matrix.diagonal fun i => (d i : ℂ)) =
        Matrix.diagonal fun i => ((Real.sqrt (d i) : ℝ) : ℂ) := by
    intro d hd
    have hD : (Matrix.diagonal fun i => ((Real.sqrt (d i) : ℝ) : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i =>
        Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg (d i), rfl⟩
    have hmul : (Matrix.diagonal fun i => ((Real.sqrt (d i) : ℝ) : ℂ)) *
        (Matrix.diagonal fun i => ((Real.sqrt (d i) : ℝ) : ℂ)) =
        Matrix.diagonal fun i => (d i : ℂ) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact_mod_cast Real.mul_self_sqrt (hd i)
    have hsq := CFC.sqrt_mul_self (Matrix.diagonal fun i => ((Real.sqrt (d i) : ℝ) : ℂ)) hD.nonneg
    rwa [hmul] at hsq
  have hρ_eq : ρ = Matrix.diagonal fun i => (((![(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have hσ_eq : σ = Matrix.diagonal fun i => (((![(1 : ℝ), 0] i) : ℝ) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ]
  have hF : rootFidelity ρ σ = Real.sqrt (1 / 2) := by
    unfold rootFidelity Matrix.traceNorm
    rw [hρ_eq, hσ_eq, hsqrt_diag _ (fun i => by fin_cases i <;> norm_num),
      hsqrt_diag _ (fun i => by fin_cases i <;> norm_num), Matrix.diagonal_mul_diagonal]
    have hprod : (Matrix.diagonal fun i : Fin 2 =>
        ((Real.sqrt (![(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ) *
          ((Real.sqrt (![(1 : ℝ), 0] i) : ℝ) : ℂ)) =
        Matrix.diagonal fun i => (((![Real.sqrt (1 / 2), 0] i) : ℝ) : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hprod]
    have hD : (Matrix.diagonal fun i : Fin 2 =>
        (((![Real.sqrt (1 / 2), 0] i) : ℝ) : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp [Real.sqrt_nonneg]
    have hct : (Matrix.diagonal fun i : Fin 2 =>
        (((![Real.sqrt (1 / 2), 0] i) : ℝ) : ℂ))ᴴ =
        Matrix.diagonal fun i : Fin 2 => (((![Real.sqrt (1 / 2), 0] i) : ℝ) : ℂ) :=
      hD.isHermitian.eq
    rw [hct, CFC.sqrt_mul_self _ hD.nonneg]
    simp [Matrix.trace]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2]
    exact Real.sq_sqrt (by norm_num)
  have hD_diff :
      ρ - σ = Matrix.diagonal fun i : Fin 2 => (((![-(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ, σ]; ring
  have htr : (ρ - σ).traceNorm = 1 := by
    unfold Matrix.traceNorm
    rw [hD_diff]
    have hct : (Matrix.diagonal fun i : Fin 2 => (((![-(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ))ᴴ *
        (Matrix.diagonal fun i : Fin 2 => (((![-(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ)) =
        Matrix.diagonal fun i : Fin 2 => (((![(1 / 4 : ℝ), 1 / 4] i) : ℝ) : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hct, hsqrt_diag _ (fun i => by fin_cases i <;> norm_num)]
    simp [Matrix.trace]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  rw [hF, htr, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Lemma 2.1(c)** (`main.tex` L457):
`F²(ρ, σ) ≤ Re Tr(ρ^{1/2} σ^{1/2}) ≤ F(ρ, σ)` for all density matrices `ρ, σ`. -/
theorem lemma_2_1_c {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ ^ 2 ≤ (CFC.sqrt ρ * CFC.sqrt σ).trace.re ∧
      (CFC.sqrt ρ * CFC.sqrt σ).trace.re ≤ rootFidelity ρ σ := by
  have hupper : (CFC.sqrt ρ * CFC.sqrt σ).trace.re ≤ rootFidelity ρ σ := by
    have h1 : (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := by simp
    simpa [rootFidelity] using
      Matrix.re_trace_conjTranspose_mul_le_traceNorm (CFC.sqrt ρ * CFC.sqrt σ) 1 h1
  refine ⟨?_, hupper⟩
  let A : Matrix ι ι ℂ := CFC.sqrt ρ
  let B : Matrix ι ι ℂ := CFC.sqrt σ
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  let A12 : Matrix ι ι ℂ := CFC.sqrt A
  let B12 : Matrix ι ι ℂ := CFC.sqrt B
  have hA12 : A12.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hB12 : B12.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hA12_sq : A12 * A12 = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hB12_sq : B12 * B12 = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (A * B)
  have hF : rootFidelity ρ σ = (Uᴴ * (A * B)).trace.re := hmax.symm
  have hrew : (Uᴴ * (A * B)).trace = ((A12 * U * B12)ᴴ * (A12 * B12)).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, hA12.isHermitian.eq, hB12.isHermitian.eq]
    calc (Uᴴ * (A * B)).trace
        = (Uᴴ * (A12 * A12 * (B12 * B12))).trace := by rw [hA12_sq, hB12_sq]
      _ = ((Uᴴ * A12 * A12 * B12) * B12).trace := by simp only [Matrix.mul_assoc]
      _ = (B12 * (Uᴴ * A12 * A12 * B12)).trace := trace_mul_comm _ B12
      _ = (B12 * (Uᴴ * A12) * (A12 * B12)).trace := by simp only [Matrix.mul_assoc]
  have hcs : rootFidelity ρ σ ≤
      hilbertSchmidtNorm (A12 * U * B12) * hilbertSchmidtNorm (A12 * B12) := by
    rw [hF, hrew]
    exact re_trace_conjTranspose_mul_le_hilbertSchmidtNorm _ _
  have hAB_hs : hilbertSchmidtNorm (A12 * B12) ^ 2 = (A * B).trace.re := by
    rw [hilbertSchmidtNorm_sq, conjTranspose_mul, hA12.isHermitian.eq, hB12.isHermitian.eq]
    have htr : (B12 * A12 * (A12 * B12)).trace = (A * B).trace := by
      calc (B12 * A12 * (A12 * B12)).trace
          = (B12 * (A12 * A12 * B12)).trace := by simp only [Matrix.mul_assoc]
        _ = ((A12 * A12 * B12) * B12).trace := trace_mul_comm B12 _
        _ = (A12 * A12 * (B12 * B12)).trace := by simp only [Matrix.mul_assoc]
        _ = (A * B).trace := by rw [hA12_sq, hB12_sq]
    rw [htr]
  have hAUB_hs : hilbertSchmidtNorm (A12 * U * B12) ^ 2 ≤ 1 := by
    rw [hilbertSchmidtNorm_sq, conjTranspose_mul, conjTranspose_mul, hA12.isHermitian.eq,
      hB12.isHermitian.eq]
    have htr : (B12 * (Uᴴ * A12) * (A12 * U * B12)).trace = ((Uᴴ * A * U)ᴴ * B).trace := by
      have hUAU : (Uᴴ * A * U)ᴴ = Uᴴ * A * U := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.isHermitian.eq,
          Matrix.mul_assoc]
      rw [hUAU]
      calc (B12 * (Uᴴ * A12) * (A12 * U * B12)).trace
          = (B12 * (Uᴴ * (A12 * A12) * U * B12)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Uᴴ * (A12 * A12) * U * B12) * B12).trace := trace_mul_comm B12 _
        _ = (Uᴴ * (A12 * A12) * U * (B12 * B12)).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * A * U * B).trace := by rw [hA12_sq, hB12_sq]
    rw [htr]
    have hle := re_trace_conjTranspose_mul_le_hilbertSchmidtNorm (Uᴴ * A * U) B
    rw [hilbertSchmidtNorm_conj_unitary hU] at hle
    have hAn : hilbertSchmidtNorm A = 1 := by
      have hsq : hilbertSchmidtNorm A ^ 2 = 1 := by
        rw [hilbertSchmidtNorm_sq, hA.isHermitian.eq,
          CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, hρ.trace_eq_one, Complex.one_re]
      nlinarith [hilbertSchmidtNorm_nonneg A]
    have hBn : hilbertSchmidtNorm B = 1 := by
      have hsq : hilbertSchmidtNorm B ^ 2 = 1 := by
        rw [hilbertSchmidtNorm_sq, hB.isHermitian.eq,
          CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg, hσ.trace_eq_one, Complex.one_re]
      nlinarith [hilbertSchmidtNorm_nonneg B]
    simpa [hAn, hBn] using hle
  calc rootFidelity ρ σ ^ 2
      ≤ (hilbertSchmidtNorm (A12 * U * B12) * hilbertSchmidtNorm (A12 * B12)) ^ 2 :=
        pow_le_pow_left₀ (rootFidelity_nonneg ρ σ) hcs 2
    _ = hilbertSchmidtNorm (A12 * U * B12) ^ 2 * hilbertSchmidtNorm (A12 * B12) ^ 2 := mul_pow ..
    _ ≤ 1 * hilbertSchmidtNorm (A12 * B12) ^ 2 := by gcongr
    _ = (CFC.sqrt ρ * CFC.sqrt σ).trace.re := by rw [one_mul, hAB_hs]

end Lemma21

/-! ### Data processing for quantum channels (trace distance, fidelity, relative entropy) -/

section DataProcessing

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι]

/-- Trace norm contracts under any `QuantumChannel`. -/
theorem traceNorm_apply_le [DecidableEq κ] (Φ : QuantumChannel ι κ α) (X : Matrix ι ι ℂ) :
    (Φ.apply X).traceNorm ≤ X.traceNorm := by
  classical
  rw [← Φ.partialTraceRight_stinespring X]
  calc (partialTraceRight (Φ.stinespring * X * Φ.stinespringᴴ)).traceNorm
      ≤ (Φ.stinespring * X * Φ.stinespringᴴ).traceNorm := traceNorm_partialTraceRight_le _
    _ = X.traceNorm := Matrix.traceNorm_isometry_conj Φ.stinespring_isometry X

/-- Trace norm distance contracts under any `QuantumChannel`. -/
theorem traceNorm_apply_sub_le [DecidableEq κ] (Φ : QuantumChannel ι κ α) (ρ σ : Matrix ι ι ℂ) :
    (Φ.apply ρ - Φ.apply σ).traceNorm ≤ (ρ - σ).traceNorm := by
  rw [← Φ.apply_sub ρ σ]
  exact traceNorm_apply_le Φ (ρ - σ)

/-- Data processing for fidelity under any `QuantumChannel`: `F(ρ, σ) ≤ F(Φ(ρ), Φ(σ))`. -/
theorem rootFidelity_le_apply [DecidableEq κ] (Φ : QuantumChannel ι κ α) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (Φ.apply ρ) (Φ.apply σ) := by
  classical
  let ψρ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p => CFC.sqrt ρ p.1 p.2
  let ψσ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p => CFC.sqrt σ p.1 p.2
  have hcoeff_ρ : coefficients ψρ = CFC.sqrt ρ := by ext i j; rfl
  have hcoeff_σ : coefficients ψσ = CFC.sqrt σ := by ext i j; rfl
  have hρ_pure : partialTraceRight (pureState ψρ) = ρ := by
    rw [partialTraceRight_pureState_eq_coefficients, hcoeff_ρ,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  have hσ_pure : partialTraceRight (pureState ψσ) = σ := by
    rw [partialTraceRight_pureState_eq_coefficients, hcoeff_σ,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  let φρ : EuclideanSpace ℂ (κ × (α × ι)) :=
    WithLp.toLp 2 fun p => (Φ.kraus p.2.1 * CFC.sqrt ρ) p.1 p.2.2
  let φσ : EuclideanSpace ℂ (κ × (α × ι)) :=
    WithLp.toLp 2 fun p => (Φ.kraus p.2.1 * CFC.sqrt σ) p.1 p.2.2
  have hφρ_pure : partialTraceRight (pureState φρ) = Φ.apply ρ := by
    rw [partialTraceRight_pureState_eq_coefficients, Φ.apply_eq_sum]
    ext k k'
    simp only [Matrix.mul_apply, conjTranspose_apply, coefficients, φρ, Fintype.sum_prod_type,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    have hprod : (Φ.kraus a * CFC.sqrt ρ) * (Φ.kraus a * CFC.sqrt ρ)ᴴ =
        Φ.kraus a * ρ * (Φ.kraus a)ᴴ := by
      rw [conjTranspose_mul, hρs, Matrix.mul_assoc (Φ.kraus a),
        ← Matrix.mul_assoc (CFC.sqrt ρ) (CFC.sqrt ρ), CFC.sqrt_mul_sqrt_self ρ hρ.nonneg,
        ← Matrix.mul_assoc]
    have hpt := congrFun (congrFun hprod k) k'
    simp only [Matrix.mul_apply, conjTranspose_apply] at hpt
    refine (Finset.sum_congr rfl fun x _ => ?_).trans hpt
    congr 1
  have hφσ_pure : partialTraceRight (pureState φσ) = Φ.apply σ := by
    rw [partialTraceRight_pureState_eq_coefficients, Φ.apply_eq_sum]
    ext k k'
    simp only [Matrix.mul_apply, conjTranspose_apply, coefficients, φσ, Fintype.sum_prod_type,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
    have hprod : (Φ.kraus a * CFC.sqrt σ) * (Φ.kraus a * CFC.sqrt σ)ᴴ =
        Φ.kraus a * σ * (Φ.kraus a)ᴴ := by
      rw [conjTranspose_mul, hσs, Matrix.mul_assoc (Φ.kraus a),
        ← Matrix.mul_assoc (CFC.sqrt σ) (CFC.sqrt σ), CFC.sqrt_mul_sqrt_self σ hσ.nonneg,
        ← Matrix.mul_assoc]
    have hpt := congrFun (congrFun hprod k) k'
    simp only [Matrix.mul_apply, conjTranspose_apply] at hpt
    refine (Finset.sum_congr rfl fun x _ => ?_).trans hpt
    congr 1
  obtain ⟨U, hU, hUeq⟩ := exists_localUnitary_inner_re_eq_rootFidelity ψρ ψσ
  let W : Matrix (α × ι) (α × ι) ℂ := (1 : Matrix α α ℂ) ⊗ₖ U
  have hW : W ∈ unitaryGroup (α × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hU' : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    simp only [W, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      hU', one_kronecker_one]
  have hinner_eq :
      inner ℂ (WithLp.toLp 2 (((1 : Matrix κ κ ℂ) ⊗ₖ W) *ᵥ φρ.ofLp)) φσ =
        inner ℂ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψρ.ofLp)) ψσ := by
    rw [inner_eq_trace_coefficients, inner_eq_trace_coefficients,
      coefficients_one_kronecker, coefficients_one_kronecker, hcoeff_ρ, hcoeff_σ]
    calc ((coefficients φρ * Wᵀ)ᴴ * coefficients φσ).trace
        = ∑ a : α, ∑ j : ι, ∑ k : κ,
            star ((coefficients φρ * Wᵀ) k (a, j)) * coefficients φσ k (a, j) := by
          simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
            Fintype.sum_prod_type]
      _ = ∑ a : α, (((Φ.kraus a * CFC.sqrt ρ) * Uᵀ)ᴴ * (Φ.kraus a * CFC.sqrt σ)).trace := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          congr 2
          simp only [W, Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply,
            kroneckerMap_apply, Matrix.one_apply, coefficients, φρ]
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm ha']
          · simp
      _ = ∑ a : α, ((Uᵀ)ᴴ * (CFC.sqrt ρ)ᴴ * ((Φ.kraus a)ᴴ * Φ.kraus a) * CFC.sqrt σ).trace := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = ((Uᵀ)ᴴ * (CFC.sqrt ρ)ᴴ * (∑ a : α, (Φ.kraus a)ᴴ * Φ.kraus a) * CFC.sqrt σ).trace := by
          rw [← trace_sum, Matrix.mul_sum, Finset.sum_mul]
      _ = ((CFC.sqrt ρ * Uᵀ)ᴴ * CFC.sqrt σ).trace := by
          rw [Φ.trace_preserving, Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc]
  have hle := inner_localUnitary_re_le_rootFidelity φρ φσ W hW
  rw [hφρ_pure, hφσ_pure, hinner_eq, hUeq, hρ_pure, hσ_pure] at hle
  exact hle

/-- Data processing for fidelity under `partialTraceRight`. -/
theorem rootFidelity_le_partialTraceRight [DecidableEq κ] {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (partialTraceRight ρ) (partialTraceRight σ) := by
  simpa only [QuantumChannel.partialTraceRightChannel_apply] using
    rootFidelity_le_apply (QuantumChannel.partialTraceRightChannel ι κ) hρ hσ

/-- Data processing for fidelity under `partialTraceLeft`. -/
theorem rootFidelity_le_partialTraceLeft [DecidableEq κ] {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (partialTraceLeft ρ) (partialTraceLeft σ) := by
  let e := Equiv.prodComm ι κ
  let ρ' := Matrix.reindex e e ρ
  let σ' := Matrix.reindex e e σ
  have hρ' : ρ'.PosSemidef := hρ.submatrix _
  have hσ' : σ'.PosSemidef := hσ.submatrix _
  have hF_eq : rootFidelity ρ' σ' = rootFidelity ρ σ := by
    let U : Matrix (κ × ι) (ι × κ) ℂ := Matrix.of fun p q => if e.symm p = q then 1 else 0
    have hU : Uᴴ * U = 1 := by
      ext q₁ q₂
      simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e q₁)]
      · simp
      · intro p _ hp
        have : e.symm p ≠ q₁ := fun h => hp (by rw [← h, Equiv.apply_symm_apply])
        simp [this]
      · simp
    have hconj : ∀ M : Matrix (ι × κ) (ι × κ) ℂ, U * M * Uᴴ = Matrix.reindex e e M := by
      intro M
      ext p₁ p₂
      simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, reindex_apply, submatrix_apply]
      rw [Finset.sum_eq_single (e.symm p₂)]
      · rw [Finset.sum_eq_single (e.symm p₁)]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · simp
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    have hsqrt_conj : ∀ {M : Matrix (ι × κ) (ι × κ) ℂ}, M.PosSemidef →
        CFC.sqrt (Matrix.reindex e e M) = U * CFC.sqrt M * Uᴴ := by
      intro M hM
      have hpos : (U * CFC.sqrt M * Uᴴ).PosSemidef :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).mul_mul_conjTranspose_same U
      have hsq : (U * CFC.sqrt M * Uᴴ) * (U * CFC.sqrt M * Uᴴ) = Matrix.reindex e e M := by
        calc (U * CFC.sqrt M * Uᴴ) * (U * CFC.sqrt M * Uᴴ)
            = U * CFC.sqrt M * (Uᴴ * U) * CFC.sqrt M * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (CFC.sqrt M * CFC.sqrt M) * Uᴴ := by
              rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * M * Uᴴ := by rw [CFC.sqrt_mul_sqrt_self M hM.nonneg]
          _ = Matrix.reindex e e M := hconj M
      have h := CFC.sqrt_mul_self (U * CFC.sqrt M * Uᴴ) hpos.nonneg
      rwa [hsq] at h
    unfold rootFidelity
    rw [hsqrt_conj hρ, hsqrt_conj hσ]
    have hmul : (U * CFC.sqrt ρ * Uᴴ) * (U * CFC.sqrt σ * Uᴴ) =
        U * (CFC.sqrt ρ * CFC.sqrt σ) * Uᴴ := by
      calc (U * CFC.sqrt ρ * Uᴴ) * (U * CFC.sqrt σ * Uᴴ)
          = U * CFC.sqrt ρ * (Uᴴ * U) * CFC.sqrt σ * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (CFC.sqrt ρ * CFC.sqrt σ) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.traceNorm_isometry_conj hU]
  have htr_ρ : partialTraceRight ρ' = partialTraceLeft ρ := by
    ext k k'; simp [ρ', partialTraceRight_apply, partialTraceLeft_apply, e]
  have htr_σ : partialTraceRight σ' = partialTraceLeft σ := by
    ext k k'; simp [σ', partialTraceRight_apply, partialTraceLeft_apply, e]
  rw [← hF_eq, ← htr_ρ, ← htr_σ]
  exact rootFidelity_le_partialTraceRight hρ' hσ'

/-- Kadison–Schwarz inequality for the adjoint of any `QuantumChannel`:
`Φ*(Y)ᴴ * Φ*(Y) ≤ Φ*(Yᴴ * Y)`. -/
theorem kadison_schwarz_adjoint (Φ : QuantumChannel ι κ α) (Y : Matrix κ κ ℂ) :
    (Φ.adjoint Y)ᴴ * Φ.adjoint Y ≤ Φ.adjoint (Yᴴ * Y) := by
  classical
  let V := Φ.stinespring
  have hVV : V * Vᴴ ≤ 1 := by
    have hP : (1 - V * Vᴴ).PosSemidef := by
      have hidem : (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
        have hself : (V * Vᴴ)ᴴ = V * Vᴴ := by simp [conjTranspose_mul]
        rw [conjTranspose_sub, conjTranspose_one, hself, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc V Vᴴ, ← Matrix.mul_assoc Vᴴ V,
          Φ.stinespring_isometry, Matrix.one_mul]
        abel
      rw [← hidem]
      exact posSemidef_conjTranspose_mul_self _
    exact sub_nonneg.mp hP.nonneg
  have hdiff_pos : ((1 - V * Vᴴ) : Matrix (κ × α) (κ × α) ℂ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hVV)
  have hconj : (((Y ⊗ₖ (1 : Matrix α α ℂ)) * V)ᴴ * (1 - V * Vᴴ) *
      ((Y ⊗ₖ (1 : Matrix α α ℂ)) * V)).PosSemidef :=
    hdiff_pos.conjTranspose_mul_mul_same _
  have heq : ((Y ⊗ₖ (1 : Matrix α α ℂ)) * V)ᴴ * (1 - V * Vᴴ) * ((Y ⊗ₖ (1 : Matrix α α ℂ)) * V) =
      Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y := by
    have h1 : Φ.adjoint (Yᴴ * Y) =
        Vᴴ * ((Yᴴ * Y) ⊗ₖ (1 : Matrix α α ℂ)) * V := (Φ.stinespring_adjoint (Yᴴ * Y)).symm
    have h2 : Φ.adjoint Y = Vᴴ * (Y ⊗ₖ (1 : Matrix α α ℂ)) * V := (Φ.stinespring_adjoint Y).symm
    have h2h : (Φ.adjoint Y)ᴴ = Vᴴ * (Yᴴ ⊗ₖ (1 : Matrix α α ℂ)) * V := by
      rw [h2, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
    rw [h1, h2h, h2, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    have hkr : (Yᴴ ⊗ₖ (1 : Matrix α α ℂ)) * (Y ⊗ₖ (1 : Matrix α α ℂ)) =
        (Yᴴ * Y) ⊗ₖ (1 : Matrix α α ℂ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Yᴴ ⊗ₖ (1 : Matrix α α ℂ)) (Y ⊗ₖ (1 : Matrix α α ℂ)), hkr]
  rw [heq] at hconj
  exact sub_nonneg.mp hconj.nonneg

/-- Symmetric Kadison–Schwarz inequality: `Φ*(Y) * Φ*(Y)ᴴ ≤ Φ*(Y * Yᴴ)`. -/
theorem kadison_schwarz_adjoint_right (Φ : QuantumChannel ι κ α) (Y : Matrix κ κ ℂ) :
    Φ.adjoint Y * (Φ.adjoint Y)ᴴ ≤ Φ.adjoint (Y * Yᴴ) := by
  have h := kadison_schwarz_adjoint Φ Yᴴ
  rw [Φ.adjoint_conjTranspose, conjTranspose_conjTranspose] at h
  simpa only [Φ.adjoint_conjTranspose] using h

/-- Quantum channels preserve support inclusion `SupportLE`. -/
theorem supportLE_apply (Φ : QuantumChannel ι κ α) {ρ σ : Matrix ι ι ℂ}
    (h : SupportLE ρ σ) (hσ : σ.PosSemidef) :
    SupportLE (Φ.apply ρ) (Φ.apply σ) := by
  classical
  intro v hv
  have hv_sum : ∑ a : α, star v ⬝ᵥ (Φ.kraus a * σ * (Φ.kraus a)ᴴ) *ᵥ v = 0 := by
    have h0 : star v ⬝ᵥ (Φ.apply σ) *ᵥ v = 0 := by rw [hv, dotProduct_zero]
    rw [Φ.apply_eq_sum] at h0
    simpa [Matrix.sum_mulVec, dotProduct_sum] using h0
  have hterm_zero : ∀ a : α, (Φ.kraus a)ᴴ *ᵥ v ∈ LinearMap.ker σ.mulVecLin := by
    intro a
    have hnn : ∀ b ∈ Finset.univ,
        (0 : ℂ) ≤ star v ⬝ᵥ (Φ.kraus b * σ * (Φ.kraus b)ᴴ) *ᵥ v := fun b _ =>
      (hσ.mul_mul_conjTranspose_same (Φ.kraus b)).dotProduct_mulVec_nonneg v
    have ha0 : star v ⬝ᵥ (Φ.kraus a * σ * (Φ.kraus a)ᴴ) *ᵥ v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hv_sum a (Finset.mem_univ a)
    have hquad : star ((Φ.kraus a)ᴴ *ᵥ v) ⬝ᵥ σ *ᵥ ((Φ.kraus a)ᴴ *ᵥ v) = 0 := by
      have hrew : star ((Φ.kraus a)ᴴ *ᵥ v) ⬝ᵥ σ *ᵥ ((Φ.kraus a)ᴴ *ᵥ v) =
          star v ⬝ᵥ (Φ.kraus a * σ * (Φ.kraus a)ᴴ) *ᵥ v := by
        rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact hrew.trans ha0
    exact (hσ.dotProduct_mulVec_zero_iff).mp hquad
  change (Φ.apply ρ) *ᵥ v = 0
  rw [Φ.apply_eq_sum, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h ((Φ.kraus a)ᴴ *ᵥ v) (hterm_zero a),
    Matrix.mulVec_zero]

/-- Monotonicity of the quadratic resolvent objective under `Y ↦ Φ*(Y)`. -/
theorem resolvent_objective_le_adjoint (Φ : QuantumChannel ι κ α) {t : ℝ} (ht : 0 < t)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (Y : Matrix κ κ ℂ) :
    2 * (Yᴴ * Φ.apply ρ).trace.re - (Yᴴ * (Φ.apply σ * Y + t • (Y * Φ.apply ρ))).trace.re ≤
      2 * ((Φ.adjoint Y)ᴴ * ρ).trace.re -
        ((Φ.adjoint Y)ᴴ * (σ * Φ.adjoint Y + t • (Φ.adjoint Y * ρ))).trace.re := by
  have hlin : ((Φ.adjoint Y)ᴴ * ρ).trace = (Yᴴ * Φ.apply ρ).trace := by
    rw [Φ.adjoint_conjTranspose, trace_mul_comm, ← Φ.trace_apply_mul, trace_mul_comm]
  have hks1 : ((Φ.adjoint Y)ᴴ * (σ * Φ.adjoint Y)).trace.re ≤
      (Yᴴ * (Φ.apply σ * Y)).trace.re := by
    have hdiff : (Φ.adjoint (Y * Yᴴ) - Φ.adjoint Y * (Φ.adjoint Y)ᴴ).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (kadison_schwarz_adjoint_right Φ Y))
    have hnn := (Complex.nonneg_iff.mp (hσ.trace_mul_nonneg hdiff)).1
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hnn
    have heq1 : (σ * Φ.adjoint (Y * Yᴴ)).trace = (Yᴴ * (Φ.apply σ * Y)).trace := by
      rw [← Φ.trace_apply_mul, ← Matrix.mul_assoc, trace_mul_comm (Φ.apply σ * Y) Yᴴ]
    have heq2 : (σ * (Φ.adjoint Y * (Φ.adjoint Y)ᴴ)).trace =
        ((Φ.adjoint Y)ᴴ * (σ * Φ.adjoint Y)).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm _ (Φ.adjoint Y)ᴴ]
    rw [heq1, heq2] at hnn
    linarith
  have hks2 : ((Φ.adjoint Y)ᴴ * (Φ.adjoint Y * ρ)).trace.re ≤
      (Yᴴ * (Y * Φ.apply ρ)).trace.re := by
    have hdiff : (Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (kadison_schwarz_adjoint Φ Y))
    have hnn := (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg hdiff)).1
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hnn
    have heq1 : (ρ * Φ.adjoint (Yᴴ * Y)).trace = (Yᴴ * (Y * Φ.apply ρ)).trace := by
      rw [← Φ.trace_apply_mul, trace_mul_comm, Matrix.mul_assoc]
    have heq2 : (ρ * ((Φ.adjoint Y)ᴴ * Φ.adjoint Y)).trace =
        ((Φ.adjoint Y)ᴴ * (Φ.adjoint Y * ρ)).trace := by
      rw [trace_mul_comm, Matrix.mul_assoc]
    rw [heq1, heq2] at hnn
    linarith
  have hre_smul : ∀ (r : ℝ) (M : Matrix ι ι ℂ), (r • M).trace.re = r * M.trace.re := fun r M => by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have hre_smul' : ∀ (r : ℝ) (M : Matrix κ κ ℂ), (r • M).trace.re = r * M.trace.re := fun r M => by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [hlin]
  simp only [Matrix.mul_add, trace_add, Complex.add_re, Matrix.mul_smul, hre_smul, hre_smul']
  nlinarith

/-- Data processing of the resolvent kernel under any `QuantumChannel`. -/
private theorem relativeEntropyResolvent_apply_le [DecidableEq κ] (Φ : QuantumChannel ι κ α)
    {t : ℝ} (ht : 0 < t) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropyResolvent t (Φ.apply ρ) (Φ.apply σ) ≤ relativeEntropyResolvent t ρ σ := by
  obtain ⟨hmem, _⟩ :=
    relativeEntropyResolvent_isGreatest ht (Φ.posSemidef_apply hρ) (Φ.posSemidef_apply hσ)
  rcases hmem with ⟨Y, hY⟩
  rw [← hY]
  exact (resolvent_objective_le_adjoint Φ ht hρ hσ Y).trans
    ((relativeEntropyResolvent_isGreatest ht hρ hσ).2 ⟨Φ.adjoint Y, rfl⟩)

/-- Data processing inequality for Umegaki relative entropy under any `QuantumChannel`:
`S(Φ(ρ) ‖ Φ(σ)) ≤ S(ρ ‖ σ)`. -/
theorem relativeEntropy_apply_le [DecidableEq κ] (Φ : QuantumChannel ι κ α) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (Φ.apply ρ) (Φ.apply σ) ≤ relativeEntropy ρ σ :=
  relativeEntropy_le_of_resolvent_le (Φ.posSemidef_apply hρ) (Φ.posSemidef_apply hσ) hρ hσ
    (by rw [Φ.trace_apply]) (fun hs => supportLE_apply Φ hs hσ)
    (fun _ ht => relativeEntropyResolvent_apply_le Φ ht hρ hσ)

end DataProcessing

/-! ### Lemma 2.6: The tripartite Petz map is a quantum channel -/

section Lemma26

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Partial trace over the right subsystem preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceRight {ι κ : Type*} [Finite ι] [Fintype κ]
    {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  rw [← QuantumChannel.partialTraceRightChannel_apply]
  exact (QuantumChannel.partialTraceRightChannel ι κ).posSemidef_apply hM

/-- The `c`-th Kraus operator `M_c : Matrix (B × C) B ℂ` of the tripartite Petz recovery map
`N_{B → BC}(X) = ρ_{BC}^{1/2} (ρ_B^{-1/2} X ρ_B^{-1/2} ⊗ I_C) ρ_{BC}^{1/2}`. -/
noncomputable def tripartitePetzKraus (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ)
    (c : C) : Matrix (B × C) B ℂ :=
  Matrix.of fun bc b => ∑ b' : B, CFC.sqrt ρBC bc (b', c) * matrixInvSqrt ρB b' b

/-- Operator-sum decomposition of `tripartitePetzMap` in terms of `tripartitePetzKraus`. -/
theorem tripartitePetzMap_eq_sum_kraus (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ)
    (X : Matrix B B ℂ) :
    tripartitePetzMap ρBC ρB X =
      ∑ c : C, tripartitePetzKraus ρBC ρB c * X * (tripartitePetzKraus ρBC ρB c)ᴴ := by
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  have hBi : (matrixInvSqrt ρB)ᴴ = matrixInvSqrt ρB := (isHermitian_matrixInvSqrt ρB).eq
  rw [tripartitePetzMap_eq]
  ext bc₁ bc₂
  have hBC_sym : ∀ p q, star (CFC.sqrt ρBC p q) = CFC.sqrt ρBC q p := fun p q => by
    simpa [conjTranspose_apply] using congrFun (congrFun hBCs q) p
  have hBi_sym : ∀ b₁ b₂, star (matrixInvSqrt ρB b₁ b₂) = matrixInvSqrt ρB b₂ b₁ := fun b₁ b₂ => by
    simpa [conjTranspose_apply] using congrFun (congrFun hBi b₂) b₁
  simp only [tripartitePetzKraus, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  calc ∑ b₂ : B, ∑ c₂ : C,
          (∑ b₁ : B, ∑ c₁ : C,
            CFC.sqrt ρBC bc₁ (b₁, c₁) *
              ((∑ b'' : B, (∑ b' : B, matrixInvSqrt ρB b₁ b' * X b' b'') *
                matrixInvSqrt ρB b'' b₂) * if c₁ = c₂ then 1 else 0)) *
          CFC.sqrt ρBC (b₂, c₂) bc₂
      = ∑ c : C, ∑ b₂ : B,
          (∑ b₁ : B, CFC.sqrt ρBC bc₁ (b₁, c) *
            (∑ b'' : B, (∑ b' : B, matrixInvSqrt ρB b₁ b' * X b' b'') *
              matrixInvSqrt ρB b'' b₂)) * CFC.sqrt ρBC (b₂, c) bc₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b₂ _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro c₁ _ hc₁; simp only [hc₁, ↓reduceIte, mul_zero]
        · simp
    _ = ∑ c : C, ∑ b'' : B,
          (∑ b' : B, (∑ b₁ : B, CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b') * X b' b'') *
            star (∑ b₂ : B, CFC.sqrt ρBC bc₂ (b₂, c) * matrixInvSqrt ρB b₂ b'') := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp_rw [star_sum, star_mul, hBC_sym, hBi_sym]
        have hexpL : ∀ b₂ : B,
            (∑ b₁ : B, CFC.sqrt ρBC bc₁ (b₁, c) *
              (∑ b'' : B, (∑ b' : B, matrixInvSqrt ρB b₁ b' * X b' b'') *
                matrixInvSqrt ρB b'' b₂)) * CFC.sqrt ρBC (b₂, c) bc₂ =
            ∑ b₁ : B, ∑ b'' : B, ∑ b' : B,
              CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b' * X b' b'' *
                matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂ := by
          intro b₂
          simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b'' _ =>
            Finset.sum_congr rfl fun b' _ => by ring
        have hexpR : ∀ b'' : B,
            (∑ b' : B, (∑ b₁ : B, CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b') * X b' b'') *
              (∑ b₂ : B, matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂) =
            ∑ b' : B, ∑ b₁ : B, ∑ b₂ : B,
              CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b' * X b' b'' *
                matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂ := by
          intro b''
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun b₂ _ => by ring
        simp_rw [hexpL, hexpR]
        calc ∑ b₂ : B, ∑ b₁ : B, ∑ b'' : B, ∑ b' : B,
                CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b' * X b' b'' *
                  matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂
            = ∑ b₁ : B, ∑ b₂ : B, ∑ b'' : B, ∑ b' : B,
                CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b' * X b' b'' *
                  matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂ := Finset.sum_comm
          _ = ∑ b₁ : B, ∑ b'' : B, ∑ b₂ : B, ∑ b' : B,
                CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b' * X b' b'' *
                  matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b'' : B, ∑ b₁ : B, ∑ b₂ : B, ∑ b' : B,
                CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b' * X b' b'' *
                  matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂ := Finset.sum_comm
          _ = ∑ b'' : B, ∑ b₁ : B, ∑ b' : B, ∑ b₂ : B,
                CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b' * X b' b'' *
                  matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b'' : B, ∑ b' : B, ∑ b₁ : B, ∑ b₂ : B,
                CFC.sqrt ρBC bc₁ (b₁, c) * matrixInvSqrt ρB b₁ b' * X b' b'' *
                  matrixInvSqrt ρB b'' b₂ * CFC.sqrt ρBC (b₂, c) bc₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Kraus completeness identity for the tripartite Petz map:
`∑ c, M_cᴴ * M_c = P_{supp(ρ_B)}` whenever `ρ_B = Tr_C(ρ_{BC})`. -/
theorem sum_conjTranspose_tripartitePetzKraus {ρBC : Matrix (B × C) (B × C) ℂ}
    (hρBC : ρBC.PosSemidef) :
    ∑ c : C, (tripartitePetzKraus ρBC (partialTraceRight ρBC) c)ᴴ *
        tripartitePetzKraus ρBC (partialTraceRight ρBC) c =
      supportProj (partialTraceRight ρBC) := by
  have hρB : (partialTraceRight ρBC).PosSemidef := posSemidef_partialTraceRight hρBC
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  have hBi : (matrixInvSqrt (partialTraceRight ρBC))ᴴ =
      matrixInvSqrt (partialTraceRight ρBC) := (isHermitian_matrixInvSqrt _).eq
  rw [← matrixInvSqrt_mul_self_mul_matrixInvSqrt hρB]
  ext b₁ b₂
  have hBC_sym : ∀ p q, star (CFC.sqrt ρBC p q) = CFC.sqrt ρBC q p := fun p q => by
    simpa [conjTranspose_apply] using congrFun (congrFun hBCs q) p
  have hBi_sym : ∀ x y, star (matrixInvSqrt (partialTraceRight ρBC) x y) =
      matrixInvSqrt (partialTraceRight ρBC) y x := fun x y => by
    simpa [conjTranspose_apply] using congrFun (congrFun hBi y) x
  have hsq : ∀ p q, ∑ r : B × C, CFC.sqrt ρBC p r * CFC.sqrt ρBC r q = ρBC p q := fun p q => by
    simpa [Matrix.mul_apply] using congrFun (congrFun (CFC.sqrt_mul_sqrt_self ρBC hρBC.nonneg) p) q
  simp only [tripartitePetzKraus, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, partialTraceRight_apply]
  have hstar_term : ∀ (c : C) (r : B × C),
      star (∑ b' : B, CFC.sqrt ρBC r (b', c) * matrixInvSqrt (partialTraceRight ρBC) b' b₁) =
        ∑ b' : B, CFC.sqrt ρBC (b', c) r * matrixInvSqrt (partialTraceRight ρBC) b₁ b' := by
    intro c r
    rw [star_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [star_mul, hBC_sym, hBi_sym, mul_comm]
  simp_rw [hstar_term]
  calc ∑ c : C, ∑ r : B × C,
          (∑ b' : B, CFC.sqrt ρBC (b', c) r * matrixInvSqrt (partialTraceRight ρBC) b₁ b') *
            (∑ b'' : B, CFC.sqrt ρBC r (b'', c) * matrixInvSqrt (partialTraceRight ρBC) b'' b₂)
      = ∑ c : C, ∑ b' : B, ∑ b'' : B,
          matrixInvSqrt (partialTraceRight ρBC) b₁ b' *
            (∑ r : B × C, CFC.sqrt ρBC (b', c) r * CFC.sqrt ρBC r (b'', c)) *
            matrixInvSqrt (partialTraceRight ρBC) b'' b₂ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hexp : ∀ r : B × C,
            (∑ b' : B, CFC.sqrt ρBC (b', c) r * matrixInvSqrt (partialTraceRight ρBC) b₁ b') *
              (∑ b'' : B, CFC.sqrt ρBC r (b'', c) * matrixInvSqrt (partialTraceRight ρBC) b'' b₂) =
            ∑ b' : B, ∑ b'' : B,
              matrixInvSqrt (partialTraceRight ρBC) b₁ b' *
                (CFC.sqrt ρBC (b', c) r * CFC.sqrt ρBC r (b'', c)) *
                matrixInvSqrt (partialTraceRight ρBC) b'' b₂ := by
          intro r
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b'' _ => by ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b'' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ b'' : B, (∑ b' : B, matrixInvSqrt (partialTraceRight ρBC) b₁ b' *
          ∑ c : C, ρBC (b', c) (b'', c)) * matrixInvSqrt (partialTraceRight ρBC) b'' b₂ := by
        simp_rw [hsq]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b'' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- **Lemma 2.6** (`main.tex` L545–558): When `ρ_B = Tr_C(ρ_{BC})` is positive definite, the
tripartite Petz map `N_{B → BC}` is a trace-preserving `QuantumChannel B (B × C) C`. -/
noncomputable def tripartitePetzChannel {ρBC : Matrix (B × C) (B × C) ℂ}
    (hρBC : ρBC.PosSemidef) (hρB : (partialTraceRight ρBC).PosDef) :
    QuantumChannel B (B × C) C where
  kraus := tripartitePetzKraus ρBC (partialTraceRight ρBC)
  trace_preserving := by
    rw [sum_conjTranspose_tripartitePetzKraus hρBC, supportProj_eq_one_of_posDef hρB]

/-- Applying `tripartitePetzChannel` equals `tripartitePetzMap`. -/
@[simp] theorem tripartitePetzChannel_apply {ρBC : Matrix (B × C) (B × C) ℂ}
    (hρBC : ρBC.PosSemidef) (hρB : (partialTraceRight ρBC).PosDef) (X : Matrix B B ℂ) :
    (tripartitePetzChannel hρBC hρB).apply X = tripartitePetzMap ρBC (partialTraceRight ρBC) X := by
  rw [QuantumChannel.apply_eq_sum, tripartitePetzMap_eq_sum_kraus]
  rfl

/-- For any positive semidefinite `ρ_{BC}` (even with singular `ρ_B = Tr_C(ρ_{BC})`), the
tripartite Petz map is trace-preserving on the support of `ρ_B`:
`Tr(N_{B → BC}(X)) = Tr(P_{supp(ρ_B)} X)`. -/
theorem trace_tripartitePetzMap {ρBC : Matrix (B × C) (B × C) ℂ} (hρBC : ρBC.PosSemidef)
    (X : Matrix B B ℂ) :
    (tripartitePetzMap ρBC (partialTraceRight ρBC) X).trace =
      (supportProj (partialTraceRight ρBC) * X).trace := by
  rw [tripartitePetzMap_eq_sum_kraus, trace_sum]
  calc ∑ c : C, (tripartitePetzKraus ρBC (partialTraceRight ρBC) c * X *
          (tripartitePetzKraus ρBC (partialTraceRight ρBC) c)ᴴ).trace
      = ∑ c : C, ((tripartitePetzKraus ρBC (partialTraceRight ρBC) c)ᴴ *
          tripartitePetzKraus ρBC (partialTraceRight ρBC) c * X).trace := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [trace_mul_comm _ (tripartitePetzKraus ρBC _ c)ᴴ, Matrix.mul_assoc]
    _ = ((∑ c : C, (tripartitePetzKraus ρBC (partialTraceRight ρBC) c)ᴴ *
          tripartitePetzKraus ρBC (partialTraceRight ρBC) c) * X).trace := by
        rw [← trace_sum, Finset.sum_mul]
    _ = (supportProj (partialTraceRight ρBC) * X).trace := by
        rw [sum_conjTranspose_tripartitePetzKraus hρBC]

/-- `petzTripartiteState` is always positive semidefinite when `ρAB` is positive semidefinite. -/
theorem posSemidef_petzTripartiteState {ρAB : Matrix (A × B) (A × B) ℂ}
    {ρBC : Matrix (B × C) (B × C) ℂ} {ρB : Matrix B B ℂ} (hAB : ρAB.PosSemidef) :
    (petzTripartiteState ρAB ρBC ρB).PosSemidef := by
  rw [← petzTripartiteFactor_mul_conjTranspose hAB]
  simpa only [conjTranspose_conjTranspose] using
    posSemidef_conjTranspose_mul_self (petzTripartiteFactor ρAB ρBC ρB)ᴴ

/-- For any tripartite density matrix `ρ`, its Petz recovery state `petzRecoveryState ρ` is a
density matrix (even when `marginalB ρ` is singular!). -/
theorem isDensityMatrix_petzRecoveryState {ρ : Matrix (A × B × C) (A × B × C) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (petzRecoveryState ρ) := by
  have hAB : IsDensityMatrix (partialTraceC ρ) := isDensityMatrix_partialTraceC hρ
  have hBC : IsDensityMatrix (partialTraceA ρ) := isDensityMatrix_partialTraceA hρ
  have hB : IsDensityMatrix (marginalB ρ) := isDensityMatrix_marginalB hρ
  refine ⟨by rw [petzRecoveryState_eq]; exact posSemidef_petzTripartiteState hAB.posSemidef, ?_⟩
  rw [petzRecoveryState_eq, petzTripartiteState_eq]
  have hpt : partialTraceLeft (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt (marginalB ρ)) *
      partialTraceC ρ * ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt (marginalB ρ))) =
      matrixInvSqrt (marginalB ρ) * partialTraceLeft (partialTraceC ρ) *
        matrixInvSqrt (marginalB ρ) := by
    ext b b'
    simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    calc ∑ a : A, ∑ a₁ : A, ∑ b₁ : B,
            (∑ a₂ : A, ∑ b₂ : B,
              (if a = a₂ then 1 else 0) * matrixInvSqrt (marginalB ρ) b b₂ *
                partialTraceC ρ (a₂, b₂) (a₁, b₁)) *
            ((if a₁ = a then 1 else 0) * matrixInvSqrt (marginalB ρ) b₁ b')
        = ∑ a : A, ∑ b₁ : B,
            (∑ b₂ : B, matrixInvSqrt (marginalB ρ) b b₂ * partialTraceC ρ (a, b₂) (a, b₁)) *
              matrixInvSqrt (marginalB ρ) b₁ b' := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [ite_true, one_mul]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            congr 1
            rw [Finset.sum_eq_single a]
            · simp
            · intro a₂ _ ha₂
              exact Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm ha₂]
            · simp
          · intro a₁ _ ha₁
            exact Finset.sum_eq_zero fun b₁ _ => by simp only [ha₁, ↓reduceIte, zero_mul, mul_zero]
          · simp
      _ = ∑ b₁ : B, (∑ b₂ : B, matrixInvSqrt (marginalB ρ) b b₂ *
            ∑ a : A, partialTraceC ρ (a, b₂) (a, b₁)) *
            matrixInvSqrt (marginalB ρ) b₁ b' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.mul_sum]
  calc Matrix.trace (liftBC (CFC.sqrt (partialTraceA ρ)) * liftB (matrixInvSqrt (marginalB ρ)) *
          liftAB (partialTraceC ρ) * liftB (matrixInvSqrt (marginalB ρ)) *
          liftBC (CFC.sqrt (partialTraceA ρ)))
      = Matrix.trace (liftBC (partialTraceA ρ) *
          (liftB (matrixInvSqrt (marginalB ρ)) * liftAB (partialTraceC ρ) *
            liftB (matrixInvSqrt (marginalB ρ)))) := by
        rw [trace_mul_comm _ (liftBC (CFC.sqrt (partialTraceA ρ)))]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (liftBC (CFC.sqrt (partialTraceA ρ)))
            (liftBC (CFC.sqrt (partialTraceA ρ))),
          ← liftBC_mul, CFC.sqrt_mul_sqrt_self _ hBC.posSemidef.nonneg]
        congr 2
        exact (Matrix.mul_assoc (liftB (A := A) (C := C) (matrixInvSqrt (marginalB ρ)))
          (liftAB (partialTraceC ρ)) (liftB (A := A) (C := C) (matrixInvSqrt (marginalB ρ)))).symm
    _ = Matrix.trace (liftBC (partialTraceA ρ) *
          liftAB (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt (marginalB ρ)) * partialTraceC ρ *
            ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt (marginalB ρ)))) := by
        rw [liftB_eq_liftAB (C := C), ← liftAB_mul, ← liftAB_mul]
    _ = Matrix.trace (marginalB ρ *
          partialTraceLeft (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt (marginalB ρ)) *
            partialTraceC ρ * ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt (marginalB ρ)))) := by
        rw [trace_liftBC_mul_liftAB, ← marginalB_eq]
    _ = Matrix.trace (marginalB ρ * (matrixInvSqrt (marginalB ρ) * marginalB ρ *
          matrixInvSqrt (marginalB ρ))) := by
        rw [hpt, ← marginalB_eq_partialTraceLeft_partialTraceC]
    _ = Matrix.trace (marginalB ρ * supportProj (marginalB ρ)) := by
        rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hB.posSemidef]
    _ = (marginalB ρ).trace := by rw [self_mul_supportProj_eq hB.posSemidef]
    _ = 1 := hB.trace_eq_one

/-- `petzTripartiteState X ρBC ρB` equals the operator-sum action of `id_A ⊗ N_{B → BC}` on `X`. -/
theorem petzTripartiteState_eq_tensorChannel (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    petzTripartiteState X ρBC ρB =
      ∑ c : C, ((1 : Matrix A A ℂ) ⊗ₖ tripartitePetzKraus ρBC ρB c) * X *
        ((1 : Matrix A A ℂ) ⊗ₖ tripartitePetzKraus ρBC ρB c)ᴴ := by
  have hinner :
      liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB X * liftB (matrixInvSqrt ρB) =
        liftAB (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * X *
          ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB)) := by
    rw [liftB_eq_liftAB, ← liftAB_mul, ← liftAB_mul]
  let Y : Matrix (A × B) (A × B) ℂ :=
    ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * X * ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB)
  have hYentry : ∀ a₁ a₂ b₁ b₂,
      Y (a₁, b₁) (a₂, b₂) =
        (matrixInvSqrt ρB * (Matrix.of fun b b' => X (a₁, b) (a₂, b')) *
          matrixInvSqrt ρB) b₁ b₂ := by
    intro a₁ a₂ b₁ b₂
    simp only [Y, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      of_apply]
    rw [Finset.sum_eq_single a₂]
    · simp only [ite_true, one_mul]
      refine Finset.sum_congr rfl fun b'' _ => ?_
      congr 1
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
      · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
    · simp
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  have hLHS :
      petzTripartiteState X ρBC ρB (a₁, b₁, c₁) (a₂, b₂, c₂) =
        tripartitePetzMap ρBC ρB (Matrix.of fun b b' => X (a₁, b) (a₂, b')) (b₁, c₁) (b₂, c₂) := by
    have hrew : petzTripartiteState X ρBC ρB =
        liftBC (CFC.sqrt ρBC) * (liftAB Y * liftBC (CFC.sqrt ρBC)) := by
      rw [petzTripartiteState_eq, ← hinner]
      simp only [Matrix.mul_assoc]
    rw [hrew, tripartitePetzMap_eq]
    have hmul_entry : ∀ (P : Matrix (B × C) (B × C) ℂ) (Q : Matrix (A × B) (A × B) ℂ)
        (R : Matrix (B × C) (B × C) ℂ),
        (liftBC (A := A) P * (liftAB (C := C) Q * liftBC (A := A) R)) (a₁, b₁, c₁) (a₂, b₂, c₂) =
          ∑ bc' : B × C, (∑ bc : B × C, P (b₁, c₁) bc *
            (Q (a₁, bc.1) (a₂, bc'.1) * if bc.2 = bc'.2 then 1 else 0)) * R bc' (b₂, c₂) := by
      intro P Q R
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftBC_apply, liftAB_apply]
      rw [Finset.sum_eq_single a₁]
      · simp only [ite_true, one_mul]
        have hstep : ∀ b : B, ∀ c : C,
            ∑ a : A, ∑ b' : B, ∑ c' : C,
              (Q (a₁, b) (a, b') * if c = c' then 1 else 0) *
                ((if a = a₂ then 1 else 0) * R (b', c') (b₂, c₂)) =
            ∑ b' : B, ∑ c' : C,
              (Q (a₁, b) (a₂, b') * if c = c' then 1 else 0) * R (b', c') (b₂, c₂) := by
          intro b c
          rw [Finset.sum_eq_single a₂]
          · simp
          · intro a _ ha
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
          · simp
        simp_rw [hstep, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
        calc ∑ b : B, ∑ c : C, ∑ b' : B, ∑ c' : C,
                (P (b₁, c₁) (b, c) * Q (a₁, b) (a₂, b') * if c = c' then 1 else 0) *
                  R (b', c') (b₂, c₂)
            = ∑ b : B, ∑ b' : B, ∑ c : C, ∑ c' : C,
                (P (b₁, c₁) (b, c) * Q (a₁, b) (a₂, b') * if c = c' then 1 else 0) *
                  R (b', c') (b₂, c₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b' : B, ∑ b : B, ∑ c : C, ∑ c' : C,
                (P (b₁, c₁) (b, c) * Q (a₁, b) (a₂, b') * if c = c' then 1 else 0) *
                  R (b', c') (b₂, c₂) := Finset.sum_comm
          _ = ∑ b' : B, ∑ b : B, ∑ c' : C, ∑ c : C,
                (P (b₁, c₁) (b, c) * Q (a₁, b) (a₂, b') * if c = c' then 1 else 0) *
                  R (b', c') (b₂, c₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b' : B, ∑ c' : C, ∑ b : B, ∑ c : C,
                (P (b₁, c₁) (b, c) * Q (a₁, b) (a₂, b') * if c = c' then 1 else 0) *
                  R (b', c') (b₂, c₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · intro a _ ha
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
      · simp
    rw [hmul_entry]
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun bc' _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun bc _ => ?_
    rw [hYentry]
    simp only [Matrix.mul_apply]
  rw [hLHS, tripartitePetzMap_eq_sum_kraus]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, of_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single a₂]
  · simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
    · simp
  · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
  · simp

end Lemma26

end Papers.arxiv_2209_02240
