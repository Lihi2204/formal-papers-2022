module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
public import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumPinsker
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Quantum Information Tools for arXiv:2208.09178

This module establishes the quantum-information inequalities used throughout Takagi, Tajima, and Gu
(arXiv:2208.09178):

* Multi-copy tensor product preservation (`isDensityMatrix_tensorProdMatrix`), multiplicativity of
  fidelity (`fidelity_tensorProdMatrix`), and additivity of base-2 relative entropy
  (`relativeEntropyBits_tensorProdMatrix`).
* Data processing of trace distance, fidelity, purified distance, and base-2 relative entropy under
  CPTP `QuantumChannel` maps.
* Triangle inequality (`purifiedDistance_triangle`) and relative-entropy upper bound
  (`purifiedDistance_le_sqrt_relativeEntropyBits`) for purified distance, plus quantum Pinsker in
  bits (`traceDistance_le_sqrt_relativeEntropyBits`) and `log 2` bounds (`log_two_pos`).
* Exact maximally-mixed relative-entropy identity (`relativeEntropyReal_maximallyMixed`) and
  `M`-qubit bound `S_bits(ρ ‖ I / 2^M) ≤ M` (`relativeEntropyBitsReal_maximallyMixed_qubits_le`).
  (See `KatsubeAndContinuity.lean` and `ContinuityBounds.lean` for Appendix C and F bounds.)
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Helper Bounds on `Real.log 2` -/

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 : ℝ) < 2 * Real.log 2 := by
    have he : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp] at hlog
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow] at hlog
    simpa using hlog
  linarith

theorem log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hlog := Real.log_lt_log (by norm_num) h
  rwa [Real.log_exp] at hlog

/-! ### Reindexing and Tensor Product Preservation -/

private def finSuccPiEquiv (ι : Type*) (N : ℕ) :
    (Fin (N + 1) → ι) ≃ ι × (Fin N → ι) where
  toFun f := (f 0, fun k => f k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv p := by
    ext
    · simp
    · simp

private theorem reindex_tensorProdMatrix_succ {ι : Type*} {N : ℕ}
    (ρs : Fin (N + 1) → Matrix ι ι ℂ) :
    Matrix.reindex (finSuccPiEquiv ι N) (finSuccPiEquiv ι N) (tensorProdMatrix ρs) =
      ρs 0 ⊗ₖ tensorProdMatrix (fun k : Fin N => ρs k.succ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccPiEquiv,
    tensorProdMatrix_apply, Matrix.kroneckerMap_apply, Fin.prod_univ_succ]

private theorem tensorProdMatrix_fin0 {ι : Type*} (f : Fin 0 → Matrix ι ι ℂ) :
    tensorProdMatrix f = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
  ext x y
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  simp [tensorProdMatrix_apply]

theorem posSemidef_tensorProdMatrix {ι : Type*} [Finite ι] {N : ℕ}
    {ρs : Fin N → Matrix ι ι ℂ} (hρs : ∀ n, (ρs n).PosSemidef) :
    (tensorProdMatrix ρs).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  induction N with
  | zero =>
    rw [tensorProdMatrix_fin0]
    exact Matrix.PosSemidef.one
  | succ N ih =>
    have hkr : (ρs 0 ⊗ₖ tensorProdMatrix (fun k : Fin N => ρs k.succ)).PosSemidef :=
      (hρs 0).kronecker (ih fun k => hρs k.succ)
    have hre : Matrix.reindex (finSuccPiEquiv ι N) (finSuccPiEquiv ι N) (tensorProdMatrix ρs) =
        ρs 0 ⊗ₖ tensorProdMatrix (fun k : Fin N => ρs k.succ) :=
      reindex_tensorProdMatrix_succ ρs
    have hback : tensorProdMatrix ρs =
        Matrix.reindex (finSuccPiEquiv ι N).symm (finSuccPiEquiv ι N).symm
          (ρs 0 ⊗ₖ tensorProdMatrix (fun k : Fin N => ρs k.succ)) := by
      rw [← hre]
      ext x y
      simp [Matrix.reindex_apply]
    rw [hback]
    exact hkr.submatrix _

theorem posDef_tensorProdMatrix {ι : Type*} [Finite ι] {N : ℕ} {σs : Fin N → Matrix ι ι ℂ}
    (hσs : ∀ n, (σs n).PosDef) :
    (tensorProdMatrix σs).PosDef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  induction N with
  | zero =>
    rw [tensorProdMatrix_fin0]
    exact Matrix.PosDef.one
  | succ N ih =>
    have hkr : (σs 0 ⊗ₖ tensorProdMatrix (fun k : Fin N => σs k.succ)).PosDef :=
      (hσs 0).kronecker (ih fun k => hσs k.succ)
    have hre := reindex_tensorProdMatrix_succ σs
    have hback : tensorProdMatrix σs =
        (σs 0 ⊗ₖ tensorProdMatrix (fun k : Fin N => σs k.succ)).submatrix
          (finSuccPiEquiv ι N) (finSuccPiEquiv ι N) := by
      rw [← hre]
      ext x y
      simp [Matrix.reindex_apply]
    rw [hback]
    exact hkr.submatrix (finSuccPiEquiv ι N).injective

theorem trace_tensorProdMatrix {ι : Type*} [Fintype ι] {N : ℕ}
    (ρs : Fin N → Matrix ι ι ℂ) :
    (tensorProdMatrix ρs).trace = ∏ n : Fin N, (ρs n).trace := by
  classical
  induction N with
  | zero =>
    have h1 : tensorProdMatrix ρs = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp [tensorProdMatrix_apply]
    rw [h1, Matrix.trace_one, Fintype.card_unique]
    simp
  | succ N ih =>
    have hre := reindex_tensorProdMatrix_succ ρs
    have htr : (tensorProdMatrix ρs).trace =
        (Matrix.reindex (finSuccPiEquiv ι N) (finSuccPiEquiv ι N) (tensorProdMatrix ρs)).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (Equiv.sum_comp (finSuccPiEquiv ι N).symm fun x => tensorProdMatrix ρs x x).symm
    rw [htr, hre, Matrix.trace_kronecker, ih (fun k => ρs k.succ), Fin.prod_univ_succ]

theorem isDensityMatrix_tensorProdMatrix {ι : Type*} [Fintype ι] {N : ℕ}
    {ρs : Fin N → Matrix ι ι ℂ} (hρs : ∀ n, IsDensityMatrix (ρs n)) :
    IsDensityMatrix (tensorProdMatrix ρs) :=
  ⟨posSemidef_tensorProdMatrix fun n => (hρs n).posSemidef, by
    rw [trace_tensorProdMatrix]
    exact Finset.prod_eq_one fun n _ => (hρs n).trace_eq_one⟩

theorem isDensityMatrix_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) :=
  ⟨hρ.posSemidef.kronecker hσ.posSemidef, by
    rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]⟩

theorem QEMStrategy.isDensityMatrix_distortedState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (S : QEMStrategy ι N) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (S.distortedState ρ) :=
  isDensityMatrix_tensorProdMatrix fun n => (S.noise n).apply_isDensityMatrix hρ

/-! ### Fidelity and Purified Distance Properties -/

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem fidelity_le_one {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    fidelity ρ σ ≤ 1 := by
  rw [fidelity_eq_sq_rootFidelity]
  have h0 : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
  have h1 : rootFidelity ρ σ ≤ 1 := rootFidelity_le_one hρ hσ
  nlinarith

theorem rootFidelity_comm {ρ σ : Matrix ι ι ℂ} :
    rootFidelity ρ σ = rootFidelity σ ρ := by
  unfold rootFidelity
  have hA : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hB : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  rw [← Matrix.traceNorm_conjTranspose (CFC.sqrt ρ * CFC.sqrt σ), conjTranspose_mul, hA, hB]

theorem fidelity_comm {ρ σ : Matrix ι ι ℂ} :
    fidelity ρ σ = fidelity σ ρ := by
  simp [fidelity_eq_sq_rootFidelity, rootFidelity_comm]

theorem purifiedDistance_comm {ρ σ : Matrix ι ι ℂ} :
    purifiedDistance ρ σ = purifiedDistance σ ρ := by
  simp [purifiedDistance_eq_sqrt, fidelity_comm]

theorem purifiedDistance_le_one (ρ σ : Matrix ι ι ℂ) :
    purifiedDistance ρ σ ≤ 1 := by
  rw [purifiedDistance_eq_sqrt]
  have h := fidelity_nonneg ρ σ
  calc
    Real.sqrt (1 - fidelity ρ σ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

theorem rootFidelity_reindex (e : ι ≃ κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = rootFidelity ρ σ := by
  let U : Matrix κ ι ℂ := Matrix.of fun k i => if e i = k then 1 else 0
  have hU_conj : ∀ A : Matrix ι ι ℂ, U * A * Uᴴ = Matrix.reindex e e A := by
    intro A
    ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm l)]
    · rw [Finset.sum_eq_single (e.symm k)]
      · simp
      · intro i _ hi
        have hne : e i ≠ k := fun h => hi (by simp [← h])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have hne : e j ≠ l := fun h => hj (by simp [← h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU_iso : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun h => hij (e.injective h.symm)
        simp [hij, hne]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU_iso2 : U * Uᴴ = 1 := by
    have := hU_conj 1
    simpa [Matrix.mul_one] using this
  have h1 : rootFidelity ρ σ ≤ rootFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) := by
    rw [← hU_conj ρ, ← hU_conj σ]
    have := rootFidelity_le_of_kraus (Finset.univ : Finset (Fin 1)) (fun _ => U)
      (by simp [hU_iso]) hρ hσ
    simpa using this
  have h2 : rootFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) ≤ rootFidelity ρ σ := by
    have hback : ∀ A : Matrix ι ι ℂ, Uᴴ * A.submatrix e.symm e.symm * U = A := fun A => by
      have hsub : A.submatrix e.symm e.symm = Matrix.reindex e e A := rfl
      rw [hsub, ← hU_conj A, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_iso, Matrix.one_mul,
        Matrix.mul_assoc, hU_iso, Matrix.mul_one]
    have hρ' : (ρ.submatrix e.symm e.symm).PosSemidef := hρ.submatrix e.symm
    have hσ' : (σ.submatrix e.symm e.symm).PosSemidef := hσ.submatrix e.symm
    have hle := rootFidelity_le_of_kraus (Finset.univ : Finset (Fin 1)) (fun _ => Uᴴ)
      (by simp [hU_iso2]) hρ' hσ'
    simpa [conjTranspose_conjTranspose, hback, Matrix.reindex_apply] using hle
  exact le_antisymm h2 h1

theorem rootFidelity_tensorProdMatrix {N : ℕ} {ρs σs : Fin N → Matrix ι ι ℂ}
    (hρs : ∀ n, (ρs n).PosSemidef) (hσs : ∀ n, (σs n).PosSemidef) :
    rootFidelity (tensorProdMatrix ρs) (tensorProdMatrix σs) =
      ∏ n : Fin N, rootFidelity (ρs n) (σs n) := by
  induction N with
  | zero =>
    rw [tensorProdMatrix_fin0 ρs, tensorProdMatrix_fin0 σs,
      Finset.prod_eq_one (fun x _ => Fin.elim0 x)]
    have h1dm : IsDensityMatrix (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) :=
      ⟨Matrix.PosSemidef.one, by rw [Matrix.trace_one, Fintype.card_unique]; simp⟩
    exact (rootFidelity_eq_one_iff_eq h1dm h1dm).mpr rfl
  | succ N ih =>
    rw [← rootFidelity_reindex (finSuccPiEquiv ι N)
      (posSemidef_tensorProdMatrix hρs) (posSemidef_tensorProdMatrix hσs)]
    rw [reindex_tensorProdMatrix_succ, reindex_tensorProdMatrix_succ]
    rw [rootFidelity_kronecker (hρs 0) (hσs 0)
      (posSemidef_tensorProdMatrix fun k => hρs k.succ)
      (posSemidef_tensorProdMatrix fun k => hσs k.succ)]
    rw [ih (fun k => hρs k.succ) (fun k => hσs k.succ), Fin.prod_univ_succ]

theorem fidelity_tensorProdMatrix {N : ℕ} {ρs σs : Fin N → Matrix ι ι ℂ}
    (hρs : ∀ n, (ρs n).PosSemidef) (hσs : ∀ n, (σs n).PosSemidef) :
    fidelity (tensorProdMatrix ρs) (tensorProdMatrix σs) =
      ∏ n : Fin N, fidelity (ρs n) (σs n) := by
  simp [fidelity_eq_sq_rootFidelity, rootFidelity_tensorProdMatrix hρs hσs, Finset.prod_pow]

/-! ### Data Processing under `QuantumChannel` -/

theorem traceDistance_apply_le (Φ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (Φ.apply ρ) (Φ.apply σ) ≤ traceDistance ρ σ :=
  traceDistance_kraus_le Finset.univ Φ.kraus Φ.trace_preserving ρ σ

theorem rootFidelity_le_apply (Φ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (Φ.apply ρ) (Φ.apply σ) :=
  rootFidelity_le_of_kraus Finset.univ Φ.kraus Φ.trace_preserving hρ hσ

theorem fidelity_le_apply (Φ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ≤ fidelity (Φ.apply ρ) (Φ.apply σ) := by
  rw [fidelity_eq_sq_rootFidelity, fidelity_eq_sq_rootFidelity]
  have h0 : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
  have h1 := rootFidelity_le_apply Φ hρ hσ
  nlinarith

theorem purifiedDistance_apply_le (Φ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    purifiedDistance (Φ.apply ρ) (Φ.apply σ) ≤ purifiedDistance ρ σ := by
  rw [purifiedDistance_eq_sqrt, purifiedDistance_eq_sqrt]
  exact Real.sqrt_le_sqrt (by linarith [fidelity_le_apply Φ hρ hσ])

theorem relativeEntropy_apply_le (Φ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Cslib.Quantum.relativeEntropy (Φ.apply ρ) (Φ.apply σ) ≤
      Cslib.Quantum.relativeEntropy ρ σ :=
  relativeEntropy_kraus_le Finset.univ Φ.kraus Φ.trace_preserving hρ hσ

theorem relativeEntropyBits_apply_le (Φ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropyBits (Φ.apply ρ) (Φ.apply σ) ≤ relativeEntropyBits ρ σ := by
  rw [relativeEntropyBits_eq_map, relativeEntropyBits_eq_map]
  have h := relativeEntropy_apply_le Φ hρ hσ
  cases h1 : Cslib.Quantum.relativeEntropy (Φ.apply ρ) (Φ.apply σ) with
  | top =>
    rw [h1] at h
    have h2 : Cslib.Quantum.relativeEntropy ρ σ = ⊤ := top_unique h
    simp [h2]
  | coe a =>
    cases h2 : Cslib.Quantum.relativeEntropy ρ σ with
    | top => simp
    | coe b =>
      rw [h1, h2] at h
      simp only [WithTop.map_coe, WithTop.coe_le_coe] at h ⊢
      exact div_le_div_of_nonneg_right h (le_of_lt log_two_pos)

/-! ### Canonical Purification and Triangle Inequality for `purifiedDistance` -/

/-- Canonical purification `|√ρ⟩ ∈ ℂ^(ι × ι)` of a positive semidefinite matrix `ρ`. -/
@[expose] def canonicalPurif (ρ : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p : ι × ι => CFC.sqrt ρ p.1 p.2

theorem coefficients_canonicalPurif (ρ : Matrix ι ι ℂ) :
    coefficients (canonicalPurif ρ) = CFC.sqrt ρ := by
  ext i j
  rfl

theorem partialTraceRight_canonicalPurif {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    Cslib.Quantum.partialTraceRight (pureState (canonicalPurif ρ)) = ρ := by
  rw [partialTraceRight_pureState_eq_coefficients, coefficients_canonicalPurif]
  have hH : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  rw [hH]
  exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg

theorem norm_canonicalPurif {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ‖canonicalPurif ρ‖ = 1 := by
  have hsq : ‖canonicalPurif ρ‖ ^ 2 = 1 := by
    have htr := trace_pureState (canonicalPurif ρ)
    rw [← Cslib.Quantum.trace_partialTraceRight, partialTraceRight_canonicalPurif hρ.posSemidef,
      hρ.trace_eq_one] at htr
    have hsqc : ((‖canonicalPurif ρ‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := htr.symm
    exact_mod_cast hsqc
  nlinarith [norm_nonneg (canonicalPurif ρ)]

private theorem traceDistance_pureState_eq (ψ φ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  have hρ := isDensityMatrix_pureState hψ
  have hσ := isDensityMatrix_pureState hφ
  have hrf : rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
    have hψsq : CFC.sqrt (pureState ψ) = pureState ψ := by
      have hp := posSemidef_pureState ψ
      have hm := pureState_mul_self_of_norm_eq_one ψ hψ
      exact (CFC.sqrt_eq_iff (pureState ψ) (pureState ψ) hp.nonneg hp.nonneg).mpr hm
    have hφsq : CFC.sqrt (pureState φ) = pureState φ := by
      have hp := posSemidef_pureState φ
      have hm := pureState_mul_self_of_norm_eq_one φ hφ
      exact (CFC.sqrt_eq_iff (pureState φ) (pureState φ) hp.nonneg hp.nonneg).mpr hm
    unfold rootFidelity
    rw [hψsq, hφsq]
    have hprod : pureState ψ * pureState φ = inner ℂ ψ φ • Matrix.of (fun i j =>
        ψ.ofLp i * star (φ.ofLp j)) := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      calc
        ∑ k, ψ.ofLp i * star (ψ.ofLp k) * (φ.ofLp k * star (φ.ofLp j))
          = ∑ k, (φ.ofLp k * star (ψ.ofLp k)) * (ψ.ofLp i * star (φ.ofLp j)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k, φ.ofLp k * star (ψ.ofLp k)) * (ψ.ofLp i * star (φ.ofLp j)) := by
            rw [← Finset.sum_mul]
    have hrank1 : (Matrix.of (fun i j => ψ.ofLp i * star (φ.ofLp j))).traceNorm = 1 := by
      set M : Matrix ι ι ℂ := Matrix.of (fun i j => ψ.ofLp i * star (φ.ofLp j))
      have hMM : Mᴴ * M = pureState φ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
          pureState_apply, star_mul', star_star]
        have hstep : ∑ k, star (ψ.ofLp k) * φ.ofLp i * (ψ.ofLp k * star (φ.ofLp j)) =
            (∑ k, star (ψ.ofLp k) * ψ.ofLp k) * (φ.ofLp i * star (φ.ofLp j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hstep]
        have hnormψ : ∑ k, star (ψ.ofLp k) * ψ.ofLp k = (1 : ℂ) := by
          have := trace_pureState ψ
          simp only [Matrix.trace, Matrix.diag, pureState_apply] at this
          have hcomm : ∑ k, star (ψ.ofLp k) * ψ.ofLp k = ∑ k, ψ.ofLp k * star (ψ.ofLp k) :=
            Finset.sum_congr rfl fun k _ => mul_comm _ _
          rw [hcomm, this, hψ]
          simp
        rw [hnormψ, one_mul]
      unfold Matrix.traceNorm
      rw [hMM, hφsq, hσ.trace_eq_one, Complex.one_re]
    rw [hprod, Matrix.traceNorm_smul, hrank1, mul_one]
  have hle : traceDistance (pureState ψ) (pureState φ) ≤ Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
    rw [← hrf]
    exact traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ
  have hge : Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) ≤ traceDistance (pureState ψ) (pureState φ) := by
    set Δ := pureState ψ - pureState φ
    have hΔH : Δ.IsHermitian := (hρ.posSemidef.isHermitian).sub hσ.posSemidef.isHermitian
    have htr2 : (Δ * Δ).trace.re = 2 * (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
      have hψ2 := pureState_mul_self_of_norm_eq_one ψ hψ
      have hφ2 := pureState_mul_self_of_norm_eq_one φ hφ
      have hcross1 : (pureState ψ * pureState φ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : (pureState ψ * pureState φ).trace = inner ℂ ψ φ * star (inner ℂ ψ φ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
            star_sum, star_mul', star_star]
          rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcross2 : (pureState φ * pureState ψ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.trace_mul_comm, hcross1]
      have hexp : Δ * Δ = pureState ψ - pureState ψ * pureState φ -
          pureState φ * pureState ψ + pureState φ := by
        simp only [Δ, Matrix.sub_mul, Matrix.mul_sub, hψ2, hφ2]
        abel
      rw [hexp, trace_add, trace_sub, trace_sub, hρ.trace_eq_one, hσ.trace_eq_one,
        hcross1, hcross2]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      ring
    set U : Matrix ι ι ℂ := (hΔH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hΔH.eigenvectorUnitary
    have hspec : Δ = U * diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * Uᴴ := by
      have h := hΔH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using h
    have htr0 : ∑ i, hΔH.eigenvalues i = 0 := by
      have hΔtr : Δ.trace = 0 := by simp [Δ, hρ.trace_eq_one, hσ.trace_eq_one]
      have htr_eq : Δ.trace = ∑ i, (hΔH.eigenvalues i : ℂ) := by
        conv_lhs => rw [hspec]
        rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
      rw [htr_eq] at hΔtr
      have := congrArg Complex.re hΔtr
      simpa using this
    have hsum_sq : ∑ i, hΔH.eigenvalues i ^ 2 = (Δ * Δ).trace.re := by
      have hΔ2 : Δ * Δ = U * diagonal (fun i => ((hΔH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [hspec]
        have hmid : (U * diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * Uᴴ) *
            (U * diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * Uᴴ) =
            U * (diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * ((Uᴴ * U) *
              diagonal (fun i => (hΔH.eigenvalues i : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
        rw [hmid, hUU, Matrix.one_mul, diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        ring
      rw [hΔ2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul,
        trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => (Complex.ofReal_re _).symm
    set Spos := Finset.univ.filter fun i => 0 ≤ hΔH.eigenvalues i
    set Sneg := Finset.univ.filter fun i => ¬ (0 ≤ hΔH.eigenvalues i)
    set P := ∑ i ∈ Spos, hΔH.eigenvalues i
    set Q := ∑ i ∈ Sneg, (-hΔH.eigenvalues i)
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun i hi => (Finset.mem_filter.mp hi).2
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      linarith
    have hPQ : P = Q := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => 0 ≤ hΔH.eigenvalues i) (fun i => hΔH.eigenvalues i)).symm
      rw [htr0] at hpart
      have hneg : ∑ i ∈ Sneg, hΔH.eigenvalues i = -Q := by
        simp [Q, Finset.sum_neg_distrib]
      linarith
    have hT : traceDistance (pureState ψ) (pureState φ) = P := by
      unfold traceDistance
      rw [hΔH.traceNorm_eq_sum_abs_eigenvalues]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ hΔH.eigenvalues i)]
      have h1 : ∑ i ∈ Spos, |hΔH.eigenvalues i| = P :=
        Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ Sneg, |hΔH.eigenvalues i| = Q :=
        Finset.sum_congr rfl fun i hi => abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)
      rw [h1, h2, hPQ]
      ring
    have hsq_le : ∑ i, hΔH.eigenvalues i ^ 2 ≤ P ^ 2 + Q ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ hΔH.eigenvalues i)]
      have h1 : ∑ i ∈ Spos, hΔH.eigenvalues i ^ 2 ≤ P ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i hi => (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ Sneg, hΔH.eigenvalues i ^ 2 ≤ Q ^ 2 := by
        have heq : ∑ i ∈ Sneg, hΔH.eigenvalues i ^ 2 = ∑ i ∈ Sneg, (-hΔH.eigenvalues i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [heq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i hi => by
          have := (Finset.mem_filter.mp hi).2; linarith
      linarith
    have hbound : 1 - ‖inner ℂ ψ φ‖ ^ 2 ≤ P ^ 2 := by
      rw [hsum_sq, htr2] at hsq_le
      rw [← hPQ] at hsq_le
      linarith
    rw [hT]
    exact Real.sqrt_le_iff.mpr ⟨hP0, hbound⟩
  exact le_antisymm hle hge

/-- Triangle inequality for the purified distance `D_F(ρ, σ) ≤ D_F(ρ, τ) + D_F(τ, σ)`
(Gilchrist–Langford–Nielsen 2005; Appendix E, `main.tex:831`). -/
theorem purifiedDistance_triangle {ρ τ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ) (hσ : IsDensityMatrix σ) :
    purifiedDistance ρ σ ≤ purifiedDistance ρ τ + purifiedDistance τ σ := by
  let ψ := canonicalPurif ρ
  let φ := canonicalPurif τ
  let χ := canonicalPurif σ
  have hψ1 : ‖ψ‖ = 1 := norm_canonicalPurif hρ
  have hφ1 : ‖φ‖ = 1 := norm_canonicalPurif hτ
  have hχ1 : ‖χ‖ = 1 := norm_canonicalPurif hσ
  obtain ⟨U₁, hU₁, h1⟩ := exists_localUnitary_inner_eq_rootFidelity ψ φ
  obtain ⟨U₂, hU₂, h2⟩ := exists_localUnitary_inner_eq_rootFidelity χ φ
  let ψ' : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U₁) *ᵥ ψ.ofLp)
  let χ' : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U₂) *ᵥ χ.ofLp)
  have hnorm_iso : ∀ (U : Matrix ι ι ℂ) (_ : U ∈ unitaryGroup ι ℂ)
      (v : EuclideanSpace ℂ (ι × ι)),
      ‖WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ v.ofLp)‖ = ‖v‖ := by
    intro U hU v
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hW : ((1 : Matrix ι ι ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ U) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
        hU', one_kronecker_one]
    have hsq : ‖WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      have hnorm_dot : ∀ w : EuclideanSpace ℂ (ι × ι),
          ((‖w‖ ^ 2 : ℝ) : ℂ) = star w.ofLp ⬝ᵥ w.ofLp := fun w => by
        have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
        push_cast
        exact h.symm
      have h3' : star (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ v.ofLp) ⬝ᵥ
            (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ v.ofLp := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hW,
          Matrix.vecMul_one]
      have h4' : ((‖WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ v.ofLp)‖ ^ 2 : ℝ) : ℂ) =
          ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [hnorm_dot, hnorm_dot]
        exact h3'
      exact_mod_cast h4'
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ v.ofLp))]
  have hψ'1 : ‖ψ'‖ = 1 := by rw [hnorm_iso U₁ hU₁ ψ, hψ1]
  have hχ'1 : ‖χ'‖ = 1 := by rw [hnorm_iso U₂ hU₂ χ, hχ1]
  have hd1 : traceDistance (pureState ψ') (pureState φ) = purifiedDistance ρ τ := by
    rw [traceDistance_pureState_eq ψ' φ hψ'1 hφ1, h1,
      partialTraceRight_canonicalPurif hρ.posSemidef,
      partialTraceRight_canonicalPurif hτ.posSemidef, Complex.norm_real,
      Real.norm_of_nonneg (rootFidelity_nonneg ρ τ)]
    rfl
  have hd2 : traceDistance (pureState φ) (pureState χ') = purifiedDistance τ σ := by
    rw [traceDistance_comm, traceDistance_pureState_eq χ' φ hχ'1 hφ1, h2,
      partialTraceRight_canonicalPurif hσ.posSemidef,
      partialTraceRight_canonicalPurif hτ.posSemidef, Complex.norm_real,
      Real.norm_of_nonneg (rootFidelity_nonneg σ τ),
      purifiedDistance_comm]
    rfl
  have hoverlap : ‖inner ℂ ψ' χ'‖ ≤ rootFidelity ρ σ := by
    by_cases hz : inner ℂ ψ' χ' = 0
    · rw [hz, norm_zero]
      exact rootFidelity_nonneg ρ σ
    · set c : ℂ := inner ℂ ψ' χ' / (‖inner ℂ ψ' χ'‖ : ℂ)
      have hc : ‖c‖ = 1 := by
        simp [c, div_self (norm_ne_zero_iff.mpr hz)]
      have hW_mem : (c • (U₂ᴴ * U₁)) ∈ unitaryGroup ι ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        change (c • (U₂ᴴ * U₁)) * (c • (U₂ᴴ * U₁))ᴴ = 1
        have hU₁_mul : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₁
        have hU₂_mul : U₂ᴴ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₂
        rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
        simp only [one_pow, Complex.ofReal_one, one_smul, conjTranspose_mul,
          conjTranspose_conjTranspose]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc U₁, hU₁_mul, Matrix.one_mul, hU₂_mul]
      have hinner_eq : inner ℂ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (c • (U₂ᴴ * U₁))) *ᵥ
          ψ.ofLp)) χ = (‖inner ℂ ψ' χ'‖ : ℂ) := by
        rw [inner_eq_trace_coefficients, coefficients_one_kronecker]
        have hstep : ((coefficients ψ * (c • (U₂ᴴ * U₁))ᵀ)ᴴ * coefficients χ).trace =
            star c * inner ℂ ψ' χ' := by
          rw [inner_eq_trace_coefficients]
          simp only [ψ', χ', coefficients_one_kronecker]
          rw [Matrix.transpose_smul, Matrix.mul_smul, conjTranspose_smul, Matrix.smul_mul,
            trace_smul, smul_eq_mul]
          congr 1
          rw [Matrix.transpose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul]
          have hT : U₂ᴴᵀᴴ = U₂ᵀ := by
            ext i j; simp
          rw [hT]
          calc
            (U₂ᵀ * U₁ᵀᴴ * (coefficients ψ)ᴴ * coefficients χ).trace
              = (U₁ᵀᴴ * (coefficients ψ)ᴴ * coefficients χ * U₂ᵀ).trace := by
                rw [Matrix.mul_assoc U₂ᵀ, Matrix.mul_assoc U₂ᵀ, Matrix.trace_mul_comm]
            _ = (U₁ᵀᴴ * (coefficients ψ)ᴴ * (coefficients χ * U₂ᵀ)).trace := by
                rw [Matrix.mul_assoc]
        rw [hstep]
        have hnorm_ne : (‖inner ℂ ψ' χ'‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        simp only [c, Complex.star_def, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnorm_ne]
      have hle := inner_localUnitary_re_le_rootFidelity ψ χ (c • (U₂ᴴ * U₁)) hW_mem
      rw [hinner_eq, Complex.ofReal_re, partialTraceRight_canonicalPurif hρ.posSemidef,
        partialTraceRight_canonicalPurif hσ.posSemidef] at hle
      exact hle
  have hd3 : purifiedDistance ρ σ ≤ traceDistance (pureState ψ') (pureState χ') := by
    rw [traceDistance_pureState_eq ψ' χ' hψ'1 hχ'1, purifiedDistance_eq_sqrt,
      fidelity_eq_sq_rootFidelity]
    refine Real.sqrt_le_sqrt ?_
    have h0 : 0 ≤ ‖inner ℂ ψ' χ'‖ := norm_nonneg _
    nlinarith
  calc
    purifiedDistance ρ σ ≤ traceDistance (pureState ψ') (pureState χ') := hd3
    _ ≤ traceDistance (pureState ψ') (pureState φ) +
        traceDistance (pureState φ) (pureState χ') := traceDistance_triangle _ _ _
    _ = purifiedDistance ρ τ + purifiedDistance τ σ := by rw [hd1, hd2]

/-! ### Pinsker and Purified-Distance Bounds from Relative Entropy -/

/-- Quantum Pinsker inequality in base-2 relative entropy (eq. (779)):
`D_tr(ρ, σ) ≤ √((ln 2 / 2) * S(ρ ‖ σ))` when `SupportLE ρ σ`. -/
theorem traceDistance_le_sqrt_relativeEntropyBits {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : SupportLE ρ σ) :
    traceDistance ρ σ ≤ Real.sqrt ((Real.log 2 / 2) * relativeEntropyBitsReal ρ σ) := by
  have hpin := traceNorm_sub_sq_div_two_le_relativeEntropy hρ hσ
  rw [relativeEntropy_of_supportLE hs, WithTop.coe_le_coe] at hpin
  have hlog : 0 < Real.log 2 := log_two_pos
  have hrel_eq : (Real.log 2 / 2) * relativeEntropyBitsReal ρ σ =
      relativeEntropyReal ρ σ / 2 := by
    rw [relativeEntropyBitsReal_eq_div_log_two]
    field_simp
  rw [hrel_eq]
  have hT0 : 0 ≤ traceDistance ρ σ := traceDistance_nonneg ρ σ
  have hsq : traceDistance ρ σ ^ 2 ≤ relativeEntropyReal ρ σ / 2 := by
    unfold traceDistance
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Purified distance upper bound by base-2 relative entropy (L830):
`D_F(ρ, σ) ≤ √(S_nats(ρ ‖ σ)) ≤ √(S_bits(ρ ‖ σ))`. -/
theorem purifiedDistance_le_sqrt_relativeEntropyReal {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : SupportLE ρ σ) :
    purifiedDistance ρ σ ≤ Real.sqrt (relativeEntropyReal ρ σ) := by
  have hexp := exp_neg_half_relativeEntropyReal_le_rootFidelity hρ hσ hs
  have hrf0 : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
  have hF : Real.exp (-relativeEntropyReal ρ σ) ≤ fidelity ρ σ := by
    rw [fidelity_eq_sq_rootFidelity]
    have hsq : Real.exp (-relativeEntropyReal ρ σ / 2) ^ 2 ≤ rootFidelity ρ σ ^ 2 := by
      nlinarith [Real.exp_pos (-relativeEntropyReal ρ σ / 2)]
    rw [← Real.exp_nat_mul] at hsq
    have h2 : (2 : ℕ) * (-relativeEntropyReal ρ σ / 2) = -relativeEntropyReal ρ σ := by ring
    rwa [h2] at hsq
  have h1sub : 1 - fidelity ρ σ ≤ relativeEntropyReal ρ σ := by
    have hlin := Real.add_one_le_exp (-relativeEntropyReal ρ σ)
    linarith
  rw [purifiedDistance_eq_sqrt]
  exact Real.sqrt_le_sqrt h1sub

theorem purifiedDistance_le_sqrt_relativeEntropyBits {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : SupportLE ρ σ) :
    purifiedDistance ρ σ ≤ Real.sqrt (relativeEntropyBitsReal ρ σ) := by
  have h0 : 0 ≤ relativeEntropyReal ρ σ := relativeEntropyReal_nonneg hρ hσ hs
  have hlog_pos : 0 < Real.log 2 := log_two_pos
  have hlog_lt : Real.log 2 < 1 := log_two_lt_one
  have hle : relativeEntropyReal ρ σ ≤ relativeEntropyBitsReal ρ σ := by
    rw [relativeEntropyBitsReal_eq_div_log_two, le_div_iff₀ hlog_pos]
    nlinarith
  exact (purifiedDistance_le_sqrt_relativeEntropyReal hρ hσ hs).trans (Real.sqrt_le_sqrt hle)

/-! ### Relative Entropy Additivity on Tensor Products and Maximally Mixed Bound -/

omit [DecidableEq ι] in
/-- For a positive definite matrix `σ` and a density matrix `ρ`, `SupportLE ρ σ` holds
automatically. -/
theorem supportLE_of_posDef {ρ σ : Matrix ι ι ℂ} (hσ : σ.PosDef) : SupportLE ρ σ := by
  intro v hv
  have hzero : v = 0 := by
    by_contra hne
    have hpos := hσ.dotProduct_mulVec_pos hne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  rw [hzero, mulVec_zero]

/-- Additivity of `relativeEntropyReal` on Kronecker products of density matrices when the second
arguments are positive definite. -/
theorem relativeEntropyReal_kronecker_of_posDef {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) :
    relativeEntropyReal (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
      relativeEntropyReal ρ₁ σ₁ + relativeEntropyReal ρ₂ σ₂ := by
  have hvn := Cslib.Quantum.vonNeumannEntropy_kronecker hρ₁ hρ₂
  unfold Cslib.Quantum.vonNeumannEntropy at hvn
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
  have htr_log_ρ : ((ρ₁ ⊗ₖ ρ₂) * cfc Real.log (ρ₁ ⊗ₖ ρ₂)).trace.re =
      (ρ₁ * cfc Real.log ρ₁).trace.re + (ρ₂ * cfc Real.log ρ₂).trace.re := by
    have hmul := congrArg (· * Real.log 2) hvn
    field_simp [hlog_ne] at hmul
    linarith
  have htr_log_σ : ((ρ₁ ⊗ₖ ρ₂) * cfc Real.log (σ₁ ⊗ₖ σ₂)).trace.re =
      (ρ₁ * cfc Real.log σ₁).trace.re + (ρ₂ * cfc Real.log σ₂).trace.re := by
    rw [Matrix.PosDef.cfc_log_kronecker hσ₁ hσ₂, Matrix.mul_add, trace_add, Complex.add_re,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.trace_kronecker, Matrix.trace_kronecker, hρ₁.trace_eq_one, hρ₂.trace_eq_one,
      mul_one, one_mul]
  unfold relativeEntropyReal
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, htr_log_ρ, htr_log_σ]
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

theorem relativeEntropyBitsReal_tensorProdMatrix_of_posDef {N : ℕ}
    {ρs σs : Fin N → Matrix ι ι ℂ}
    (hρs : ∀ n, IsDensityMatrix (ρs n)) (hσs : ∀ n, (σs n).PosDef) :
    relativeEntropyBitsReal (tensorProdMatrix ρs) (tensorProdMatrix σs) =
      ∑ n : Fin N, relativeEntropyBitsReal (ρs n) (σs n) := by
  have hnats : relativeEntropyReal (tensorProdMatrix ρs) (tensorProdMatrix σs) =
      ∑ n : Fin N, relativeEntropyReal (ρs n) (σs n) := by
    induction N with
    | zero =>
      rw [tensorProdMatrix_fin0 ρs, tensorProdMatrix_fin0 σs]
      simp [relativeEntropyReal]
    | succ N ih =>
      have hre := relativeEntropy_reindex (finSuccPiEquiv ι N)
        (posSemidef_tensorProdMatrix fun n => (hρs n).posSemidef).isHermitian
        (posDef_tensorProdMatrix hσs).posSemidef
      have hs1 : SupportLE (tensorProdMatrix ρs) (tensorProdMatrix σs) :=
        supportLE_of_posDef (posDef_tensorProdMatrix hσs)
      have hs2 : SupportLE (ρs 0 ⊗ₖ tensorProdMatrix fun k : Fin N => ρs k.succ)
          (σs 0 ⊗ₖ tensorProdMatrix fun k : Fin N => σs k.succ) :=
        supportLE_of_posDef ((hσs 0).kronecker (posDef_tensorProdMatrix fun k => hσs k.succ))
      rw [reindex_tensorProdMatrix_succ, reindex_tensorProdMatrix_succ,
        relativeEntropy_of_supportLE hs1, relativeEntropy_of_supportLE hs2,
        WithTop.coe_eq_coe] at hre
      rw [← hre,
        relativeEntropyReal_kronecker_of_posDef (hρs 0)
          (isDensityMatrix_tensorProdMatrix fun k => hρs k.succ)
          (hσs 0) (posDef_tensorProdMatrix fun k => hσs k.succ),
        ih (fun k => hρs k.succ) (fun k => hσs k.succ), Fin.sum_univ_succ]
  simp_rw [relativeEntropyBitsReal_eq_div_log_two]
  rw [hnats, Finset.sum_div]

private theorem cfc_diagonal_real {α : Type*} [Fintype α] [DecidableEq α]
    (f : ℝ → ℝ) (d : α → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  classical
  let D : Matrix α α ℂ := diagonal fun i => (d i : ℂ)
  have hD : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  let T : Set ℝ := spectrum ℝ D ∪ Set.range d
  have hT : T.Finite := D.finite_real_spectrum.union (Set.finite_range d)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hc : cfc f D = Polynomial.aeval D P := by
    rw [← cfc_polynomial P D hD.isSelfAdjoint]
    exact cfc_congr fun r hr => (hp r (Or.inl hr)).symm
  have haeval (Q : Polynomial ℝ) :
      Polynomial.aeval D Q = diagonal fun i => ((Q.eval (d i) : ℝ) : ℂ) := by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, ihp, ihq]
      ext i j
      by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, Polynomial.eval_monomial,
          Complex.real_smul]
      · simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, hij]
  rw [hc, haeval P]
  congr 1; funext i
  exact congrArg Complex.ofReal (hp (d i) (Or.inr ⟨i, rfl⟩))

private theorem trace_mul_diagonal_re {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (f : α → ℝ) (hM : ∀ i, ((M i i).re : ℂ) = M i i) :
    (M * diagonal fun i => (f i : ℂ)).trace.re = ∑ i, (M i i).re * f i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hM i]
  simp

private theorem cfc_conj_unitary_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : ℝ → ℝ) (U : unitaryGroup α ℂ) {D : Matrix α α ℂ} (hD : D.IsHermitian) :
    cfc f (U.1 * D * U.1ᴴ) = U.1 * cfc f D * U.1ᴴ := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) U
  have hcont : Continuous e.toStarAlgHom := by
    change Continuous fun A : Matrix α α ℂ => U.1 * A * U.1ᴴ
    fun_prop
  have hconj := StarAlgHom.map_cfc e.toStarAlgHom f D
    (D.finite_real_spectrum.continuousOn _) hcont hD.isSelfAdjoint
    (hD.isSelfAdjoint.map e.toStarAlgHom)
  simpa [e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hconj.symm

/-- General additivity of `relativeEntropy` on Kronecker products of density matrices
(handles rank-deficient second arguments as well, including `⊤` on support mismatch). -/
theorem relativeEntropy_kronecker {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hσ₁ : IsDensityMatrix σ₁)
    (hρ₂ : IsDensityMatrix ρ₂) (hσ₂ : IsDensityMatrix σ₂) :
    Cslib.Quantum.relativeEntropy (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
      Cslib.Quantum.relativeEntropy ρ₁ σ₁ + Cslib.Quantum.relativeEntropy ρ₂ σ₂ := by
  have hsupp : SupportLE (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) ↔ SupportLE ρ₁ σ₁ ∧ SupportLE ρ₂ σ₂ := by
    constructor
    · intro h
      have hρ₂_ne : ρ₂ ≠ 0 := by
        intro hz
        have := hρ₂.trace_eq_one
        rw [hz, trace_zero] at this
        exact zero_ne_one this
      have hρ₁_ne : ρ₁ ≠ 0 := by
        intro hz
        have := hρ₁.trace_eq_one
        rw [hz, trace_zero] at this
        exact zero_ne_one this
      obtain ⟨w₂, hw₂⟩ : ∃ w₂ : κ → ℂ, ρ₂ *ᵥ w₂ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hρ₂_ne
        ext i j
        have hcol := congrFun (hall (Pi.single j 1)) i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
      obtain ⟨w₁, hw₁⟩ : ∃ w₁ : ι → ℂ, ρ₁ *ᵥ w₁ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hρ₁_ne
        ext i j
        have hcol := congrFun (hall (Pi.single j 1)) i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
      constructor
      · intro v₁ hv₁
        have hv : (σ₁ ⊗ₖ σ₂) *ᵥ (fun p : ι × κ => v₁ p.1 * w₂ p.2) = 0 := by
          rw [Matrix.kronecker_mulVec_mul, hv₁]
          ext p; simp
        have hres := h _ hv
        rw [Matrix.kronecker_mulVec_mul] at hres
        obtain ⟨k, hk⟩ : ∃ k : κ, (ρ₂ *ᵥ w₂) k ≠ 0 := by
          by_contra hall; push Not at hall; exact hw₂ (funext hall)
        ext i
        have hi := congrFun hres (i, k)
        simp only [Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_right hk
      · intro v₂ hv₂
        have hv : (σ₁ ⊗ₖ σ₂) *ᵥ (fun p : ι × κ => w₁ p.1 * v₂ p.2) = 0 := by
          rw [Matrix.kronecker_mulVec_mul, hv₂]
          ext p; simp
        have hres := h _ hv
        rw [Matrix.kronecker_mulVec_mul] at hres
        obtain ⟨i, hi⟩ : ∃ i : ι, (ρ₁ *ᵥ w₁) i ≠ 0 := by
          by_contra hall; push Not at hall; exact hw₁ (funext hall)
        ext k
        have hk := congrFun hres (i, k)
        simp only [Pi.zero_apply, mul_eq_zero] at hk
        exact hk.resolve_left hi
    · rintro ⟨h1, h2⟩ v hv
      have hH₁ := hσ₁.posSemidef.isHermitian
      have hH₂ := hσ₂.posSemidef.isHermitian
      let U₁ : Matrix ι ι ℂ := (hH₁.eigenvectorUnitary : Matrix ι ι ℂ)
      let U₂ : Matrix κ κ ℂ := (hH₂.eigenvectorUnitary : Matrix κ κ ℂ)
      let d₁ := hH₁.eigenvalues
      let d₂ := hH₂.eigenvalues
      let c : ι × κ → ℂ := (U₁ᴴ ⊗ₖ U₂ᴴ) *ᵥ v
      have hU₁ : U₁ * U₁ᴴ = 1 := Unitary.coe_mul_star_self hH₁.eigenvectorUnitary
      have hU₂ : U₂ * U₂ᴴ = 1 := Unitary.coe_mul_star_self hH₂.eigenvectorUnitary
      have hU₁' : U₁ᴴ * U₁ = 1 := Unitary.coe_star_mul_self hH₁.eigenvectorUnitary
      have hU₂' : U₂ᴴ * U₂ = 1 := Unitary.coe_star_mul_self hH₂.eigenvectorUnitary
      have hspec₁ : σ₁ = U₁ * diagonal (fun i => (d₁ i : ℂ)) * U₁ᴴ := by
        simpa [U₁, d₁, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hH₁.spectral_theorem
      have hspec₂ : σ₂ = U₂ * diagonal (fun j => (d₂ j : ℂ)) * U₂ᴴ := by
        simpa [U₂, d₂, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hH₂.spectral_theorem
      have hv_eq : v = ∑ p : ι × κ, c p • fun q : ι × κ => U₁ q.1 p.1 * U₂ q.2 p.2 := by
        have hrecon : (U₁ ⊗ₖ U₂) *ᵥ c = v := by
          simp only [c, Matrix.mulVec_mulVec, ← mul_kronecker_mul, hU₁, hU₂,
            one_kronecker_one, Matrix.one_mulVec]
        rw [← hrecon]
        ext q
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ => by ring
      have hc_zero : ∀ p : ι × κ, d₁ p.1 * d₂ p.2 ≠ 0 → c p = 0 := by
        intro p hp
        have hdiag : (U₁ᴴ ⊗ₖ U₂ᴴ) *ᵥ ((σ₁ ⊗ₖ σ₂) *ᵥ v) = 0 := by rw [hv, mulVec_zero]
        have hσ₁_spec : U₁ᴴ * σ₁ * U₁ = diagonal (fun i => (d₁ i : ℂ)) := by
          conv_lhs => rw [hspec₁]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₁', Matrix.one_mul,
            Matrix.mul_assoc, hU₁', Matrix.mul_one]
        have hσ₂_spec : U₂ᴴ * σ₂ * U₂ = diagonal (fun j => (d₂ j : ℂ)) := by
          conv_lhs => rw [hspec₂]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₂', Matrix.one_mul,
            Matrix.mul_assoc, hU₂', Matrix.mul_one]
        have hprod : ((U₁ᴴ * σ₁ * U₁) ⊗ₖ (U₂ᴴ * σ₂ * U₂)) *ᵥ c = 0 := by
          have hmul : (U₁ᴴ * σ₁ * U₁) ⊗ₖ (U₂ᴴ * σ₂ * U₂) =
              (U₁ᴴ ⊗ₖ U₂ᴴ) * (σ₁ ⊗ₖ σ₂) * (U₁ ⊗ₖ U₂) := by
            rw [← mul_kronecker_mul, ← mul_kronecker_mul]
          have hrecon : (U₁ ⊗ₖ U₂) *ᵥ c = v := by
            simp only [c, Matrix.mulVec_mulVec, ← mul_kronecker_mul, hU₁, hU₂,
              one_kronecker_one, Matrix.one_mulVec]
          rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrecon, hdiag]
        have hp0 := congrFun hprod p
        rw [hσ₁_spec, hσ₂_spec] at hp0
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
          Pi.zero_apply] at hp0
        rw [Finset.sum_eq_single p] at hp0
        · simp only [↓reduceIte] at hp0
          have hd_ne : (d₁ p.1 : ℂ) * (d₂ p.2 : ℂ) ≠ 0 := by
            exact_mod_cast hp
          exact (mul_eq_zero.mp hp0).resolve_left hd_ne
        · intro q _ hqp
          have : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun h => hqp (Prod.ext h.1.symm h.2.symm)
          by_cases h1' : p.1 = q.1
          · have h2' : p.2 ≠ q.2 := fun h2' => this ⟨h1', h2'⟩
            simp [h1', h2']
          · simp [h1']
        · intro hm; exact absurd (Finset.mem_univ p) hm
      rw [hv_eq, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Matrix.mulVec_smul]
      by_cases hdp : d₁ p.1 * d₂ p.2 = 0
      · rcases mul_eq_zero.mp hdp with h10 | h20
        · have hu₁ : σ₁ *ᵥ (fun i => U₁ i p.1) = 0 := by
            have := hH₁.mulVec_eigenvectorBasis p.1
            have hcol : (fun i => U₁ i p.1) = (hH₁.eigenvectorBasis p.1).ofLp := by
              ext i; simp [U₁, Matrix.IsHermitian.eigenvectorUnitary_apply]
            have h10' : hH₁.eigenvalues p.1 = 0 := h10
            rw [hcol, this, h10']; simp
          have hρu₁ : ρ₁ *ᵥ (fun i => U₁ i p.1) = 0 := h1 _ hu₁
          have hmulv : (ρ₁ ⊗ₖ ρ₂) *ᵥ (fun q : ι × κ => U₁ q.1 p.1 * U₂ q.2 p.2) = 0 := by
            have hk := Matrix.kronecker_mulVec_mul ρ₁ ρ₂ (fun i => U₁ i p.1) (fun j => U₂ j p.2)
            rw [hk, hρu₁]
            ext q; simp
          rw [hmulv, smul_zero]
        · have hu₂ : σ₂ *ᵥ (fun j => U₂ j p.2) = 0 := by
            have := hH₂.mulVec_eigenvectorBasis p.2
            have hcol : (fun j => U₂ j p.2) = (hH₂.eigenvectorBasis p.2).ofLp := by
              ext j; simp [U₂, Matrix.IsHermitian.eigenvectorUnitary_apply]
            have h20' : hH₂.eigenvalues p.2 = 0 := h20
            rw [hcol, this, h20']; simp
          have hρu₂ : ρ₂ *ᵥ (fun j => U₂ j p.2) = 0 := h2 _ hu₂
          have hmulv : (ρ₁ ⊗ₖ ρ₂) *ᵥ (fun q : ι × κ => U₁ q.1 p.1 * U₂ q.2 p.2) = 0 := by
            have hk := Matrix.kronecker_mulVec_mul ρ₁ ρ₂ (fun i => U₁ i p.1) (fun j => U₂ j p.2)
            rw [hk, hρu₂]
            ext q; simp
          rw [hmulv, smul_zero]
      · rw [hc_zero p hdp, zero_smul]
  by_cases hs : SupportLE ρ₁ σ₁ ∧ SupportLE ρ₂ σ₂
  · rcases hs with ⟨hs1, hs2⟩
    have hs12 : SupportLE (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) := hsupp.mpr ⟨hs1, hs2⟩
    rw [relativeEntropy_of_supportLE hs1, relativeEntropy_of_supportLE hs2,
      relativeEntropy_of_supportLE hs12, ← WithTop.coe_add, WithTop.coe_eq_coe]
    have hvn := Cslib.Quantum.vonNeumannEntropy_kronecker hρ₁ hρ₂
    unfold Cslib.Quantum.vonNeumannEntropy at hvn
    have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
    have htr_log_ρ : ((ρ₁ ⊗ₖ ρ₂) * cfc Real.log (ρ₁ ⊗ₖ ρ₂)).trace.re =
        (ρ₁ * cfc Real.log ρ₁).trace.re + (ρ₂ * cfc Real.log ρ₂).trace.re := by
      have hmul := congrArg (· * Real.log 2) hvn
      field_simp [hlog_ne] at hmul
      linarith
    have hH₁ := hσ₁.posSemidef.isHermitian
    have hH₂ := hσ₂.posSemidef.isHermitian
    let U₁ : Matrix ι ι ℂ := (hH₁.eigenvectorUnitary : Matrix ι ι ℂ)
    let U₂ : Matrix κ κ ℂ := (hH₂.eigenvectorUnitary : Matrix κ κ ℂ)
    let d₁ := hH₁.eigenvalues
    let d₂ := hH₂.eigenvalues
    have hU₁ : U₁ᴴ * U₁ = 1 := Unitary.coe_star_mul_self hH₁.eigenvectorUnitary
    have hU₂ : U₂ᴴ * U₂ = 1 := Unitary.coe_star_mul_self hH₂.eigenvectorUnitary
    have hU₁₂ : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU₁, hU₂, one_kronecker_one]
    have hU₁₂_mem : (U₁ ⊗ₖ U₂) ∈ unitaryGroup (ι × κ) ℂ :=
      Matrix.mem_unitaryGroup_iff'.mpr hU₁₂
    let U₁₂ : unitaryGroup (ι × κ) ℂ := ⟨U₁ ⊗ₖ U₂, hU₁₂_mem⟩
    have hspec₁ : σ₁ = U₁ * diagonal (fun i => (d₁ i : ℂ)) * U₁ᴴ := by
      simpa [U₁, d₁, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hH₁.spectral_theorem
    have hspec₂ : σ₂ = U₂ * diagonal (fun j => (d₂ j : ℂ)) * U₂ᴴ := by
      simpa [U₂, d₂, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hH₂.spectral_theorem
    have hσ₁₂_eq : σ₁ ⊗ₖ σ₂ =
        U₁₂.1 * diagonal (fun p : ι × κ => ((d₁ p.1 * d₂ p.2 : ℝ) : ℂ)) * U₁₂.1ᴴ := by
      have hdiag : diagonal (fun i => (d₁ i : ℂ)) ⊗ₖ diagonal (fun j => (d₂ j : ℂ)) =
          diagonal (fun p : ι × κ => ((d₁ p.1 * d₂ p.2 : ℝ) : ℂ)) := by
        ext ⟨i, j⟩ ⟨i', j'⟩
        by_cases h : (i, j) = (i', j')
        · cases h; simp [Matrix.kroneckerMap_apply]
        · have hne : ¬(i = i' ∧ j = j') := fun hc => h (Prod.ext hc.1 hc.2)
          by_cases hi : i = i'
          · have hj : j ≠ j' := fun hj => hne ⟨hi, hj⟩
            simp [hi, hj, Matrix.kroneckerMap_apply]
          · simp [hi, Matrix.kroneckerMap_apply]
      calc
        σ₁ ⊗ₖ σ₂ = (U₁ * diagonal (fun i => (d₁ i : ℂ)) * U₁ᴴ) ⊗ₖ
            (U₂ * diagonal (fun j => (d₂ j : ℂ)) * U₂ᴴ) := by
          conv_lhs => rw [hspec₁, hspec₂]
        _ = (U₁ ⊗ₖ U₂) * (diagonal (fun i => (d₁ i : ℂ)) ⊗ₖ diagonal (fun j => (d₂ j : ℂ))) *
            (U₁ ⊗ₖ U₂)ᴴ := by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
        _ = U₁₂.1 * diagonal (fun p : ι × κ => ((d₁ p.1 * d₂ p.2 : ℝ) : ℂ)) * U₁₂.1ᴴ := by
          rw [hdiag]
    have hD₁₂ : (diagonal fun p : ι × κ => ((d₁ p.1 * d₂ p.2 : ℝ) : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext p; simp)
    have hD₁ : (diagonal fun i : ι => (d₁ i : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
    have hD₂ : (diagonal fun j : κ => (d₂ j : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
    have hcfc₁₂ : cfc Real.log (σ₁ ⊗ₖ σ₂) =
        U₁₂.1 * diagonal (fun p : ι × κ => (Real.log (d₁ p.1 * d₂ p.2) : ℂ)) * U₁₂.1ᴴ := by
      rw [hσ₁₂_eq, cfc_conj_unitary_eq Real.log U₁₂ hD₁₂, cfc_diagonal_real]
    have hcfc₁ : cfc Real.log σ₁ =
        U₁ * diagonal (fun i : ι => (Real.log (d₁ i) : ℂ)) * U₁ᴴ := by
      conv_lhs => rw [hspec₁]
      rw [cfc_conj_unitary_eq Real.log hH₁.eigenvectorUnitary hD₁, cfc_diagonal_real]
    have hcfc₂ : cfc Real.log σ₂ =
        U₂ * diagonal (fun j : κ => (Real.log (d₂ j) : ℂ)) * U₂ᴴ := by
      conv_lhs => rw [hspec₂]
      rw [cfc_conj_unitary_eq Real.log hH₂.eigenvectorUnitary hD₂, cfc_diagonal_real]
    -- Compute diagonal entries of `A₁ = U₁ᴴ * ρ₁ * U₁` and `A₂ = U₂ᴴ * ρ₂ * U₂`
    let A₁ := U₁ᴴ * ρ₁ * U₁
    let A₂ := U₂ᴴ * ρ₂ * U₂
    have hA₁_psd : A₁.PosSemidef := hρ₁.posSemidef.conjTranspose_mul_mul_same U₁
    have hA₂_psd : A₂.PosSemidef := hρ₂.posSemidef.conjTranspose_mul_mul_same U₂
    have hA₁_re : ∀ i, ((A₁ i i).re : ℂ) = A₁ i i := fun i => by
      have := hA₁_psd.diag_nonneg (i := i)
      exact Complex.ext (Complex.ofReal_re _)
        (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp this).2)
    have hA₂_re : ∀ j, ((A₂ j j).re : ℂ) = A₂ j j := fun j => by
      have := hA₂_psd.diag_nonneg (i := j)
      exact Complex.ext (Complex.ofReal_re _)
        (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp this).2)
    have hU₁_r : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH₁.eigenvectorUnitary.2
    have hU₂_r : U₂ * U₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH₂.eigenvectorUnitary.2
    have hA₁_sum : ∑ i, (A₁ i i).re = 1 := by
      have htr : A₁.trace = 1 := by
        dsimp only [A₁]
        rw [Matrix.trace_mul_cycle, hU₁_r, Matrix.one_mul, hρ₁.trace_eq_one]
      have := congrArg Complex.re htr
      simpa [Matrix.trace, Matrix.diag] using this
    have hA₂_sum : ∑ j, (A₂ j j).re = 1 := by
      have htr : A₂.trace = 1 := by
        dsimp only [A₂]
        rw [Matrix.trace_mul_cycle, hU₂_r, Matrix.one_mul, hρ₂.trace_eq_one]
      have := congrArg Complex.re htr
      simpa [Matrix.trace, Matrix.diag] using this
    have hA₁_zero : ∀ i, d₁ i = 0 → (A₁ i i).re = 0 := by
      intro i hi
      have hu : σ₁ *ᵥ (fun r => U₁ r i) = 0 := by
        have hcol : (fun r => U₁ r i) = (hH₁.eigenvectorBasis i).ofLp := by
          ext r; simp [U₁, Matrix.IsHermitian.eigenvectorUnitary_apply]
        have hi' : hH₁.eigenvalues i = 0 := hi
        rw [hcol, hH₁.mulVec_eigenvectorBasis i, hi']; simp
      have hρu : ρ₁ *ᵥ (fun r => U₁ r i) = 0 := hs1 _ hu
      have hentry : A₁ i i = star (fun r => U₁ r i) ⬝ᵥ (ρ₁ *ᵥ (fun r => U₁ r i)) := by
        simp [A₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, mul_assoc]
      rw [hentry, hρu, dotProduct_zero, Complex.zero_re]
    have hA₂_zero : ∀ j, d₂ j = 0 → (A₂ j j).re = 0 := by
      intro j hj
      have hu : σ₂ *ᵥ (fun r => U₂ r j) = 0 := by
        have hcol : (fun r => U₂ r j) = (hH₂.eigenvectorBasis j).ofLp := by
          ext r; simp [U₂, Matrix.IsHermitian.eigenvectorUnitary_apply]
        have hj' : hH₂.eigenvalues j = 0 := hj
        rw [hcol, hH₂.mulVec_eigenvectorBasis j, hj']; simp
      have hρu : ρ₂ *ᵥ (fun r => U₂ r j) = 0 := hs2 _ hu
      have hentry : A₂ j j = star (fun r => U₂ r j) ⬝ᵥ (ρ₂ *ᵥ (fun r => U₂ r j)) := by
        simp [A₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, mul_assoc]
      rw [hentry, hρu, dotProduct_zero, Complex.zero_re]
    have htr_log_σ₁ : (ρ₁ * cfc Real.log σ₁).trace.re = ∑ i, (A₁ i i).re * Real.log (d₁ i) := by
      rw [hcfc₁, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      have hmul : U₁ᴴ * ρ₁ * (U₁ * diagonal fun i => (Real.log (d₁ i) : ℂ)) =
          A₁ * diagonal fun i => (Real.log (d₁ i) : ℂ) := by
        simp [A₁, Matrix.mul_assoc]
      rw [hmul]
      exact trace_mul_diagonal_re A₁ _ hA₁_re
    have htr_log_σ₂ : (ρ₂ * cfc Real.log σ₂).trace.re = ∑ j, (A₂ j j).re * Real.log (d₂ j) := by
      rw [hcfc₂, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      have hmul : U₂ᴴ * ρ₂ * (U₂ * diagonal fun j => (Real.log (d₂ j) : ℂ)) =
          A₂ * diagonal fun j => (Real.log (d₂ j) : ℂ) := by
        simp [A₂, Matrix.mul_assoc]
      rw [hmul]
      exact trace_mul_diagonal_re A₂ _ hA₂_re
    have htr_log_σ₁₂ : ((ρ₁ ⊗ₖ ρ₂) * cfc Real.log (σ₁ ⊗ₖ σ₂)).trace.re =
        ∑ p : ι × κ, (A₁ p.1 p.1).re * (A₂ p.2 p.2).re * Real.log (d₁ p.1 * d₂ p.2) := by
      rw [hcfc₁₂, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      have hmul : U₁₂.1ᴴ * (ρ₁ ⊗ₖ ρ₂) *
          (U₁₂.1 * diagonal fun p : ι × κ => (Real.log (d₁ p.1 * d₂ p.2) : ℂ)) =
          (A₁ ⊗ₖ A₂) * diagonal fun p : ι × κ => (Real.log (d₁ p.1 * d₂ p.2) : ℂ) := by
        have hA₁₂ : U₁₂.1ᴴ * (ρ₁ ⊗ₖ ρ₂) * U₁₂.1 = A₁ ⊗ₖ A₂ := by
          simp only [U₁₂, A₁, A₂, conjTranspose_kronecker, ← mul_kronecker_mul]
        rw [← Matrix.mul_assoc, hA₁₂]
      rw [hmul]
      have hA₁₂_re : ∀ p : ι × κ, (((A₁ ⊗ₖ A₂) p p).re : ℂ) = (A₁ ⊗ₖ A₂) p p := fun p => by
        rw [Matrix.kroneckerMap_apply, ← hA₁_re p.1, ← hA₂_re p.2, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [trace_mul_diagonal_re (A₁ ⊗ₖ A₂) _ hA₁₂_re]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.kroneckerMap_apply, ← hA₁_re p.1, ← hA₂_re p.2, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      simp
    have htr_log_σ_add : ((ρ₁ ⊗ₖ ρ₂) * cfc Real.log (σ₁ ⊗ₖ σ₂)).trace.re =
        (ρ₁ * cfc Real.log σ₁).trace.re + (ρ₂ * cfc Real.log σ₂).trace.re := by
      rw [htr_log_σ₁₂, htr_log_σ₁, htr_log_σ₂, Fintype.sum_prod_type]
      have hterm : ∀ i j,
          (A₁ i i).re * (A₂ j j).re * Real.log (d₁ i * d₂ j) =
            (A₁ i i).re * (A₂ j j).re * (Real.log (d₁ i) + Real.log (d₂ j)) := by
        intro i j
        by_cases h10 : d₁ i = 0
        · rw [hA₁_zero i h10]; simp
        · by_cases h20 : d₂ j = 0
          · rw [hA₂_zero j h20]; simp
          · rw [Real.log_mul h10 h20]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      congr 1
      · calc
          ∑ i, ∑ j, (A₁ i i).re * (A₂ j j).re * Real.log (d₁ i)
            = ∑ i, ((∑ j, (A₂ j j).re) * ((A₁ i i).re * Real.log (d₁ i))) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i, (A₁ i i).re * Real.log (d₁ i) := by simp [hA₂_sum]
      · rw [Finset.sum_comm]
        calc
          ∑ j, ∑ i, (A₁ i i).re * (A₂ j j).re * Real.log (d₂ j)
            = ∑ j, ((∑ i, (A₁ i i).re) * ((A₂ j j).re * Real.log (d₂ j))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j, (A₂ j j).re * Real.log (d₂ j) := by simp [hA₁_sum]
    unfold relativeEntropyReal
    simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]
    rw [htr_log_ρ, htr_log_σ_add]
    ring
  · -- Support mismatch: at least one side is `⊤`
    have hns : ¬ SupportLE (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) := fun h => hs (hsupp.mp h)
    rw [relativeEntropy_of_not_supportLE hns]
    by_cases h1 : SupportLE ρ₁ σ₁
    · have h2 : ¬ SupportLE ρ₂ σ₂ := fun h2 => hs ⟨h1, h2⟩
      rw [relativeEntropy_of_not_supportLE h2, WithTop.add_top]
    · rw [relativeEntropy_of_not_supportLE h1, WithTop.top_add]

theorem relativeEntropy_tensorProdMatrix {N : ℕ} {ρs σs : Fin N → Matrix ι ι ℂ}
    (hρs : ∀ n, IsDensityMatrix (ρs n)) (hσs : ∀ n, IsDensityMatrix (σs n)) :
    Cslib.Quantum.relativeEntropy (tensorProdMatrix ρs) (tensorProdMatrix σs) =
      ∑ n : Fin N, Cslib.Quantum.relativeEntropy (ρs n) (σs n) := by
  induction N with
  | zero =>
    rw [tensorProdMatrix_fin0 ρs, tensorProdMatrix_fin0 σs, Cslib.Quantum.relativeEntropy_self]
    simp
  | succ N ih =>
    rw [← relativeEntropy_reindex (finSuccPiEquiv ι N)
      (posSemidef_tensorProdMatrix fun n => (hρs n).posSemidef).isHermitian
      (posSemidef_tensorProdMatrix fun n => (hσs n).posSemidef)]
    rw [reindex_tensorProdMatrix_succ, reindex_tensorProdMatrix_succ]
    rw [relativeEntropy_kronecker (hρs 0) (hσs 0)
      (isDensityMatrix_tensorProdMatrix fun k => hρs k.succ)
      (isDensityMatrix_tensorProdMatrix fun k => hσs k.succ)]
    rw [ih (fun k => hρs k.succ) (fun k => hσs k.succ), Fin.sum_univ_succ]

private theorem withTop_map_div_sum {α : Type*} (s : Finset α) (f : α → WithTop ℝ) :
    WithTop.map (· / Real.log 2) (∑ a ∈ s, f a) =
      ∑ a ∈ s, WithTop.map (· / Real.log 2) (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    cases hfa : f a with
    | top => simp
    | coe x =>
      cases hfs : ∑ b ∈ s, f b with
      | top => simp
      | coe y =>
        simp only [WithTop.map_coe, ← WithTop.coe_add, add_div]

theorem relativeEntropyBits_tensorProdMatrix {N : ℕ} {ρs σs : Fin N → Matrix ι ι ℂ}
    (hρs : ∀ n, IsDensityMatrix (ρs n)) (hσs : ∀ n, IsDensityMatrix (σs n)) :
    relativeEntropyBits (tensorProdMatrix ρs) (tensorProdMatrix σs) =
      ∑ n : Fin N, relativeEntropyBits (ρs n) (σs n) := by
  simp_rw [relativeEntropyBits_eq_map]
  rw [relativeEntropy_tensorProdMatrix hρs hσs]
  exact withTop_map_div_sum Finset.univ _

/-- Exact formula `S_nats(ρ ‖ I / d) = ln d - S_nats(ρ)` for any density matrix `ρ` on `ℂ^ι`. -/
theorem relativeEntropyReal_maximallyMixed [Nonempty ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    relativeEntropyReal ρ (maximallyMixed ι) =
      Real.log (Fintype.card ι) - ρ.vonNeumannEntropy := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  have hsmul : maximallyMixed ι = ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
    ext i j; simp [maximallyMixed_eq_smul_one, Complex.real_smul]
  have h1 : Cslib.Quantum.relativeEntropy ρ (maximallyMixed ι) =
      Cslib.Quantum.relativeEntropy ρ 1 +
        ((-(Real.log (Fintype.card ι : ℝ)⁻¹ * ρ.trace.re) : ℝ) : WithTop ℝ) := by
    rw [hsmul]
    exact relativeEntropy_smul_right hρ.posSemidef.isHermitian Matrix.isHermitian_one hc
  have hs_mm : SupportLE ρ (maximallyMixed ι) := supportLE_of_posDef (posDef_maximallyMixed ι)
  have hs_one : SupportLE ρ (1 : Matrix ι ι ℂ) := supportLE_of_posDef Matrix.PosDef.one
  rw [relativeEntropy_of_supportLE hs_mm, relativeEntropy_of_supportLE hs_one,
    ← WithTop.coe_add, WithTop.coe_eq_coe] at h1
  have hrel1 : relativeEntropyReal ρ 1 = -ρ.vonNeumannEntropy := by
    unfold relativeEntropyReal
    have hlog1 : cfc Real.log (1 : Matrix ι ι ℂ) = 0 := by
      have h1diag : (1 : Matrix ι ι ℂ) = diagonal fun _ : ι => ((1 : ℝ) : ℂ) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [h1diag, cfc_diagonal_real]
      ext i j; simp [Real.log_one]
    rw [hlog1, sub_zero, hρ.posSemidef.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    simp
  rw [h1, hrel1, hρ.trace_eq_one, Complex.one_re, mul_one, Real.log_inv]
  ring

/-- Upper bound `S_bits(ρ ‖ I / d) ≤ log₂ d` for any density matrix `ρ` on `ℂ^ι`. -/
theorem relativeEntropyBitsReal_maximallyMixed_le [Nonempty ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    relativeEntropyBitsReal ρ (maximallyMixed ι) ≤ Real.logb 2 (Fintype.card ι) := by
  have hvn_nonneg : 0 ≤ ρ.vonNeumannEntropy :=
    hρ.posSemidef.vonNeumannEntropy_nonneg (by rw [hρ.trace_eq_one]; simp)
  rw [relativeEntropyBitsReal_eq_div_log_two, Real.logb, relativeEntropyReal_maximallyMixed hρ]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt log_two_pos)

/-- Upper bound `S_bits(ρ ‖ I / 2^M) ≤ M` for any `M`-qubit density matrix `ρ` (eq. (809)). -/
theorem relativeEntropyBitsReal_maximallyMixed_qubits_le {M : ℕ}
    {ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyBitsReal ρ (maximallyMixed (Fin M → Bool)) ≤ (M : ℝ) := by
  have h := relativeEntropyBitsReal_maximallyMixed_le hρ
  have hcard : (Fintype.card (Fin M → Bool) : ℝ) = (2 : ℝ) ^ M := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  exact h

end Papers.arxiv_2208_09178

end



