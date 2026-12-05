module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2212_10710.DiscreteEvolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quantum Birth and Death Processes, Unitary Propagators, and Spectral Amplitudes

Formalization of Section 4 of `arXiv:2212.10710` (`arXiv:2212.10710v1`) on
both finite (`Fin (N + 1)`) and semi-infinite (`ℕ`) state spaces: vertex and eigenlevel Hilbert
bases, spectral decompositions of `ℋ` and `ℋᵈ`, continuous-time Schrödinger evolution
`e^{-i ℋ t}` and discrete-time unitary evolution `U = e^{-i ℋᵈ}`, initial-value expansions,
transition probability amplitudes `Ψ(x, y; t)` and `Ψᵈ(x, y; ℓ)`, and the Wick-rotation
comparison with classical transition probabilities, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.inner_vertexKet`,
  `Papers.arxiv_2212_10710.fin_vertexKet_complete`,
  `Papers.arxiv_2212_10710.nat_vertexKet_hasSum`,
  `Papers.arxiv_2212_10710.fin_eigenKet_eq_sum_vertexKet`,
  `Papers.arxiv_2212_10710.nat_eigenKet_hasSum_vertexKet`,
  `Papers.arxiv_2212_10710.inner_eigenKet`,
  `Papers.arxiv_2212_10710.fin_eigenKet_complete`,
  `Papers.arxiv_2212_10710.nat_eigenKet_hasSum`: orthonormality and completeness of `|x⟩` and
  `‖n⟫` in `ℓ²(V, ℂ)`.
* `Papers.arxiv_2212_10710.finQuantumHamiltonian_eq_spectral`,
  `Papers.arxiv_2212_10710.finDiscreteHamiltonian_eq_spectral`,
  `Papers.arxiv_2212_10710.natQuantumHamiltonian_spectral_hasSum`,
  `Papers.arxiv_2212_10710.natDiscreteHamiltonian_spectral_hasSum`: spectral representations of
  `ℋ` and `ℋᵈ` on `Fin (N + 1)` and `ℕ`.
* `Papers.arxiv_2212_10710.finQuantumHamiltonianComplex`,
  `Papers.arxiv_2212_10710.finQuantumPropagator`,
  `Papers.arxiv_2212_10710.finQuantumState`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude`,
  `Papers.arxiv_2212_10710.finDiscreteHamiltonianComplex`,
  `Papers.arxiv_2212_10710.finDiscreteUnitary`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumState`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude`: finite continuous- and discrete-time
  quantum propagators, Schrödinger equation, unitarity, norm conservation, and spectral formulas.
* `Papers.arxiv_2212_10710.natQuantumUnitaryGroup`,
  `Papers.arxiv_2212_10710.natQuantumState`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude`,
  `Papers.arxiv_2212_10710.natDiscreteUnitary`,
  `Papers.arxiv_2212_10710.natDiscreteQuantumState`,
  `Papers.arxiv_2212_10710.natDiscreteQuantumAmplitude`: semi-infinite unitary evolution on
  `ℓ²(ℕ, ℂ)` and spectral transition amplitudes.
* `Papers.arxiv_2212_10710.finSpectralGeneratingKernel`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_wick_comparison`: analytic-continuation bridge
  comparing `Ψ(x, y; t)` and `𝒫(x, y; t)`.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`), Section 4:
  - `\eqref{xcomp}`, `\eqref{ncomp}` (lines 627–663): `inner_vertexKet`, `fin_vertexKet_complete`,
    `nat_vertexKet_hasSum`, `fin_eigenKet_eq_sum_vertexKet`, `nat_eigenKet_hasSum_vertexKet`,
    `inner_vertexKet_eigenKet`, `inner_eigenKet`, `fin_eigenKet_complete`, `nat_eigenKet_hasSum`,
    `fin_eigenKet_completeness_entry`, `nat_eigenKet_completeness_entry`.
  - `\eqref{Hspec}`–`\eqref{Hdspec}` (lines 664–674): `finQuantumHamiltonian_eq_spectral`,
    `finDiscreteHamiltonian_eq_spectral`, `natQuantumHamiltonian_spectral_hasSum`,
    `natDiscreteHamiltonian_spectral_hasSum`.
  - `\eqref{Scheq}`–`\eqref{inid}` (lines 675–699): `finQuantumState_hasDerivAt`,
    `finQuantumState_schrodinger`, `finQuantumPropagator_mem_unitaryGroup`,
    `finDiscreteUnitary_mem_unitaryGroup`, `finDiscreteUnitary_eq_spectral`,
    `finDiscreteQuantumState_succ`, `finQuantumState_norm_sq`, `finDiscreteQuantumState_norm_sq`,
    `natQuantumState_norm`, `natDiscreteQuantumState_succ`, `natDiscreteQuantumState_norm`.
  - Theorem 4.1 (`\label{theo3}`, `\eqref{inisol}`–`\eqref{psiformd}`, lines 702–740):
    `finQuantumState_eq_spectral`, `finDiscreteQuantumState_eq_spectral`,
    `finQuantumAmplitude_eq_spectral`, `finDiscreteQuantumAmplitude_eq_spectral`,
    `natQuantumState_hasSum_eigenKet`, `natQuantumState_hasSum_double`,
    `natDiscreteQuantumState_hasSum_eigenKet`, `natDiscreteQuantumState_hasSum_double`,
    `natQuantumAmplitude_hasSum`, `natQuantumAmplitude_eq_spectral`,
    `natDiscreteQuantumAmplitude_hasSum`, `natDiscreteQuantumAmplitude_eq_spectral`.
  - Remark 4.2 (lines 790–795): `finSpectralGeneratingKernel`,
    `finQuantumAmplitude_wick_comparison`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset Filter Complex
open scoped ENNReal BigOperators Matrix Topology InnerProductSpace

/-! ### Section 1: Vertex Kets `|x⟩` and Eigenlevel Kets `‖n⟫` in `ℓ²(V, ℂ)` -/

private lemma vertexKet_eq_single {V : Type*} [DecidableEq V] (x : V) :
    vertexKet x = lp.single 2 x (1 : ℂ) := by
  refine lp.ext (funext fun y ↦ ?_)
  by_cases hy : y = x
  · subst hy; simp
  · rw [vertexKet_apply_of_ne hy, lp.single_apply, Pi.single_eq_of_ne hy]

/-- Orthonormality `⟨y | x⟩ = δ_{y,x}` of the vertex basis kets in `ℓ²(V, ℂ)`. -/
theorem inner_vertexKet {V : Type*} [DecidableEq V] (y x : V) :
    ⟪vertexKet y, vertexKet x⟫_ℂ = if y = x then 1 else 0 := by
  rw [vertexKet_eq_single y, lp.inner_single_left]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [vertexKet_apply_of_ne hyx]; simp [hyx]

/-- Coordinate extraction `⟨x | ψ⟩ = ψ(x)` on `ℓ²(V, ℂ)`. -/
@[simp]
theorem inner_vertexKet_left {V : Type*} (x : V) (ψ : lp (fun _ : V ↦ ℂ) 2) :
    ⟪vertexKet x, ψ⟫_ℂ = ψ x := by
  classical
  rw [vertexKet_eq_single x, lp.inner_single_left]; simp

/-- Conjugate coordinate extraction `⟨ψ | x⟩ = conj(ψ(x))` on `ℓ²(V, ℂ)`. -/
@[simp]
theorem inner_vertexKet_right {V : Type*} (ψ : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    ⟪ψ, vertexKet x⟫_ℂ = starRingEnd ℂ (ψ x) := by
  classical
  rw [vertexKet_eq_single x, lp.inner_single_right]; simp

/-- Finite resolution of the identity `ψ = ∑_x ⟨x | ψ⟩ |x⟩` (`∑_x |x⟩⟨x| = 1`) on `Fin (N + 1)`. -/
theorem fin_vertexKet_complete {N : ℕ} (ψ : lp (fun _ : Fin (N + 1) ↦ ℂ) 2) :
    ψ = ∑ x : Fin (N + 1), ⟪vertexKet x, ψ⟫_ℂ • vertexKet x := by
  refine lp.ext (funext fun y ↦ ?_)
  have hsum_apply : ∀ (s : Finset (Fin (N + 1)))
      (f : Fin (N + 1) → lp (fun _ : Fin (N + 1) ↦ ℂ) 2),
      (∑ x ∈ s, f x) y = ∑ x ∈ s, f x y := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a t hat ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum_apply]
  have hterm : ∀ x : Fin (N + 1), (⟪vertexKet x, ψ⟫_ℂ • vertexKet x) y =
      if y = x then ψ x else 0 := fun x ↦ by
    rw [inner_vertexKet_left]
    change ψ x * vertexKet x y = _
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [vertexKet_apply_of_ne hyx, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
  simp_rw [hterm]
  simp

/-- Semi-infinite resolution of the identity `∑'_{x : ℕ} ⟨x | ψ⟩ |x⟩ = ψ` in `ℓ²(ℕ, ℂ)`. -/
theorem nat_vertexKet_hasSum (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun x : ℕ ↦ ⟪vertexKet x, ψ⟫_ℂ • vertexKet x) ψ := by
  have hs := lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ψ
  refine hs.congr_fun fun x ↦ ?_
  rw [inner_vertexKet_left, vertexKet_eq_single x]
  refine lp.ext (funext fun y ↦ ?_)
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [Pi.single_eq_of_ne hyx]

/-- Expansion `‖n⟫ = ∑_x φ̂_n(x) |x⟩` on `Fin (N + 1)`. -/
theorem fin_eigenKet_eq_sum_vertexKet {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    eigenKet (finHilbertBasis B D hBD) n =
      ∑ x : Fin (N + 1), (finPhiHat B D hBD n x : ℂ) • vertexKet x := by
  conv_lhs => rw [fin_vertexKet_complete (eigenKet (finHilbertBasis B D hBD) n)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_vertexKet_left, eigenKet_apply, finHilbertBasis_apply]

/-- Expansion `‖n⟫ = ∑'_{x : ℕ} φ̂_n(x) |x⟩` in `ℓ²(ℕ, ℂ)`. -/
theorem nat_eigenKet_hasSum_vertexKet (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (n : ℕ) :
    HasSum (fun x : ℕ ↦ (phiHat n x : ℂ) • vertexKet x) (eigenKet phiHat n) := by
  refine (nat_vertexKet_hasSum (eigenKet phiHat n)).congr_fun fun x ↦ ?_
  rw [inner_vertexKet_left, eigenKet_apply]

/-- Dual pairing `⟨x ‖ n⟫ = φ̂_n(x)` between vertex and eigenlevel kets. -/
theorem inner_vertexKet_eigenKet {V : Type*} (phiHat : HilbertBasis V ℝ (lp (fun _ : V ↦ ℝ) 2))
    (x n : V) :
    ⟪vertexKet x, eigenKet phiHat n⟫_ℂ = (phiHat n x : ℂ) := by
  rw [inner_vertexKet_left, eigenKet_apply]

/-- Dual pairing `⟨⟨n ‖ x⟩ = φ̂_n(x)` (using reality of `φ̂_n(x)`). -/
theorem inner_eigenKet_vertexKet {V : Type*} (phiHat : HilbertBasis V ℝ (lp (fun _ : V ↦ ℝ) 2))
    (n x : V) :
    ⟪eigenKet phiHat n, vertexKet x⟫_ℂ = (phiHat n x : ℂ) := by
  rw [inner_vertexKet_right, eigenKet_apply, Complex.conj_ofReal]

/-- Orthonormality `⟨⟨m ‖ n⟫ = δ_{m,n}` of the complex eigenlevel kets `‖n⟫`. -/
theorem inner_eigenKet {V : Type*} [DecidableEq V]
    (phiHat : HilbertBasis V ℝ (lp (fun _ : V ↦ ℝ) 2)) (m n : V) :
    ⟪eigenKet phiHat m, eigenKet phiHat n⟫_ℂ = if m = n then 1 else 0 := by
  rw [← complexifyHilbertBasis_apply, ← complexifyHilbertBasis_apply]
  exact (orthonormal_iff_ite.mp (complexifyHilbertBasis phiHat).orthonormal) m n

/-- Finite eigenlevel resolution of the identity `ψ = ∑_n ⟨⟨n ‖ ψ⟩ ‖n⟫` on `Fin (N + 1)`. -/
theorem fin_eigenKet_complete {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (hBD : IsFinBirthDeathRates B D) (ψ : lp (fun _ : Fin (N + 1) ↦ ℂ) 2) :
    ψ = ∑ n : Fin (N + 1),
      ⟪eigenKet (finHilbertBasis B D hBD) n, ψ⟫_ℂ • eigenKet (finHilbertBasis B D hBD) n := by
  have hs := (complexifyHilbertBasis (finHilbertBasis B D hBD)).hasSum_repr ψ
  have heq := hs.unique (hasSum_fintype _)
  refine heq.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [HilbertBasis.repr_apply_apply, complexifyHilbertBasis_apply]

/-- Semi-infinite eigenlevel resolution of the identity `∑'_{n : ℕ} ⟨⟨n ‖ ψ⟩ ‖n⟫ = ψ` in
`ℓ²(ℕ, ℂ)`. -/
theorem nat_eigenKet_hasSum (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ ⟪eigenKet phiHat n, ψ⟫_ℂ • eigenKet phiHat n) ψ := by
  refine ((complexifyHilbertBasis phiHat).hasSum_repr ψ).congr_fun fun n ↦ ?_
  rw [HilbertBasis.repr_apply_apply, complexifyHilbertBasis_apply]

/-- Matrix-element completeness `∑_n ⟨x ‖ n⟫ ⟨⟨n ‖ y⟩ = δ_{x,y}` (`\eqref{ncomp}`) on
`Fin (N + 1)`. -/
theorem fin_eigenKet_completeness_entry {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x y : Fin (N + 1)) :
    (∑ n : Fin (N + 1),
      ⟪vertexKet x, eigenKet (finHilbertBasis B D hBD) n⟫_ℂ *
        ⟪eigenKet (finHilbertBasis B D hBD) n, vertexKet y⟫_ℂ) =
      if x = y then 1 else 0 := by
  simp_rw [inner_vertexKet_eigenKet, inner_eigenKet_vertexKet, finHilbertBasis_apply,
    ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, finPhiHat_complete hBD x y]
  split_ifs <;> simp

/-- Matrix-element completeness `∑'_{n : ℕ} ⟨x ‖ n⟫ ⟨⟨n ‖ y⟩ = δ_{x,y}` (`\eqref{ncomp}`) on `ℕ`. -/
theorem nat_eigenKet_completeness_entry (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (x y : ℕ) :
    HasSum (fun n : ℕ ↦ ⟪vertexKet x, eigenKet phiHat n⟫_ℂ * ⟪eigenKet phiHat n, vertexKet y⟫_ℂ)
      (if x = y then 1 else 0) := by
  rcases natHilbertBasis_complete phiHat x y with ⟨hsum, htsum⟩
  have hc := Complex.ofRealCLM.hasSum hsum.hasSum
  rw [htsum] at hc
  have hval : Complex.ofRealCLM (if x = y then (1 : ℝ) else 0) = if x = y then (1 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [hval] at hc
  refine hc.congr_fun fun n ↦ ?_
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, inner_vertexKet_eigenKet,
    inner_eigenKet_vertexKet]

/-! ### Section 2: Spectral Representations of `ℋ` and `ℋᵈ` (`\eqref{Hspec}`, `\eqref{Hdspec}`) -/

/-- Spectral representation `ℋ_{x,y} = ∑_n ℰ(n) φ̂_n(x) φ̂_n(y)` (`\eqref{Hspec}`) on
`Fin (N + 1)`. -/
theorem finQuantumHamiltonian_eq_spectral {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x y : Fin (N + 1)) :
    finQuantumHamiltonian B D x y =
      ∑ n : Fin (N + 1),
        finEigenvalue B D hBD n * finPhiHat B D hBD n x * finPhiHat B D hBD n y := by
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun z n ↦ finPhiHat B D hBD n z
  have hUUt : U * Uᵀ = 1 := by
    have hUtU : Uᵀ * U = 1 := by
      ext n m; rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [U] using finPhiHat_orthonormal hBD n m
    exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUtU
  have hHU : finQuantumHamiltonian B D * U = U * Matrix.diagonal (finEigenvalue B D hBD) := by
    ext z n; rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, mul_comm] using
      congr_fun (finQuantumHamiltonian_mulVec_finPhiHat hBD n) z
  have hH : finQuantumHamiltonian B D =
      U * Matrix.diagonal (finEigenvalue B D hBD) * Uᵀ := by
    calc finQuantumHamiltonian B D
        = finQuantumHamiltonian B D * (U * Uᵀ) := by rw [hUUt, Matrix.mul_one]
      _ = (finQuantumHamiltonian B D * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal (finEigenvalue B D hBD) * Uᵀ := by rw [hHU]
  conv_lhs => rw [hH]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_diagonal]
  simp only [U, Matrix.of_apply, Matrix.transpose_apply]
  ring

/-- Spectral representation `ℋᵈ_{x,y} = ∑_n ℰᵈ(n) φ̂_n(x) φ̂_n(y)` (`\eqref{Hdspec}`) on
`Fin (N + 1)`. -/
theorem finDiscreteHamiltonian_eq_spectral {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (x y : Fin (N + 1)) :
    finDiscreteHamiltonian b d x y =
      ∑ n : Fin (N + 1),
        finEigenvalue b d hBD n * finPhiHat b d hBD n x * finPhiHat b d hBD n y := by
  rw [finDiscreteHamiltonian_eq_quantumHamiltonian]
  exact finQuantumHamiltonian_eq_spectral hBD x y

private lemma natQuantumHamiltonianApply_realVertexKet_support (B D : ℕ → ℝ) (y z : ℕ)
    (hz : z ∉ ({y - 1, y, y + 1} : Finset ℕ)) :
    natQuantumHamiltonianApply B D (realVertexKet y) z = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  rcases hz with ⟨hz1, hz2, hz3⟩
  have hv0 : (realVertexKet y : ℕ → ℝ) z = 0 := realVertexKet_apply_of_ne hz2
  have hv1 : (realVertexKet y : ℕ → ℝ) (z + 1) = 0 :=
    realVertexKet_apply_of_ne (fun h ↦ hz1 (by omega))
  rw [natQuantumHamiltonianApply_apply, hv0, hv1]
  split_ifs with hz0
  · ring
  · have hvm1 : (realVertexKet y : ℕ → ℝ) (z - 1) = 0 :=
      realVertexKet_apply_of_ne (fun h ↦ hz3 (by omega))
    rw [hvm1]
    ring

private lemma natQuantumHamiltonianApply_realVertexKet_memℓp (B D : ℕ → ℝ) (y : ℕ) :
    Memℓp (natQuantumHamiltonianApply B D (realVertexKet y)) 2 := by
  refine memℓp_gen (hasSum_sum_of_ne_finset_zero (s := {y - 1, y, y + 1}) fun z hz ↦ ?_).summable
  rw [natQuantumHamiltonianApply_realVertexKet_support B D y z hz, norm_zero,
    Real.zero_rpow (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)]

private lemma natQuantumHamiltonianApply_realVertexKet_inner {B D : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates B D) (u : ℕ → ℝ) (y : ℕ) :
    (∑' z : ℕ, u z * natQuantumHamiltonianApply B D (realVertexKet y) z) =
      natQuantumHamiltonianApply B D u y := by
  rcases (isNatBirthDeathRates_iff B D).mp hBD with ⟨_, hD0, _⟩
  rw [tsum_eq_sum (s := {y - 1, y, y + 1}) fun z hz ↦ by
    rw [natQuantumHamiltonianApply_realVertexKet_support B D y z hz, mul_zero]]
  have hket : ∀ a b : ℕ, (realVertexKet a : ℕ → ℝ) b = if b = a then 1 else 0 := fun a b ↦ by
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba, realVertexKet_apply_of_ne hba]
  rcases y with _ | _ | m
  · have hs : ({0 - 1, 0, 0 + 1} : Finset ℕ) = {0, 1} := by decide
    rw [hs, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [natQuantumHamiltonianApply_apply, hket, hD0]
    norm_num
    ring
  · have hs : ({1 - 1, 1, 1 + 1} : Finset ℕ) = {0, 1, 2} := by decide
    rw [hs]
    rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [natQuantumHamiltonianApply_apply, hket, hD0]
    norm_num
    ring
  · have hs : ({m + 2 - 1, m + 2, m + 2 + 1} : Finset ℕ) = {m + 1, m + 2, m + 3} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega : m + 2 ≠ m + 3)]
    have t1 : natQuantumHamiltonianApply B D (realVertexKet (m + 2)) (m + 1) =
        -Real.sqrt (B (m + 1) * D (m + 2)) := by
      rw [natQuantumHamiltonianApply_apply]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [realVertexKet_apply_of_ne (by omega : m + 1 ≠ m + 2),
        realVertexKet_apply_of_ne (by omega : m + 1 - 1 ≠ m + 2),
        show m + 1 + 1 = m + 2 by omega, realVertexKet_apply_self]
      ring
    have t2 : natQuantumHamiltonianApply B D (realVertexKet (m + 2)) (m + 2) =
        B (m + 2) + D (m + 2) := by
      rw [natQuantumHamiltonianApply_apply]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [realVertexKet_apply_self,
        realVertexKet_apply_of_ne (by omega : m + 2 - 1 ≠ m + 2),
        realVertexKet_apply_of_ne (by omega : m + 2 + 1 ≠ m + 2)]
      ring
    have t3 : natQuantumHamiltonianApply B D (realVertexKet (m + 2)) (m + 3) =
        -Real.sqrt (B (m + 2) * D (m + 3)) := by
      rw [natQuantumHamiltonianApply_apply]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [realVertexKet_apply_of_ne (by omega : m + 3 ≠ m + 2),
        show m + 3 - 1 = m + 2 by omega, realVertexKet_apply_self,
        realVertexKet_apply_of_ne (by omega : m + 3 + 1 ≠ m + 2)]
      ring
    have rhs : natQuantumHamiltonianApply B D u (m + 2) =
        (B (m + 2) + D (m + 2)) * u (m + 2) - Real.sqrt (B (m + 1) * D (m + 2)) * u (m + 1) -
          Real.sqrt (B (m + 2) * D (m + 3)) * u (m + 3) := by
      rw [natQuantumHamiltonianApply_apply]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by omega]
    rw [t1, t2, t3, rhs]
    ring

/-- Semi-infinite spectral representation `ℋ_{x,y} = ∑'_{n : ℕ} E(n) φ̂_n(x) φ̂_n(y)`
(`\eqref{Hspec}`) on `ℓ²(ℕ, ℝ)`. -/
theorem natQuantumHamiltonian_spectral_hasSum {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {E : ℕ → ℝ}
    (hEig : ∀ n x : ℕ, natQuantumHamiltonianApply B D (phiHat n) x = E n * phiHat n x)
    (x y : ℕ) :
    HasSum (fun n : ℕ ↦ E n * phiHat n x * phiHat n y)
      (natQuantumHamiltonianApply B D (realVertexKet y) x) := by
  let hy : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨natQuantumHamiltonianApply B D (realVertexKet y),
      natQuantumHamiltonianApply_realVertexKet_memℓp B D y⟩
  have hinner_n : ∀ n : ℕ, ⟪phiHat n, hy⟫_ℝ = E n * phiHat n y := fun n ↦ by
    rw [lp.inner_eq_tsum]
    have hc : (fun z : ℕ ↦ inner ℝ (phiHat n z) (hy z)) =
        fun z : ℕ ↦ phiHat n z * natQuantumHamiltonianApply B D (realVertexKet y) z :=
      funext fun z ↦ mul_comm _ _
    rw [hc, natQuantumHamiltonianApply_realVertexKet_inner hBD (phiHat n) y, hEig n y]
  have hinner_x : ∀ n : ℕ, ⟪realVertexKet x, phiHat n⟫_ℝ = phiHat n x := fun n ↦ by
    have hex : realVertexKet x = lp.single 2 x (1 : ℝ) :=
      lp.ext (funext fun z ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · rw [realVertexKet_apply_of_ne hzx, lp.single_apply, Pi.single_eq_of_ne hzx])
    rw [hex, lp.inner_single_left]; simp
  have hs := phiHat.summable_inner_mul_inner (realVertexKet x) hy
  have ht := phiHat.tsum_inner_mul_inner (realVertexKet x) hy
  have hex : realVertexKet x = lp.single 2 x (1 : ℝ) :=
    lp.ext (funext fun z ↦ by
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [realVertexKet_apply_of_ne hzx, lp.single_apply, Pi.single_eq_of_ne hzx])
  have hval : ⟪realVertexKet x, hy⟫_ℝ = natQuantumHamiltonianApply B D (realVertexKet y) x := by
    rw [hex, lp.inner_single_left]; simp [hy]
  rw [hval] at ht
  have hcongr : (fun n : ℕ ↦ ⟪realVertexKet x, phiHat n⟫_ℝ * ⟪phiHat n, hy⟫_ℝ) =
      fun n : ℕ ↦ E n * phiHat n x * phiHat n y :=
    funext fun n ↦ by rw [hinner_x n, hinner_n n]; ring
  rw [hcongr] at hs ht
  exact ht ▸ hs.hasSum

/-- Semi-infinite spectral representation `ℋᵈ_{x,y} = ∑'_{n : ℕ} Eᵈ(n) φ̂_n(x) φ̂_n(y)`
(`\eqref{Hdspec}`) on `ℓ²(ℕ, ℝ)`. -/
theorem natDiscreteHamiltonian_spectral_hasSum {b d : ℕ → ℝ} (hBD : IsNatBirthDeathRates b d)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {Ed : ℕ → ℝ}
    (hEig : ∀ n x : ℕ, natDiscreteHamiltonianApply b d (phiHat n) x = Ed n * phiHat n x)
    (x y : ℕ) :
    HasSum (fun n : ℕ ↦ Ed n * phiHat n x * phiHat n y)
      (natDiscreteHamiltonianApply b d (realVertexKet y) x) := by
  simp_rw [natDiscreteHamiltonianApply_eq_quantumHamiltonianApply] at hEig ⊢
  exact natQuantumHamiltonian_spectral_hasSum hBD phiHat hEig x y

/-! ### Section 3: Finite Continuous & Discrete Quantum Propagators and Theorem 4.1 -/

/-- Complexified finite quantum Hamiltonian matrix `ℋ_ℂ` on `Fin (N + 1)`. -/
def finQuantumHamiltonianComplex {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (finQuantumHamiltonian B D).map Complex.ofReal

theorem finQuantumHamiltonianComplex_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finQuantumHamiltonianComplex B D = (finQuantumHamiltonian B D).map Complex.ofReal := by
  rfl

@[simp]
theorem finQuantumHamiltonianComplex_apply {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (x y : Fin (N + 1)) :
    finQuantumHamiltonianComplex B D x y = (finQuantumHamiltonian B D x y : ℂ) := by
  rfl

/-- Continuous-time quantum propagator `e^{-i ℋ t}` on `Fin (N + 1)`. -/
def finQuantumPropagator {N : ℕ} (B D : Fin (N + 1) → ℝ) (t : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • finQuantumHamiltonianComplex B D)

theorem finQuantumPropagator_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finQuantumPropagator B D = fun t : ℝ ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • finQuantumHamiltonianComplex B D) := by
  rfl

@[simp]
theorem finQuantumPropagator_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (t : ℝ)
    (x y : Fin (N + 1)) :
    finQuantumPropagator B D t x y =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • finQuantumHamiltonianComplex B D) x y := by
  rfl

/-- Continuous-time quantum state `ψ(x; t) = (e^{-i ℋ t} φ)(x)` on `Fin (N + 1)`. -/
def finQuantumState {N : ℕ} (B D : Fin (N + 1) → ℝ) (φ : Fin (N + 1) → ℂ) (t : ℝ) :
    Fin (N + 1) → ℂ :=
  finQuantumPropagator B D t *ᵥ φ

theorem finQuantumState_def {N : ℕ} (B D : Fin (N + 1) → ℝ) (φ : Fin (N + 1) → ℂ) :
    finQuantumState B D φ = fun t ↦ finQuantumPropagator B D t *ᵥ φ := by
  rfl

@[simp]
theorem finQuantumState_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (φ : Fin (N + 1) → ℂ)
    (t : ℝ) (x : Fin (N + 1)) :
    finQuantumState B D φ t x = (finQuantumPropagator B D t *ᵥ φ) x := by
  rfl

/-- Continuous-time quantum transition amplitude `Ψ(x, y; t) = ⟨x | e^{-i ℋ t} | y⟩`
on `Fin (N + 1)`. -/
def finQuantumAmplitude {N : ℕ} (B D : Fin (N + 1) → ℝ) (t : ℝ) (x y : Fin (N + 1)) : ℂ :=
  finQuantumPropagator B D t x y

theorem finQuantumAmplitude_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finQuantumAmplitude B D = fun t x y ↦ finQuantumPropagator B D t x y := by
  rfl

@[simp]
theorem finQuantumAmplitude_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (t : ℝ)
    (x y : Fin (N + 1)) :
    finQuantumAmplitude B D t x y = finQuantumPropagator B D t x y := by
  rfl

/-- Complexified finite discrete-time quantum Hamiltonian `ℋᵈ_ℂ` on `Fin (N + 1)`. -/
def finDiscreteHamiltonianComplex {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (finDiscreteHamiltonian b d).map Complex.ofReal

theorem finDiscreteHamiltonianComplex_def {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finDiscreteHamiltonianComplex b d = (finDiscreteHamiltonian b d).map Complex.ofReal := by
  rfl

@[simp]
theorem finDiscreteHamiltonianComplex_apply {N : ℕ} (b d : Fin (N + 1) → ℝ)
    (x y : Fin (N + 1)) :
    finDiscreteHamiltonianComplex b d x y = (finDiscreteHamiltonian b d x y : ℂ) := by
  rfl

/-- One-step discrete quantum unitary matrix `U = e^{-i ℋᵈ}` (`\eqref{Udef}`) on `Fin (N + 1)`. -/
def finDiscreteUnitary {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  NormedSpace.exp ((-Complex.I) • finDiscreteHamiltonianComplex b d)

theorem finDiscreteUnitary_def {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finDiscreteUnitary b d =
      NormedSpace.exp ((-Complex.I) • finDiscreteHamiltonianComplex b d) := by
  rfl

/-- Discrete-time quantum state `ψᵈ(x; ℓ) = (U^ℓ φᵈ)(x)` on `Fin (N + 1)`. -/
def finDiscreteQuantumState {N : ℕ} (b d : Fin (N + 1) → ℝ) (φd : Fin (N + 1) → ℂ) (ℓ : ℕ) :
    Fin (N + 1) → ℂ :=
  (finDiscreteUnitary b d ^ ℓ) *ᵥ φd

theorem finDiscreteQuantumState_def {N : ℕ} (b d : Fin (N + 1) → ℝ) (φd : Fin (N + 1) → ℂ) :
    finDiscreteQuantumState b d φd = fun ℓ ↦ (finDiscreteUnitary b d ^ ℓ) *ᵥ φd := by
  rfl

@[simp]
theorem finDiscreteQuantumState_apply {N : ℕ} (b d : Fin (N + 1) → ℝ) (φd : Fin (N + 1) → ℂ)
    (ℓ : ℕ) (x : Fin (N + 1)) :
    finDiscreteQuantumState b d φd ℓ x = ((finDiscreteUnitary b d ^ ℓ) *ᵥ φd) x := by
  rfl

/-- Discrete-time quantum transition amplitude `Ψᵈ(x, y; ℓ) = (U^ℓ)_{x,y}` on `Fin (N + 1)`. -/
def finDiscreteQuantumAmplitude {N : ℕ} (b d : Fin (N + 1) → ℝ) (ℓ : ℕ)
    (x y : Fin (N + 1)) : ℂ :=
  (finDiscreteUnitary b d ^ ℓ) x y

theorem finDiscreteQuantumAmplitude_def {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finDiscreteQuantumAmplitude b d = fun ℓ x y ↦ (finDiscreteUnitary b d ^ ℓ) x y := by
  rfl

@[simp]
theorem finDiscreteQuantumAmplitude_apply {N : ℕ} (b d : Fin (N + 1) → ℝ) (ℓ : ℕ)
    (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude b d ℓ x y = (finDiscreteUnitary b d ^ ℓ) x y := by
  rfl

private lemma finQuantumHamiltonianComplex_conjTranspose {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    (finQuantumHamiltonianComplex B D)ᴴ = finQuantumHamiltonianComplex B D := by
  ext x y
  simp only [Matrix.conjTranspose_apply, finQuantumHamiltonianComplex_apply, star_def,
    Complex.conj_ofReal]
  exact congr_arg Complex.ofReal
    (congr_fun (congr_fun (finQuantumHamiltonian_isSymm B D).eq x) y)

/-- Spectral expansion `e^{-i ℋ t}_{x,y} = ∑_n e^{-i ℰ(n) t} φ̂_n(x) φ̂_n(y)` (`\eqref{psiform}`)
on `Fin (N + 1)`. -/
theorem finQuantumAmplitude_eq_spectral {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (t : ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D t x y =
      ∑ n : Fin (N + 1),
        Complex.exp (-Complex.I * (finEigenvalue B D hBD n : ℂ) * (t : ℂ)) *
          (finPhiHat B D hBD n x : ℂ) * (finPhiHat B D hBD n y : ℂ) := by
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.of fun z n ↦ (finPhiHat B D hBD n z : ℂ)
  have hUtU : Uᵀ * U = 1 := by
    ext n m; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [U, Matrix.transpose_apply, Matrix.of_apply, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, finPhiHat_orthonormal hBD n m]
    split_ifs <;> simp
  have hUUt : U * Uᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUtU
  let uU : (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)ˣ := ⟨U, Uᵀ, hUUt, hUtU⟩
  have hHU : finQuantumHamiltonianComplex B D * U =
      U * Matrix.diagonal (fun n ↦ (finEigenvalue B D hBD n : ℂ)) := by
    ext z n; rw [Matrix.mul_diagonal]
    have hz := congr_fun (finQuantumHamiltonian_mulVec_finPhiHat hBD n) z
    simp only [Matrix.mul_apply, finQuantumHamiltonianComplex_apply, U, Matrix.of_apply,
      ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    exact congr_arg Complex.ofReal (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hz)
  have hconj : (-Complex.I * (t : ℂ)) • finQuantumHamiltonianComplex B D =
      uU.val * Matrix.diagonal
        (fun n ↦ -Complex.I * (finEigenvalue B D hBD n : ℂ) * (t : ℂ)) * uU⁻¹.val := by
    have hsmul : ((-Complex.I * (t : ℂ)) • finQuantumHamiltonianComplex B D) * uU.val =
        uU.val * Matrix.diagonal
          (fun n ↦ -Complex.I * (finEigenvalue B D hBD n : ℂ) * (t : ℂ)) := by
      change ((-Complex.I * (t : ℂ)) • finQuantumHamiltonianComplex B D) * U = _
      rw [Matrix.smul_mul, hHU]; ext a b
      simp only [Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]; ring
    have hmul := congr_arg (· * uU⁻¹.val) hsmul
    rwa [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hmul
  have huU_val : uU.val = U := rfl
  have huU_inv : uU⁻¹.val = Uᵀ := rfl
  rw [finQuantumAmplitude_apply, finQuantumPropagator_apply, hconj, Matrix.exp_units_conj,
    huU_val, huU_inv, Matrix.exp_diagonal, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_diagonal]
  simp only [U, Matrix.of_apply, Matrix.transpose_apply, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  ring

/-- Symmetry `Ψ(x, y; t) = Ψ(y, x; t)` of the finite quantum transition amplitude. -/
theorem finQuantumAmplitude_symm {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (t : ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D t x y = finQuantumAmplitude B D t y x := by
  rw [finQuantumAmplitude_eq_spectral hBD, finQuantumAmplitude_eq_spectral hBD]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Initial condition `Ψ(x, y; 0) = δ_{x,y}` of the finite quantum amplitude. -/
theorem finQuantumAmplitude_zero {N : ℕ} (B D : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D 0 x y = if x = y then 1 else 0 := by
  simp [finQuantumAmplitude_apply, finQuantumPropagator_apply, NormedSpace.exp_zero,
    Matrix.one_apply]

/-- Unitarity `e^{-i ℋ t} ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ` of the finite propagator. -/
theorem finQuantumPropagator_mem_unitaryGroup {N : ℕ} (B D : Fin (N + 1) → ℝ) (t : ℝ) :
    finQuantumPropagator B D t ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := by
  let X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    (-Complex.I * (t : ℂ)) • finQuantumHamiltonianComplex B D
  have hX : Xᴴ = -X := by
    dsimp [X]
    rw [Matrix.conjTranspose_smul, finQuantumHamiltonianComplex_conjTranspose]
    have hst : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by
      simp [Complex.conj_ofReal]
    rw [hst, neg_smul]
  rw [Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hX,
    ← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

/-- Unitarity `U = e^{-i ℋᵈ} ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ` (`\eqref{Udef}`). -/
theorem finDiscreteUnitary_mem_unitaryGroup {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finDiscreteUnitary b d ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := by
  have heq : finDiscreteUnitary b d = finQuantumPropagator b d 1 := by
    rw [finDiscreteUnitary_def, finDiscreteHamiltonianComplex_def,
      finDiscreteHamiltonian_eq_quantumHamiltonian, ← finQuantumHamiltonianComplex_def]
    change _ = NormedSpace.exp ((-Complex.I * ((1 : ℝ) : ℂ)) • finQuantumHamiltonianComplex b d)
    simp
  rw [heq]
  exact finQuantumPropagator_mem_unitaryGroup b d 1

/-- Bridge identifying `U^ℓ` with the continuous-time propagator `e^{-i ℋ ℓ}` at `t = ℓ`. -/
theorem finDiscreteUnitary_pow_eq_propagator {N : ℕ} (b d : Fin (N + 1) → ℝ) (ℓ : ℕ) :
    finDiscreteUnitary b d ^ ℓ = finQuantumPropagator b d (ℓ : ℝ) := by
  induction ℓ with
  | zero =>
    ext x y
    simp [finQuantumPropagator_apply, NormedSpace.exp_zero]
  | succ m ih =>
    rw [pow_succ, ih, finDiscreteUnitary_def, finDiscreteHamiltonianComplex_def,
      finDiscreteHamiltonian_eq_quantumHamiltonian, ← finQuantumHamiltonianComplex_def]
    change NormedSpace.exp ((-Complex.I * (m : ℂ)) • finQuantumHamiltonianComplex b d) *
        NormedSpace.exp ((-Complex.I) • finQuantumHamiltonianComplex b d) =
      NormedSpace.exp ((-Complex.I * ((m + 1 : ℕ) : ℂ)) • finQuantumHamiltonianComplex b d)
    have hcomm : Commute
        ((-Complex.I * (m : ℂ)) • finQuantumHamiltonianComplex b d)
        ((-Complex.I) • finQuantumHamiltonianComplex b d) :=
      (Commute.refl (finQuantumHamiltonianComplex b d)).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    congr 2; push_cast; ring

/-- Spectral decomposition `U_{x,y} = ∑_n e^{-i ℰᵈ(n)} φ̂_n(x) φ̂_n(y)` (`\eqref{Udef}`) on
`Fin (N + 1)`. -/
theorem finDiscreteUnitary_eq_spectral {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (x y : Fin (N + 1)) :
    finDiscreteUnitary b d x y =
      ∑ n : Fin (N + 1),
        Complex.exp (-Complex.I * (finEigenvalue b d hBD n : ℂ)) *
          (finPhiHat b d hBD n x : ℂ) * (finPhiHat b d hBD n y : ℂ) := by
  have h1 := congr_fun (congr_fun (finDiscreteUnitary_pow_eq_propagator b d 1) x) y
  rw [pow_one, Nat.cast_one] at h1
  rw [h1, ← finQuantumAmplitude_apply, finQuantumAmplitude_eq_spectral hBD 1 x y]
  simp

/-- Spectral expansion `Ψᵈ(x, y; ℓ) = ∑_n e^{-i ℰᵈ(n) ℓ} φ̂_n(x) φ̂_n(y)` (`\eqref{psiformd}`)
on `Fin (N + 1)`. -/
theorem finDiscreteQuantumAmplitude_eq_spectral {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude b d ℓ x y =
      ∑ n : Fin (N + 1),
        Complex.exp (-Complex.I * (finEigenvalue b d hBD n : ℂ) * (ℓ : ℂ)) *
          (finPhiHat b d hBD n x : ℂ) * (finPhiHat b d hBD n y : ℂ) := by
  rw [finDiscreteQuantumAmplitude_apply, finDiscreteUnitary_pow_eq_propagator]
  exact finQuantumAmplitude_eq_spectral hBD (ℓ : ℝ) x y

/-- Symmetry `Ψᵈ(x, y; ℓ) = Ψᵈ(y, x; ℓ)` of the discrete quantum transition amplitude. -/
theorem finDiscreteQuantumAmplitude_symm {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude b d ℓ x y = finDiscreteQuantumAmplitude b d ℓ y x := by
  rw [finDiscreteQuantumAmplitude_eq_spectral hBD, finDiscreteQuantumAmplitude_eq_spectral hBD]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- One-step recurrence `ψᵈ(ℓ + 1) = U ψᵈ(ℓ)` (`\eqref{Udef}`) on `Fin (N + 1)`. -/
theorem finDiscreteQuantumState_succ {N : ℕ} (b d : Fin (N + 1) → ℝ)
    (φd : Fin (N + 1) → ℂ) (ℓ : ℕ) :
    finDiscreteQuantumState b d φd (ℓ + 1) =
      finDiscreteUnitary b d *ᵥ finDiscreteQuantumState b d φd ℓ := by
  change (finDiscreteUnitary b d ^ (ℓ + 1)) *ᵥ φd =
    finDiscreteUnitary b d *ᵥ ((finDiscreteUnitary b d ^ ℓ) *ᵥ φd)
  rw [pow_succ', Matrix.mulVec_mulVec]

/-- Spectral initial-value formula `ψ(x; t) = ∑_{n, z} e^{-i ℰ(n) t} φ̂_n(x) φ̂_n(z) φ(z)`
(`\eqref{inisol}`–`\eqref{inisol2}`) on `Fin (N + 1)`. -/
theorem finQuantumState_eq_spectral {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (φ : Fin (N + 1) → ℂ) (t : ℝ) (x : Fin (N + 1)) :
    finQuantumState B D φ t x =
      ∑ n : Fin (N + 1),
        Complex.exp (-Complex.I * (finEigenvalue B D hBD n : ℂ) * (t : ℂ)) *
          (finPhiHat B D hBD n x : ℂ) *
          ∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z := by
  rw [finQuantumState_apply, Matrix.mulVec, dotProduct]
  simp_rw [← finQuantumAmplitude_apply, finQuantumAmplitude_eq_spectral hBD t x, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- Spectral initial-value formula `ψᵈ(x; ℓ) = ∑_{n, z} e^{-i ℰᵈ(n) ℓ} φ̂_n(x) φ̂_n(z) φᵈ(z)`
(`\eqref{inisold}`–`\eqref{inisol2d}`) on `Fin (N + 1)`. -/
theorem finDiscreteQuantumState_eq_spectral {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (φd : Fin (N + 1) → ℂ) (ℓ : ℕ) (x : Fin (N + 1)) :
    finDiscreteQuantumState b d φd ℓ x =
      ∑ n : Fin (N + 1),
        Complex.exp (-Complex.I * (finEigenvalue b d hBD n : ℂ) * (ℓ : ℂ)) *
          (finPhiHat b d hBD n x : ℂ) *
          ∑ z : Fin (N + 1), (finPhiHat b d hBD n z : ℂ) * φd z := by
  rw [finDiscreteQuantumState_apply, Matrix.mulVec, dotProduct]
  simp_rw [← finDiscreteQuantumAmplitude_apply, finDiscreteQuantumAmplitude_eq_spectral hBD ℓ x,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- Time derivative `∂_t ψ(x; t) = -i (ℋ ψ(t))(x)` on `Fin (N + 1)`. -/
theorem finQuantumState_hasDerivAt {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (φ : Fin (N + 1) → ℂ) (t : ℝ) (x : Fin (N + 1)) :
    HasDerivAt (fun s ↦ finQuantumState B D φ s x)
      (-Complex.I * (finQuantumHamiltonianComplex B D *ᵥ finQuantumState B D φ t) x) t := by
  have heq : (fun s : ℝ ↦ finQuantumState B D φ s x) = fun s : ℝ ↦
      ∑ n : Fin (N + 1),
        Complex.exp (-Complex.I * (finEigenvalue B D hBD n : ℂ) * (s : ℂ)) *
          (finPhiHat B D hBD n x : ℂ) *
          ∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z :=
    funext fun s ↦ finQuantumState_eq_spectral hBD φ s x
  rw [heq]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ n : Fin (N + 1),
        Complex.exp (-Complex.I * (finEigenvalue B D hBD n : ℂ) * (s : ℂ)) *
          (finPhiHat B D hBD n x : ℂ) *
          ∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z)
      (∑ n : Fin (N + 1),
        (Complex.exp (-Complex.I * (finEigenvalue B D hBD n : ℂ) * (t : ℂ)) *
          (-Complex.I * (finEigenvalue B D hBD n : ℂ))) *
          (finPhiHat B D hBD n x : ℂ) *
          ∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z) t := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hlin : HasDerivAt
        (fun s : ℝ ↦ -Complex.I * (finEigenvalue B D hBD n : ℂ) * (s : ℂ))
        (-Complex.I * (finEigenvalue B D hBD n : ℂ)) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul
        (-Complex.I * (finEigenvalue B D hBD n : ℂ))
    exact (((Complex.hasDerivAt_exp _).comp t hlin).mul_const _).mul_const _
  refine hsum.congr_deriv ?_
  have hvec : finQuantumState B D φ t = ∑ n : Fin (N + 1),
      (Complex.exp (-Complex.I * (finEigenvalue B D hBD n : ℂ) * (t : ℂ)) *
        ∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z) •
        fun y ↦ (finPhiHat B D hBD n y : ℂ) := by
    ext y; rw [finQuantumState_eq_spectral hBD φ t y, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hvec, Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hmul : (finQuantumHamiltonianComplex B D *ᵥ fun y ↦ (finPhiHat B D hBD n y : ℂ)) x =
      (finEigenvalue B D hBD n : ℂ) * (finPhiHat B D hBD n x : ℂ) := by
    have hx := congr_fun (finQuantumHamiltonian_mulVec_finPhiHat hBD n) x
    simp only [Matrix.mulVec, dotProduct, finQuantumHamiltonianComplex_apply,
      ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    exact congr_arg Complex.ofReal hx
  rw [hmul]; ring

/-- Schrödinger equation `i ∂_t ψ(x; t) = (ℋ ψ(t))(x)` (`\eqref{Scheq}`) on `Fin (N + 1)`. -/
theorem finQuantumState_schrodinger {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (φ : Fin (N + 1) → ℂ) (t : ℝ) (x : Fin (N + 1)) :
    Complex.I * deriv (fun s ↦ finQuantumState B D φ s x) t =
      (finQuantumHamiltonianComplex B D *ᵥ finQuantumState B D φ t) x := by
  rw [(finQuantumState_hasDerivAt hBD φ t x).deriv, ← mul_assoc, mul_neg, Complex.I_mul_I,
    neg_neg, one_mul]

private lemma unitary_mulVec_norm_sq {N : ℕ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ) (v : Fin (N + 1) → ℂ) :
    (∑ x : Fin (N + 1), ‖(U *ᵥ v) x‖ ^ 2) = ∑ z : Fin (N + 1), ‖v z‖ ^ 2 := by
  have hstarU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h1 : (∑ x : Fin (N + 1), ((‖(U *ᵥ v) x‖ ^ 2 : ℝ) : ℂ)) =
      ∑ z : Fin (N + 1), ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := fun w ↦ by
      rw [← Complex.normSq_eq_norm_sq, mul_comm, star_def, Complex.mul_conj]
    simp_rw [hnorm]
    calc ∑ x : Fin (N + 1), star ((U *ᵥ v) x) * (U *ᵥ v) x
        = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := rfl
      _ = (star v ᵥ* Uᴴ ᵥ* U) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      _ = star v ⬝ᵥ v := by rw [Matrix.vecMul_vecMul, hstarU, Matrix.vecMul_one]
      _ = ∑ z : Fin (N + 1), star (v z) * v z := rfl
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum] using h1)

/-- Norm conservation `∑_x ‖ψ(x; t)‖² = ∑_z ‖φ(z)‖²` (`\eqref{inic}`) on `Fin (N + 1)`. -/
theorem finQuantumState_norm_sq {N : ℕ} (B D : Fin (N + 1) → ℝ) (φ : Fin (N + 1) → ℂ) (t : ℝ) :
    (∑ x : Fin (N + 1), ‖finQuantumState B D φ t x‖ ^ 2) = ∑ z : Fin (N + 1), ‖φ z‖ ^ 2 :=
  unitary_mulVec_norm_sq (finQuantumPropagator_mem_unitaryGroup B D t) φ

/-- Norm conservation `∑_x ‖ψᵈ(x; ℓ)‖² = ∑_z ‖φᵈ(z)‖²` (`\eqref{inid}`) on `Fin (N + 1)`. -/
theorem finDiscreteQuantumState_norm_sq {N : ℕ} (b d : Fin (N + 1) → ℝ)
    (φd : Fin (N + 1) → ℂ) (ℓ : ℕ) :
    (∑ x : Fin (N + 1), ‖finDiscreteQuantumState b d φd ℓ x‖ ^ 2) =
      ∑ z : Fin (N + 1), ‖φd z‖ ^ 2 :=
  unitary_mulVec_norm_sq (Submonoid.pow_mem _ (finDiscreteUnitary_mem_unitaryGroup b d) ℓ) φd

/-- Total branching probability `∑_x ‖Ψ(x, y; t)‖² = 1` on `Fin (N + 1)`. -/
theorem finQuantumAmplitude_sum_norm_sq {N : ℕ} (B D : Fin (N + 1) → ℝ) (t : ℝ)
    (y : Fin (N + 1)) :
    (∑ x : Fin (N + 1), ‖finQuantumAmplitude B D t x y‖ ^ 2) = 1 := by
  let δy : Fin (N + 1) → ℂ := fun z ↦ if z = y then 1 else 0
  have hcol : ∀ x : Fin (N + 1), finQuantumAmplitude B D t x y =
      finQuantumState B D δy t x := fun x ↦ by
    simp [finQuantumState_apply, Matrix.mulVec, dotProduct, δy]
  simp_rw [hcol]
  rw [finQuantumState_norm_sq, Finset.sum_eq_single y]
  · simp [δy]
  · intro z _ hzy; simp [δy, hzy]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Total discrete branching probability `∑_x ‖Ψᵈ(x, y; ℓ)‖² = 1` on `Fin (N + 1)`. -/
theorem finDiscreteQuantumAmplitude_sum_norm_sq {N : ℕ} (b d : Fin (N + 1) → ℝ) (ℓ : ℕ)
    (y : Fin (N + 1)) :
    (∑ x : Fin (N + 1), ‖finDiscreteQuantumAmplitude b d ℓ x y‖ ^ 2) = 1 := by
  let δy : Fin (N + 1) → ℂ := fun z ↦ if z = y then 1 else 0
  have hcol : ∀ x : Fin (N + 1), finDiscreteQuantumAmplitude b d ℓ x y =
      finDiscreteQuantumState b d δy ℓ x := fun x ↦ by
    simp [finDiscreteQuantumState_apply, Matrix.mulVec, dotProduct, δy]
  simp_rw [hcol]
  rw [finDiscreteQuantumState_norm_sq, Finset.sum_eq_single y]
  · simp [δy]
  · intro z _ hzy; simp [δy, hzy]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-! ### Section 4: Semi-Infinite Quantum Evolution on `ℓ²(ℕ, ℂ)` -/

private lemma norm_exp_neg_I_mul_real (a : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ))‖ = 1 := by
  have heq : -Complex.I * (a : ℂ) = (-a : ℝ) * Complex.I := by push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (-a)

private lemma memℓp_phase_mul (E : ℕ → ℝ) (t : ℝ) (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * c n) 2 := by
  have hc : Memℓp (fun n : ℕ ↦ c n) 2 := lp.memℓp c
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hc ⊢
  refine hc.congr fun n ↦ ?_
  have hnorm : ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (E n : ℂ) * (t : ℂ) = -Complex.I * ((E n * t : ℝ) : ℂ) by
      push_cast; ring]
    exact norm_exp_neg_I_mul_real (E n * t)
  rw [norm_mul, hnorm, one_mul]

private def diagPhaseIso (E : ℕ → ℝ) (t : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun c := ⟨fun n ↦ Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * c n,
    memℓp_phase_mul E t c⟩
  map_add' c₁ c₂ := lp.ext (funext fun n ↦ mul_add _ (c₁ n) (c₂ n))
  map_smul' α c := lp.ext (funext fun n ↦ by
    change _ * (α * c n) = α * (_ * c n); ring)
  invFun c := ⟨fun n ↦ Complex.exp (-Complex.I * (E n : ℂ) * ((-t : ℝ) : ℂ)) * c n,
    memℓp_phase_mul E (-t) c⟩
  left_inv c := lp.ext (funext fun n ↦ by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    have hz : -Complex.I * (E n : ℂ) * ((-t : ℝ) : ℂ) + -Complex.I * (E n : ℂ) * (t : ℂ) = 0 := by
      push_cast; ring
    rw [hz, Complex.exp_zero, one_mul])
  right_inv c := lp.ext (funext fun n ↦ by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    have hz : -Complex.I * (E n : ℂ) * (t : ℂ) + -Complex.I * (E n : ℂ) * ((-t : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hz, Complex.exp_zero, one_mul])
  norm_map' c := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    apply Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _)
    let pc : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun n ↦ Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * c n, memℓp_phase_mul E t c⟩
    change ‖pc‖ ^ (2 : ℝ≥0∞).toReal = ‖c‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
    congr 1; funext n
    have hnorm : ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (E n : ℂ) * (t : ℂ) = -Complex.I * ((E n * t : ℝ) : ℂ) by
        push_cast; ring]
      exact norm_exp_neg_I_mul_real (E n * t)
    change ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * c n‖ ^ (2 : ℝ≥0∞).toReal = _
    rw [norm_mul, hnorm, one_mul]

/-- Spectral unitary propagator `e^{-i ℋ t}` on `ℓ²(ℕ, ℂ)` built from `phiHat` and real spectrum
`E : ℕ → ℝ`. -/
def natQuantumUnitaryGroup (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (complexifyHilbertBasis phiHat).repr.trans
    ((diagPhaseIso E t).trans (complexifyHilbertBasis phiHat).repr.symm)

/-- Semi-infinite continuous-time quantum state `|ψ(t)⟩ = e^{-i ℋ t} |ψ(0)⟩` in `ℓ²(ℕ, ℂ)`. -/
def natQuantumState (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (t : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  natQuantumUnitaryGroup phiHat E t ψ₀

theorem natQuantumState_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) :
    natQuantumState phiHat E ψ₀ = fun t ↦ natQuantumUnitaryGroup phiHat E t ψ₀ := by
  rfl

/-- Norm preservation `‖|ψ(t)⟩‖ = ‖|ψ(0)⟩‖` (`\eqref{inic}`) on `ℓ²(ℕ, ℂ)`. -/
@[simp]
theorem natQuantumState_norm (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (t : ℝ) :
    ‖natQuantumState phiHat E ψ₀ t‖ = ‖ψ₀‖ :=
  (natQuantumUnitaryGroup phiHat E t).norm_map ψ₀

/-- Semi-infinite continuous-time transition amplitude `Ψ(x, y; t) = ⟨x | e^{-i ℋ t} | y⟩`. -/
def natQuantumAmplitude (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) (x y : ℕ) : ℂ :=
  ⟪vertexKet x, natQuantumState phiHat E (vertexKet y) t⟫_ℂ

theorem natQuantumAmplitude_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (E : ℕ → ℝ) :
    natQuantumAmplitude phiHat E = fun t x y ↦
      ⟪vertexKet x, natQuantumState phiHat E (vertexKet y) t⟫_ℂ := by
  rfl

@[simp]
theorem natQuantumAmplitude_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) (x y : ℕ) :
    natQuantumAmplitude phiHat E t x y =
      ⟪vertexKet x, natQuantumState phiHat E (vertexKet y) t⟫_ℂ := by
  rfl

/-- One-step discrete quantum unitary `U = e^{-i ℋᵈ}` (`\eqref{Udef}`) on `ℓ²(ℕ, ℂ)`. -/
def natDiscreteUnitary (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (Ed : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  natQuantumUnitaryGroup phiHat Ed 1

/-- Semi-infinite discrete-time quantum state `|ψᵈ(ℓ)⟩ = U^ℓ |ψᵈ(0)⟩` in `ℓ²(ℕ, ℂ)`. -/
def natDiscreteQuantumState (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (ℓ : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  natQuantumState phiHat Ed ψ₀ (ℓ : ℝ)

theorem natDiscreteQuantumState_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) :
    natDiscreteQuantumState phiHat Ed ψ₀ = fun ℓ : ℕ ↦ natQuantumState phiHat Ed ψ₀ (ℓ : ℝ) := by
  rfl

/-- Semi-infinite discrete-time transition amplitude `Ψᵈ(x, y; ℓ) = ⟨x | U^ℓ | y⟩`. -/
def natDiscreteQuantumAmplitude (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ℓ : ℕ) (x y : ℕ) : ℂ :=
  ⟪vertexKet x, natDiscreteQuantumState phiHat Ed (vertexKet y) ℓ⟫_ℂ

theorem natDiscreteQuantumAmplitude_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) :
    natDiscreteQuantumAmplitude phiHat Ed = fun (ℓ : ℕ) x y ↦
      ⟪vertexKet x, natDiscreteQuantumState phiHat Ed (vertexKet y) ℓ⟫_ℂ := by
  rfl

@[simp]
theorem natDiscreteQuantumAmplitude_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ℓ : ℕ) (x y : ℕ) :
    natDiscreteQuantumAmplitude phiHat Ed ℓ x y =
      ⟪vertexKet x, natDiscreteQuantumState phiHat Ed (vertexKet y) ℓ⟫_ℂ := by
  rfl

private lemma repr_natQuantumState (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (t : ℝ) (n : ℕ) :
    (complexifyHilbertBasis phiHat).repr (natQuantumState phiHat E ψ₀ t) n =
      Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * ⟪eigenKet phiHat n, ψ₀⟫_ℂ := by
  change (complexifyHilbertBasis phiHat).repr
    ((complexifyHilbertBasis phiHat).repr.symm
      (diagPhaseIso E t ((complexifyHilbertBasis phiHat).repr ψ₀))) n = _
  rw [(complexifyHilbertBasis phiHat).repr.apply_symm_apply]
  change Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
    (complexifyHilbertBasis phiHat).repr ψ₀ n = _
  rw [HilbertBasis.repr_apply_apply, complexifyHilbertBasis_apply]

/-- Unitary group law `e^{-i ℋ (t + s)} = e^{-i ℋ t} ∘ e^{-i ℋ s}` on `ℓ²(ℕ, ℂ)`. -/
theorem natQuantumState_add (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (t s : ℝ) :
    natQuantumState phiHat E ψ₀ (t + s) =
      natQuantumUnitaryGroup phiHat E t (natQuantumState phiHat E ψ₀ s) := by
  apply (complexifyHilbertBasis phiHat).repr.injective
  refine lp.ext (funext fun n ↦ ?_)
  change (complexifyHilbertBasis phiHat).repr (natQuantumState phiHat E ψ₀ (t + s)) n =
    (complexifyHilbertBasis phiHat).repr
      (natQuantumState phiHat E (natQuantumState phiHat E ψ₀ s) t) n
  rw [repr_natQuantumState, repr_natQuantumState]
  have hin : ⟪eigenKet phiHat n, natQuantumState phiHat E ψ₀ s⟫_ℂ =
      Complex.exp (-Complex.I * (E n : ℂ) * (s : ℂ)) * ⟪eigenKet phiHat n, ψ₀⟫_ℂ := by
    nth_rw 1 [← complexifyHilbertBasis_apply]
    rw [← HilbertBasis.repr_apply_apply, repr_natQuantumState]
  rw [hin, ← mul_assoc, ← Complex.exp_add]
  have hts : -Complex.I * (E n : ℂ) * ((t + s : ℝ) : ℂ) =
      -Complex.I * (E n : ℂ) * (t : ℂ) + -Complex.I * (E n : ℂ) * (s : ℂ) := by
    push_cast; ring
  rw [hts]

/-- One-step recurrence `|ψᵈ(ℓ + 1)⟩ = U |ψᵈ(ℓ)⟩` (`\eqref{Udef}`) on `ℓ²(ℕ, ℂ)`. -/
theorem natDiscreteQuantumState_succ (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (ℓ : ℕ) :
    natDiscreteQuantumState phiHat Ed ψ₀ (ℓ + 1) =
      natDiscreteUnitary phiHat Ed (natDiscreteQuantumState phiHat Ed ψ₀ ℓ) := by
  change natQuantumState phiHat Ed ψ₀ ((ℓ + 1 : ℕ) : ℝ) =
    natQuantumUnitaryGroup phiHat Ed 1 (natQuantumState phiHat Ed ψ₀ (ℓ : ℝ))
  rw [Nat.cast_add, Nat.cast_one, add_comm (ℓ : ℝ) 1]
  exact natQuantumState_add phiHat Ed ψ₀ 1 (ℓ : ℝ)

/-- Norm preservation `‖|ψᵈ(ℓ)⟩‖ = ‖|ψᵈ(0)⟩‖` (`\eqref{inid}`) on `ℓ²(ℕ, ℂ)`. -/
@[simp]
theorem natDiscreteQuantumState_norm (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (ℓ : ℕ) :
    ‖natDiscreteQuantumState phiHat Ed ψ₀ ℓ‖ = ‖ψ₀‖ :=
  natQuantumState_norm phiHat Ed ψ₀ (ℓ : ℝ)

/-- Eigenket series solution `|ψ(t)⟩ = ∑'_{n : ℕ} e^{-i E(n) t} ⟨⟨n ‖ ψ(0)⟩ ‖n⟫` (`\eqref{inisol}`)
in `ℓ²(ℕ, ℂ)`. -/
theorem natQuantumState_hasSum_eigenKet (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (t : ℝ) :
    HasSum (fun n : ℕ ↦
      (Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * ⟪eigenKet phiHat n, ψ₀⟫_ℂ) •
        eigenKet phiHat n)
      (natQuantumState phiHat E ψ₀ t) := by
  refine ((complexifyHilbertBasis phiHat).hasSum_repr (natQuantumState phiHat E ψ₀ t)).congr_fun
    fun n ↦ ?_
  rw [repr_natQuantumState, complexifyHilbertBasis_apply]

/-- Double-sum initial-value expansion `\eqref{inisol2}` on `ℓ²(ℕ, ℂ)` when `ψ₀` is `ℓ²`. -/
theorem natQuantumState_hasSum_double (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (t : ℝ) :
    HasSum (fun n : ℕ ↦
      (Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
        ∑' z : ℕ, (phiHat n z : ℂ) * ψ₀ z) • eigenKet phiHat n)
      (natQuantumState phiHat E ψ₀ t) := by
  refine (natQuantumState_hasSum_eigenKet phiHat E ψ₀ t).congr_fun fun n ↦ ?_
  have hin : ⟪eigenKet phiHat n, ψ₀⟫_ℂ = ∑' z : ℕ, (phiHat n z : ℂ) * ψ₀ z := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun z ↦ ?_
    rw [RCLike.inner_apply, eigenKet_apply, starRingEnd_apply, star_def, Complex.conj_ofReal,
      mul_comm]
  rw [hin]

/-- Discrete eigenket series solution `\eqref{inisold}` in `ℓ²(ℕ, ℂ)`. -/
theorem natDiscreteQuantumState_hasSum_eigenKet
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (ℓ : ℕ) :
    HasSum (fun n : ℕ ↦
      (Complex.exp (-Complex.I * (Ed n : ℂ) * (ℓ : ℂ)) * ⟪eigenKet phiHat n, ψ₀⟫_ℂ) •
        eigenKet phiHat n)
      (natDiscreteQuantumState phiHat Ed ψ₀ ℓ) :=
  natQuantumState_hasSum_eigenKet phiHat Ed ψ₀ (ℓ : ℝ)

/-- Discrete double-sum initial-value expansion `\eqref{inisol2d}` in `ℓ²(ℕ, ℂ)`. -/
theorem natDiscreteQuantumState_hasSum_double
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) (ℓ : ℕ) :
    HasSum (fun n : ℕ ↦
      (Complex.exp (-Complex.I * (Ed n : ℂ) * (ℓ : ℂ)) *
        ∑' z : ℕ, (phiHat n z : ℂ) * ψ₀ z) • eigenKet phiHat n)
      (natDiscreteQuantumState phiHat Ed ψ₀ ℓ) :=
  natQuantumState_hasSum_double phiHat Ed ψ₀ (ℓ : ℝ)

/-- Convergent spectral series `∑'_{n : ℕ} e^{-i E(n) t} φ̂_n(x) φ̂_n(y) = Ψ(x, y; t)`
(`\eqref{psiform}`) on `ℕ`. -/
theorem natQuantumAmplitude_hasSum (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) (x y : ℕ) :
    HasSum (fun n : ℕ ↦
      Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * (phiHat n x : ℂ) * (phiHat n y : ℂ))
      (natQuantumAmplitude phiHat E t x y) := by
  have hmap := (innerSL ℂ (vertexKet x)).hasSum
    (natQuantumState_hasSum_eigenKet phiHat E (vertexKet y) t)
  rw [innerSL_apply_apply, ← natQuantumAmplitude_apply] at hmap
  refine hmap.congr_fun fun n ↦ ?_
  simp only [innerSL_apply_apply, inner_smul_right, inner_eigenKet_vertexKet,
    inner_vertexKet_eigenKet]
  ring

/-- Spectral `tsum` formula for `Ψ(x, y; t)` (`\eqref{psiform}`) on `ℕ`. -/
theorem natQuantumAmplitude_eq_spectral (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) (x y : ℕ) :
    natQuantumAmplitude phiHat E t x y =
      ∑' n : ℕ,
        Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * (phiHat n x : ℂ) * (phiHat n y : ℂ) :=
  (natQuantumAmplitude_hasSum phiHat E t x y).tsum_eq.symm

/-- Symmetry `Ψ(x, y; t) = Ψ(y, x; t)` on `ℕ`. -/
theorem natQuantumAmplitude_symm (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) (x y : ℕ) :
    natQuantumAmplitude phiHat E t x y = natQuantumAmplitude phiHat E t y x := by
  rw [natQuantumAmplitude_eq_spectral, natQuantumAmplitude_eq_spectral]
  exact tsum_congr fun n ↦ by ring

/-- Convergent spectral series `∑'_{n : ℕ} e^{-i Eᵈ(n) ℓ} φ̂_n(x) φ̂_n(y) = Ψᵈ(x, y; ℓ)`
(`\eqref{psiformd}`) on `ℕ`. -/
theorem natDiscreteQuantumAmplitude_hasSum (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ℓ : ℕ) (x y : ℕ) :
    HasSum (fun n : ℕ ↦
      Complex.exp (-Complex.I * (Ed n : ℂ) * (ℓ : ℂ)) * (phiHat n x : ℂ) * (phiHat n y : ℂ))
      (natDiscreteQuantumAmplitude phiHat Ed ℓ x y) :=
  natQuantumAmplitude_hasSum phiHat Ed (ℓ : ℝ) x y

/-- Spectral `tsum` formula for `Ψᵈ(x, y; ℓ)` (`\eqref{psiformd}`) on `ℕ`. -/
theorem natDiscreteQuantumAmplitude_eq_spectral
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (Ed : ℕ → ℝ) (ℓ : ℕ) (x y : ℕ) :
    natDiscreteQuantumAmplitude phiHat Ed ℓ x y =
      ∑' n : ℕ,
        Complex.exp (-Complex.I * (Ed n : ℂ) * (ℓ : ℂ)) * (phiHat n x : ℂ) * (phiHat n y : ℂ) :=
  (natDiscreteQuantumAmplitude_hasSum phiHat Ed ℓ x y).tsum_eq.symm

/-! ### Section 5: Remark 4.2 — Wick-Rotation Comparison of `Ψ(x, y; t)` and `𝒫(x, y; t)` -/

/-- Complex-time spectral generating kernel
`G(z; x, y) = ∑_n e^{-ℰ(n) z} φ̂_n(x) φ̂_n(y)` unifying quantum and classical propagators on
`Fin (N + 1)`. -/
def finSpectralGeneratingKernel {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (z : ℂ) (x y : Fin (N + 1)) : ℂ :=
  ∑ n : Fin (N + 1),
    Complex.exp (-(finEigenvalue B D hBD n : ℂ) * z) *
      (finPhiHat B D hBD n x : ℂ) * (finPhiHat B D hBD n y : ℂ)

theorem finSpectralGeneratingKernel_def {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (hBD : IsFinBirthDeathRates B D) :
    finSpectralGeneratingKernel B D hBD = fun z x y ↦
      ∑ n : Fin (N + 1),
        Complex.exp (-(finEigenvalue B D hBD n : ℂ) * z) *
          (finPhiHat B D hBD n x : ℂ) * (finPhiHat B D hBD n y : ℂ) := by
  rfl

/-- Remark 4.2 (`main.tex:790–795`): `Ψ(x, y; t) = G(i t; x, y)` whereas
`𝒫(x, y; t) = φ̂₀(x) φ̂₀(y)⁻¹ G(t; x, y)`. -/
theorem finQuantumAmplitude_wick_comparison {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (t : ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D t x y =
        finSpectralGeneratingKernel B D hBD (Complex.I * (t : ℂ)) x y ∧
      (finClassicalTransition B D t x y : ℂ) =
        (finPhiHat B D hBD 0 x : ℂ) * (finPhiHat B D hBD 0 y : ℂ)⁻¹ *
          finSpectralGeneratingKernel B D hBD (t : ℂ) x y := by
  refine ⟨?_, ?_⟩
  · rw [finQuantumAmplitude_eq_spectral hBD, finSpectralGeneratingKernel_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hz : -Complex.I * (finEigenvalue B D hBD n : ℂ) * (t : ℂ) =
        -(finEigenvalue B D hBD n : ℂ) * (Complex.I * (t : ℂ)) := by ring
    rw [hz]
  · rw [finClassicalTransition_eq_spectral hBD, finSpectralGeneratingKernel_def]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_exp,
      Complex.ofReal_neg, mul_assoc]

end Papers.arxiv_2212_10710
