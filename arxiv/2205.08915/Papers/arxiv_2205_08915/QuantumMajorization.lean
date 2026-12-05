module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2205_08915.ClassicalMajorization
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Quantum Majorization, Marginal Average Sets, and Trace Distance Contraction

This module formalizes unitary equivalence, random-unitary quantum majorization, base-2 Hartley
entropy (alongside canonical `Matrix.vonNeumannEntropyTwo` and `Matrix.traceDist`), the marginal
average set $S_n(\rho)$ with its subsystem-permutation symmetrization characterization, and
trace-distance partial-trace contraction from Henrik Wilming, *"Correlations in typicality and an
affirmative solution to the exact catalytic entropy conjecture"*, `arXiv:2205.08915v1`.

## Main declarations

* `Papers.arxiv_2205_08915.UnitarilyEquiv`, `Papers.arxiv_2205_08915.QuantumMajorizes`,
  `Papers.arxiv_2205_08915.quantumMajorizes_iff_exists_unitary_weights`
* `Papers.arxiv_2205_08915.hartleyEntropyBase2`,
  `Papers.arxiv_2205_08915.traceDistInf`,
  `Papers.arxiv_2205_08915.tensorPower`, `Papers.arxiv_2205_08915.avgMarginal`
* `Papers.arxiv_2205_08915.marginalAverageSet`,
  `Papers.arxiv_2205_08915.mem_marginalAverageSet_iff_of_isDensityMatrix`,
  `Papers.arxiv_2205_08915.mem_marginalAverageSet_iff_exists_uniform_marginals`
* `Papers.arxiv_2205_08915.traceDist_eq_traceNorm_div_two`,
  `Papers.arxiv_2205_08915.traceDist_marginal_le`,
  `Papers.arxiv_2205_08915.traceDist_avgMarginal_le`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v1`):

* Lines 167–188 (von Neumann entropy base 2, unitary equivalence, and random-unitary majorization):
  `UnitarilyEquiv`, `QuantumMajorizes`, `quantumMajorizes_iff_exists_unitary_weights`,
  `hartleyEntropyBase2` (with canonical `Matrix.vonNeumannEntropyTwo`).
* Lines 231–240 (Definition 3 of $S_n(\rho)$ and subsystem permutation symmetrization):
  `tensorPower`, `avgMarginal`, `marginalAverageSet`,
  `mem_marginalAverageSet_iff_exists_uniform_marginals`.
* Lines 252–276 (Lemma 5 `\label{lemma:typ}` trace distance to a set and channel contraction):
  `traceDistInf`, `traceDist_marginal_le`, `traceDist_avgMarginal_le` (with canonical
  `Matrix.traceDist`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Function InformationTheory Matrix ProbabilityTheory
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2205_08915

/-! ### 1. Unitary orbit, quantum majorization, entropies, and trace distance -/

section BasicDefinitions

variable {d : Type*}

/-- Two square complex matrices `ρ` and `σ` are unitarily equivalent if `σ = U ρ U†` for some
unitary matrix `U ∈ unitaryGroup d ℂ`. -/
def UnitarilyEquiv [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) : Prop :=
  ∃ U : Matrix.unitaryGroup d ℂ, σ = U.1 * ρ * star U.1

/-- Definitional expansion of `UnitarilyEquiv`. -/
theorem unitarilyEquiv_def [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    UnitarilyEquiv ρ σ ↔ ∃ U : Matrix.unitaryGroup d ℂ, σ = U.1 * ρ * star U.1 := by rfl

/-- Quantum majorization (`ρ ⪰ σ`): `ρ` quantum-majorizes `σ` if `σ` lies in the convex hull of
the unitary orbit of `ρ`. -/
def QuantumMajorizes [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) : Prop :=
  σ ∈ convexHull ℝ {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ}

/-- Definitional expansion of `QuantumMajorizes`. -/
theorem quantumMajorizes_def [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    QuantumMajorizes ρ σ ↔ σ ∈ convexHull ℝ {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} := by rfl

/-- The base-2 Hartley (rank) entropy `H₀(ρ) = log₂(rank(ρ))` of a matrix `ρ`. -/
def hartleyEntropyBase2 [Fintype d] (ρ : Matrix d d ℂ) : ℝ :=
  Real.log (ρ.rank : ℝ) / Real.log 2

/-- Definitional expansion of `hartleyEntropyBase2`. -/
theorem hartleyEntropyBase2_def [Fintype d] (ρ : Matrix d d ℂ) :
    hartleyEntropyBase2 ρ = Real.log (ρ.rank : ℝ) / Real.log 2 := by rfl

/-- The infimal trace distance `sInf ((Matrix.traceDist ρ') '' S)` from a matrix `ρ'` to a set
`S` of matrices. -/
def traceDistInf [Fintype d] [DecidableEq d] (ρ' : Matrix d d ℂ) (S : Set (Matrix d d ℂ)) : ℝ :=
  sInf (Matrix.traceDist ρ' '' S)

/-- Definitional expansion of `traceDistInf`. -/
theorem traceDistInf_def [Fintype d] [DecidableEq d] (ρ' : Matrix d d ℂ) (S : Set (Matrix d d ℂ)) :
    traceDistInf ρ' S = sInf (Matrix.traceDist ρ' '' S) := by rfl

/-- The `n`-fold tensor (Kronecker) power `ρ^{⊗ n}` on `Fin n → d`, defined via
`Matrix.piKronecker`. -/
def tensorPower (n : ℕ) (ρ : Matrix d d ℂ) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.piKronecker (fun _ : Fin n ↦ ρ)

/-- Definitional expansion of `tensorPower`. -/
theorem tensorPower_def (n : ℕ) (ρ : Matrix d d ℂ) :
    tensorPower n ρ = Matrix.piKronecker (fun _ : Fin n ↦ ρ) := by rfl

/-- The average single-site marginal `n⁻¹ • ∑ i : Fin n, Tr_{-i}(ρ_n)` of an `n`-partite
matrix `ρ_n`. -/
def avgMarginal {n : ℕ} [Fintype d] (ρ_n : Matrix (Fin n → d) (Fin n → d) ℂ) : Matrix d d ℂ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.marginal i ρ_n

/-- Definitional expansion of `avgMarginal`. -/
theorem avgMarginal_def {n : ℕ} [Fintype d] (ρ_n : Matrix (Fin n → d) (Fin n → d) ℂ) :
    avgMarginal ρ_n = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.marginal i ρ_n := by rfl

/-- The marginal average set
`S_n(ρ) = {n⁻¹ • ∑ i, σ_{i} | ρ^{⊗ n} ⪰ σ, σ ≥ 0, Tr[σ] = 1}` of `n`-partite density matrices `σ`
quantum-majorized by `ρ^{⊗ n}`. -/
def marginalAverageSet (n : ℕ) [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) :
    Set (Matrix d d ℂ) :=
  {ρ' | ∃ σ : Matrix (Fin n → d) (Fin n → d) ℂ,
    QuantumMajorizes (tensorPower n ρ) σ ∧ σ.PosSemidef ∧ σ.trace = 1 ∧ ρ' = avgMarginal σ}

/-- Definitional expansion of `marginalAverageSet`. -/
theorem mem_marginalAverageSet_iff {n : ℕ} [Fintype d] [DecidableEq d]
    {ρ ρ' : Matrix d d ℂ} :
    ρ' ∈ marginalAverageSet n ρ ↔
      ∃ σ : Matrix (Fin n → d) (Fin n → d) ℂ,
        QuantumMajorizes (tensorPower n ρ) σ ∧
          σ.PosSemidef ∧ σ.trace = 1 ∧ ρ' = avgMarginal σ := by rfl

end BasicDefinitions

/-! ### 2. Properties of unitary equivalence and quantum majorization -/

section UnitaryAndMajorizationAPI

variable {d : Type*} [Fintype d] [DecidableEq d]

namespace UnitarilyEquiv

/-- Unitary equivalence is reflexive. -/
@[refl]
theorem refl (ρ : Matrix d d ℂ) : UnitarilyEquiv ρ ρ :=
  ⟨1, by simp⟩

/-- Unitary equivalence is symmetric. -/
@[symm]
theorem symm {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) : UnitarilyEquiv σ ρ := by
  rcases h with ⟨U, rfl⟩
  refine ⟨star U, ?_⟩
  symm
  calc (star U : Matrix.unitaryGroup d ℂ).1 * (U.1 * ρ * star U.1) *
        star (star U : Matrix.unitaryGroup d ℂ).1
      = (star U.1 * U.1) * ρ * (star U.1 * U.1) := by
        simp only [Unitary.coe_star, star_star, Matrix.mul_assoc]
    _ = ρ := by
        rw [Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, Matrix.mul_one]

/-- Unitary equivalence is transitive. -/
@[trans]
theorem trans {ρ σ τ : Matrix d d ℂ} (h₁ : UnitarilyEquiv ρ σ) (h₂ : UnitarilyEquiv σ τ) :
    UnitarilyEquiv ρ τ := by
  rcases h₁ with ⟨U, rfl⟩
  rcases h₂ with ⟨V, rfl⟩
  refine ⟨V * U, ?_⟩
  simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

/-- For `U ∈ Matrix.unitaryGroup d ℂ`, `U.1ᴴ * U.1 = 1`. -/
theorem unitary_conjTranspose_mul_self (U : Matrix.unitaryGroup d ℂ) :
    U.1ᴴ * U.1 = 1 := by
  rw [← star_eq_conjTranspose]
  exact Unitary.star_mul_self_of_mem U.2

/-- For `U ∈ Matrix.unitaryGroup d ℂ`, `U.1 * U.1ᴴ = 1`. -/
theorem unitary_mul_conjTranspose_self (U : Matrix.unitaryGroup d ℂ) :
    U.1 * U.1ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact Unitary.mul_star_self_of_mem U.2

/-- Unitary equivalence preserves trace. -/
theorem trace_eq {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) : σ.trace = ρ.trace := by
  rcases h with ⟨U, rfl⟩
  rw [star_eq_conjTranspose]
  exact Matrix.trace_conj_of_conjTranspose_mul_self (unitary_conjTranspose_mul_self U) ρ

/-- Unitary equivalence preserves Hermiticity. -/
theorem isHermitian {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) (hρ : ρ.IsHermitian) :
    σ.IsHermitian := by
  rcases h with ⟨U, rfl⟩
  rw [star_eq_conjTranspose]
  exact (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self
    (unitary_conjTranspose_mul_self U)).mpr hρ

/-- Unitary equivalence preserves positive semidefiniteness. -/
theorem posSemidef {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) (hρ : ρ.PosSemidef) :
    σ.PosSemidef := by
  rcases h with ⟨U, rfl⟩
  rw [star_eq_conjTranspose]
  exact hρ.mul_mul_conjTranspose_same U.1

/-- Unitary equivalence preserves the density matrix property. -/
theorem isDensityMatrix {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) (hρ : ρ.IsDensityMatrix) :
    σ.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨h.posSemidef hρ.posSemidef, h.trace_eq.trans hρ.trace⟩

/-- Unitary equivalence preserves the von Neumann entropy. -/
theorem vonNeumannEntropy_eq {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) :
    σ.vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rcases h with ⟨U, rfl⟩
  rw [star_eq_conjTranspose]
  exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self
    (unitary_conjTranspose_mul_self U) ρ

/-- Unitary equivalence preserves the base-2 von Neumann entropy. -/
theorem vonNeumannEntropyTwo_eq {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) :
    σ.vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo := by
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def, h.vonNeumannEntropy_eq]

/-- Reindexing a square matrix along an equivalence `e : d ≃ d` yields a unitarily equivalent
matrix. -/
theorem submatrix_equiv (ρ : Matrix d d ℂ) (e : d ≃ d) :
    UnitarilyEquiv ρ (ρ.submatrix e e) := by
  let W : Matrix d d ℂ := (1 : Matrix d d ℂ).submatrix e id
  have hW_mem : W ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [W, Matrix.mul_apply, Matrix.star_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e i)]
    · simp [e.injective.eq_iff, eq_comm]
    · intro k hk
      simp [hk.symm]
  refine ⟨⟨W, hW_mem⟩, ?_⟩
  ext i j
  simp [W, Matrix.mul_apply, Matrix.one_apply]

end UnitarilyEquiv

/-- The set of matrices quantum-majorized by `ρ` is convex. -/
theorem convex_setOf_quantumMajorizes (ρ : Matrix d d ℂ) :
    Convex ℝ {σ : Matrix d d ℂ | QuantumMajorizes ρ σ} :=
  convex_convexHull ℝ {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ}

/-- Explicit random-unitary ensemble characterization of `QuantumMajorizes`:
`QuantumMajorizes ρ σ` holds iff there exist `m > 0`, a probability distribution `p : Fin m → ℝ`,
and unitaries `U : Fin m → Matrix.unitaryGroup d ℂ` such that
`σ = ∑ i : Fin m, p i • ((U i).1 * ρ * star (U i).1)`. -/
theorem quantumMajorizes_iff_exists_unitary_weights {ρ σ : Matrix d d ℂ} :
    QuantumMajorizes ρ σ ↔
      ∃ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix.unitaryGroup d ℂ),
        0 < m ∧ IsProbDist p ∧ σ = ∑ i : Fin m, p i • ((U i).1 * ρ * star (U i).1) := by
  constructor
  · intro hmaj
    let T : Set (Matrix d d ℂ) :=
      {X | ∃ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix.unitaryGroup d ℂ),
        0 < m ∧ IsProbDist p ∧ X = ∑ i : Fin m, p i • ((U i).1 * ρ * star (U i).1)}
    have hsub : {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} ⊆ T := by
      rintro _ ⟨U₀, rfl⟩
      refine ⟨1, fun _ ↦ 1, fun _ ↦ U₀, zero_lt_one, ?_, by simp⟩
      rw [ProbabilityTheory.isProbDist_iff]
      exact ⟨fun _ ↦ zero_le_one, by simp⟩
    have hconv : Convex ℝ T := by
      rintro X₁ ⟨m₁, p₁, U₁, hm₁, hp₁, rfl⟩ X₂ ⟨m₂, p₂, U₂, _, hp₂, rfl⟩ a b ha hb hab
      let p : Fin (m₁ + m₂) → ℝ :=
        Fin.addCases (fun i ↦ a * p₁ i) (fun j ↦ b * p₂ j)
      refine ⟨m₁ + m₂, p, Fin.addCases U₁ U₂, by omega, ?_, ?_⟩
      · rw [ProbabilityTheory.isProbDist_iff]
        refine ⟨fun k ↦ ?_, ?_⟩
        · refine Fin.addCases (motive := fun k ↦ 0 ≤ p k)
            (fun i ↦ ?_) (fun j ↦ ?_) k
          · simp only [p, Fin.addCases_left]
            exact mul_nonneg ha (hp₁.nonneg i)
          · simp only [p, Fin.addCases_right]
            exact mul_nonneg hb (hp₂.nonneg j)
        · simp only [p]
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, ← mul_sum, hp₁.sum_eq_one,
            hp₂.sum_eq_one, mul_one, hab]
      · simp only [p]
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, mul_smul, ← smul_sum]
    exact convexHull_min hsub hconv hmaj
  · rintro ⟨m, p, U, _, hp, rfl⟩
    rw [quantumMajorizes_def]
    exact mem_convexHull_of_exists_fintype p (fun i ↦ (U i).1 * ρ * star (U i).1)
      hp.nonneg hp.sum_eq_one (fun i ↦ ⟨U i, rfl⟩) rfl

namespace QuantumMajorizes

/-- Every unitarily equivalent matrix is quantum-majorized. -/
theorem of_unitarilyEquiv {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) :
    QuantumMajorizes ρ σ :=
  subset_convexHull ℝ {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} h

/-- Quantum majorization is reflexive. -/
@[refl]
theorem refl (ρ : Matrix d d ℂ) : QuantumMajorizes ρ ρ :=
  of_unitarilyEquiv (UnitarilyEquiv.refl ρ)

/-- Quantum majorization is invariant under unitary conjugation on the right argument. -/
theorem conj_unitary {ρ σ : Matrix d d ℂ} (h : QuantumMajorizes ρ σ)
    (U : Matrix.unitaryGroup d ℂ) :
    QuantumMajorizes ρ (U.1 * σ * star U.1) := by
  let f : Matrix d d ℂ → Matrix d d ℂ := fun X ↦ U.1 * X * star U.1
  have hlin : IsLinearMap ℝ f :=
    { map_add := fun X Y ↦ by simp only [f, Matrix.mul_add, Matrix.add_mul]
      map_smul := fun c X ↦ by simp only [f, Matrix.mul_smul, Matrix.smul_mul] }
  have himg : f σ ∈ convexHull ℝ (f '' {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ}) := by
    rw [← hlin.image_convexHull]
    exact Set.mem_image_of_mem f h
  refine convexHull_mono ?_ himg
  rintro _ ⟨τ, hτ, rfl⟩
  exact hτ.trans ⟨U, rfl⟩

/-- Quantum majorization is transitive. -/
@[trans]
theorem trans {ρ σ τ : Matrix d d ℂ} (h₁ : QuantumMajorizes ρ σ) (h₂ : QuantumMajorizes σ τ) :
    QuantumMajorizes ρ τ := by
  refine convexHull_min ?_ (convex_convexHull ℝ {ω : Matrix d d ℂ | UnitarilyEquiv ρ ω}) h₂
  rintro ω ⟨U, rfl⟩
  exact h₁.conj_unitary U

/-- Quantum majorization is invariant under unitary equivalence on the left. -/
theorem of_unitarilyEquiv_left {ρ₁ ρ₂ σ : Matrix d d ℂ} (hρ : UnitarilyEquiv ρ₁ ρ₂)
    (h : QuantumMajorizes ρ₂ σ) : QuantumMajorizes ρ₁ σ :=
  (of_unitarilyEquiv hρ).trans h

/-- Quantum majorization is invariant under unitary equivalence on the right. -/
theorem of_unitarilyEquiv_right {ρ σ₁ σ₂ : Matrix d d ℂ} (h : QuantumMajorizes ρ σ₁)
    (hσ : UnitarilyEquiv σ₁ σ₂) : QuantumMajorizes ρ σ₂ :=
  h.trans (of_unitarilyEquiv hσ)

/-- Quantum majorization preserves trace. -/
theorem trace_eq {ρ σ : Matrix d d ℂ} (h : QuantumMajorizes ρ σ) : σ.trace = ρ.trace := by
  have hconv : Convex ℝ {X : Matrix d d ℂ | X.trace = ρ.trace} := by
    intro X (hX : X.trace = ρ.trace) Y (hY : Y.trace = ρ.trace) a b _ _ hab
    change (a • X + b • Y).trace = ρ.trace
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX, hY,
      RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, ← add_mul,
      ← RCLike.ofReal_add, hab, RCLike.ofReal_one, one_mul]
  have hsub : {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} ⊆
      {X : Matrix d d ℂ | X.trace = ρ.trace} :=
    fun _ hτ ↦ hτ.trace_eq
  exact convexHull_min hsub hconv h

/-- Quantum majorization preserves Hermiticity. -/
theorem isHermitian {ρ σ : Matrix d d ℂ} (h : QuantumMajorizes ρ σ) (hρ : ρ.IsHermitian) :
    σ.IsHermitian := by
  have hconv : Convex ℝ {X : Matrix d d ℂ | X.IsHermitian} := by
    intro X (hX : X.IsHermitian) Y (hY : Y.IsHermitian) a b _ _ _
    exact (hX.smul (IsSelfAdjoint.all a)).add (hY.smul (IsSelfAdjoint.all b))
  have hsub : {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} ⊆
      {X : Matrix d d ℂ | X.IsHermitian} :=
    fun _ hτ ↦ hτ.isHermitian hρ
  exact convexHull_min hsub hconv h

/-- Quantum majorization preserves positive semidefiniteness. -/
theorem posSemidef {ρ σ : Matrix d d ℂ} (h : QuantumMajorizes ρ σ) (hρ : ρ.PosSemidef) :
    σ.PosSemidef := by
  have hconv : Convex ℝ {X : Matrix d d ℂ | X.PosSemidef} :=
    fun _ (hX : Matrix.PosSemidef _) _ (hY : Matrix.PosSemidef _) _ _ ha hb _ ↦
      (hX.smul ha).add (hY.smul hb)
  have hsub : {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} ⊆
      {X : Matrix d d ℂ | X.PosSemidef} :=
    fun _ hτ ↦ hτ.posSemidef hρ
  exact convexHull_min hsub hconv h

/-- Quantum majorization preserves the density matrix property. -/
theorem isDensityMatrix {ρ σ : Matrix d d ℂ} (h : QuantumMajorizes ρ σ)
    (hρ : ρ.IsDensityMatrix) : σ.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨h.posSemidef hρ.posSemidef, h.trace_eq.trans hρ.trace⟩

/-- Quantum majorization does not decrease the von Neumann entropy of a positive semidefinite
matrix. -/
theorem vonNeumannEntropy_le {ρ σ : Matrix d d ℂ} (h : QuantumMajorizes ρ σ)
    (hρ : ρ.PosSemidef) : ρ.vonNeumannEntropy ≤ σ.vonNeumannEntropy := by
  let S : Set (Matrix d d ℂ) :=
    {X : Matrix d d ℂ | X.PosSemidef ∧ ρ.vonNeumannEntropy ≤ X.vonNeumannEntropy}
  have hconv : Convex ℝ S := by
    intro X (hX : X ∈ S) Y (hY : Y ∈ S) a b ha hb hab
    refine ⟨(hX.1.smul ha).add (hY.1.smul hb), ?_⟩
    have hconc := Matrix.concaveOn_vonNeumannEntropy.2 hX.1 hY.1 ha hb hab
    simp only [smul_eq_mul] at hconc
    have hcomb : a * ρ.vonNeumannEntropy + b * ρ.vonNeumannEntropy = ρ.vonNeumannEntropy := by
      rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hX.2 ha, mul_le_mul_of_nonneg_left hY.2 hb]
  have hsub : {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} ⊆ S :=
    fun _ (hτ : UnitarilyEquiv ρ _) ↦ ⟨hτ.posSemidef hρ, hτ.vonNeumannEntropy_eq.symm.le⟩
  exact (convexHull_min hsub hconv h).2

/-- Quantum majorization does not decrease the base-2 von Neumann entropy of a positive
semidefinite matrix. -/
theorem vonNeumannEntropyTwo_le {ρ σ : Matrix d d ℂ} (h : QuantumMajorizes ρ σ)
    (hρ : ρ.PosSemidef) : ρ.vonNeumannEntropyTwo ≤ σ.vonNeumannEntropyTwo := by
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def]
  exact div_le_div_of_nonneg_right (h.vonNeumannEntropy_le hρ) (Real.log_nonneg one_le_two)

end QuantumMajorizes

omit [DecidableEq d] in
/-- The `n`-fold tensor power of a density matrix is a density matrix. -/
theorem isDensityMatrix_tensorPower {n : ℕ} {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    (tensorPower n ρ).IsDensityMatrix := by
  rw [tensorPower_def, Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.piKronecker fun _ ↦ hρ.posSemidef, ?_⟩
  rw [Matrix.trace_piKronecker]
  simp [hρ.trace]

/-- When `ρ` is a density matrix, any `σ` quantum-majorized by `tensorPower n ρ` is automatically
positive semidefinite of unit trace, simplifying membership in `marginalAverageSet n ρ`. -/
theorem mem_marginalAverageSet_iff_of_isDensityMatrix {n : ℕ} {ρ ρ' : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ρ' ∈ marginalAverageSet n ρ ↔
      ∃ σ : Matrix (Fin n → d) (Fin n → d) ℂ,
        QuantumMajorizes (tensorPower n ρ) σ ∧ ρ' = avgMarginal σ := by
  rw [mem_marginalAverageSet_iff]
  refine ⟨fun ⟨σ, hmaj, _, _, havg⟩ ↦ ⟨σ, hmaj, havg⟩, fun ⟨σ, hmaj, havg⟩ ↦ ?_⟩
  have hσ := hmaj.isDensityMatrix (isDensityMatrix_tensorPower hρ)
  exact ⟨σ, hmaj, hσ.posSemidef, hσ.trace, havg⟩

end UnitaryAndMajorizationAPI

/-! ### 3. Symmetrization lemma for `marginalAverageSet` -/

section Symmetrization

variable {d : Type*}

/-- Coordinate permutation equivalence `(Fin n → d) ≃ (Fin n → d)` induced by a permutation
`π : Equiv.Perm (Fin n)`. -/
def coordPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : (Fin n → d) ≃ (Fin n → d) :=
  Equiv.arrowCongr π (Equiv.refl d)

@[simp]
theorem coordPerm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (ω : Fin n → d) (i : Fin n) :
    coordPerm π ω i = ω (π.symm i) := by rfl

@[simp]
theorem coordPerm_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (coordPerm (d := d) π).symm = coordPerm π.symm := by rfl

/-- Marginal at site `i` of a matrix whose site coordinates are permuted by `coordPerm π`. -/
theorem marginal_submatrix_coordPerm [Fintype d] {n : ℕ} (π : Equiv.Perm (Fin n))
    (Γ : Matrix (Fin n → d) (Fin n → d) ℂ) (i : Fin n) :
    Matrix.marginal i (Γ.submatrix (coordPerm π) (coordPerm π)) =
      Matrix.marginal (π i) Γ := by
  ext a b
  simp only [Matrix.marginal_apply, submatrix_apply]
  let eSub : {j : Fin n // j ≠ i} ≃ {k : Fin n // k ≠ π i} :=
    { toFun := fun j ↦ ⟨π j.1, fun h ↦ j.2 (π.injective h)⟩
      invFun := fun k ↦ ⟨π.symm k.1, fun h ↦ k.2 (by simp [← h])⟩
      left_inv := fun j ↦ Subtype.ext (by simp)
      right_inv := fun k ↦ Subtype.ext (by simp) }
  let eEnv : ({j : Fin n // j ≠ i} → d) ≃ ({k : Fin n // k ≠ π i} → d) :=
    Equiv.arrowCongr eSub (Equiv.refl d)
  rw [← Equiv.sum_comp eEnv]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsplit (c : d) :
      coordPerm π ((Matrix.piSplitRight i fun _ ↦ d).symm (τ, c)) =
        (Matrix.piSplitRight (π i) fun _ ↦ d).symm (eEnv τ, c) := by
    ext k
    by_cases hk : k = π i
    · subst hk
      simp [coordPerm_apply]
    · have hπk : π.symm k ≠ i := fun h ↦ hk (by simp [← h])
      rw [coordPerm_apply, Matrix.piSplitRight_symm_apply_ne hπk,
        Matrix.piSplitRight_symm_apply_ne hk]
      rfl
  rw [hsplit a, hsplit b]

/-- `avgMarginal` is an `ℝ`-linear map. -/
theorem isLinearMap_avgMarginal [Fintype d] (n : ℕ) :
    IsLinearMap ℝ (avgMarginal (n := n) (d := d)) where
  map_add X Y := by
    simp only [avgMarginal_def, Matrix.marginal_add, Finset.sum_add_distrib, smul_add]
  map_smul c X := by
    simp only [avgMarginal_def, Matrix.marginal_smul, ← Finset.smul_sum, smul_comm (n : ℝ)⁻¹ c]

/-- `avgMarginal` is continuous. -/
theorem continuous_avgMarginal [Fintype d] (n : ℕ) :
    Continuous (avgMarginal (n := n) (d := d)) := by
  rw [funext avgMarginal_def]
  exact Continuous.const_smul
    (continuous_finsetSum Finset.univ fun i _ ↦
      Matrix.continuous_marginal (R := ℂ) (α := fun _ : Fin n ↦ d) i)
    (n : ℝ)⁻¹

/-- For `0 < n`, `avgMarginal` maps `n`-partite density matrices to density matrices. -/
theorem isDensityMatrix_avgMarginal [Fintype d] {n : ℕ} (hn : 0 < n)
    {σ : Matrix (Fin n → d) (Fin n → d) ℂ} (hσ : σ.IsDensityMatrix) :
    (avgMarginal σ).IsDensityMatrix := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [avgMarginal_def, Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · have hsum_psd : (∑ i : Fin n, Matrix.marginal i σ).PosSemidef := by
      classical
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero (fun i _ ↦ hσ.posSemidef.marginal)
    exact hsum_psd.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  · rw [Matrix.trace_smul, Matrix.trace_sum]
    simp only [Matrix.trace_marginal, hσ.trace, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, RCLike.real_smul_eq_coe_mul]
    push_cast
    exact inv_mul_cancel₀ hnC

/-- Every element of `marginalAverageSet n ρ` for `0 < n` is a density matrix. -/
theorem marginalAverageSet_subset_isDensityMatrix [Fintype d] [DecidableEq d]
    {n : ℕ} (hn : 0 < n) (ρ : Matrix d d ℂ) :
    marginalAverageSet n ρ ⊆ {τ : Matrix d d ℂ | τ.IsDensityMatrix} := by
  rintro _ ⟨σ, _, hpsd, htr, rfl⟩
  exact isDensityMatrix_avgMarginal hn (Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩)

/-- If every single-site marginal of `ρ_n` equals `ρ'` and `0 < n`, then `avgMarginal ρ_n = ρ'`. -/
theorem avgMarginal_of_forall_marginal_eq [Fintype d] {n : ℕ} (hn : 0 < n)
    {ρ_n : Matrix (Fin n → d) (Fin n → d) ℂ} {ρ' : Matrix d d ℂ}
    (h : ∀ i : Fin n, Matrix.marginal i ρ_n = ρ') :
    avgMarginal ρ_n = ρ' := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [avgMarginal_def]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-- Symmetrization characterization of `marginalAverageSet`: for `0 < n`, a matrix `ρ'` belongs to
`marginalAverageSet n ρ` iff there exists an `n`-partite density matrix `ρ_n` quantum-majorized by
`tensorPower n ρ` whose single-site marginals are all identically equal to `ρ'`. -/
theorem mem_marginalAverageSet_iff_exists_uniform_marginals [Fintype d] [DecidableEq d]
    {n : ℕ} (hn : 0 < n) (ρ ρ' : Matrix d d ℂ) :
    ρ' ∈ marginalAverageSet n ρ ↔
      ∃ ρ_n : Matrix (Fin n → d) (Fin n → d) ℂ,
        QuantumMajorizes (tensorPower n ρ) ρ_n ∧
        ρ_n.IsDensityMatrix ∧
        ∀ i : Fin n, Matrix.marginal i ρ_n = ρ' := by
  refine ⟨fun ⟨ρ_n, hmaj, hpsd, htr, havg⟩ ↦ ?_, fun ⟨ρ_n, hmaj, hdens, hall⟩ ↦
    ⟨ρ_n, hmaj, hdens.posSemidef, hdens.trace, (avgMarginal_of_forall_marginal_eq hn hall).symm⟩⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hdens : ρ_n.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩
  let σ : Fin n → Matrix (Fin n → d) (Fin n → d) ℂ := fun k ↦
    ρ_n.submatrix (coordPerm (Equiv.addRight k)) (coordPerm (Equiv.addRight k))
  let ρ_sym : Matrix (Fin n → d) (Fin n → d) ℂ := (n : ℝ)⁻¹ • ∑ k : Fin n, σ k
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_w : ∑ _k ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0]
  have hmaj_sym : QuantumMajorizes (tensorPower n ρ) ρ_sym := by
    have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        σ k ∈ {X : Matrix (Fin n → d) (Fin n → d) ℂ | QuantumMajorizes (tensorPower n ρ) X} :=
      fun k _ ↦ hmaj.of_unitarilyEquiv_right
        (UnitarilyEquiv.submatrix_equiv ρ_n (coordPerm (Equiv.addRight k)))
    have hcomb : ∑ k : Fin n, (n : ℝ)⁻¹ • σ k ∈
        {X : Matrix (Fin n → d) (Fin n → d) ℂ | QuantumMajorizes (tensorPower n ρ) X} :=
      (convex_setOf_quantumMajorizes (tensorPower n ρ)).sum_mem
        (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) hsum_w hmem
    rwa [← Finset.smul_sum] at hcomb
  have hdens_sym : ρ_sym.IsDensityMatrix := by
    have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        σ k ∈ {X : Matrix (Fin n → d) (Fin n → d) ℂ | X.IsDensityMatrix} :=
      fun k _ ↦ (UnitarilyEquiv.submatrix_equiv ρ_n
        (coordPerm (Equiv.addRight k))).isDensityMatrix hdens
    have hcomb := Matrix.convex_setOf_isDensityMatrix.sum_mem
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) hsum_w hmem
    rwa [← Finset.smul_sum] at hcomb
  refine ⟨ρ_sym, hmaj_sym, hdens_sym, fun i ↦ ?_⟩
  have hmarg : Matrix.marginal i ρ_sym =
      (n : ℝ)⁻¹ • ∑ k : Fin n, Matrix.marginal (i + k) ρ_n := by
    simp only [ρ_sym, σ, Matrix.marginal_smul]
    congr 1
    have hsum : Matrix.marginal i (∑ k : Fin n,
          ρ_n.submatrix (coordPerm (Equiv.addRight k)) (coordPerm (Equiv.addRight k))) =
        ∑ k : Fin n, Matrix.marginal i
          (ρ_n.submatrix (coordPerm (Equiv.addRight k)) (coordPerm (Equiv.addRight k))) := by
      ext a b
      simp only [Matrix.marginal_apply, Matrix.sum_apply]
      rw [Finset.sum_comm]
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ ↦
      marginal_submatrix_coordPerm (Equiv.addRight k) ρ_n i
  rw [hmarg, havg, avgMarginal_def]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j ↦ Matrix.marginal j ρ_n)

end Symmetrization

/-! ### 4. Trace distance bridge and partial-trace contraction -/

section TraceDistance

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Bridge between canonical `Matrix.traceDist` (`schattenNorm 1 (ρ - σ) / 2`) and Day–So
`Matrix.traceNorm (ρ - σ) / 2`. -/
theorem traceDist_eq_traceNorm_div_two (ρ σ : Matrix d d ℂ) :
    Matrix.traceDist ρ σ = Matrix.traceNorm (ρ - σ) / 2 := by
  rw [Matrix.traceDist_def, Matrix.schattenNorm_one, ← Matrix.traceNorm_eq_sum_singularValues]

/-- For any `τ ∈ S`, `traceDistInf ρ' S ≤ Matrix.traceDist ρ' τ`. -/
theorem traceDistInf_le_of_mem {ρ' τ : Matrix d d ℂ} {S : Set (Matrix d d ℂ)} (hτ : τ ∈ S) :
    traceDistInf ρ' S ≤ Matrix.traceDist ρ' τ :=
  csInf_le ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact Matrix.traceDist_nonneg ρ' σ⟩ ⟨τ, hτ, rfl⟩

/-- `traceDistInf ρ' S` is nonnegative for every set `S` of matrices. -/
theorem traceDistInf_nonneg (ρ' : Matrix d d ℂ) (S : Set (Matrix d d ℂ)) :
    0 ≤ traceDistInf ρ' S := by
  rw [traceDistInf_def]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact le_csInf (hne.image _) (by rintro _ ⟨σ, _, rfl⟩; exact Matrix.traceDist_nonneg ρ' σ)

/-- Lifting a unitary matrix on site `i` via `Matrix.subsystemLift` yields a multipartite unitary
matrix. -/
theorem subsystemLift_mem_unitaryGroup {n : ℕ} (i : Fin n) {U : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    Matrix.subsystemLift (α := fun _ : Fin n ↦ d) i U ∈
      Matrix.unitaryGroup (Fin n → d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [← Matrix.subsystemLift_conjTranspose, ← Matrix.subsystemLift_mul, hU,
    Matrix.subsystemLift_one]

omit [DecidableEq d] in
/-- Contraction of trace norm under single-site partial trace (`Matrix.marginal`): for any
`n`-partite matrix `Δ` and site `i : Fin n`, `(Matrix.marginal i Δ).traceNorm ≤ Δ.traceNorm`. -/
theorem traceNorm_marginal_le {n : ℕ} (i : Fin n)
    (Δ : Matrix (Fin n → d) (Fin n → d) ℂ) :
    (Matrix.marginal i Δ).traceNorm ≤ Δ.traceNorm := by
  classical
  obtain ⟨P, hP, hP_psd⟩ := Matrix.exists_unitary_mul_posSemidef (Matrix.marginal i Δ)
  have hPlift : Matrix.subsystemLift (α := fun _ : Fin n ↦ d) i P ∈
      Matrix.unitaryGroup (Fin n → d) ℂ :=
    subsystemLift_mem_unitaryGroup i hP
  calc (Matrix.marginal i Δ).traceNorm
      = (P * Matrix.marginal i Δ).traceNorm :=
        (Matrix.traceNorm_unitary_mul ⟨P, hP⟩ (Matrix.marginal i Δ)).symm
    _ = RCLike.re (P * Matrix.marginal i Δ).trace := hP_psd.traceNorm_eq_re_trace
    _ = RCLike.re (Matrix.subsystemLift i P * Δ).trace :=
        congrArg RCLike.re (Matrix.trace_mul_marginal i P Δ)
    _ ≤ Δ.traceNorm := Matrix.re_trace_unitary_mul_le_traceNorm Δ hPlift

/-- Contraction of trace distance under single-site partial trace (`Matrix.marginal`). -/
theorem traceDist_marginal_le {n : ℕ} (i : Fin n)
    (ρ_n σ_n : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Matrix.traceDist (Matrix.marginal i ρ_n) (Matrix.marginal i σ_n) ≤
      Matrix.traceDist ρ_n σ_n := by
  rw [traceDist_eq_traceNorm_div_two, traceDist_eq_traceNorm_div_two, ← Matrix.marginal_sub]
  exact div_le_div_of_nonneg_right (traceNorm_marginal_le i (ρ_n - σ_n)) zero_le_two

omit [DecidableEq d] in
/-- The trace norm of a finite sum of matrices is bounded by the sum of their trace norms. -/
theorem traceNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix d d ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le (f a) (∑ i ∈ s, f i)).trans (by linarith)

/-- Contraction of trace distance under `avgMarginal`: for `0 < n` and any `n`-partite matrices
`ρ_n, σ_n`, `Matrix.traceDist (avgMarginal ρ_n) (avgMarginal σ_n) ≤ Matrix.traceDist ρ_n σ_n`. -/
theorem traceDist_avgMarginal_le {n : ℕ} (hn : 0 < n)
    (ρ_n σ_n : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Matrix.traceDist (avgMarginal ρ_n) (avgMarginal σ_n) ≤ Matrix.traceDist ρ_n σ_n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsub : avgMarginal ρ_n - avgMarginal σ_n =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i : Fin n, (Matrix.marginal i ρ_n - Matrix.marginal i σ_n) := by
    rw [avgMarginal_def, avgMarginal_def, ← smul_sub, ← Finset.sum_sub_distrib,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hnorm_sum : (∑ i : Fin n, (Matrix.marginal i ρ_n - Matrix.marginal i σ_n)).traceNorm ≤
      (n : ℝ) * (ρ_n - σ_n).traceNorm := by
    calc (∑ i : Fin n, (Matrix.marginal i ρ_n - Matrix.marginal i σ_n)).traceNorm
        ≤ ∑ i : Fin n, (Matrix.marginal i ρ_n - Matrix.marginal i σ_n).traceNorm :=
          traceNorm_sum_le Finset.univ _
      _ ≤ ∑ _i : Fin n, (ρ_n - σ_n).traceNorm :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← Matrix.marginal_sub]
            exact traceNorm_marginal_le i (ρ_n - σ_n)
      _ = (n : ℝ) * (ρ_n - σ_n).traceNorm := by simp
  rw [traceDist_eq_traceNorm_div_two, traceDist_eq_traceNorm_div_two, hsub, Matrix.traceNorm_smul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc (n : ℝ)⁻¹ * (∑ i : Fin n, (Matrix.marginal i ρ_n - Matrix.marginal i σ_n)).traceNorm
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (ρ_n - σ_n).traceNorm) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (ρ_n - σ_n).traceNorm := inv_mul_cancel_left₀ hn0 _

end TraceDistance

end Papers.arxiv_2205_08915

end
