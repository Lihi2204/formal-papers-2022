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

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Analysis.Matrix.Entropy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Universal Sampling Lower Bounds in Quantum Error Mitigation

This module defines the mathematical objects of Takagi, Tajima, and Gu (arXiv:2208.09178):
finite-dimensional completely positive trace-preserving (CPTP) quantum channels via Kraus
representations, multi-copy tensor-product states, local depolarizing channels on `M` qubits,
layered noisy circuits, observable distinguishability `D_𝕆(ρ, σ)`, squared fidelity `F(ρ, σ)`,
purified distance `D_F(ρ, σ)`, base-2 quantum relative entropy `S(ρ ‖ σ)`, trailing quantum
processes, general quantum error mitigation (QEM) strategies, accuracy-probability and
bias/standard-deviation performance criteria, generalized contraction coefficients `η^{𝔼,𝕆}`,
relative-entropy contraction constants `ξ_𝒩`, and thermal Gibbs free energy.

## Main definitions

* `Papers.arxiv_2208_09178.QuantumChannel`: CPTP map in Kraus form with `apply`, `id`, `comp`,
  `ofUnitary`, and `IsUnital`.
* `Papers.arxiv_2208_09178.tensorProdMatrix`: `N`-copy tensor product of matrices on `Fin N → ι`.
* `Papers.arxiv_2208_09178.maximallyMixed`: maximally mixed state `I / d` on `ℂ^ι`.
* `Papers.arxiv_2208_09178.singleQubitDepolarizing`,
  `Papers.arxiv_2208_09178.localDepolarizing`:
  single-qubit and `M`-qubit local depolarizing channels `⨂_m 𝒟_{γ_m}` on `Fin M → Bool`.
* `Papers.arxiv_2208_09178.expVal`, `Papers.arxiv_2208_09178.obsDistinguishability`:
  expectation value `Tr(A ρ)` and observable distinguishability `D_𝕆(ρ, σ)`.
* `Papers.arxiv_2208_09178.fidelity`, `Papers.arxiv_2208_09178.purifiedDistance`,
  `Papers.arxiv_2208_09178.relativeEntropyBits`: paper conventions for squared fidelity,
  purified distance, and base-2 relative entropy.
* `Papers.arxiv_2208_09178.TrailingProcess`, `Papers.arxiv_2208_09178.QEMStrategy`:
  general coherent trailing process and `N`-sample QEM strategy with accuracy-probability and
  bias/standard-deviation performance predicates.
* `Papers.arxiv_2208_09178.generalizedContraction`,
  `Papers.arxiv_2208_09178.HasRelEntropyContraction`:
  generalized contraction coefficient `η^{𝔼,𝕆}` and relative-entropy contraction bound `ξ`.
* `Papers.arxiv_2208_09178.LayeredCircuitCopy`: `L`-layer noisy circuit with intermediate
  fixed-point-preserving channels `Λ_{l}`, `Ξ_{l}`, unitaries `U_l`, and noise `𝒩_l`.
* `Papers.arxiv_2208_09178.gibbsState`, `Papers.arxiv_2208_09178.freeEnergy`:
  thermal Gibbs state and nonequilibrium free energy.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### Quantum Channels (CPTP Maps in Kraus Form) -/

/-- A completely positive trace-preserving (CPTP) quantum channel `ℂ^ι → ℂ^κ` given by a finite
family of Kraus operators `K_j` satisfying `∑ j, K_jᴴ * K_j = 1`. -/
@[ext]
structure QuantumChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] where
  /-- Number of Kraus operators in the representation. -/
  numKraus : ℕ
  /-- The Kraus operators `K_j : Matrix κ ι ℂ`. -/
  kraus : Fin numKraus → Matrix κ ι ℂ
  /-- Trace-preservation condition `∑ j, K_jᴴ * K_j = 1`. -/
  trace_preserving : ∑ j, (kraus j)ᴴ * kraus j = 1

namespace QuantumChannel

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Action of a quantum channel `Φ` on a matrix `ρ`: `Φ(ρ) = ∑ j, K_j ρ K_jᴴ`. -/
@[expose] def apply (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ j, Φ.kraus j * ρ * (Φ.kraus j)ᴴ

theorem apply_eq_sum (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    Φ.apply ρ = ∑ j, Φ.kraus j * ρ * (Φ.kraus j)ᴴ := rfl

/-- A channel `Φ : ℂ^ι → ℂ^ι` is unital if `Φ(1) = 1`. -/
@[expose] def IsUnital (Φ : QuantumChannel ι ι) : Prop :=
  Φ.apply 1 = 1

/-- The identity quantum channel on `ℂ^ι`. -/
def id : QuantumChannel ι ι where
  numKraus := 1
  kraus _ := 1
  trace_preserving := by simp

/-- Unitary quantum channel `ρ ↦ U ρ Uᴴ` associated to `U ∈ unitaryGroup ι ℂ`. -/
def ofUnitary (U : unitaryGroup ι ℂ) : QuantumChannel ι ι where
  numKraus := 1
  kraus _ := U.1
  trace_preserving := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact Unitary.coe_star_mul_self U

/-- Composition `Ψ ∘ Φ` of CPTP quantum channels. -/
def comp (Ψ : QuantumChannel κ μ) (Φ : QuantumChannel ι κ) : QuantumChannel ι μ where
  numKraus := Ψ.numKraus * Φ.numKraus
  kraus p := Ψ.kraus (finProdFinEquiv.symm p).1 * Φ.kraus (finProdFinEquiv.symm p).2
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    calc
      ∑ a : Fin Ψ.numKraus, ∑ b : Fin Φ.numKraus,
          (Ψ.kraus a * Φ.kraus b)ᴴ * (Ψ.kraus a * Φ.kraus b)
        = ∑ b : Fin Φ.numKraus, ∑ a : Fin Ψ.numKraus,
            (Φ.kraus b)ᴴ * ((Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ∑ b : Fin Φ.numKraus,
            (Φ.kraus b)ᴴ * (∑ a : Fin Ψ.numKraus, (Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ b : Fin Φ.numKraus, (Φ.kraus b)ᴴ * Φ.kraus b := by
          simp [Ψ.trace_preserving]
      _ = 1 := Φ.trace_preserving

@[simp]
theorem apply_id (ρ : Matrix ι ι ℂ) : (QuantumChannel.id (ι := ι)).apply ρ = ρ := by
  unfold apply id
  simp only [Fin.sum_univ_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

@[simp]
theorem apply_ofUnitary (U : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    (QuantumChannel.ofUnitary U).apply ρ = U.1 * ρ * U.1ᴴ := by
  unfold apply ofUnitary
  simp only [Fin.sum_univ_one]

@[simp]
theorem apply_comp (Ψ : QuantumChannel κ μ) (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  unfold apply comp
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_mul]
  simp [Matrix.mul_assoc]

@[simp]
theorem apply_add (Φ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    Φ.apply (ρ + σ) = Φ.apply ρ + Φ.apply σ := by
  simp [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

@[simp]
theorem apply_smul (Φ : QuantumChannel ι κ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ := by
  simp [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

@[simp]
theorem apply_rsmul (Φ : QuantumChannel ι κ) (c : ℝ) (ρ : Matrix ι ι ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ := by
  have h1 : c • ρ = (c : ℂ) • ρ := by
    ext i j; simp [Complex.real_smul]
  have h2 : c • Φ.apply ρ = (c : ℂ) • Φ.apply ρ := by
    ext i j; simp [Complex.real_smul]
  rw [h1, h2, apply_smul]

@[simp]
theorem apply_zero (Φ : QuantumChannel ι κ) : Φ.apply 0 = 0 := by
  simp [apply]

@[simp]
theorem apply_sub (Φ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    Φ.apply (ρ - σ) = Φ.apply ρ - Φ.apply σ := by
  simp [apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem apply_sum {α : Type*} (Φ : QuantumChannel ι κ) (s : Finset α)
    (ρ : α → Matrix ι ι ℂ) :
    Φ.apply (∑ a ∈ s, ρ a) = ∑ a ∈ s, Φ.apply (ρ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem trace_apply (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Φ.apply ρ).trace = ρ.trace := by
  unfold apply
  rw [trace_sum]
  calc
    ∑ j, (Φ.kraus j * ρ * (Φ.kraus j)ᴴ).trace
      = ∑ j, ((Φ.kraus j)ᴴ * Φ.kraus j * ρ).trace := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ j, (Φ.kraus j)ᴴ * Φ.kraus j) * ρ).trace := by
        rw [Matrix.sum_mul, trace_sum]
    _ = ρ.trace := by rw [Φ.trace_preserving, Matrix.one_mul]

theorem apply_posSemidef (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (Φ.apply ρ).PosSemidef := by
  unfold apply
  exact posSemidef_sum Finset.univ fun j _ => hρ.mul_mul_conjTranspose_same (Φ.kraus j)

theorem apply_isDensityMatrix (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ.apply ρ) :=
  ⟨Φ.apply_posSemidef hρ.posSemidef, by rw [Φ.trace_apply, hρ.trace_eq_one]⟩

theorem apply_isHermitian (Φ : QuantumChannel ι κ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (Φ.apply H).IsHermitian := by
  unfold apply IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

theorem isUnital_id : (QuantumChannel.id (ι := ι)).IsUnital := by
  simp [IsUnital]

theorem isUnital_ofUnitary (U : unitaryGroup ι ℂ) : (QuantumChannel.ofUnitary U).IsUnital := by
  unfold IsUnital
  rw [apply_ofUnitary, Matrix.mul_one]
  exact Unitary.coe_mul_star_self U

theorem isUnital_comp {Ψ Φ : QuantumChannel ι ι} (hΨ : Ψ.IsUnital) (hΦ : Φ.IsUnital) :
    (Ψ.comp Φ).IsUnital := by
  unfold IsUnital at hΨ hΦ ⊢
  rw [apply_comp, hΦ, hΨ]

/-- Convex combination `p • Φ + (1 - p) • Ψ` of two CPTP channels for `0 ≤ p ≤ 1`. -/
def convexComb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Φ Ψ : QuantumChannel ι κ) : QuantumChannel ι κ where
  numKraus := Φ.numKraus + Ψ.numKraus
  kraus j :=
    match finSumFinEquiv.symm j with
    | Sum.inl a => (Real.sqrt p : ℂ) • Φ.kraus a
    | Sum.inr b => (Real.sqrt (1 - p) : ℂ) • Ψ.kraus b
  trace_preserving := by
    rw [← finSumFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    have h1 : ∀ a : Fin Φ.numKraus,
        (((Real.sqrt p : ℂ) • Φ.kraus a)ᴴ * ((Real.sqrt p : ℂ) • Φ.kraus a)) =
          (p : ℂ) • ((Φ.kraus a)ᴴ * Φ.kraus a) := fun a => by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    have h2 : ∀ b : Fin Ψ.numKraus,
        (((Real.sqrt (1 - p) : ℂ) • Ψ.kraus b)ᴴ * ((Real.sqrt (1 - p) : ℂ) • Ψ.kraus b)) =
          ((1 - p : ℝ) : ℂ) • ((Ψ.kraus b)ᴴ * Ψ.kraus b) := fun b => by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
    simp_rw [h1, h2, ← Finset.smul_sum, Φ.trace_preserving, Ψ.trace_preserving, ← add_smul]
    norm_cast
    simp

@[simp]
theorem apply_convexComb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Φ Ψ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (convexComb p hp0 hp1 Φ Ψ).apply ρ =
      (p : ℂ) • Φ.apply ρ + ((1 - p : ℝ) : ℂ) • Ψ.apply ρ := by
  unfold apply convexComb
  rw [← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hp1)]

/-- Composition of a finite sequence of channels `Φ 0, …, Φ (L - 1)` applied in order
`Φ (L - 1) ∘ ⋯ ∘ Φ 0`. -/
def compChain : ∀ {L : ℕ}, (Fin L → QuantumChannel ι ι) → QuantumChannel ι ι
  | 0, _ => QuantumChannel.id
  | _ + 1, Φ => (Φ (Fin.last _)).comp (compChain (fun l => Φ l.castSucc))

@[simp]
theorem compChain_zero (Φ : Fin 0 → QuantumChannel ι ι) :
    compChain Φ = QuantumChannel.id := by
  unfold compChain; rfl

@[simp]
theorem apply_compChain_succ {L : ℕ} (Φ : Fin (L + 1) → QuantumChannel ι ι)
    (ρ : Matrix ι ι ℂ) :
    (compChain Φ).apply ρ =
      (Φ (Fin.last L)).apply ((compChain (fun l => Φ l.castSucc)).apply ρ) := by
  simp [compChain]

end QuantumChannel

/-! ### Multi-Copy Tensor Products and Maximally Mixed States -/

/-- The `N`-fold tensor product matrix `⨂_{n : Fin N} ρs n` acting on `ℂ^(Fin N → ι)`. -/
@[expose] def tensorProdMatrix {ι : Type*} {N : ℕ} (ρs : Fin N → Matrix ι ι ℂ) :
    Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  Matrix.of fun x y => ∏ n : Fin N, ρs n (x n) (y n)

@[simp]
theorem tensorProdMatrix_apply {ι : Type*} {N : ℕ} (ρs : Fin N → Matrix ι ι ℂ)
    (x y : Fin N → ι) :
    tensorProdMatrix ρs x y = ∏ n : Fin N, ρs n (x n) (y n) := rfl

/-- The maximally mixed state `I / |ι|` on `ℂ^ι`. -/
@[expose] def maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

theorem maximallyMixed_eq_smul_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    maximallyMixed ι = ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := rfl

theorem trace_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (maximallyMixed ι).trace = 1 := by
  unfold maximallyMixed
  rw [trace_smul, trace_one, smul_eq_mul]
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel₀ hcard

theorem posDef_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (maximallyMixed ι).PosDef := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsmul : maximallyMixed ι = ((Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ) := by
    ext i j
    simp [maximallyMixed, Complex.real_smul]
  rw [hsmul]
  exact Matrix.PosDef.one.smul hpos

theorem isDensityMatrix_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maximallyMixed ι) :=
  ⟨(posDef_maximallyMixed ι).posSemidef, trace_maximallyMixed ι⟩

theorem QuantumChannel.apply_maximallyMixed_of_isUnital {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : QuantumChannel ι ι} (hΦ : Φ.IsUnital) :
    Φ.apply (maximallyMixed ι) = maximallyMixed ι := by
  unfold maximallyMixed
  rw [Φ.apply_smul, hΦ]

theorem tensorProdMatrix_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    tensorProdMatrix (fun _ : Fin N => maximallyMixed ι) = maximallyMixed (Fin N → ι) := by
  ext x y
  simp only [tensorProdMatrix_apply, maximallyMixed, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [Matrix.smul_apply, Matrix.one_apply, hxy, ↓reduceIte, smul_zero]
    have hex : ∃ n : Fin N, x n ≠ y n := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    rcases hex with ⟨n, hn⟩
    exact Finset.prod_eq_zero (Finset.mem_univ n) (by simp [hn])

/-! ### Single-Qubit and M-Qubit Local Depolarizing Channels -/

/-- Enumeration of the four single-qubit Pauli bit pairs `(a, b) ∈ Bool × Bool`. -/
@[expose] def pauliIdxToBits : Fin 4 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (true, false)
  | ⟨2, _⟩ => (false, true)
  | ⟨3, _⟩ => (true, true)

/-- Completely depolarizing channel `Φ_m` on qubit `m` of an `M`-qubit system `ℂ^(Fin M → Bool)`,
defined as the uniform single-qubit Pauli twirl `(1/4) ∑_{a,b} P_{m,a,b} ρ P_{m,a,b}ᴴ`. -/
@[expose] def singleQubitCompleteDepolarizing (M : ℕ) (m : Fin M) :
    QuantumChannel (Fin M → Bool) (Fin M → Bool) where
  numKraus := 4
  kraus j :=
    let ab := pauliIdxToBits j
    ((2 : ℂ)⁻¹) • pauliString (Pi.single m ab.1) (Pi.single m ab.2)
  trace_preserving := by
    have h4 : ∀ j : Fin 4,
        ((((2 : ℂ)⁻¹) • pauliString
            (Pi.single m (pauliIdxToBits j).1) (Pi.single m (pauliIdxToBits j).2))ᴴ *
          (((2 : ℂ)⁻¹) • pauliString
            (Pi.single m (pauliIdxToBits j).1) (Pi.single m (pauliIdxToBits j).2))) =
          ((4 : ℂ)⁻¹) • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) := by
      intro j
      set a := (pauliIdxToBits j).1
      set b := (pauliIdxToBits j).2
      have hU := pauliString_mem_unitaryGroup (Pi.single m a) (Pi.single m b)
      have hUU : (pauliString (Pi.single m a) (Pi.single m b))ᴴ *
          pauliString (Pi.single m a) (Pi.single m b) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hU
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUU]
      congr 1
      norm_num
    simp_rw [h4]
    rw [Fin.sum_univ_four]
    simp only [← add_smul]
    norm_num

theorem apply_singleQubitCompleteDepolarizing_eq_sum (M : ℕ) (m : Fin M)
    (ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (singleQubitCompleteDepolarizing M m).apply ρ =
      ((4 : ℂ)⁻¹) • ∑ a : Bool, ∑ b : Bool,
        pauliString (Pi.single m a) (Pi.single m b) * ρ *
          (pauliString (Pi.single m a) (Pi.single m b))ᴴ := by
  unfold QuantumChannel.apply singleQubitCompleteDepolarizing
  rw [Fin.sum_univ_four]
  simp only [Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul, smul_smul]
  have h14 : star (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
  simp_rw [h14, ← smul_add]
  congr 1
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  change (pauliString (Pi.single m false) (Pi.single m false) * ρ *
      (pauliString (Pi.single m false) (Pi.single m false))ᴴ +
    pauliString (Pi.single m true) (Pi.single m false) * ρ *
      (pauliString (Pi.single m true) (Pi.single m false))ᴴ +
    pauliString (Pi.single m false) (Pi.single m true) * ρ *
      (pauliString (Pi.single m false) (Pi.single m true))ᴴ +
    pauliString (Pi.single m true) (Pi.single m true) * ρ *
      (pauliString (Pi.single m true) (Pi.single m true))ᴴ) = _
  abel

/-- Single-qubit depolarizing channel `𝒟_γ` acting on qubit `m` of an `M`-qubit system:
`𝒟_{m,γ}(ρ) = (1 - γ) ρ + γ Φ_m(ρ)` for `0 ≤ γ ≤ 1`. -/
def singleQubitDepolarizing (M : ℕ) (m : Fin M) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    QuantumChannel (Fin M → Bool) (Fin M → Bool) :=
  QuantumChannel.convexComb (1 - γ) (sub_nonneg.mpr hγ1) (by linarith)
    QuantumChannel.id (singleQubitCompleteDepolarizing M m)

theorem apply_singleQubitDepolarizing (M : ℕ) (m : Fin M) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (singleQubitDepolarizing M m γ hγ0 hγ1).apply ρ =
      ((1 - γ : ℝ) : ℂ) • ρ + (γ : ℂ) • (singleQubitCompleteDepolarizing M m).apply ρ := by
  unfold singleQubitDepolarizing
  rw [QuantumChannel.apply_convexComb, QuantumChannel.apply_id]
  have h : (1 : ℝ) - (1 - γ) = γ := by ring
  rw [h]

theorem isUnital_singleQubitCompleteDepolarizing (M : ℕ) (m : Fin M) :
    (singleQubitCompleteDepolarizing M m).IsUnital := by
  unfold QuantumChannel.IsUnital QuantumChannel.apply singleQubitCompleteDepolarizing
  have hterm : ∀ j : Fin 4,
      (((2 : ℂ)⁻¹) • pauliString
          (Pi.single m (pauliIdxToBits j).1) (Pi.single m (pauliIdxToBits j).2)) * 1 *
        (((2 : ℂ)⁻¹) • pauliString
          (Pi.single m (pauliIdxToBits j).1) (Pi.single m (pauliIdxToBits j).2))ᴴ =
        ((4 : ℂ)⁻¹) • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) := by
    intro j
    set a := (pauliIdxToBits j).1
    set b := (pauliIdxToBits j).2
    have hU := pauliString_mem_unitaryGroup (Pi.single m a) (Pi.single m b)
    have hUU : pauliString (Pi.single m a) (Pi.single m b) *
        (pauliString (Pi.single m a) (Pi.single m b))ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.mul_one, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUU]
    congr 1
    norm_num
  simp_rw [hterm]
  rw [Fin.sum_univ_four]
  simp only [← add_smul]
  norm_num

theorem isUnital_singleQubitDepolarizing (M : ℕ) (m : Fin M) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (singleQubitDepolarizing M m γ hγ0 hγ1).IsUnital := by
  unfold QuantumChannel.IsUnital
  rw [apply_singleQubitDepolarizing, isUnital_singleQubitCompleteDepolarizing, ← add_smul]
  norm_cast
  simp

/-- Heterogeneous `M`-qubit local depolarizing channel `⨂_{m : Fin M} 𝒟_{γ m}` on
`ℂ^(Fin M → Bool)`. -/
@[expose] def localDepolarizing (M : ℕ) (γ : Fin M → ℝ)
    (hγ0 : ∀ m, 0 ≤ γ m) (hγ1 : ∀ m, γ m ≤ 1) :
    QuantumChannel (Fin M → Bool) (Fin M → Bool) :=
  QuantumChannel.compChain fun m => singleQubitDepolarizing M m (γ m) (hγ0 m) (hγ1 m)

theorem localDepolarizing_eq_compChain (M : ℕ) (γ : Fin M → ℝ)
    (hγ0 : ∀ m, 0 ≤ γ m) (hγ1 : ∀ m, γ m ≤ 1) :
    localDepolarizing M γ hγ0 hγ1 =
      QuantumChannel.compChain fun m => singleQubitDepolarizing M m (γ m) (hγ0 m) (hγ1 m) := rfl

/-- Homogeneous `M`-qubit local depolarizing channel `𝒟_γ^{⊗ M}` on `ℂ^(Fin M → Bool)`. -/
@[expose] def uniformLocalDepolarizing (M : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    QuantumChannel (Fin M → Bool) (Fin M → Bool) :=
  localDepolarizing M (fun _ => γ) (fun _ => hγ0) (fun _ => hγ1)

theorem uniformLocalDepolarizing_eq_localDepolarizing (M : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    uniformLocalDepolarizing M γ hγ0 hγ1 =
      localDepolarizing M (fun _ => γ) (fun _ => hγ0) (fun _ => hγ1) := rfl

theorem isUnital_compChain {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {L : ℕ} (Φ : Fin L → QuantumChannel ι ι),
      (∀ l, (Φ l).IsUnital) → (QuantumChannel.compChain Φ).IsUnital
  | 0, _, _ => QuantumChannel.isUnital_id
  | L + 1, Φ, hΦ =>
    QuantumChannel.isUnital_comp (hΦ (Fin.last L))
      (isUnital_compChain (fun l => Φ l.castSucc) (fun l => hΦ l.castSucc))

theorem isUnital_localDepolarizing (M : ℕ) (γ : Fin M → ℝ)
    (hγ0 : ∀ m, 0 ≤ γ m) (hγ1 : ∀ m, γ m ≤ 1) :
    (localDepolarizing M γ hγ0 hγ1).IsUnital :=
  isUnital_compChain _ fun m => isUnital_singleQubitDepolarizing M m (γ m) (hγ0 m) (hγ1 m)

theorem isUnital_uniformLocalDepolarizing (M : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (uniformLocalDepolarizing M γ hγ0 hγ1).IsUnital :=
  isUnital_localDepolarizing M _ _ _

/-! ### Expectation Values, Fidelity, Purified Distance, and Base-2 Relative Entropy -/

/-- Real expectation value `Tr(A ρ)` of a matrix `A` on a state `ρ`. -/
@[expose] def expVal {ι : Type*} [Fintype ι] (A ρ : Matrix ι ι ℂ) : ℝ :=
  (A * ρ).trace.re

theorem expVal_eq_trace_re {ι : Type*} [Fintype ι] (A ρ : Matrix ι ι ℂ) :
    expVal A ρ = (A * ρ).trace.re := rfl

theorem expVal_sub_right {ι : Type*} [Fintype ι] (A ρ σ : Matrix ι ι ℂ) :
    expVal A ρ - expVal A σ = (A * (ρ - σ)).trace.re := by
  simp [expVal, Matrix.mul_sub]

/-- Observable-dependent distinguishability `D_𝕆(ρ, σ) := sup_{A ∈ 𝕆} |Tr[A(ρ - σ)]|`
(eq. (355)). -/
@[expose] def obsDistinguishability {ι : Type*} [Fintype ι] (observables : Set (Matrix ι ι ℂ))
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  sSup { r : ℝ | ∃ A ∈ observables, r = |expVal A ρ - expVal A σ| }

theorem obsDistinguishability_eq_sSup {ι : Type*} [Fintype ι]
    (observables : Set (Matrix ι ι ℂ)) (ρ σ : Matrix ι ι ℂ) :
    obsDistinguishability observables ρ σ =
      sSup { r : ℝ | ∃ A ∈ observables, r = |expVal A ρ - expVal A σ| } := rfl

section FidelityAndEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Uhlmann fidelity `F(ρ, σ) := (‖√ρ √σ‖₁)²` (eq. (374)). -/
@[expose] def fidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  rootFidelity ρ σ ^ 2

theorem fidelity_eq_sq_rootFidelity (ρ σ : Matrix ι ι ℂ) :
    fidelity ρ σ = rootFidelity ρ σ ^ 2 := rfl

/-- Purified distance `D_F(ρ, σ) := √(1 - F(ρ, σ))` (eq. (673)). -/
@[expose] def purifiedDistance (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - fidelity ρ σ)

theorem purifiedDistance_eq_sqrt (ρ σ : Matrix ι ι ℂ) :
    purifiedDistance ρ σ = Real.sqrt (1 - fidelity ρ σ) := rfl

/-- Finite part of base-2 quantum relative entropy `S(ρ ‖ σ) = S_nats(ρ ‖ σ) / ln 2` (in bits). -/
@[expose] def relativeEntropyBitsReal (ρ σ : Matrix ι ι ℂ) : ℝ :=
  relativeEntropyReal ρ σ / Real.log 2

theorem relativeEntropyBitsReal_eq_div_log_two (ρ σ : Matrix ι ι ℂ) :
    relativeEntropyBitsReal ρ σ = relativeEntropyReal ρ σ / Real.log 2 := rfl

/-- Extended base-2 quantum relative entropy `S(ρ ‖ σ) ∈ ℝ ∪ {∞}` (in bits). -/
@[expose] def relativeEntropyBits (ρ σ : Matrix ι ι ℂ) : WithTop ℝ :=
  WithTop.map (· / Real.log 2) (Cslib.Quantum.relativeEntropy ρ σ)

theorem relativeEntropyBits_eq_map (ρ σ : Matrix ι ι ℂ) :
    relativeEntropyBits ρ σ =
      WithTop.map (· / Real.log 2) (Cslib.Quantum.relativeEntropy ρ σ) := rfl

theorem relativeEntropyBits_of_supportLE {ρ σ : Matrix ι ι ℂ} (hs : SupportLE ρ σ) :
    relativeEntropyBits ρ σ = (relativeEntropyBitsReal ρ σ : WithTop ℝ) := by
  simp [relativeEntropyBits, relativeEntropyBitsReal, relativeEntropy_of_supportLE hs]

theorem relativeEntropyBits_of_not_supportLE {ρ σ : Matrix ι ι ℂ} (hs : ¬ SupportLE ρ σ) :
    relativeEntropyBits ρ σ = ⊤ := by
  simp [relativeEntropyBits, relativeEntropy_of_not_supportLE hs]

theorem fidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ fidelity ρ σ :=
  sq_nonneg _

theorem purifiedDistance_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ purifiedDistance ρ σ :=
  Real.sqrt_nonneg _

end FidelityAndEntropy

/-! ### Trailing Quantum Processes and General QEM Strategies -/

/-- A trailing quantum process on `N` distorted copies of `ℂ^ι`: a general (possibly
continuous-outcome) positive-operator-valued probability measure (POVM) on `(ℝ, Borel)` acting on
`ℂ^(Fin N → ι)` (`main.tex:555`). By Heisenberg duality, any coherent CPTP channel followed by a
measurement and arbitrary (possibly nonlinear) classical postprocessing reduces to such a POVM. -/
@[ext]
structure TrailingProcess (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) where
  /-- Positive semidefinite POVM effect matrix assigned to each Borel set `s ⊆ ℝ`. -/
  effect : Set ℝ → Matrix (Fin N → ι) (Fin N → ι) ℂ
  /-- Every measurable set has a positive semidefinite effect matrix. -/
  posSemidef : ∀ s : Set ℝ, MeasurableSet s → (effect s).PosSemidef
  /-- Normalization: total effect over `ℝ` is the identity `1`. -/
  effect_univ : effect Set.univ = 1
  /-- Countable additivity on pairwise disjoint Borel sets. -/
  effect_iUnion : ∀ f : ℕ → Set ℝ, (∀ n, MeasurableSet (f n)) →
    Pairwise (Function.onFun Disjoint f) → HasSum (fun n => effect (f n)) (effect (⋃ n, f n))

namespace TrailingProcess

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The effect assigned to the empty set is `0`. -/
theorem effect_empty (P : TrailingProcess ι N) : P.effect ∅ = 0 := by
  have hsum : HasSum (fun _ : ℕ => P.effect ∅) (P.effect ∅) := by
    simpa [Set.iUnion_empty] using
      P.effect_iUnion (fun _ => ∅) (fun _ => MeasurableSet.empty)
        (fun _ _ _ => Set.empty_disjoint _)
  have h0 : HasSum (fun _ : ℕ => P.effect ∅) 0 := by
    simpa using (hasSum_nat_add_iff' (f := fun _ : ℕ => P.effect ∅) 1).mpr hsum
  exact hsum.unique h0

/-- Finite additivity over a finite family of pairwise disjoint Borel sets. -/
theorem effect_sum_fin {k : ℕ} (P : TrailingProcess ι N) (B : Fin k → Set ℝ)
    (hmeas : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    ∑ j : Fin k, P.effect (B j) = P.effect (⋃ j : Fin k, B j) := by
  let f : ℕ → Set ℝ := fun n => if h : n < k then B ⟨n, h⟩ else ∅
  have hf_meas : ∀ n, MeasurableSet (f n) := fun n => by
    dsimp [f]; split_ifs
    · exact hmeas _
    · exact MeasurableSet.empty
  have hf_disj : Pairwise (Function.onFun Disjoint f) := fun m n hmn => by
    dsimp [Function.onFun, f]
    split_ifs with hm hn
    · exact hdisj (fun h => hmn (by simpa using congrArg Fin.val h))
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  have hf_union : (⋃ n : ℕ, f n) = ⋃ j : Fin k, B j := by
    ext x
    simp only [Set.mem_iUnion, f]
    constructor
    · rintro ⟨n, hn⟩
      split_ifs at hn with hlt
      · exact ⟨⟨n, hlt⟩, hn⟩
      · simp at hn
    · rintro ⟨j, hj⟩
      exact ⟨j.1, by simp [j.2, hj]⟩
  have hsum := P.effect_iUnion f hf_meas hf_disj
  rw [hf_union] at hsum
  have hfin : HasSum (fun n : ℕ => P.effect (f n)) (∑ j : Fin k, P.effect (B j)) := by
    have hrange : (∑ n ∈ Finset.range k, P.effect (f n)) = ∑ j : Fin k, P.effect (B j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f, j.2]
    rw [← hrange]
    refine (hasSum_nat_add_iff' (f := fun n => P.effect (f n)) k).mp ?_
    have htail : (fun n : ℕ => P.effect (f (n + k))) = 0 := by
      ext n i j
      have hnk : ¬ n + k < k := by omega
      simp [f, hnk, P.effect_empty]
    rw [htail, sub_self]
    exact hasSum_zero
  exact hfin.unique hsum

/-- Any finite measurable partition `B : Fin k → Set ℝ` induces a finite-outcome `POVM` on
`ℂ^(Fin N → ι)`. -/
def toFinitePOVM {k : ℕ} (P : TrailingProcess ι N) (B : Fin k → Set ℝ)
    (hmeas : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (huniv : (⋃ j : Fin k, B j) = Set.univ) : POVM (Fin k) (Fin N → ι) where
  effect j := P.effect (B j)
  posSemidef j := P.posSemidef (B j) (hmeas j)
  sum_effect := by
    rw [P.effect_sum_fin B hmeas hdisj, huniv, P.effect_univ]

theorem toFinitePOVM_effect {k : ℕ} (P : TrailingProcess ι N) (B : Fin k → Set ℝ)
    (hmeas : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (huniv : (⋃ j : Fin k, B j) = Set.univ) (j : Fin k) :
    (P.toFinitePOVM B hmeas hdisj huniv).effect j = P.effect (B j) := by
  unfold toFinitePOVM
  exact congrArg P.effect rfl

theorem densityProb_toFinitePOVM {k : ℕ} (P : TrailingProcess ι N) (B : Fin k → Set ℝ)
    (hmeas : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (huniv : (⋃ j : Fin k, B j) = Set.univ)
    (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) (j : Fin k) :
    (P.toFinitePOVM B hmeas hdisj huniv).densityProb τ j =
      (P.effect (B j) * τ).trace.re := by
  rw [POVM.densityProb, P.toFinitePOVM_effect]

/-- Outcome probability measure on `(ℝ, Borel)` induced by a trailing process `P` on a positive
semidefinite state `τ` (defaulting to `0` if `¬ τ.PosSemidef`). -/
@[expose] def probMeasure (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    MeasureTheory.Measure ℝ := by
  classical
  exact if hτ : τ.PosSemidef then
    MeasureTheory.Measure.ofMeasurable
      (fun s _ => ENNReal.ofReal ((P.effect s * τ).trace.re))
      (by simp [P.effect_empty])
      (fun f hf hdisj => by
        have hsum_mat := P.effect_iUnion f hf hdisj
        let L : Matrix (Fin N → ι) (Fin N → ι) ℂ →L[ℝ] ℝ :=
          { toFun := fun M => (M * τ).trace.re
            map_add' := fun M₁ M₂ => by simp [Matrix.add_mul, Matrix.trace_add]
            map_smul' := fun r M => by
              simp [Matrix.trace_smul, smul_eq_mul]
            cont :=
              Complex.reCLM.continuous.comp
                (Continuous.matrix_trace (continuous_id.matrix_mul continuous_const)) }
        have hsum_real : HasSum (fun n => (P.effect (f n) * τ).trace.re)
            ((P.effect (⋃ n, f n) * τ).trace.re) := hsum_mat.map L L.continuous
        have hnn : ∀ n, 0 ≤ (P.effect (f n) * τ).trace.re := fun n =>
          (Complex.nonneg_iff.mp ((P.posSemidef (f n) (hf n)).trace_mul_nonneg hτ)).1
        rw [← hsum_real.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum_real.summable])
  else 0

theorem probMeasure_apply (P : TrailingProcess ι N) {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ}
    (hτ : τ.PosSemidef) {s : Set ℝ} (hs : MeasurableSet s) :
    P.probMeasure τ s = ENNReal.ofReal ((P.effect s * τ).trace.re) := by
  classical
  change (dite τ.PosSemidef (fun _ => MeasureTheory.Measure.ofMeasurable
    (fun t _ => ENNReal.ofReal ((P.effect t * τ).trace.re)) _ _) (fun _ => 0)) s = _
  split_ifs
  exact MeasureTheory.Measure.ofMeasurable_apply s hs

theorem probMeasure_real (P : TrailingProcess ι N) {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ}
    (hτ : τ.PosSemidef) {s : Set ℝ} (hs : MeasurableSet s) :
    (P.probMeasure τ).real s = (P.effect s * τ).trace.re := by
  rw [MeasureTheory.measureReal_def, P.probMeasure_apply hτ hs]
  have hnn : 0 ≤ (P.effect s * τ).trace.re :=
    (Complex.nonneg_iff.mp ((P.posSemidef s hs).trace_mul_nonneg hτ)).1
  exact ENNReal.toReal_ofReal hnn

theorem isProbabilityMeasure_probMeasure (P : TrailingProcess ι N)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : IsDensityMatrix τ) :
    MeasureTheory.IsProbabilityMeasure (P.probMeasure τ) :=
  ⟨by
    rw [P.probMeasure_apply hτ.posSemidef MeasurableSet.univ, P.effect_univ, Matrix.one_mul,
      hτ.trace_eq_one, Complex.one_re, ENNReal.ofReal_one]⟩

/-- Outcome probability `Pr[s | τ]` assigned by a trailing process `P` to a Borel set `s ⊆ ℝ`
on an `N`-copy state `τ`. -/
@[expose] def prob (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (s : Set ℝ) : ℝ :=
  (P.effect s * τ).trace.re

theorem prob_eq_densityProb {k : ℕ} (P : TrailingProcess ι N) (B : Fin k → Set ℝ)
    (hmeas : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (huniv : (⋃ j : Fin k, B j) = Set.univ)
    (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) (j : Fin k) :
    P.prob τ (B j) = (P.toFinitePOVM B hmeas hdisj huniv).densityProb τ j :=
  (P.densityProb_toFinitePOVM B hmeas hdisj huniv τ j).symm

theorem prob_nonneg (P : TrailingProcess ι N) {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ}
    (hτ : τ.PosSemidef) {s : Set ℝ} (hs : MeasurableSet s) : 0 ≤ P.prob τ s :=
  (Complex.nonneg_iff.mp ((P.posSemidef s hs).trace_mul_nonneg hτ)).1

theorem sum_prob {k : ℕ} (P : TrailingProcess ι N) (B : Fin k → Set ℝ)
    (hmeas : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (huniv : (⋃ j : Fin k, B j) = Set.univ)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : IsDensityMatrix τ) :
    ∑ j : Fin k, P.prob τ (B j) = 1 := by
  simp only [P.prob_eq_densityProb B hmeas hdisj huniv]
  rw [(P.toFinitePOVM B hmeas hdisj huniv).sum_densityProb, hτ.trace_eq_one, Complex.one_re]

/-- Probability `Pr[|x - Ê| ≤ δ]` that the estimate lies in the closed ball around `x`. -/
@[expose] def probWithin (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (x δ : ℝ) : ℝ :=
  (P.effect {a : ℝ | |x - a| ≤ δ} * τ).trace.re

theorem probWithin_eq_trace_re (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (x δ : ℝ) :
    P.probWithin τ x δ = (P.effect {a : ℝ | |x - a| ≤ δ} * τ).trace.re := rfl

theorem probWithin_eq_probMeasure_real (P : TrailingProcess ι N)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : τ.PosSemidef) (x δ : ℝ) :
    P.probWithin τ x δ = (P.probMeasure τ).real {a : ℝ | |x - a| ≤ δ} := by
  have hmeas : MeasurableSet {a : ℝ | |x - a| ≤ δ} :=
    (continuous_const.sub continuous_id).abs.measurable (measurableSet_Iic)
  exact (P.probMeasure_real hτ hmeas).symm

/-- Strict-inequality probability `Pr[|x - Ê| < δ]`. -/
@[expose] def probWithinStrict (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (x δ : ℝ) : ℝ :=
  (P.effect {a : ℝ | |x - a| < δ} * τ).trace.re

theorem probWithinStrict_eq_trace_re (P : TrailingProcess ι N)
    (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) (x δ : ℝ) :
    P.probWithinStrict τ x δ = (P.effect {a : ℝ | |x - a| < δ} * τ).trace.re := rfl

/-- Expected value `⟨Ê⟩ = ∫ a dP_τ(a)` of the output estimate on state `τ`. -/
@[expose] def mean (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) : ℝ :=
  ∫ a : ℝ, a ∂(P.probMeasure τ)

theorem mean_eq_integral (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    P.mean τ = ∫ a : ℝ, a ∂(P.probMeasure τ) := rfl

/-- Variance `Var(Ê) = ∫ (a - ⟨Ê⟩)² dP_τ(a)` of the output estimate on state `τ`. -/
@[expose] def variance (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) : ℝ :=
  ∫ a : ℝ, (a - P.mean τ) ^ 2 ∂(P.probMeasure τ)

theorem variance_eq_integral (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    P.variance τ = ∫ a : ℝ, (a - P.mean τ) ^ 2 ∂(P.probMeasure τ) := rfl

/-- Standard deviation `σ(Ê) = √Var(Ê)` of the output estimate on state `τ`. -/
@[expose] def stdDev (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) : ℝ :=
  Real.sqrt (P.variance τ)

theorem stdDev_eq_sqrt_variance (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    P.stdDev τ = Real.sqrt (P.variance τ) := rfl

theorem variance_nonneg (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    0 ≤ P.variance τ := by
  rw [P.variance_eq_integral]
  exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _

theorem stdDev_nonneg (P : TrailingProcess ι N) (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    0 ≤ P.stdDev τ := by
  rw [P.stdDev_eq_sqrt_variance]
  exact Real.sqrt_nonneg _

/-- Embedding of any finite-outcome POVM `(M, readout)` (`main.tex:681`) as a general
`TrailingProcess`. -/
@[expose] def ofFinitePOVM {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ) :
    TrailingProcess ι N where
  effect s := ∑ k : Fin numOutcomes, Set.indicator s (fun _ => M.effect k) (readout k)
  posSemidef s _ := by
    classical
    refine Finset.sum_induction _ (fun (X : Matrix (Fin N → ι) (Fin N → ι) ℂ) => X.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ => ?_
    by_cases hk : readout k ∈ s
    · rw [Set.indicator_of_mem hk]; exact M.posSemidef k
    · rw [Set.indicator_of_notMem hk]; exact Matrix.PosSemidef.zero
  effect_univ := by
    simp only [Set.indicator_univ]
    exact M.sum_effect
  effect_iUnion f _ hdisj := by
    refine hasSum_sum fun k _ => ?_
    by_cases hmem : readout k ∈ ⋃ n, f n
    · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hmem
      have hsingle : (fun n : ℕ => Set.indicator (f n) (fun _ => M.effect k) (readout k)) =
          Pi.single n₀ (M.effect k) := by
        ext n
        by_cases hn : n = n₀
        · subst hn; simp [hn₀]
        · have hnot : readout k ∉ f n := fun hfn =>
            (hdisj hn).le_bot ⟨hfn, hn₀⟩
          simp [hn, hnot]
      have hpi : HasSum (Pi.single n₀ (M.effect k)) (M.effect k) := by
        simpa using hasSum_single n₀ (f := Pi.single n₀ (M.effect k))
          fun n hn => Pi.single_eq_of_ne hn _
      simpa [hsingle, Set.indicator_of_mem hmem] using hpi
    · have hzero : (fun n : ℕ => Set.indicator (f n) (fun _ => M.effect k) (readout k)) = 0 := by
        ext n
        have hnot : readout k ∉ f n := fun hfn => hmem (Set.mem_iUnion.mpr ⟨n, hfn⟩)
        simp [hnot]
      rw [hzero, Set.indicator_of_notMem hmem]
      exact hasSum_zero

theorem probWithin_ofFinitePOVM {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) (x δ : ℝ) :
    (ofFinitePOVM M readout).probWithin τ x δ =
      ∑ k ∈ Finset.univ.filter (fun k => |x - readout k| ≤ δ), M.densityProb τ k := by
  classical
  simp only [probWithin, ofFinitePOVM, Finset.sum_mul, Matrix.trace_sum,
    Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : |x - readout k| ≤ δ
  · simp [hk, POVM.densityProb]
  · simp [hk]

theorem probWithinStrict_ofFinitePOVM {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) (x δ : ℝ) :
    (ofFinitePOVM M readout).probWithinStrict τ x δ =
      ∑ k ∈ Finset.univ.filter (fun k => |x - readout k| < δ), M.densityProb τ k := by
  classical
  simp only [probWithinStrict, ofFinitePOVM, Finset.sum_mul, Matrix.trace_sum,
    Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : |x - readout k| < δ
  · simp [hk, POVM.densityProb]
  · simp [hk]

theorem probMeasure_ofFinitePOVM {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : τ.PosSemidef) :
    (ofFinitePOVM M readout).probMeasure τ =
      ∑ k : Fin numOutcomes,
        ENNReal.ofReal (M.densityProb τ k) • MeasureTheory.Measure.dirac (readout k) := by
  classical
  ext s hs
  rw [(ofFinitePOVM M readout).probMeasure_apply hτ hs, ← MeasureTheory.Measure.sum_fintype,
    MeasureTheory.Measure.sum_apply _ hs, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.dirac_apply' _ hs]
  have hsum : ((ofFinitePOVM M readout).effect s * τ).trace.re =
      ∑ k : Fin numOutcomes, Set.indicator s (fun _ => M.densityProb τ k) (readout k) := by
    simp only [ofFinitePOVM, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : readout k ∈ s
    · simp [hk, POVM.densityProb]
    · simp [hk]
  rw [hsum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : readout k ∈ s
    · simp [hk, Set.indicator_of_mem]
    · simp [hk, Set.indicator_of_notMem]
  · intro k _
    by_cases hk : readout k ∈ s
    · rw [Set.indicator_of_mem hk]; exact M.densityProb_nonneg hτ k
    · rw [Set.indicator_of_notMem hk]

theorem integrable_ofFinitePOVM {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : τ.PosSemidef) (f : ℝ → ℝ) :
    MeasureTheory.Integrable f ((ofFinitePOVM M readout).probMeasure τ) := by
  rw [probMeasure_ofFinitePOVM M readout hτ, ← MeasureTheory.Measure.sum_fintype]
  exact MeasureTheory.integrable_sum_dirac (fun _ => ENNReal.ofReal_lt_top.ne)
    ((hasSum_fintype _).summable)

theorem integral_ofFinitePOVM {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : τ.PosSemidef) (f : ℝ → ℝ) :
    (∫ a : ℝ, f a ∂((ofFinitePOVM M readout).probMeasure τ)) =
      ∑ k : Fin numOutcomes, M.densityProb τ k * f (readout k) := by
  rw [probMeasure_ofFinitePOVM M readout hτ, ← MeasureTheory.Measure.sum_fintype,
    MeasureTheory.integral_sum_dirac (fun _ => ENNReal.ofReal_lt_top.ne), tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (M.densityProb_nonneg hτ k)]

theorem mean_ofFinitePOVM {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : τ.PosSemidef) :
    (ofFinitePOVM M readout).mean τ = ∑ k : Fin numOutcomes, M.densityProb τ k * readout k :=
  integral_ofFinitePOVM M readout hτ id

theorem variance_ofFinitePOVM {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : τ.PosSemidef) :
    (ofFinitePOVM M readout).variance τ =
      ∑ k : Fin numOutcomes,
        M.densityProb τ k * (readout k - (ofFinitePOVM M readout).mean τ) ^ 2 :=
  integral_ofFinitePOVM M readout hτ _

theorem probWithin_eq_sum {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ) (x δ : ℝ) :
    (ofFinitePOVM M readout).probWithin τ x δ =
      ∑ k ∈ Finset.univ.filter (fun k => |x - readout k| ≤ δ), M.densityProb τ k :=
  probWithin_ofFinitePOVM M readout τ x δ

theorem mean_eq_sum {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : τ.PosSemidef) :
    (ofFinitePOVM M readout).mean τ = ∑ k : Fin numOutcomes, M.densityProb τ k * readout k :=
  mean_ofFinitePOVM M readout hτ

theorem variance_eq_sum {numOutcomes : ℕ}
    (M : POVM (Fin numOutcomes) (Fin N → ι)) (readout : Fin numOutcomes → ℝ)
    {τ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hτ : τ.PosSemidef) :
    (ofFinitePOVM M readout).variance τ =
      ∑ k : Fin numOutcomes,
        M.densityProb τ k * (readout k - (ofFinitePOVM M readout).mean τ) ^ 2 :=
  variance_ofFinitePOVM M readout hτ

end TrailingProcess

/-- A general quantum error mitigation (QEM) strategy using `N` distorted state copies with
effective noise channels `noise : Fin N → QuantumChannel ι ι` and observable-dependent
trailing quantum processes `process A`. -/
@[ext]
structure QEMStrategy (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) where
  /-- Effective noise channel `ℰ_n` acting on the `n`-th sample (`n : Fin N`). -/
  noise : Fin N → QuantumChannel ι ι
  /-- Trailing quantum process `𝒫_A` producing the final estimate `Ê_A` for observable `A`. -/
  process : Matrix ι ι ℂ → TrailingProcess ι N

namespace QEMStrategy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The `N`-copy distorted state `⨂_{n : Fin N} ℰ_n(ρ)`. -/
@[expose] def distortedState (S : QEMStrategy ι N) (ρ : Matrix ι ι ℂ) :
    Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  tensorProdMatrix fun n => (S.noise n).apply ρ

theorem distortedState_eq_tensorProd (S : QEMStrategy ι N) (ρ : Matrix ι ι ℂ) :
    S.distortedState ρ = tensorProdMatrix fun n => (S.noise n).apply ρ := rfl

/-- Accuracy-probability requirement (`main.tex:346`):
`Prob(|Tr(A ρ) - Ê_A(ρ)| ≤ δ) ≥ 1 - ε` for all `ρ ∈ states` and `A ∈ observables`. -/
@[expose] def AchievesAccuracy (S : QEMStrategy ι N)
    (states observables : Set (Matrix ι ι ℂ)) (δ ε : ℝ) : Prop :=
  ∀ ρ ∈ states, ∀ A ∈ observables,
    1 - ε ≤ (S.process A).probWithin (S.distortedState ρ) (expVal A ρ) δ

/-- Strict accuracy-probability variant `Prob(|Tr(A ρ) - Ê_A(ρ)| < δ) ≥ 1 - ε`. -/
@[expose] def AchievesStrictAccuracy (S : QEMStrategy ι N)
    (states observables : Set (Matrix ι ι ℂ)) (δ ε : ℝ) : Prop :=
  ∀ ρ ∈ states, ∀ A ∈ observables,
    1 - ε ≤ (S.process A).probWithinStrict (S.distortedState ρ) (expVal A ρ) δ

/-- Bias `b_A(ρ) := ⟨Ê_A(ρ)⟩ - Tr(A ρ)` of the QEM estimator. -/
@[expose] def bias (S : QEMStrategy ι N) (A ρ : Matrix ι ι ℂ) : ℝ :=
  (S.process A).mean (S.distortedState ρ) - expVal A ρ

theorem bias_eq_mean_sub (S : QEMStrategy ι N) (A ρ : Matrix ι ι ℂ) :
    S.bias A ρ = (S.process A).mean (S.distortedState ρ) - expVal A ρ := rfl

/-- Standard deviation `σ_A^{QEM}(ρ)` of the QEM estimator. -/
@[expose] def stdDev (S : QEMStrategy ι N) (A ρ : Matrix ι ι ℂ) : ℝ :=
  (S.process A).stdDev (S.distortedState ρ)

theorem stdDev_eq_process_stdDev (S : QEMStrategy ι N) (A ρ : Matrix ι ι ℂ) :
    S.stdDev A ρ = (S.process A).stdDev (S.distortedState ρ) := rfl

/-- Finite second-moment regularity and worst-case bias and standard deviation bounds
`|b_A(ρ)| ≤ bMax` and `σ_A^{QEM}(ρ) ≤ σMax` over `ρ ∈ states` and `A ∈ observables`
(guarding the Bochner integrals in `mean` and `variance` against infinite-moment totalization). -/
@[expose] def HasBoundedBiasStdDev (S : QEMStrategy ι N)
    (states observables : Set (Matrix ι ι ℂ)) (bMax σMax : ℝ) : Prop :=
  (∀ ρ ∈ states, IsDensityMatrix ρ → ∀ A ∈ observables,
    MeasureTheory.Integrable (fun a : ℝ => a ^ 2)
      ((S.process A).probMeasure (S.distortedState ρ))) ∧
  (∀ ρ ∈ states, ∀ A ∈ observables, |S.bias A ρ| ≤ bMax) ∧
    (∀ ρ ∈ states, ∀ A ∈ observables, S.stdDev A ρ ≤ σMax)

end QEMStrategy

/-! ### Contraction Coefficients and Layered Noisy Circuits -/

section Contraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized contraction coefficient `η^{𝔼,𝕆}` (eq. (392)) for a family of channels `noise`
on a domain `domain` of states with respect to observables `observables`:
`η^{𝔼,𝕆} := sup_{n, ρ ∈ domain, σ ∈ domain, D_𝕆(ρ,σ) > 0} D_tr(ℰ_n(ρ), ℰ_n(σ)) / D_𝕆(ρ, σ)`. -/
@[expose] def generalizedContraction {N : ℕ} (noise : Fin N → QuantumChannel ι ι)
    (domain observables : Set (Matrix ι ι ℂ)) : ℝ :=
  sSup { r : ℝ | ∃ (n : Fin N) (ρ : Matrix ι ι ℂ) (_ : ρ ∈ domain)
    (σ : Matrix ι ι ℂ) (_ : σ ∈ domain),
    0 < obsDistinguishability observables ρ σ ∧
      r = traceDistance ((noise n).apply ρ) ((noise n).apply σ) /
        obsDistinguishability observables ρ σ }

theorem generalizedContraction_eq_sSup {N : ℕ} (noise : Fin N → QuantumChannel ι ι)
    (domain observables : Set (Matrix ι ι ℂ)) :
    generalizedContraction noise domain observables =
      sSup { r : ℝ | ∃ (n : Fin N) (ρ : Matrix ι ι ℂ) (_ : ρ ∈ domain)
        (σ : Matrix ι ι ℂ) (_ : σ ∈ domain),
        0 < obsDistinguishability observables ρ σ ∧
          r = traceDistance ((noise n).apply ρ) ((noise n).apply σ) /
            obsDistinguishability observables ρ σ } := rfl

/-- Relative-entropy contraction bound `S(𝒩(ρ) ‖ σ) ≤ ξ S(ρ ‖ σ)` for all density matrices `ρ`
(eq. (946)), with fixed point `𝒩(σ) = σ`. -/
@[expose] def HasRelEntropyContraction (𝒩 : QuantumChannel ι ι) (σ : Matrix ι ι ℂ) (ξ : ℝ) :
    Prop :=
  𝒩.apply σ = σ ∧
    ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ →
      relativeEntropyBits (𝒩.apply ρ) σ ≤ (ξ : WithTop ℝ) * relativeEntropyBits ρ σ

end Contraction

/-- One noisy copy of an `L`-layer quantum circuit with ideal unitary layers `U_l`,
intermediate pre- and post-layer channels `Λ_l`, `Ξ_l`, and per-layer noise channels `𝒩_l`
(eq. (763) and eq. (971)). -/
@[ext]
structure LayeredCircuitCopy (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) where
  /-- Ideal unitary layers `U_1, …, U_L`. -/
  unitary : Fin L → unitaryGroup ι ℂ
  /-- Pre-layer mitigation channel `Λ_l` applied before `U_l`. -/
  preChannel : Fin L → QuantumChannel ι ι
  /-- Post-layer mitigation channel `Ξ_l` applied after `U_l`. -/
  postChannel : Fin L → QuantumChannel ι ι
  /-- Noise channel `𝒩_l` occurring after the `l`-th layer. -/
  noiseLayer : Fin L → QuantumChannel ι ι

namespace LayeredCircuitCopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The ideal unitary channel `𝒰 = 𝒰_L ∘ ⋯ ∘ 𝒰_1`. -/
@[expose] def idealUnitary (C : LayeredCircuitCopy ι L) : QuantumChannel ι ι :=
  QuantumChannel.compChain fun l => QuantumChannel.ofUnitary (C.unitary l)

/-- The inverse ideal unitary channel `𝒰† = 𝒰_1† ∘ ⋯ ∘ 𝒰_L†`. -/
@[expose] def idealUnitaryInv (C : LayeredCircuitCopy ι L) : QuantumChannel ι ι :=
  QuantumChannel.compChain fun l => QuantumChannel.ofUnitary (star (C.unitary l.rev))

theorem idealUnitaryInv_eq_compChain (C : LayeredCircuitCopy ι L) :
    C.idealUnitaryInv =
      QuantumChannel.compChain fun l => QuantumChannel.ofUnitary (star (C.unitary l.rev)) := rfl

/-- One noisy layer `𝒩_l ∘ Ξ_l ∘ 𝒰_l ∘ Λ_l`. -/
@[expose] def singleLayer (C : LayeredCircuitCopy ι L) (l : Fin L) : QuantumChannel ι ι :=
  (C.noiseLayer l).comp
    ((C.postChannel l).comp
      ((QuantumChannel.ofUnitary (C.unitary l)).comp (C.preChannel l)))

theorem singleLayer_eq_comp (C : LayeredCircuitCopy ι L) (l : Fin L) :
    C.singleLayer l =
      (C.noiseLayer l).comp
        ((C.postChannel l).comp
          ((QuantumChannel.ofUnitary (C.unitary l)).comp (C.preChannel l))) := rfl

/-- The full noisy layered circuit map `ℱ = ∏_{l=1}^L (𝒩_l ∘ Ξ_l ∘ 𝒰_l ∘ Λ_l)` (eq. (776)). -/
@[expose] def noisyCircuit (C : LayeredCircuitCopy ι L) : QuantumChannel ι ι :=
  QuantumChannel.compChain C.singleLayer

theorem noisyCircuit_eq_compChain (C : LayeredCircuitCopy ι L) :
    C.noisyCircuit = QuantumChannel.compChain C.singleLayer := rfl

/-- Effective noise channel `ℰ = ℱ ∘ 𝒰†` acting on ideal output states `ρ = 𝒰(ρ_in)`
(eq. (763)). -/
@[expose] def effectiveNoise (C : LayeredCircuitCopy ι L) : QuantumChannel ι ι :=
  C.noisyCircuit.comp C.idealUnitaryInv

theorem effectiveNoise_eq_comp (C : LayeredCircuitCopy ι L) :
    C.effectiveNoise = C.noisyCircuit.comp C.idealUnitaryInv := rfl

theorem idealUnitaryInv_apply_idealUnitary (C : LayeredCircuitCopy ι L) (ρ : Matrix ι ι ℂ) :
    C.idealUnitaryInv.apply (C.idealUnitary.apply ρ) = ρ := by
  induction L with
  | zero => simp [idealUnitary, idealUnitaryInv]
  | succ L ih =>
    let C' : LayeredCircuitCopy ι L :=
      { unitary := fun l => C.unitary l.castSucc
        preChannel := fun l => C.preChannel l.castSucc
        postChannel := fun l => C.postChannel l.castSucc
        noiseLayer := fun l => C.noiseLayer l.castSucc }
    have hU : C.idealUnitary.apply ρ =
        (QuantumChannel.ofUnitary (C.unitary (Fin.last L))).apply (C'.idealUnitary.apply ρ) := by
      simp [idealUnitary, C']
    -- Peel off the first unitary in `idealUnitaryInv` (index 0, which corresponds to `Fin.last L`)
    have hinv : ∀ τ : Matrix ι ι ℂ,
        C.idealUnitaryInv.apply τ =
          C'.idealUnitaryInv.apply
            ((QuantumChannel.ofUnitary (star (C.unitary (Fin.last L)))).apply τ) := by
      intro τ
      unfold idealUnitaryInv
      -- Inductively compare `compChain` of length `L + 1` with splitting off index 0
      have hsplit : ∀ {k : ℕ} (g : Fin (k + 1) → QuantumChannel ι ι) (x : Matrix ι ι ℂ),
          (QuantumChannel.compChain g).apply x =
            (QuantumChannel.compChain (fun j : Fin k => g j.succ)).apply ((g 0).apply x) := by
        intro k
        induction k with
        | zero =>
          intro g x
          simp [QuantumChannel.compChain]
        | succ k ihk =>
          intro g x
          rw [QuantumChannel.apply_compChain_succ]
          rw [ihk (fun j => g j.castSucc) x]
          have hlast : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := by
            ext; simp
          rw [hlast]
          rw [QuantumChannel.apply_compChain_succ]
          rfl
      rw [hsplit]
      have h0 : (0 : Fin (L + 1)).rev = Fin.last L := Fin.rev_zero L
      rw [h0]
      congr 1
      have hfn : (fun j : Fin L => QuantumChannel.ofUnitary (star (C.unitary j.succ.rev))) =
          (fun j : Fin L => QuantumChannel.ofUnitary (star (C'.unitary j.rev))) := by
        funext j
        have hrev : j.succ.rev = j.rev.castSucc := Fin.rev_succ j
        simp [C', hrev]
      rw [hfn]
    rw [hU, hinv]
    have hcancel :
        (QuantumChannel.ofUnitary (star (C.unitary (Fin.last L)))).apply
          ((QuantumChannel.ofUnitary (C.unitary (Fin.last L))).apply
            (C'.idealUnitary.apply ρ)) = C'.idealUnitary.apply ρ := by
      simp only [QuantumChannel.apply_ofUnitary, Unitary.coe_star]
      set U := C.unitary (Fin.last L)
      have hU1 : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      change (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * C'.idealUnitary.apply ρ *
          (U : Matrix ι ι ℂ)ᴴ) * ((U : Matrix ι ι ℂ)ᴴ)ᴴ = C'.idealUnitary.apply ρ
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc, hU1, Matrix.mul_one]
    rw [hcancel]
    exact ih C'

theorem effectiveNoise_apply_idealUnitary (C : LayeredCircuitCopy ι L) (ρ_in : Matrix ι ι ℂ) :
    C.effectiveNoise.apply (C.idealUnitary.apply ρ_in) = C.noisyCircuit.apply ρ_in := by
  rw [C.effectiveNoise_eq_comp, QuantumChannel.apply_comp, C.idealUnitaryInv_apply_idealUnitary]

end LayeredCircuitCopy

/-! ### Thermal Gibbs State and Free Energy (Appendix G) -/

section ThermodynamicsDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Thermal Gibbs state `σ_{β, H} := exp(-β H) / Tr(exp(-β H))` for a Hermitian Hamiltonian `H`
and inverse temperature `β` (Appendix G, `main.tex:1050`). -/
@[expose] def gibbsState (β : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let E := NormedSpace.exp ((-(β : ℂ)) • H)
  (E.trace)⁻¹ • E

theorem gibbsState_eq_smul_exp (β : ℝ) (H : Matrix ι ι ℂ) :
    gibbsState β H =
      ((NormedSpace.exp ((-(β : ℂ)) • H)).trace)⁻¹ • NormedSpace.exp ((-(β : ℂ)) • H) := rfl

/-- Nonequilibrium free energy `F(τ) := Tr(τ H) - S_nats(τ) / β` in natural-log units
(Appendix G, `main.tex:1054`). -/
@[expose] def freeEnergy (β : ℝ) (H τ : Matrix ι ι ℂ) : ℝ :=
  expVal H τ - τ.vonNeumannEntropy / β

theorem freeEnergy_eq_expVal_sub (β : ℝ) (H τ : Matrix ι ι ℂ) :
    freeEnergy β H τ = expVal H τ - τ.vonNeumannEntropy / β := rfl

end ThermodynamicsDefs

end Papers.arxiv_2208_09178

end
