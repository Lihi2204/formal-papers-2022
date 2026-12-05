module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "A Stochastic Calculus Approach
   to the Oracle Separation of BQP and PH", toc-v018a017, DOI:
   https://doi.org/10.4086/toc.2022.v018a017. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import Papers.toc_v018a017.BrownianPrelims
public import Papers.toc_v018a017.ClassicalBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Forrelation algorithms, Proposition 6.1, and Main Separation Theorem (Section 6)

This module formalizes Section 6 and the main oracle separation (Equations (1)–(2)) of Wu
(*A Stochastic Calculus Approach to the Oracle Separation of BQP and PH*, Theory of Computing 2022,
`doi:10.4086/toc.2022.v018a017`):

* **1-query Quantum Forrelation algorithm** (`forrelationInit₁`, `forrelationUnitary₁`,
  `forrelationAcceptSet₁`, `forrelationQueryAlg₁_acceptProb`): a 1-query algorithm in
  `Cslib.Quantum.run` accepting `(x, y)` with exact probability `(1 + φ(x, y)) / 2`.
* **2-query Quantum Forrelation algorithm** (`forrelationInit₂`, `forrelationUnitary₂`,
  `forrelationAcceptSet₂`, `forrelationQueryAlg₂_acceptProb`): the 2-query algorithm of Section 6
  accepting `(x, y)` with exact probability `φ(x, y)²`.
* **Proposition 6.1** (`prop_6_1_forrelation_lower_bound`): for all `n ≥ 1`,
  `E[φ(B_τ)] ≥ ε / 4 = 1 / (32 · ln(2 · 2^n))`.
* **Equation (2)** (`eq_2_quantum_rounded_advantage_ge`): the 1-query quantum algorithm
  distinguishes the rounded distribution `D'` from uniform with advantage at least
  `ε / 8 = 1 / (64 · ln(2 · 2^n))`.
* **Main Separation Theorem** (`oracle_separation_forrelation_exists`): unconditional existence
  for every `n ≥ 1` of a probability distribution `D'` on `BitString (2 * 2 ^ n)` separated by the
  1-query quantum algorithm (`≥ 1 / (64 · ln(2 · 2^n))`) while fooling every unbounded fan-in
  depth-`d`, size-`m` Boolean circuit up to
  `(2 · ln(2 · 2^n) · √(2^n))⁻¹ · (32 · (1536 · ln m)^{d - 1})²`.
* **Joint non-vacuity witness** (`nonvacuity_witness_n2`): explicit non-degenerate instantiation
  at `n = 2` (`N = 4`, `2N = 8` bits) with a concrete depth-2, size-2 unbounded fan-in circuit.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory PaperLib PaperLib.Probability PaperLib.Computability
open Cslib Cslib.BitString Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded
open scoped BigOperators NNReal ENNReal Matrix Topology

namespace Papers.toc_v018a017

/-! ### Complex Hadamard isometry and quantum query building blocks -/

private lemma sum_norm_sq_hadamard_complex (n : ℕ) (c : Fin (2 ^ n) → ℂ) :
    ∑ i : Fin (2 ^ n), ‖∑ j : Fin (2 ^ n), ((normalizedHadamard n i j : ℝ) : ℂ) * c j‖ ^ 2 =
      ∑ j : Fin (2 ^ n), ‖c j‖ ^ 2 := by
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hmul (v : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)) :
      (Matrix.toEuclideanLin (normalizedHadamard n) (WithLp.toLp 2 v)).ofLp i =
        ∑ j : Fin (2 ^ n), normalizedHadamard n i j * v j := rfl
  have hre : ∑ i : Fin (2 ^ n),
        (∑ j : Fin (2 ^ n), normalizedHadamard n i j * (c j).re) ^ 2 =
      ∑ j : Fin (2 ^ n), (c j).re ^ 2 := by
    have h := congrArg (fun r : ℝ ↦ r ^ 2)
      (norm_toEuclideanLin_normalizedHadamard n (WithLp.toLp 2 fun j ↦ (c j).re))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    simpa only [hmul, Real.norm_eq_abs, sq_abs] using h
  have him : ∑ i : Fin (2 ^ n),
        (∑ j : Fin (2 ^ n), normalizedHadamard n i j * (c j).im) ^ 2 =
      ∑ j : Fin (2 ^ n), (c j).im ^ 2 := by
    have h := congrArg (fun r : ℝ ↦ r ^ 2)
      (norm_toEuclideanLin_normalizedHadamard n (WithLp.toLp 2 fun j ↦ (c j).im))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    simpa only [hmul, Real.norm_eq_abs, sq_abs] using h
  simp_rw [hnorm, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    sum_add_distrib]
  rw [hre, him]

private lemma normalizedHadamard_zero_row (n : ℕ) (j : Fin (2 ^ n)) :
    normalizedHadamard n ⟨0, Nat.two_pow_pos n⟩ j = (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
  have hbits0 : Matrix.bitsEquiv n (fun _ ↦ (0 : Fin 2)) = ⟨0, Nat.two_pow_pos n⟩ := by
    apply Fin.ext
    rw [Matrix.bitsEquiv_val_eq_bitIndex, Matrix.bitIndex_def]
    simp
  let σ : Fin n → Fin 2 := (Matrix.bitsEquiv n).symm j
  have hj : j = Matrix.bitsEquiv n σ := ((Matrix.bitsEquiv n).apply_symm_apply j).symm
  have hsyl : Matrix.sylvesterHadamard n ⟨0, Nat.two_pow_pos n⟩ j = 1 := by
    rw [← hbits0, hj, Matrix.sylvesterHadamard_bitsEquiv_apply]
    simp
  rw [normalizedHadamard_apply, hsyl, mul_one]

/-- Block-diagonal isometry on `State (2 * 2 ^ n) Unit` acting as the identity on the left (`x`)
branch and as `normalizedHadamard n` on the right (`y`) branch. -/
def forrelationRightHad (n : ℕ) :
    State (2 * 2 ^ n) Unit →ₗᵢ[ℂ] State (2 * 2 ^ n) Unit where
  toFun ψ := WithLp.toLp 2 fun p ↦
    match (forrelationIndexEquiv n).symm p.1 with
    | Sum.inl _ => ψ.ofLp p
    | Sum.inr i => ∑ j : Fin (2 ^ n), ((normalizedHadamard n i j : ℝ) : ℂ) *
        ψ.ofLp (forrelationIndexEquiv n (Sum.inr j), p.2)
  map_add' ψ φ := by
    ext p
    simp only [PiLp.add_apply]
    cases h : (forrelationIndexEquiv n).symm p.1 with
    | inl i => rfl
    | inr i => simp only [mul_add, sum_add_distrib]
  map_smul' c ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases h : (forrelationIndexEquiv n).symm p.1 with
    | inl i => rfl
    | inr i =>
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ by ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let eProd : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) × (Bool × Unit) ≃
        Fin (2 * 2 ^ n) × Bool × Unit :=
      Equiv.prodCongr (forrelationIndexEquiv n) (Equiv.refl _)
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← eProd.sum_comp]
    conv_rhs => rw [← eProd.sum_comp]
    rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [eProd, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply]
    congr 1
    exact sum_norm_sq_hadamard_complex n fun j ↦ ψ.ofLp (forrelationIndexEquiv n (Sum.inr j), r)

private lemma forrelationRightHad_apply_inl (n : ℕ) (ψ : State (2 * 2 ^ n) Unit)
    (i : Fin (2 ^ n)) (r : Bool × Unit) :
    (forrelationRightHad n ψ).ofLp (forrelationIndexEquiv n (Sum.inl i), r) =
      ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), r) := by
  change (match (forrelationIndexEquiv n).symm (forrelationIndexEquiv n (Sum.inl i)) with
    | Sum.inl _ => ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), r)
    | Sum.inr k => ∑ j : Fin (2 ^ n), ((normalizedHadamard n k j : ℝ) : ℂ) *
        ψ.ofLp (forrelationIndexEquiv n (Sum.inr j), r)) = _
  rw [Equiv.symm_apply_apply]

private lemma forrelationRightHad_apply_inr (n : ℕ) (ψ : State (2 * 2 ^ n) Unit)
    (i : Fin (2 ^ n)) (r : Bool × Unit) :
    (forrelationRightHad n ψ).ofLp (forrelationIndexEquiv n (Sum.inr i), r) =
      ∑ j : Fin (2 ^ n), ((normalizedHadamard n i j : ℝ) : ℂ) *
        ψ.ofLp (forrelationIndexEquiv n (Sum.inr j), r) := by
  change (match (forrelationIndexEquiv n).symm (forrelationIndexEquiv n (Sum.inr i)) with
    | Sum.inl _ => ψ.ofLp (forrelationIndexEquiv n (Sum.inr i), r)
    | Sum.inr k => ∑ j : Fin (2 ^ n), ((normalizedHadamard n k j : ℝ) : ℂ) *
        ψ.ofLp (forrelationIndexEquiv n (Sum.inr j), r)) = _
  rw [Equiv.symm_apply_apply]

/-- Block-diagonal isometry on `State (2 * 2 ^ n) Unit` acting as `normalizedHadamard n` on the
left (`x`) branch and as the identity on the right (`y`) branch. -/
def forrelationLeftHad (n : ℕ) :
    State (2 * 2 ^ n) Unit →ₗᵢ[ℂ] State (2 * 2 ^ n) Unit where
  toFun ψ := WithLp.toLp 2 fun p ↦
    match (forrelationIndexEquiv n).symm p.1 with
    | Sum.inl i => ∑ j : Fin (2 ^ n), ((normalizedHadamard n i j : ℝ) : ℂ) *
        ψ.ofLp (forrelationIndexEquiv n (Sum.inl j), p.2)
    | Sum.inr _ => ψ.ofLp p
  map_add' ψ φ := by
    ext p
    simp only [PiLp.add_apply]
    cases h : (forrelationIndexEquiv n).symm p.1 with
    | inl i => simp only [mul_add, sum_add_distrib]
    | inr i => rfl
  map_smul' c ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases h : (forrelationIndexEquiv n).symm p.1 with
    | inl i =>
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ by ring
    | inr i => rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let eProd : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) × (Bool × Unit) ≃
        Fin (2 * 2 ^ n) × Bool × Unit :=
      Equiv.prodCongr (forrelationIndexEquiv n) (Equiv.refl _)
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← eProd.sum_comp]
    conv_rhs => rw [← eProd.sum_comp]
    rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [eProd, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply]
    congr 1
    exact sum_norm_sq_hadamard_complex n fun j ↦ ψ.ofLp (forrelationIndexEquiv n (Sum.inl j), r)

private lemma forrelationLeftHad_apply_inl (n : ℕ) (ψ : State (2 * 2 ^ n) Unit)
    (i : Fin (2 ^ n)) (r : Bool × Unit) :
    (forrelationLeftHad n ψ).ofLp (forrelationIndexEquiv n (Sum.inl i), r) =
      ∑ j : Fin (2 ^ n), ((normalizedHadamard n i j : ℝ) : ℂ) *
        ψ.ofLp (forrelationIndexEquiv n (Sum.inl j), r) := by
  change (match (forrelationIndexEquiv n).symm (forrelationIndexEquiv n (Sum.inl i)) with
    | Sum.inl k => ∑ j : Fin (2 ^ n), ((normalizedHadamard n k j : ℝ) : ℂ) *
        ψ.ofLp (forrelationIndexEquiv n (Sum.inl j), r)
    | Sum.inr _ => ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), r)) = _
  rw [Equiv.symm_apply_apply]

/-- Single-qubit Hadamard gate acting on the branch selector `Sum.inl i` vs. `Sum.inr i`. -/
def forrelationSelHad (n : ℕ) :
    State (2 * 2 ^ n) Unit →ₗᵢ[ℂ] State (2 * 2 ^ n) Unit where
  toFun ψ := WithLp.toLp 2 fun p ↦
    match (forrelationIndexEquiv n).symm p.1 with
    | Sum.inl i => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), p.2) +
          ψ.ofLp (forrelationIndexEquiv n (Sum.inr i), p.2))
    | Sum.inr i => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), p.2) -
          ψ.ofLp (forrelationIndexEquiv n (Sum.inr i), p.2))
  map_add' ψ φ := by
    ext p
    simp only [PiLp.add_apply]
    cases h : (forrelationIndexEquiv n).symm p.1 with
    | inl i => ring
    | inr i => ring
  map_smul' c ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases h : (forrelationIndexEquiv n).symm p.1 with
    | inl i => ring
    | inr i => ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let eProd : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) × (Bool × Unit) ≃
        Fin (2 * 2 ^ n) × Bool × Unit :=
      Equiv.prodCongr (forrelationIndexEquiv n) (Equiv.refl _)
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← eProd.sum_comp]
    conv_rhs => rw [← eProd.sum_comp]
    rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [eProd, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    set a : ℂ := ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), r)
    set b : ℂ := ψ.ofLp (forrelationIndexEquiv n (Sum.inr i), r)
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hn (a + b), hn (a - b), hn a, hn b]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    linarith

private lemma forrelationSelHad_apply_inl (n : ℕ) (ψ : State (2 * 2 ^ n) Unit)
    (i : Fin (2 ^ n)) (r : Bool × Unit) :
    (forrelationSelHad n ψ).ofLp (forrelationIndexEquiv n (Sum.inl i), r) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), r) +
          ψ.ofLp (forrelationIndexEquiv n (Sum.inr i), r)) := by
  change (match (forrelationIndexEquiv n).symm (forrelationIndexEquiv n (Sum.inl i)) with
    | Sum.inl k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (forrelationIndexEquiv n (Sum.inl k), r) +
          ψ.ofLp (forrelationIndexEquiv n (Sum.inr k), r))
    | Sum.inr k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (forrelationIndexEquiv n (Sum.inl k), r) -
          ψ.ofLp (forrelationIndexEquiv n (Sum.inr k), r))) = _
  rw [Equiv.symm_apply_apply]

/-- Branch-swap isometry exchanging `(forrelationIndexEquiv n (Sum.inl i), r)` and
`(forrelationIndexEquiv n (Sum.inr i), r)`. -/
def forrelationSwapBranch (n : ℕ) :
    State (2 * 2 ^ n) Unit →ₗᵢ[ℂ] State (2 * 2 ^ n) Unit where
  toFun ψ := WithLp.toLp 2 fun p ↦
    match (forrelationIndexEquiv n).symm p.1 with
    | Sum.inl i => ψ.ofLp (forrelationIndexEquiv n (Sum.inr i), p.2)
    | Sum.inr i => ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), p.2)
  map_add' ψ φ := by
    ext p
    simp only [PiLp.add_apply]
    cases h : (forrelationIndexEquiv n).symm p.1 <;> rfl
  map_smul' c ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases h : (forrelationIndexEquiv n).symm p.1 <;> rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let eProd : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) × (Bool × Unit) ≃
        Fin (2 * 2 ^ n) × Bool × Unit :=
      Equiv.prodCongr (forrelationIndexEquiv n) (Equiv.refl _)
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← eProd.sum_comp]
    conv_rhs => rw [← eProd.sum_comp]
    rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
    simp only [eProd, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply]

private lemma forrelationSwapBranch_apply_inr (n : ℕ) (ψ : State (2 * 2 ^ n) Unit)
    (i : Fin (2 ^ n)) (r : Bool × Unit) :
    (forrelationSwapBranch n ψ).ofLp (forrelationIndexEquiv n (Sum.inr i), r) =
      ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), r) := by
  change (match (forrelationIndexEquiv n).symm (forrelationIndexEquiv n (Sum.inr i)) with
    | Sum.inl k => ψ.ofLp (forrelationIndexEquiv n (Sum.inr k), r)
    | Sum.inr k => ψ.ofLp (forrelationIndexEquiv n (Sum.inl k), r)) = _
  rw [Equiv.symm_apply_apply]

/-! ### 1-query Quantum Forrelation algorithm (Section 6) -/

/-- Initial unit state of the 1-query Forrelation algorithm: uniform superposition over all `2N`
oracle indices with control bit `true`. -/
def forrelationInit₁ (n : ℕ) : State (2 * 2 ^ n) Unit :=
  WithLp.toLp 2 fun p ↦ if p.2.1 then (((Real.sqrt (2 * (2 ^ n : ℝ)))⁻¹ : ℝ) : ℂ) else 0

theorem norm_forrelationInit₁ (n : ℕ) : ‖forrelationInit₁ n‖ = 1 := by
  have hsq : ‖forrelationInit₁ n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hterm (k : Fin (2 * 2 ^ n)) :
        ∑ r : Bool × Unit, ‖(forrelationInit₁ n).ofLp (k, r)‖ ^ 2 =
          (2 * (2 ^ n : ℝ))⁻¹ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_unique, forrelationInit₁, ↓reduceIte, Bool.false_eq_true,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (2 ^ n : ℝ))]
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (forrelationInit₁ n)]

/-- Unitary schedule for the 1-query Forrelation algorithm: identity before the query, followed by
controlled Hadamard on the right branch and branch-selector Hadamard after query 1. -/
def forrelationUnitary₁ (n : ℕ) : ℕ → State (2 * 2 ^ n) Unit →ₗᵢ[ℂ] State (2 * 2 ^ n) Unit
  | 0 => LinearIsometry.id
  | _ + 1 => (forrelationSelHad n).comp (forrelationRightHad n)

/-- Accepting measurement outcome set of the 1-query Forrelation algorithm: left branch (`Sum.inl`)
with control bit `true`. -/
def forrelationAcceptSet₁ (n : ℕ) : Finset (Fin (2 * 2 ^ n) × Bool × Unit) :=
  univ.image fun i : Fin (2 ^ n) ↦ (forrelationIndexEquiv n (Sum.inl i), true, ())

/-- **Exact acceptance probability of the 1-query Quantum Forrelation algorithm**:
on input `z : BitString (2 * 2 ^ n)` representing `(x, y) ∈ {-1, 1}^N × {-1, 1}^N`,
`forrelationUnitary₁ n` makes `1` phase-oracle query and accepts with exact probability
`(1 + φ(x, y)) / 2`. -/
theorem forrelationQueryAlg₁_acceptProb (n : ℕ) (z : BitString (2 * 2 ^ n)) :
    measureProb (run (forrelationUnitary₁ n) (forrelationInit₁ n) z 1) (forrelationAcceptSet₁ n) =
      (1 + forrelation
        (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (z (forrelationIndexEquiv n (Sum.inl i))))
        (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (z (forrelationIndexEquiv n (Sum.inr j))))) /
        2 := by
  let x : EuclideanSpace ℝ (Fin (2 ^ n)) :=
    WithLp.toLp 2 fun i ↦ signVal (z (forrelationIndexEquiv n (Sum.inl i)))
  let y : EuclideanSpace ℝ (Fin (2 ^ n)) :=
    WithLp.toLp 2 fun j ↦ signVal (z (forrelationIndexEquiv n (Sum.inr j)))
  let ψ := run (forrelationUnitary₁ n) (forrelationInit₁ n) z 1
  have hsign (k : Fin (2 * 2 ^ n)) :
      (if true && z k then (-1 : ℂ) else 1) = ((signVal (z k) : ℝ) : ℂ) := by
    cases z k <;> simp [signVal]
  have hamp (i : Fin (2 ^ n)) :
      ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), true, ()) =
        (((2 * Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          ((x.ofLp i + (Matrix.toEuclideanLin (normalizedHadamard n) y).ofLp i : ℝ) : ℂ) := by
    have hψ : ψ = forrelationSelHad n
        (forrelationRightHad n (phaseOracle z (forrelationInit₁ n))) := rfl
    rw [hψ, forrelationSelHad_apply_inl, forrelationRightHad_apply_inl,
      forrelationRightHad_apply_inr]
    have hleft :
        (phaseOracle z (forrelationInit₁ n)).ofLp
          (forrelationIndexEquiv n (Sum.inl i), true, ()) =
        ((x.ofLp i : ℝ) : ℂ) * (((Real.sqrt (2 * (2 ^ n : ℝ)))⁻¹ : ℝ) : ℂ) := by
      simp only [phaseOracle_apply, forrelationInit₁, ↓reduceIte, hsign, x]
    have hright :
        ∑ j : Fin (2 ^ n), ((normalizedHadamard n i j : ℝ) : ℂ) *
          (phaseOracle z (forrelationInit₁ n)).ofLp
            (forrelationIndexEquiv n (Sum.inr j), true, ()) =
        (((Matrix.toEuclideanLin (normalizedHadamard n) y).ofLp i : ℝ) : ℂ) *
          (((Real.sqrt (2 * (2 ^ n : ℝ)))⁻¹ : ℝ) : ℂ) := by
      simp only [phaseOracle_apply, forrelationInit₁, ↓reduceIte, hsign]
      have hmul : (Matrix.toEuclideanLin (normalizedHadamard n) y).ofLp i =
          ∑ j : Fin (2 ^ n), normalizedHadamard n i j * y.ofLp j := rfl
      rw [hmul, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.ofReal_mul, y]
      ring
    rw [hleft, hright]
    have hsqrt : (Real.sqrt 2)⁻¹ * (Real.sqrt (2 * (2 ^ n : ℝ)))⁻¹ =
        (2 * Real.sqrt (2 ^ n : ℝ))⁻¹ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_inv, ← mul_assoc,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * (2 ^ n : ℝ)))⁻¹ : ℝ) : ℂ) =
        (((2 * Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hsqrt
    have hlin : ∀ (u v c₁ c₂ : ℂ), c₁ * (u * c₂ + v * c₂) = (c₁ * c₂) * (u + v) := by
      intros; ring
    rw [hlin, hsqrtC, Complex.ofReal_add]
  have hinj : Function.Injective (fun i : Fin (2 ^ n) ↦
      (forrelationIndexEquiv n (Sum.inl i), true, ())) := by
    intro i j hij
    have h1 := (Prod.mk.inj hij).1
    exact Sum.inl.inj ((forrelationIndexEquiv n).injective h1)
  have hmeas : measureProb ψ (forrelationAcceptSet₁ n) =
      ∑ i : Fin (2 ^ n), ‖ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), true, ())‖ ^ 2 := by
    unfold measureProb forrelationAcceptSet₁
    rw [sum_image fun i _ j _ h ↦ hinj h]
  rw [hmeas]
  have hterm (i : Fin (2 ^ n)) :
      ‖ψ.ofLp (forrelationIndexEquiv n (Sum.inl i), true, ())‖ ^ 2 =
        (4 * (2 ^ n : ℝ))⁻¹ *
          (x.ofLp i + (Matrix.toEuclideanLin (normalizedHadamard n) y).ofLp i) ^ 2 := by
    rw [hamp i, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inv_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))]
    norm_num
  simp_rw [hterm, ← mul_sum]
  have hexpand : ∑ i : Fin (2 ^ n),
        (x.ofLp i + (Matrix.toEuclideanLin (normalizedHadamard n) y).ofLp i) ^ 2 =
      ‖x‖ ^ 2 + 2 * inner ℝ x (Matrix.toEuclideanLin (normalizedHadamard n) y) +
        ‖Matrix.toEuclideanLin (normalizedHadamard n) y‖ ^ 2 := by
    have hsq1 : ‖x‖ ^ 2 = ∑ i : Fin (2 ^ n), x.ofLp i ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    have hsq2 : ‖Matrix.toEuclideanLin (normalizedHadamard n) y‖ ^ 2 =
        ∑ i : Fin (2 ^ n), (Matrix.toEuclideanLin (normalizedHadamard n) y).ofLp i ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    have hin : inner ℝ x (Matrix.toEuclideanLin (normalizedHadamard n) y) =
        ∑ i : Fin (2 ^ n), x.ofLp i * (Matrix.toEuclideanLin (normalizedHadamard n) y).ofLp i := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsq1, hsq2, hin, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ by ring
  have hnorm_x : ‖x‖ ^ 2 = (2 ^ n : ℝ) := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, x, abs_signVal, one_pow,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hnorm_y : ‖Matrix.toEuclideanLin (normalizedHadamard n) y‖ ^ 2 = (2 ^ n : ℝ) := by
    rw [norm_toEuclideanLin_normalizedHadamard]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, y, abs_signVal, one_pow,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hforr : inner ℝ x (Matrix.toEuclideanLin (normalizedHadamard n) y) =
      (2 ^ n : ℝ) * forrelation x y := by
    rw [forrelation_eq_inner]
    field_simp
  rw [hexpand, hnorm_x, hnorm_y, hforr]
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  field_simp [h2n]
  ring

/-! ### 2-query Quantum Forrelation algorithm (Section 6, `paper.md:330`) -/

/-- Initial unit state `|0⟩` of the 2-query Forrelation algorithm (`paper.md:330`). -/
def forrelationInit₂ (n : ℕ) : State (2 * 2 ^ n) Unit :=
  ket (forrelationIndexEquiv n (Sum.inl ⟨0, Nat.two_pow_pos n⟩), true, ())

theorem norm_forrelationInit₂ (n : ℕ) : ‖forrelationInit₂ n‖ = 1 :=
  norm_ket _

/-- Unitary schedule for the 2-query Forrelation algorithm (`paper.md:330`):
prepare uniform superposition (`H_N` on `x`), query `x`, apply `H_N` and swap to `y`, query `y`,
apply `H_N` on `y`. -/
def forrelationUnitary₂ (n : ℕ) : ℕ → State (2 * 2 ^ n) Unit →ₗᵢ[ℂ] State (2 * 2 ^ n) Unit
  | 0 => forrelationLeftHad n
  | 1 => (forrelationSwapBranch n).comp (forrelationLeftHad n)
  | _ + 2 => forrelationRightHad n

/-- Accepting measurement outcome set `{|0⟩}` (on the right branch) of the 2-query algorithm. -/
def forrelationAcceptSet₂ (n : ℕ) : Finset (Fin (2 * 2 ^ n) × Bool × Unit) :=
  {(forrelationIndexEquiv n (Sum.inr ⟨0, Nat.two_pow_pos n⟩), true, ())}

/-- **Exact acceptance probability of the 2-query Quantum Forrelation algorithm** (`paper.md:330`):
accepting when measuring `|0⟩` after `H_N O_y H_N O_x H_N |0⟩` occurs with exact probability
`φ(x, y)²`. -/
theorem forrelationQueryAlg₂_acceptProb (n : ℕ) (z : BitString (2 * 2 ^ n)) :
    measureProb (run (forrelationUnitary₂ n) (forrelationInit₂ n) z 2) (forrelationAcceptSet₂ n) =
      (forrelation
        (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (z (forrelationIndexEquiv n (Sum.inl i))))
        (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (z (forrelationIndexEquiv n (Sum.inr j))))) ^
        2 := by
  let e := forrelationIndexEquiv n
  let z0 : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  let x : EuclideanSpace ℝ (Fin (2 ^ n)) := WithLp.toLp 2 fun i ↦ signVal (z (e (Sum.inl i)))
  let y : EuclideanSpace ℝ (Fin (2 ^ n)) := WithLp.toLp 2 fun j ↦ signVal (z (e (Sum.inr j)))
  have hsign (k : Fin (2 * 2 ^ n)) :
      (if true && z k then (-1 : ℂ) else 1) = ((signVal (z k) : ℝ) : ℂ) := by
    cases z k <;> simp [signVal]
  have hstep0 (i : Fin (2 ^ n)) :
      (run (forrelationUnitary₂ n) (forrelationInit₂ n) z 0).ofLp
          (forrelationIndexEquiv n (Sum.inl i), true, ()) =
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    have hr0 : run (forrelationUnitary₂ n) (forrelationInit₂ n) z 0 =
        forrelationLeftHad n (forrelationInit₂ n) := rfl
    rw [hr0, forrelationLeftHad_apply_inl, sum_eq_single z0]
    · have hket : (forrelationInit₂ n).ofLp (forrelationIndexEquiv n (Sum.inl z0), true, ()) =
          1 := by
        simp [forrelationInit₂, z0, ket_apply]
      rw [hket, mul_one]
      have hsym : normalizedHadamard n i z0 = normalizedHadamard n z0 i := by
        have h := congr_fun (congr_fun (normalizedHadamard_transpose n) i) z0
        simpa [Matrix.transpose_apply] using h.symm
      rw [hsym, normalizedHadamard_zero_row]
    · intro j _ hj
      have hne : (forrelationIndexEquiv n (Sum.inl j), true, ()) ≠
          (forrelationIndexEquiv n (Sum.inl z0), true, ()) := fun h ↦
        hj (Sum.inl.inj ((forrelationIndexEquiv n).injective (Prod.mk.inj h).1))
      have hket : (forrelationInit₂ n).ofLp (forrelationIndexEquiv n (Sum.inl j), true, ()) =
          0 := by
        simpa [forrelationInit₂, z0, ket_apply] using hne
      rw [hket, mul_zero]
    · intro h; exact absurd (mem_univ z0) h
  have hstep1 (j : Fin (2 ^ n)) :
      (run (forrelationUnitary₂ n) (forrelationInit₂ n) z 1).ofLp
          (forrelationIndexEquiv n (Sum.inr j), true, ()) =
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Matrix.toEuclideanLin (normalizedHadamard n) x).ofLp j : ℝ) : ℂ) := by
    have hr1 : run (forrelationUnitary₂ n) (forrelationInit₂ n) z 1 =
        forrelationSwapBranch n (forrelationLeftHad n (phaseOracle z
          (run (forrelationUnitary₂ n) (forrelationInit₂ n) z 0))) := rfl
    rw [hr1, forrelationSwapBranch_apply_inr, forrelationLeftHad_apply_inl]
    simp only [phaseOracle_apply, hsign, hstep0]
    have hmul : (Matrix.toEuclideanLin (normalizedHadamard n) x).ofLp j =
        ∑ i : Fin (2 ^ n), normalizedHadamard n j i * x.ofLp i := rfl
    rw [hmul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.ofReal_mul, x, e]
    ring
  have hstep2 :
      (run (forrelationUnitary₂ n) (forrelationInit₂ n) z 2).ofLp
          (forrelationIndexEquiv n (Sum.inr z0), true, ()) =
        ((forrelation x y : ℝ) : ℂ) := by
    have hr2 : run (forrelationUnitary₂ n) (forrelationInit₂ n) z 2 =
        forrelationRightHad n (phaseOracle z
          (run (forrelationUnitary₂ n) (forrelationInit₂ n) z 1)) := rfl
    rw [hr2, forrelationRightHad_apply_inr]
    simp only [phaseOracle_apply, hsign, hstep1, z0, normalizedHadamard_zero_row]
    have hforr_eq : forrelation x y =
        (1 / (2 ^ n : ℝ)) *
          ∑ j : Fin (2 ^ n),
            y.ofLp j * (Matrix.toEuclideanLin (normalizedHadamard n) x).ofLp j := by
      rw [forrelation_eq_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      have hmul : (Matrix.toEuclideanLin (normalizedHadamard n) x).ofLp j =
          ∑ i : Fin (2 ^ n), normalizedHadamard n j i * x.ofLp i := rfl
      rw [hmul, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have hsym : normalizedHadamard n j i = normalizedHadamard n i j := by
        have h := congr_fun (congr_fun (normalizedHadamard_transpose n) j) i
        simpa [Matrix.transpose_apply] using h.symm
      rw [hsym]
      ring
    rw [hforr_eq, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hinv : (Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹ = 1 / (2 ^ n : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    have hinvC : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hinv
    simp only [Complex.ofReal_mul, y, e]
    calc (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
            (((signVal (z (forrelationIndexEquiv n (Sum.inr j))) : ℝ) : ℂ) *
              ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
                (((Matrix.toEuclideanLin (normalizedHadamard n) x).ofLp j : ℝ) : ℂ)))
        = ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
            (((signVal (z (forrelationIndexEquiv n (Sum.inr j))) : ℝ) : ℂ) *
              (((Matrix.toEuclideanLin (normalizedHadamard n) x).ofLp j : ℝ) : ℂ)) := by ring
      _ = ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) *
            (((signVal (z (forrelationIndexEquiv n (Sum.inr j))) : ℝ) : ℂ) *
              (((Matrix.toEuclideanLin (normalizedHadamard n) x).ofLp j : ℝ) : ℂ)) := by
          rw [hinvC]
  unfold measureProb forrelationAcceptSet₂
  rw [sum_singleton, hstep2, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Multilinear extension and uniform expectation of the Forrelation functional -/

/-- Under the uniform distribution on `BitString (2 * 2 ^ n)`, the expected Forrelation is `0`. -/
theorem expect_forrelation_uniform (n : ℕ) :
    𝔼 z : BitString (2 * 2 ^ n),
      forrelation
        (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (z (forrelationIndexEquiv n (Sum.inl i))))
        (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (z (forrelationIndexEquiv n (Sum.inr j)))) =
      0 := by
  let e := forrelationIndexEquiv n
  have hrew (z : BitString (2 * 2 ^ n)) :
      forrelation
        (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (z (e (Sum.inl i))))
        (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (z (e (Sum.inr j)))) =
      (1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
        normalizedHadamard n i j * chi ℝ {e (Sum.inl i), e (Sum.inr j)} z := by
    rw [forrelation_eq_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h ↦ by
      have := e.injective h; cases this
    rw [chi_eq_prod_signVal, prod_pair hne]
    ring
  change 𝔼 z : BitString (2 * 2 ^ n),
      forrelation
        (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (z (e (Sum.inl i))))
        (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (z (e (Sum.inr j)))) = 0
  simp_rw [hrew]
  rw [← mul_expect, expect_sum_comm]
  have hzero (i : Fin (2 ^ n)) :
      𝔼 z : BitString (2 * 2 ^ n), ∑ j : Fin (2 ^ n),
          normalizedHadamard n i j * chi ℝ {e (Sum.inl i), e (Sum.inr j)} z = 0 := by
    rw [expect_sum_comm]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [← mul_expect]
    have hne : ({e (Sum.inl i), e (Sum.inr j)} : Finset (Fin (2 * 2 ^ n))) ≠ ∅ := by simp
    have hchi0 : 𝔼 z : BitString (2 * 2 ^ n), chi ℝ {e (Sum.inl i), e (Sum.inr j)} z = 0 := by
      have h : 𝔼 z : BitString (2 * 2 ^ n),
          chi ℝ {e (Sum.inl i), e (Sum.inr j)} z * chi ℝ ∅ z =
          if ({e (Sum.inl i), e (Sum.inr j)} : Finset (Fin (2 * 2 ^ n))) = ∅ then 1 else 0 :=
        expect_chi_mul_chi _ _
      simpa [chi_empty, hne] using h
    rw [hchi0, mul_zero]
  rw [sum_eq_zero fun i _ ↦ hzero i, mul_zero]

/-- The multilinear extension of the Boolean Forrelation function coincides everywhere on
`ℝ^{N + N}` with `forrelationVec`. -/
theorem multilinearEval_forrelation (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))) :
    multilinearEval (fun b : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool ↦
        forrelation
          (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (b (Sum.inl i)))
          (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (b (Sum.inr j)))) x =
      forrelationVec x := by
  let g : ((Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool) → ℝ := fun b ↦
    forrelation
      (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (b (Sum.inl i)))
      (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (b (Sum.inr j)))
  have hg_eq (b : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool) :
      g b = (1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
        normalizedHadamard n i j * chi ℝ {Sum.inl i, Sum.inr j} b := by
    dsimp [g]
    rw [forrelation_eq_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    have hne : (Sum.inl i : Fin (2 ^ n) ⊕ Fin (2 ^ n)) ≠ Sum.inr j := by simp
    rw [chi_eq_prod_signVal, prod_pair hne]
    ring
  have hfc (S : Finset (Fin (2 ^ n) ⊕ Fin (2 ^ n))) :
      fourierCoeff g S = (1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
        if ({Sum.inl i, Sum.inr j} : Finset (Fin (2 ^ n) ⊕ Fin (2 ^ n))) = S then
          normalizedHadamard n i j
        else 0 := by
    simp only [fourierCoeff, hg_eq]
    have hstep : 𝔼 b, ((1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
          normalizedHadamard n i j * chi ℝ {Sum.inl i, Sum.inr j} b) * chi ℝ S b =
        (1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
          normalizedHadamard n i j *
            𝔼 b, chi ℝ {Sum.inl i, Sum.inr j} b * chi ℝ S b := by
      have hterm_b (b : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool) :
          ((1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
              normalizedHadamard n i j * chi ℝ {Sum.inl i, Sum.inr j} b) * chi ℝ S b =
            (1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
              normalizedHadamard n i j * (chi ℝ {Sum.inl i, Sum.inr j} b * chi ℝ S b) := by
        rw [mul_assoc]
        congr 1
        rw [sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm_b]
      rw [← mul_expect, expect_sum_comm]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [expect_sum_comm]
      refine sum_congr rfl fun j _ ↦ (mul_expect _ _ _).symm
    rw [hstep]
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [expect_chi_mul_chi]
    split_ifs <;> ring
  change multilinearEval g x = forrelationVec x
  rw [multilinearEval_eq_sum]
  simp_rw [hfc, mul_assoc, sum_mul]
  rw [← mul_sum]
  have hswap : ∑ S : Finset (Fin (2 ^ n) ⊕ Fin (2 ^ n)),
        ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
          (if ({Sum.inl i, Sum.inr j} : Finset (Fin (2 ^ n) ⊕ Fin (2 ^ n))) = S then
            normalizedHadamard n i j else 0) * ∏ k ∈ S, x.ofLp k =
      ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
        x.ofLp (Sum.inl i) * normalizedHadamard n i j * x.ofLp (Sum.inr j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_eq_single ({Sum.inl i, Sum.inr j} : Finset (Fin (2 ^ n) ⊕ Fin (2 ^ n)))]
    · have hne : (Sum.inl i : Fin (2 ^ n) ⊕ Fin (2 ^ n)) ≠ Sum.inr j := by simp
      rw [ite_eq_left rfl, prod_pair hne]
      ring
    · intro S _ hS
      rw [ite_eq_right (Ne.symm hS), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [hswap, forrelationVec_eq, forrelation_eq_sum]

/-! ### Proposition 6.1: Lower bound on `E[φ(B_τ)]` -/

private lemma continuous_forrelationBrownian {Ω : Type*} {n : ℕ}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n))}
    (hWcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ W t ω)) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)) :=
  (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanLin (forrelationEmbedMatrix n))).comp (hWcont ω)

private lemma forrelationBrownian_stopped_props {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {n : ℕ}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n))}
    (hW : IsFilteredBrownian ℱ W 1 P) (hW0 : ∀ ω, W 0 ω = 0)
    (hWcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ W t ω)) :
    let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
      fun t ω ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)
    let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
    IsFilteredBrownian ℱ B (forrelationCovMatrix n) P ∧
    (∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) ∧
    (∀ ω, B 0 ω = 0) ∧
    Measurable (stoppedValue B τ) ∧
    (∀ ω, stoppedValue B τ ω ∈ closedCube (Fin (2 ^ n) ⊕ Fin (2 ^ n)) 1) := by
  refine ⟨forrelationBrownian_isFilteredBrownian hW, continuous_forrelationBrownian hWcont,
    fun ω ↦ by simp [hW0 ω], ?_, ?_⟩
  · exact measurable_stoppedValue_cubeExitTime (forrelationBrownian_isFilteredBrownian hW)
      (continuous_forrelationBrownian hWcont) (forrelationEpsilon n) (1 / 2)
  · intro ω
    rw [mem_closedCube_iff]
    intro i
    have hhalf := mem_closedCube_iff.1
      (stoppedValue_cubeExitTime_mem_closedCube (T := forrelationEpsilon n)
        (continuous_forrelationBrownian hWcont) (fun ω' ↦ by simp [hW0 ω'])
        (by norm_num : (0 : ℝ) ≤ 1 / 2) ω) i
    linarith

/-- **Proposition 6.1** (`paper.md:333`): for every `n ≥ 1`, any continuous standard `2^n`-dim
filtered Brownian motion `W` lifted to `B_t = (W_t, H_N W_t)`, and stopping time
`τ = cubeExitTime B (forrelationEpsilon n) (1 / 2)`,
`E[φ(B_τ)] ≥ ε / 4 = 1 / (32 · ln(2 · 2^n))`. -/
theorem prop_6_1_forrelation_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n))}
    (hW : IsFilteredBrownian ℱ W 1 P)
    (hWcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ W t ω)) :
    let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
      fun t ω ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)
    let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
    (forrelationEpsilon n : ℝ) / 4 ≤ ∫ ω, forrelationVec (stoppedValue B τ ω) ∂P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
    fun t ω ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)
  have hB : IsFilteredBrownian ℱ B (forrelationCovMatrix n) P :=
    forrelationBrownian_isFilteredBrownian hW
  have hBcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω) := continuous_forrelationBrownian hWcont
  let ε : ℝ≥0 := forrelationEpsilon n
  have hε_pos : (0 : ℝ) < (ε : ℝ) := forrelationEpsilon_pos n
  let τ : Ω → WithTop ℝ≥0 := cubeExitTime B ε (1 / 2)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_cubeExitTime hB.adapted hBcont ε (1 / 2)
  have hb : ∀ ω, τ ω ≤ ε := cubeExitTime_le B ε (1 / 2)
  -- Step 1: `E[φ(B_τ)] = E[‖W_τ‖²] / N = E[τ]` by `forrelationVec_embed` and Proposition 3.5.
  have hforr_eq : ∫ ω, forrelationVec (stoppedValue B τ ω) ∂P =
      ∫ ω, ((τ ω).untopA : ℝ) ∂P := by
    have hpt (ω : Ω) :
        forrelationVec (stoppedValue B τ ω) =
          (1 / (2 ^ n : ℝ)) * ‖stoppedValue W τ ω‖ ^ 2 := by
      exact forrelationVec_embed (stoppedValue W τ ω)
    simp_rw [hpt, integral_const_mul]
    rw [prop_3_5_repaired hW hWcont hτ hb, Fintype.card_fin]
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h2n]
  dsimp only
  change (ε : ℝ) / 4 ≤ ∫ ω, forrelationVec (stoppedValue B τ ω) ∂P
  rw [hforr_eq]
  -- Step 2: Measurability and integrability of `ω ↦ (τ ω).untopA`.
  have huntop_coe (ω : Ω) : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
    cases hT : τ ω with
    | top => exact absurd (hT ▸ hb ω) (not_le.2 (WithTop.coe_lt_top ε))
    | coe r₀ => rfl
  have hmeas_τ : Measurable (fun ω ↦ ((τ ω).untopA : ℝ)) := by
    refine measurable_of_Iic fun c ↦ ?_
    by_cases hc : 0 ≤ c
    · let cNN : ℝ≥0 := ⟨c, hc⟩
      have hset : (fun ω ↦ ((τ ω).untopA : ℝ)) ⁻¹' Set.Iic c =
          {ω | τ ω ≤ (cNN : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
        conv_rhs => rw [← huntop_coe ω]
        rw [WithTop.coe_le_coe]
        exact Iff.rfl
      rw [hset]
      exact ℱ.le cNN _ (hτ cNN)
    · have hset : (fun ω ↦ ((τ ω).untopA : ℝ)) ⁻¹' Set.Iic c = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        linarith [NNReal.coe_nonneg (τ ω).untopA]
      rw [hset]
      exact MeasurableSet.empty
  have hint_τ : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P := by
    refine Integrable.of_bound hmeas_τ.aestronglyMeasurable (ε : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hle : (τ ω).untopA ≤ ε := WithTop.coe_le_coe.1 (by rw [huntop_coe ω]; exact hb ω)
    exact NNReal.coe_le_coe.2 hle
  -- Step 3: Markov's inequality at `t₀ = ε / 2`.
  let t₀ : ℝ≥0 := ε / 2
  have ht₀_val : (t₀ : ℝ) = (ε : ℝ) / 2 := by simp [t₀]
  have ht₀_pos : (0 : ℝ≥0) < t₀ := NNReal.coe_pos.1 (by rw [ht₀_val]; linarith)
  have ht₀_lt : t₀ < ε := NNReal.coe_lt_coe.1 (by rw [ht₀_val]; linarith)
  let E : Set Ω := {ω | τ ω ≤ (t₀ : WithTop ℝ≥0)}
  have hE_meas : MeasurableSet E := ℱ.le t₀ _ (hτ t₀)
  have hmarkov : ((ε : ℝ) / 2) * P.real Eᶜ ≤ ∫ ω, ((τ ω).untopA : ℝ) ∂P := by
    calc ((ε : ℝ) / 2) * P.real Eᶜ
        = ∫ _ω in Eᶜ, (t₀ : ℝ) ∂P := by
          rw [setIntegral_const, smul_eq_mul, ht₀_val, mul_comm]
      _ ≤ ∫ ω in Eᶜ, ((τ ω).untopA : ℝ) ∂P := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hint_τ.integrableOn
            hE_meas.compl fun ω hω ↦ ?_
          have hgt : (t₀ : WithTop ℝ≥0) < τ ω := lt_of_not_ge hω
          rw [← huntop_coe ω, WithTop.coe_lt_coe] at hgt
          exact (NNReal.coe_lt_coe.2 hgt).le
      _ ≤ ∫ ω, ((τ ω).untopA : ℝ) ∂P :=
          setIntegral_le_integral hint_τ
            (Filter.Eventually.of_forall fun ω ↦ NNReal.coe_nonneg _)
  -- Step 4: Union bound over the `2N` coordinates via Proposition 3.7 (repaired).
  have hE_union : E = ⋃ i : Fin (2 ^ n) ⊕ Fin (2 ^ n),
      {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|} := by
    ext ω
    simp only [E, τ, Set.mem_ofPred_eq, Set.mem_iUnion,
      cubeExitTime_le_iff_of_lt hBcont ht₀_lt (1 / 2) ω]
    constructor
    · rintro ⟨s, hst, i, hi⟩; exact ⟨i, s, hst, hi⟩
    · rintro ⟨i, s, hst, hi⟩; exact ⟨s, hst, i, hi⟩
  have hcoord_tail (i : Fin (2 ^ n) ⊕ Fin (2 ^ n)) :
      P.real {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|} ≤
        (2 * (2 ^ n : ℝ) ^ 2)⁻¹ := by
    have hWi : TauCeti.Probability.IsFilteredPreBrownianReal ℱ (fun t ω ↦ (B t ω).ofLp i) P :=
      hB.coord_isFilteredPreBrownianReal (forrelationCovMatrix_diag n i)
    have hWic : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ (B t ω).ofLp i) :=
      Filter.Eventually.of_forall fun ω ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hBcont ω)
    set a : ℝ := (ε : ℝ)⁻¹
    have ha_pos : 0 < a := inv_pos.2 hε_pos
    have hat : a * (t₀ : ℝ) = 1 / 2 := by
      rw [ht₀_val]
      dsimp [a]
      field_simp [hε_pos.ne']
    have hbound := prop_3_7_two_sided_repaired hWi hWic ha_pos ht₀_pos
    rw [hat] at hbound
    refine hbound.trans_eq ?_
    have hexp_arg : -(a ^ 2 * (t₀ : ℝ) / 2) = -(((2 : ℕ) : ℝ) * Real.log (2 * (2 ^ n : ℝ))) := by
      rw [ht₀_val]
      dsimp [a, ε]
      rw [forrelationEpsilon_coe]
      have hpow : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hlog : 0 < Real.log (2 * (2 ^ n : ℝ)) := Real.log_pos (by linarith)
      field_simp [hlog.ne']
      ring
    rw [hexp_arg, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by positivity : (0 : ℝ) < 2 * (2 ^ n : ℝ))]
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp [h2n]
  have hPE_le : P.real E ≤ 1 / 2 := by
    have hENN : P E ≤ ∑ i : Fin (2 ^ n) ⊕ Fin (2 ^ n),
        P {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|} := by
      rw [hE_union]
      exact measure_iUnion_fintype_le P _
    have hReal : P.real E ≤ ∑ i : Fin (2 ^ n) ⊕ Fin (2 ^ n),
        P.real {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|} := by
      have hne : ∀ i : Fin (2 ^ n) ⊕ Fin (2 ^ n),
          P {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|} ≠ ⊤ := fun _ ↦ measure_ne_top P _
      calc P.real E
          = (P E).toReal := rfl
        _ ≤ (∑ i, P {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|}).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ hne i) hENN
        _ = ∑ i, P.real {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|} :=
            ENNReal.toReal_sum fun i _ ↦ hne i
    have hsum_le : ∑ i : Fin (2 ^ n) ⊕ Fin (2 ^ n),
        P.real {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|} ≤ (2 ^ n : ℝ)⁻¹ := by
      calc ∑ i : Fin (2 ^ n) ⊕ Fin (2 ^ n),
              P.real {ω | ∃ s ≤ t₀, (1 / 2 : ℝ) ≤ |(B s ω).ofLp i|}
          ≤ ∑ _i : Fin (2 ^ n) ⊕ Fin (2 ^ n), (2 * (2 ^ n : ℝ) ^ 2)⁻¹ :=
            sum_le_sum fun i _ ↦ hcoord_tail i
        _ = (2 * (2 ^ n : ℝ)) * (2 * (2 ^ n : ℝ) ^ 2)⁻¹ := by
            simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
            ring
        _ = (2 ^ n : ℝ)⁻¹ := by
            have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
            field_simp [h2n]
    have h2le : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
      have hnat : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact_mod_cast hnat
    have hinv_le : (2 ^ n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2le
    exact hReal.trans (hsum_le.trans hinv_le)
  have hcompl_ge : (1 / 2 : ℝ) ≤ P.real Eᶜ := by
    have hadd : P.real E + P.real Eᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hE_meas.compl, Set.union_compl_self,
        Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  calc (ε : ℝ) / 4
      = ((ε : ℝ) / 2) * (1 / 2) := by ring
    _ ≤ ((ε : ℝ) / 2) * P.real Eᶜ :=
        mul_le_mul_of_nonneg_left hcompl_ge (by linarith)
    _ ≤ ∫ ω, ((τ ω).untopA : ℝ) ∂P := hmarkov

/-! ### Equation (2): Quantum advantage on the rounded discrete distribution `D'` -/

/-- **Equation (2)** (`paper.md:40`, Section 6): on the discrete rounded distribution
`D' = forrelationRoundedDist P (stoppedValue B τ)`, the 1-query Quantum Forrelation algorithm
`forrelationUnitary₁ n` distinguishes `D'` from uniform with advantage at least
`ε / 8 = 1 / (64 · ln(2 · 2^n))` for every `n ≥ 1`. -/
theorem eq_2_quantum_rounded_advantage_ge {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n))}
    (hW : IsFilteredBrownian ℱ W 1 P) (hW0 : ∀ ω, W 0 ω = 0)
    (hWcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ W t ω)) :
    let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
      fun t ω ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)
    let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
    let D' := forrelationRoundedDist P (stoppedValue B τ)
    let qAcc (z : BitString (2 * 2 ^ n)) : ℝ :=
      measureProb (run (forrelationUnitary₁ n) (forrelationInit₁ n) z 1) (forrelationAcceptSet₁ n)
    (64 * Real.log (2 * (2 ^ n : ℝ)))⁻¹ ≤
      ∑ z : BitString (2 * 2 ^ n), D' z * qAcc z - 𝔼 z : BitString (2 * 2 ^ n), qAcc z := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
    fun t ω ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)
  let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
  obtain ⟨_, _, _, hmeas, hcube1⟩ := forrelationBrownian_stopped_props hW hW0 hWcont
  let D' := forrelationRoundedDist P (stoppedValue B τ)
  let qAcc (z : BitString (2 * 2 ^ n)) : ℝ :=
    measureProb (run (forrelationUnitary₁ n) (forrelationInit₁ n) z 1) (forrelationAcceptSet₁ n)
  let phi (z : BitString (2 * 2 ^ n)) : ℝ :=
    forrelation
      (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (z (forrelationIndexEquiv n (Sum.inl i))))
      (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (z (forrelationIndexEquiv n (Sum.inr j))))
  have hqAcc (z : BitString (2 * 2 ^ n)) : qAcc z = (1 + phi z) / 2 :=
    forrelationQueryAlg₁_acceptProb n z
  have hsum1 : ∑ z : BitString (2 * 2 ^ n), D' z = 1 :=
    sum_forrelationRoundedDist hmeas hcube1
  have hD_acc : ∑ z : BitString (2 * 2 ^ n), D' z * qAcc z =
      (1 + ∫ ω, forrelationVec (stoppedValue B τ ω) ∂P) / 2 := by
    have h1 : ∑ z : BitString (2 * 2 ^ n), D' z * qAcc z =
        (1 + ∑ z : BitString (2 * 2 ^ n), D' z * phi z) / 2 := by
      simp_rw [hqAcc]
      have hterm (z : BitString (2 * 2 ^ n)) :
          D' z * ((1 + phi z) / 2) = (D' z + D' z * phi z) / 2 := by ring
      simp_rw [hterm, ← sum_div, sum_add_distrib, hsum1]
    rw [h1, sum_forrelationRoundedDist_mul hmeas hcube1 phi]
    have hcomp : (fun b : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool ↦
          phi (b ∘ (forrelationIndexEquiv n).symm)) =
        fun b ↦ forrelation
          (WithLp.toLp 2 fun i : Fin (2 ^ n) ↦ signVal (b (Sum.inl i)))
          (WithLp.toLp 2 fun j : Fin (2 ^ n) ↦ signVal (b (Sum.inr j))) := by
      funext b
      simp [phi]
    rw [hcomp]
    simp_rw [multilinearEval_forrelation]
    rfl
  have hU_acc : 𝔼 z : BitString (2 * 2 ^ n), qAcc z = 1 / 2 := by
    simp_rw [hqAcc, add_div]
    rw [expect_add_distrib, expect_const univ_nonempty, ← expect_div, expect_forrelation_uniform]
    norm_num
  dsimp only
  change (64 * Real.log (2 * (2 ^ n : ℝ)))⁻¹ ≤
    ∑ z : BitString (2 * 2 ^ n), D' z * qAcc z - 𝔼 z : BitString (2 * 2 ^ n), qAcc z
  rw [hD_acc, hU_acc]
  have hprop := prop_6_1_forrelation_lower_bound hn hW hWcont
  have hval : (forrelationEpsilon n : ℝ) / 8 = (64 * Real.log (2 * (2 ^ n : ℝ)))⁻¹ := by
    rw [forrelationEpsilon_coe]
    have hpow : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hlog : 0 < Real.log (2 * (2 ^ n : ℝ)) := Real.log_pos (by linarith)
    field_simp [hlog.ne']
    ring
  linarith

/-! ### Main Oracle Separation Theorem (Section 1, Equations (1)–(2)) -/

/-- **Main Oracle Separation Theorem** (Wu 2022, Equations (1)–(2)):
for every `n ≥ 1`, there exists a probability distribution `D'` on `BitString (2 * 2 ^ n)`
(constructed unconditionally by randomized rounding of the stopped Forrelation Brownian motion
`B_τ`) such that:
1. The 1-query quantum algorithm `forrelationUnitary₁ n` distinguishes `D'` from uniform with
   advantage at least `1 / (64 · ln(2 · 2^n))` (`Ω(1 / log N)`).
2. Every unbounded fan-in Boolean circuit `circ` of AND/OR depth `d ≥ 1` and size `m ≥ 2`
   distinguishes `D'` from uniform with `±1`-bias at most
   `(2 · ln(2 · 2^n) · √(2^n))⁻¹ · (32 · (1536 · ln m)^{d - 1})²` (`O(polylog(N) / √N)` for
   quasipolynomial size). -/
theorem oracle_separation_forrelation_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ D' : BitString (2 * 2 ^ n) → ℝ,
      (∀ z, 0 ≤ D' z) ∧
      (∑ z : BitString (2 * 2 ^ n), D' z = 1) ∧
      (let qAcc (z : BitString (2 * 2 ^ n)) : ℝ :=
        measureProb (run (forrelationUnitary₁ n) (forrelationInit₁ n) z 1)
          (forrelationAcceptSet₁ n)
       (64 * Real.log (2 * (2 ^ n : ℝ)))⁻¹ ≤
        ∑ z : BitString (2 * 2 ^ n), D' z * qAcc z - 𝔼 z : BitString (2 * 2 ^ n), qAcc z) ∧
      (∀ {d : ℕ}, 1 ≤ d →
        ∀ {f : BitString (2 * 2 ^ n) → Bool}
          {circ : Circuit Unbounded.signature (2 * 2 ^ n) 1},
          circ.Computes Unbounded.interpretation (single f) →
          circ.depthWith Unbounded.andOrCost ≤ d → 2 ≤ circ.size →
          |∑ z : BitString (2 * 2 ^ n), D' z * signVal (f z) -
              𝔼 z : BitString (2 * 2 ^ n), signVal (f z)| ≤
            (2 * Real.log (2 * (2 ^ n : ℝ)) * Real.sqrt (2 ^ n : ℝ))⁻¹ *
              (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ 2) := by
  obtain ⟨Ω, mΩ, ℱ, P, W, hP, hW, hW0, hWcont⟩ :=
    exists_continuous_isFilteredBrownian_standard (Fin (2 ^ n))
  let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
    fun t ω ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)
  let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
  obtain ⟨hB, hBcont, hB0, hmeas, hcube1⟩ := forrelationBrownian_stopped_props hW hW0 hWcont
  refine ⟨forrelationRoundedDist P (stoppedValue B τ),
    fun z ↦ forrelationRoundedDist_nonneg hcube1 z,
    sum_forrelationRoundedDist hmeas hcube1,
    eq_2_quantum_rounded_advantage_ge hn hW hW0 hWcont, ?_⟩
  intro d hd1 f circ hC hd hm
  exact classical_ac0_rounded_advantage_le hB hBcont hB0 hd1 hC hd hm

/-! ### Unconditional non-degenerate joint non-vacuity witness at `n = 2` (`N = 4`, `2N = 8`) -/

/-- Unconditional non-degenerate joint non-vacuity witness at `n = 2` (`N = 4`, `2N = 8` bits):
exhibits a concrete depth-2, size-2 unbounded fan-in circuit computing `f(z) = (z₀ ∧ z₁) ∨ z₂`
together with a probability distribution `D'` on `BitString 8` witnessing the strictly positive
1-query quantum distinguishing advantage and the classical `AC⁰` upper bound simultaneously. -/
theorem nonvacuity_witness_n2 :
    ∃ (D' : BitString (2 * 2 ^ 2) → ℝ) (f : BitString (2 * 2 ^ 2) → Bool)
      (circ : Circuit Unbounded.signature (2 * 2 ^ 2) 1),
      (∀ z, 0 ≤ D' z) ∧
      (∑ z : BitString (2 * 2 ^ 2), D' z = 1) ∧
      circ.Computes Unbounded.interpretation (single f) ∧
      circ.depthWith Unbounded.andOrCost ≤ 2 ∧
      2 ≤ circ.size ∧
      (0 : ℝ) < (64 * Real.log (2 * (2 ^ 2 : ℝ)))⁻¹ ∧
      (let qAcc (z : BitString (2 * 2 ^ 2)) : ℝ :=
        measureProb (run (forrelationUnitary₁ 2) (forrelationInit₁ 2) z 1)
          (forrelationAcceptSet₁ 2)
       (64 * Real.log (2 * (2 ^ 2 : ℝ)))⁻¹ ≤
        ∑ z : BitString (2 * 2 ^ 2), D' z * qAcc z - 𝔼 z : BitString (2 * 2 ^ 2), qAcc z) ∧
      |∑ z : BitString (2 * 2 ^ 2), D' z * signVal (f z) -
          𝔼 z : BitString (2 * 2 ^ 2), signVal (f z)| ≤
        (2 * Real.log (2 * (2 ^ 2 : ℝ)) * Real.sqrt (2 ^ 2 : ℝ))⁻¹ *
          (32 * (1536 * Real.log (circ.size : ℝ)) ^ (2 - 1)) ^ 2 := by
  obtain ⟨D', hnn, hsum, hquant, hclass⟩ := oracle_separation_forrelation_exists (n :=
    2) (by norm_num)
  let f : BitString (2 * 2 ^ 2) → Bool := fun z ↦ (z 0 && z 1) || z 2
  let l0 : Line Unbounded.signature (2 * 2 ^ 2) 0 :=
    ⟨.and 2, fun i ↦ if i.val = 0 then .input 0 else .input 1⟩
  let l1 : Line Unbounded.signature (2 * 2 ^ 2) 1 :=
    ⟨.or 2, fun i ↦ if i.val = 0 then .gate 0 else .input 2⟩
  let circ : Circuit Unbounded.signature (2 * 2 ^ 2) 1 :=
    { size := 2
      program := (Program.empty.gate l0).gate l1
      outputs := fun _ ↦ .gate 1 }
  have hC : circ.Computes Unbounded.interpretation (single f) := by
    intro z
    ext j
    fin_cases j
    change ((Program.empty.gate l0).gate l1).eval Unbounded.interpretation z (Fin.last 1) = f z
    rw [Program.eval_gate_last]
    have h0 : (Program.empty.gate l0).eval Unbounded.interpretation z (Fin.last 0) =
        (z 0 && z 1) := by
      rw [Program.eval_gate_last]
      simp [Line.eval, Wire.elim, l0, Fin.forall_fin_two]
    have h0' : (Program.empty.gate l0).eval Unbounded.interpretation z 0 = (z 0 && z 1) := h0
    simp [Line.eval, Wire.elim, l1, f, h0', Fin.exists_fin_two]
  have hd : circ.depthWith Unbounded.andOrCost ≤ 2 := by
    decide
  have hm : 2 ≤ circ.size := le_rfl
  have hpos : (0 : ℝ) < (64 * Real.log (2 * (2 ^ 2 : ℝ)))⁻¹ := by
    have hlog : 0 < Real.log (2 * (2 ^ 2 : ℝ)) := Real.log_pos (by norm_num)
    positivity
  exact ⟨D', f, circ, hnn, hsum, hC, hd, hm, hpos, hquant, hclass (by norm_num) hC hd hm⟩

end Papers.toc_v018a017
