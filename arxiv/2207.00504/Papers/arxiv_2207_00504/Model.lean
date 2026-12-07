module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v2),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid

/-!
# Binary XORSAT Spin Glass Model, Gibbs Measures, Degree Profiles, and Binary Entropy

This module formalizes the foundational mathematical model for lossy compression via binary
XORSAT / closest vector problem (CVP) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Bit/spin conversion and binary XORSAT energy (`spinOfBit`, `distortion`, `xorsatEnergy`)**:
   Maps bits `x : ZMod 2` to Ising spins `±1`, connects normalized Hamming distortion to the
   Ising external-field energy `E(σ) = n (2 d_H(x, y) - 1)`, and proves parity equivalence
   between `G.toBinaryMatrix.checkedBy` and factor-node spin products `checkProd`.
2. **Hard and softened Gibbs measures (`boltzmannWeight`, `gibbsProb`, `softEnergy`,
   `softGibbsProb`)**: Proves equivalence between minimizing Hamming distortion / energy on
   codewords and maximizing `gibbsProb` for `β > 0`, shows that violated clauses contribute
   `2 * J` to `softEnergy`, and proves `softGibbsProb G β J s x → gibbsProb G β s x` as `J → ∞`.
3. **Empirical and ensemble degree profiles (`profileAvgDeg`, `profileRate`)**: Proves the
   Tanner-graph handshaking identity `m ∑ i p_i = n ∑ i λ_i = |E|` and derives the rate formulas
   for degree-2 cycle codes, `{2, 3}`-regular LDPC codes, and `{1, 2}`-cycle codes.
4. **Base-2 binary entropy and planted codeword bound (`binaryEntropy`, `minHammingDist`,
   `minDistortion`)**: Bridges `Real.binEntropy` to base-2 entropy and proves that any codeword
   within distance `K` (or distortion `ε`) bounds the optimal distortion from above.

## Main declarations

* `Papers.arxiv_2207_00504.spinOfBit`, `Papers.arxiv_2207_00504.distortion`,
  `Papers.arxiv_2207_00504.xorsatEnergy`, `Papers.arxiv_2207_00504.checkProd`.
* `Papers.arxiv_2207_00504.boltzmannWeight`, `Papers.arxiv_2207_00504.partitionFun`,
  `Papers.arxiv_2207_00504.gibbsProb`, `Papers.arxiv_2207_00504.softEnergy`,
  `Papers.arxiv_2207_00504.softPartitionFun`, `Papers.arxiv_2207_00504.softGibbsProb`,
  `Papers.arxiv_2207_00504.tendsto_softGibbsProb_atTop`.
* `Papers.arxiv_2207_00504.vnDegreeFraction`, `Papers.arxiv_2207_00504.checkDegreeFraction`,
  `Papers.arxiv_2207_00504.profileAvgDeg`, `Papers.arxiv_2207_00504.profileRate`,
  `Papers.arxiv_2207_00504.rate_deg2_profile`, `Papers.arxiv_2207_00504.rate_deg23_profile`,
  `Papers.arxiv_2207_00504.rate_deg12_profile`.
* `Papers.arxiv_2207_00504.binaryEntropy`, `Papers.arxiv_2207_00504.minHammingDist`,
  `Papers.arxiv_2207_00504.minDistortion`,
  `Papers.arxiv_2207_00504.planted_min_hammingDist_le`.

## Source correspondence

* `sections/introduction.tex:30` (`binaryEntropy`).
* `sections/definitions.tex:4-50` (`distortion`, `xorsatEnergy`, `gibbsProb`, `softEnergy`,
  `softGibbsProb`, `tendsto_softGibbsProb_atTop`).
* `sections/definitions.tex:57-67` (degree profiles, edge-count identity, `profileRate`).
* `sections/deg2_results.tex:13-20` (`rate_deg2_profile`).
* `sections/deg3_results.tex:6-18` (`rate_deg23_profile`, `rate_deg12_profile`).
* `sections/ldpc.tex:21-24` (`planted_min_hammingDist_le`).

## Formalization Notes

* `sections/definitions.tex:38` writes `E(σ) = 2 d_H(x, y) - 1`, omitting the factor `n`
  (`xorsatEnergy_spinOfBit_eq_card_mul`, witnessed by
  `exists_xorsatEnergy_ne_two_mul_distortion_sub_one`).
* `sections/definitions.tex:64` writes `R = (n - m) / m`, whereas `R = 1 - α = (n - m) / n`
  with `α = m / n` (`designRate_eq_profileRate`, witnessed by `exists_designRate_ne_sub_div_m`).
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset Filter Matrix Topology

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

private lemma zmod2_add_val_cast (a b : ZMod 2) :
    ((a + b).val : ℝ) = if a = b then 0 else 1 := by
  have h : (a + b).val = if a = b then 0 else 1 := by
    revert a b; decide
  rw [h]
  split_ifs <;> norm_num

/-! ### 1. Bit/Spin Conversion and Binary XORSAT Model -/

section BitSpin

/-- Convert a binary variable `x : ZMod 2` into an Ising spin `(-1)^x ∈ {1, -1}`. -/
def spinOfBit (x : ZMod 2) : ℝ :=
  if x = 0 then 1 else -1

/-- Definitional unfolding of `spinOfBit`. -/
theorem spinOfBit_def :
    spinOfBit = fun x : ZMod 2 ↦ if x = 0 then (1 : ℝ) else -1 := by rfl

/-- Pointwise evaluation of `spinOfBit`. -/
@[simp, grind =]
theorem spinOfBit_apply (x : ZMod 2) :
    spinOfBit x = if x = 0 then 1 else -1 := by rfl

/-- Spin associated to bit `0`. -/
theorem spinOfBit_zero : spinOfBit 0 = 1 := by simp

/-- Spin associated to bit `1`. -/
theorem spinOfBit_one : spinOfBit 1 = -1 := by simp

/-- Every spin `spinOfBit x` squares to `1`. -/
theorem spinOfBit_sq (x : ZMod 2) : spinOfBit x ^ 2 = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp

/-- Multiplying `spinOfBit x` by itself yields `1`. -/
theorem spinOfBit_mul_self (x : ZMod 2) : spinOfBit x * spinOfBit x = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp

/-- `spinOfBit x` is never zero. -/
theorem spinOfBit_ne_zero (x : ZMod 2) : spinOfBit x ≠ 0 := by
  rcases zmod2_cases x with rfl | rfl <;> simp

/-- `spinOfBit x` takes values in `{1, -1}`. -/
theorem spinOfBit_eq_one_or_neg_one (x : ZMod 2) :
    spinOfBit x = 1 ∨ spinOfBit x = -1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp

/-- `spinOfBit` is injective on `ZMod 2`. -/
theorem spinOfBit_injective : Function.Injective spinOfBit := by
  intro x y h
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · rfl
  · simp at h; norm_num at h
  · simp at h; norm_num at h
  · rfl

/-- `spinOfBit x = 1` iff `x = 0`. -/
theorem spinOfBit_eq_one_iff (x : ZMod 2) : spinOfBit x = 1 ↔ x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> simp; norm_num

/-- `spinOfBit x = -1` iff `x = 1`. -/
theorem spinOfBit_eq_neg_one_iff (x : ZMod 2) : spinOfBit x = -1 ↔ x = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp; norm_num

/-- Group homomorphism from `(ZMod 2, +)` to `(ℝ, *)` via `(-1)^(x + y) = (-1)^x * (-1)^y`. -/
theorem spinOfBit_add (x y : ZMod 2) :
    spinOfBit (x + y) = spinOfBit x * spinOfBit y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · simp
  · simp
  · simp
  · simp [show (1 + 1 : ZMod 2) = 0 by decide]

/-- Product of spins of `x` and `y` is `1` when `x = y` and `-1` otherwise. -/
theorem spinOfBit_mul_spinOfBit (x y : ZMod 2) :
    spinOfBit x * spinOfBit y = if x = y then 1 else -1 := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> simp

/-- Spin of a `Finset` sum in `ZMod 2` equals the product of the spins. -/
theorem spinOfBit_sum {ι : Type*} (s : Finset ι) (x : ι → ZMod 2) :
    spinOfBit (∑ i ∈ s, x i) = ∏ i ∈ s, spinOfBit (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, spinOfBit_add, ih]

/-- A finite product of spins equals `1` iff the `ZMod 2` sum of bits vanishes. -/
theorem spinOfBit_prod_eq_one_iff {ι : Type*} (s : Finset ι) (x : ι → ZMod 2) :
    (∏ i ∈ s, spinOfBit (x i)) = 1 ↔ ∑ i ∈ s, x i = 0 := by
  rw [← spinOfBit_sum, spinOfBit_eq_one_iff]

/-- A finite product of spins equals `-1` iff the `ZMod 2` sum of bits is `1`. -/
theorem spinOfBit_prod_eq_neg_one_iff {ι : Type*} (s : Finset ι) (x : ι → ZMod 2) :
    (∏ i ∈ s, spinOfBit (x i)) = -1 ↔ ∑ i ∈ s, x i = 1 := by
  rw [← spinOfBit_sum, spinOfBit_eq_neg_one_iff]

end BitSpin

section EnergyDistortion

variable {V : Type*} [Fintype V]

/-- Normalized Hamming distortion `d_H(x, y) = hammingDist x y / n` on `V → ZMod 2`. -/
noncomputable def distortion (x y : V → ZMod 2) : ℝ :=
  (hammingDist x y : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `distortion`. -/
theorem distortion_def :
    (distortion : (V → ZMod 2) → (V → ZMod 2) → ℝ) =
      fun x y ↦ (hammingDist x y : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- Pointwise evaluation of `distortion`. -/
@[simp, grind =]
theorem distortion_apply (x y : V → ZMod 2) :
    distortion x y = (hammingDist x y : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- Normalized Hamming distortion is nonnegative. -/
theorem distortion_nonneg (x y : V → ZMod 2) : 0 ≤ distortion x y := by
  rw [distortion_apply]; positivity

/-- Normalized Hamming distortion is at most `1` when `V` is nonempty. -/
theorem distortion_le_one [Nonempty V] (x y : V → ZMod 2) : distortion x y ≤ 1 := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hle : (hammingDist x y : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hammingDist_le_card_fintype (x := x) (y := y)
  rw [distortion_apply, div_le_one hcard]
  exact hle

/-- Symmetry of normalized Hamming distortion. -/
theorem distortion_comm (x y : V → ZMod 2) : distortion x y = distortion y x := by
  simp [distortion_apply, hammingDist_comm]

/-- Self-distortion is zero. -/
theorem distortion_self (x : V → ZMod 2) : distortion x x = 0 := by
  simp [distortion_apply]

/-- Normalized Hamming distortion vanishes iff the two binary vectors coincide. -/
theorem distortion_eq_zero_iff [Nonempty V] {x y : V → ZMod 2} :
    distortion x y = 0 ↔ x = y := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [distortion_apply, div_eq_zero_iff]
  simp [hcard, hammingDist_eq_zero]

/-- Triangle inequality for normalized Hamming distortion. -/
theorem distortion_triangle (x y z : V → ZMod 2) :
    distortion x z ≤ distortion x y + distortion y z := by
  rw [distortion_apply, distortion_apply, distortion_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hammingDist_triangle x y z

/-- Normalized Hamming distortion expressed as `(1 / n) ∑ i, (x i + y i).val` in `ZMod 2`. -/
theorem distortion_eq_sum_zmod_div (x y : V → ZMod 2) :
    distortion x y = (∑ i : V, ((x i + y i).val : ℝ)) / (Fintype.card V : ℝ) := by
  rw [distortion_apply, hammingDist, Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, zmod2_add_val_cast]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i <;> simp [h]

/-- Ising external-field energy `E(σ) = -∑ i, s_i σ_i` at spin configuration `(-1)^{x_i}`. -/
def xorsatEnergy (s : V → ℝ) (x : V → ZMod 2) : ℝ :=
  -∑ i : V, s i * spinOfBit (x i)

/-- Definitional unfolding of `xorsatEnergy`. -/
theorem xorsatEnergy_def :
    (xorsatEnergy : (V → ℝ) → (V → ZMod 2) → ℝ) =
      fun s x ↦ -∑ i : V, s i * spinOfBit (x i) := by rfl

/-- Pointwise evaluation of `xorsatEnergy`. -/
@[simp, grind =]
theorem xorsatEnergy_apply (s : V → ℝ) (x : V → ZMod 2) :
    xorsatEnergy s x = -∑ i : V, s i * spinOfBit (x i) := by rfl

/-- Exact relation between the Ising energy with source fields `s_i = (-1)^{y_i}` and the
unnormalized Hamming distance: `E(σ) = 2 * hammingDist x y - n`. -/
theorem xorsatEnergy_spinOfBit_eq (x y : V → ZMod 2) :
    xorsatEnergy (fun i ↦ spinOfBit (y i)) x =
      2 * (hammingDist x y : ℝ) - (Fintype.card V : ℝ) := by
  rw [xorsatEnergy_apply, hammingDist, Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpoint : ∀ i : V, -(spinOfBit (y i) * spinOfBit (x i)) =
      2 * (if x i ≠ y i then (1 : ℝ) else 0) - 1 := fun i ↦ by
    rw [spinOfBit_mul_spinOfBit]
    by_cases h : x i = y i
    · simp [h]
    · simp [h, ne_comm.mp h]; norm_num
  simp_rw [hpoint, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Exact relation `E(σ) = n * (2 * d_H(x, y) - 1)` when `V` is nonempty. -/
theorem xorsatEnergy_spinOfBit_eq_card_mul [Nonempty V] (x y : V → ZMod 2) :
    xorsatEnergy (fun i ↦ spinOfBit (y i)) x =
      (Fintype.card V : ℝ) * (2 * distortion x y - 1) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [xorsatEnergy_spinOfBit_eq, distortion_apply]
  field_simp [hcard]

/-- Divided form `E(σ) / n = 2 * d_H(x, y) - 1` for nonempty `V`. -/
theorem xorsatEnergy_spinOfBit_div_card [Nonempty V] (x y : V → ZMod 2) :
    xorsatEnergy (fun i ↦ spinOfBit (y i)) x / (Fintype.card V : ℝ) =
      2 * distortion x y - 1 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [xorsatEnergy_spinOfBit_eq_card_mul, mul_div_cancel_left₀ _ hcard]

/-- Counterexample showing `E(σ) = 2 * d_H(x, y) - 1` fails without the factor `n`. -/
theorem exists_xorsatEnergy_ne_two_mul_distortion_sub_one :
    ∃ x y : Fin 2 → ZMod 2,
      xorsatEnergy (fun i ↦ spinOfBit (y i)) x ≠ 2 * distortion x y - 1 := by
  refine ⟨0, 0, ?_⟩
  rw [xorsatEnergy_spinOfBit_eq_card_mul, distortion_self]
  norm_num

/-- Minimizing `xorsatEnergy (fun i ↦ spinOfBit (y i))` is equivalent to minimizing
`hammingDist · y`. -/
theorem xorsatEnergy_spinOfBit_le_iff (y x x' : V → ZMod 2) :
    xorsatEnergy (fun i ↦ spinOfBit (y i)) x ≤ xorsatEnergy (fun i ↦ spinOfBit (y i)) x' ↔
      hammingDist x y ≤ hammingDist x' y := by
  rw [xorsatEnergy_spinOfBit_eq, xorsatEnergy_spinOfBit_eq]
  refine ⟨fun h ↦ (Nat.cast_le (α := ℝ)).mp (by linarith), fun h ↦ ?_⟩
  have hle : (hammingDist x y : ℝ) ≤ hammingDist x' y := Nat.cast_le.mpr h
  linarith

/-- Minimizing `xorsatEnergy (fun i ↦ spinOfBit (y i))` is equivalent to minimizing normalized
`distortion · y` when `V` is nonempty. -/
theorem xorsatEnergy_spinOfBit_le_iff_distortion [Nonempty V] (y x x' : V → ZMod 2) :
    xorsatEnergy (fun i ↦ spinOfBit (y i)) x ≤ xorsatEnergy (fun i ↦ spinOfBit (y i)) x' ↔
      distortion x y ≤ distortion x' y := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [xorsatEnergy_spinOfBit_eq_card_mul, xorsatEnergy_spinOfBit_eq_card_mul]
  exact ⟨fun h ↦ by linarith [(mul_le_mul_iff_right₀ hcard).mp h],
    fun h ↦ mul_le_mul_of_nonneg_left (by linarith) hcard.le⟩

end EnergyDistortion

section Gibbs

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Product of spin variables adjacent to factor node `a` in Tanner graph `G`. -/
def checkProd (G : TannerGraph V F) (x : V → ZMod 2) (a : F) : ℝ :=
  ∏ i ∈ G.vnNeighbors a, spinOfBit (x i)

/-- Definitional unfolding of `checkProd`. -/
theorem checkProd_def :
    (checkProd : TannerGraph V F → (V → ZMod 2) → F → ℝ) =
      fun G x a ↦ ∏ i ∈ G.vnNeighbors a, spinOfBit (x i) := by rfl

/-- Pointwise evaluation of `checkProd`. -/
@[simp, grind =]
theorem checkProd_apply (G : TannerGraph V F) (x : V → ZMod 2) (a : F) :
    checkProd G x a = ∏ i ∈ G.vnNeighbors a, spinOfBit (x i) := by rfl

/-- `checkProd G x a = 1` iff the binary neighbor sum around `a` vanishes mod `2`. -/
theorem checkProd_eq_one_iff (G : TannerGraph V F) (x : V → ZMod 2) (a : F) :
    checkProd G x a = 1 ↔ ∑ i ∈ G.vnNeighbors a, x i = 0 := by
  rw [checkProd_apply, spinOfBit_prod_eq_one_iff]

/-- `checkProd G x a = -1` iff the binary neighbor sum around `a` equals `1` mod `2`. -/
theorem checkProd_eq_neg_one_iff (G : TannerGraph V F) (x : V → ZMod 2) (a : F) :
    checkProd G x a = -1 ↔ ∑ i ∈ G.vnNeighbors a, x i = 1 := by
  rw [checkProd_apply, spinOfBit_prod_eq_neg_one_iff]

/-- Every factor spin product takes value `1` or `-1`. -/
theorem checkProd_eq_one_or_neg_one (G : TannerGraph V F) (x : V → ZMod 2) (a : F) :
    checkProd G x a = 1 ∨ checkProd G x a = -1 := by
  rw [checkProd_apply, ← spinOfBit_sum]
  exact spinOfBit_eq_one_or_neg_one _

/-- A binary word belongs to `G.toBinaryMatrix.checkedBy` iff every factor spin product equals
`1`. -/
theorem mem_checkedBy_iff_checkProd_eq_one (G : TannerGraph V F) (x : V → ZMod 2) :
    x ∈ G.toBinaryMatrix.checkedBy ↔ ∀ a : F, checkProd G x a = 1 := by
  rw [G.mem_checkedBy_toBinaryMatrix_iff]
  simp_rw [checkProd_eq_one_iff]

/-- If factor `a` has nonzero syndrome, then its factor spin product equals `-1`. -/
theorem checkProd_eq_neg_one_of_mulVec_ne_zero (G : TannerGraph V F) {x : V → ZMod 2} {a : F}
    (ha : (G.toBinaryMatrix *ᵥ x) a ≠ 0) : checkProd G x a = -1 := by
  rw [G.mulVec_toBinaryMatrix_apply] at ha
  rw [checkProd_eq_neg_one_iff]
  exact (zmod2_cases _).resolve_left ha

/-- Any non-codeword `x ∉ G.toBinaryMatrix.checkedBy` violates at least one factor, giving
`checkProd G x a = -1`. -/
theorem checkProd_eq_neg_one_of_not_mem (G : TannerGraph V F) {x : V → ZMod 2}
    (hx : x ∉ G.toBinaryMatrix.checkedBy) : ∃ a : F, checkProd G x a = -1 := by
  rw [mem_checkedBy_iff_checkProd_eq_one, not_forall] at hx
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, (checkProd_eq_one_or_neg_one G x a).resolve_left ha⟩

/-- Unnormalized hard-constraint Boltzmann weight `I[x ∈ C] * exp (-β E(x))`. -/
noncomputable def boltzmannWeight (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) : ℝ :=
  Set.indicator (G.toBinaryMatrix.checkedBy : Set (V → ZMod 2))
    (fun x ↦ Real.exp (-β * xorsatEnergy s x)) x

/-- Definitional unfolding of `boltzmannWeight`. -/
theorem boltzmannWeight_def (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    boltzmannWeight G β s =
      Set.indicator (G.toBinaryMatrix.checkedBy : Set (V → ZMod 2))
        (fun x ↦ Real.exp (-β * xorsatEnergy s x)) := by rfl

/-- Pointwise evaluation of `boltzmannWeight`. -/
@[simp, grind =]
theorem boltzmannWeight_apply (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) (x : V → ZMod 2) :
    boltzmannWeight G β s x =
      Set.indicator (G.toBinaryMatrix.checkedBy : Set (V → ZMod 2))
        (fun x ↦ Real.exp (-β * xorsatEnergy s x)) x := by rfl

/-- Boltzmann weight on a valid codeword `x ∈ G.toBinaryMatrix.checkedBy`. -/
theorem boltzmannWeight_of_mem (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) {x : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    boltzmannWeight G β s x = Real.exp (-β * xorsatEnergy s x) := by
  simp [hx]

/-- Boltzmann weight vanishes outside `G.toBinaryMatrix.checkedBy`. -/
theorem boltzmannWeight_of_not_mem (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) {x : V → ZMod 2}
    (hx : x ∉ G.toBinaryMatrix.checkedBy) :
    boltzmannWeight G β s x = 0 := by
  simp [hx]

/-- Boltzmann weight written explicitly in product-of-indicators form. -/
theorem boltzmannWeight_eq_prod_indicator (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) :
    boltzmannWeight G β s x =
      (∏ a : F, if ∑ i ∈ G.vnNeighbors a, x i = 0 then (1 : ℝ) else 0) *
        Real.exp (β * ∑ i : V, s i * spinOfBit (x i)) := by
  have hexp : -β * xorsatEnergy s x = β * ∑ i : V, s i * spinOfBit (x i) := by
    rw [xorsatEnergy_apply]; ring
  by_cases hx : x ∈ G.toBinaryMatrix.checkedBy
  · have hall : ∀ a : F, ∑ i ∈ G.vnNeighbors a, x i = 0 :=
      (G.mem_checkedBy_toBinaryMatrix_iff x).mp hx
    rw [boltzmannWeight_of_mem G β s hx, hexp]
    simp [hall]
  · rw [boltzmannWeight_of_not_mem G β s hx]
    rw [G.mem_checkedBy_toBinaryMatrix_iff, not_forall] at hx
    obtain ⟨a, ha⟩ := hx
    have hprod : (∏ a' : F, if ∑ i ∈ G.vnNeighbors a', x i = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
    simp [hprod]

/-- Boltzmann weights are nonnegative. -/
theorem boltzmannWeight_nonneg (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) (x : V → ZMod 2) :
    0 ≤ boltzmannWeight G β s x := by
  classical
  rw [boltzmannWeight_apply, Set.indicator_apply]
  split_ifs <;> positivity

/-- Boltzmann weight is strictly positive on every valid codeword. -/
theorem boltzmannWeight_pos_of_mem (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) {x : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    0 < boltzmannWeight G β s x := by
  rw [boltzmannWeight_of_mem G β s hx]
  exact Real.exp_pos _

/-- Partition function `Z(β)` of the hard-constraint XORSAT Gibbs measure. -/
noncomputable def partitionFun [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) : ℝ :=
  ∑ x : V → ZMod 2, boltzmannWeight G β s x

/-- Definitional unfolding of `partitionFun`. -/
theorem partitionFun_def [DecidableEq V] (G : TannerGraph V F) (β : ℝ) :
    partitionFun G β = fun s ↦ ∑ x : V → ZMod 2, boltzmannWeight G β s x := by rfl

/-- Pointwise evaluation of `partitionFun`. -/
@[simp, grind =]
theorem partitionFun_apply [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    partitionFun G β s = ∑ x : V → ZMod 2, boltzmannWeight G β s x := by rfl

/-- The hard-constraint partition function is strictly positive because `0` is always a
codeword. -/
theorem partitionFun_pos [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    0 < partitionFun G β s := by
  rw [partitionFun_apply]
  refine Finset.sum_pos' (fun x _ ↦ boltzmannWeight_nonneg G β s x) ?_
  exact ⟨0, Finset.mem_univ 0,
    boltzmannWeight_pos_of_mem G β s G.toBinaryMatrix.checkedBy.zero_mem⟩

/-- Hard-constraint Gibbs probability law `μ(σ) = boltzmannWeight / Z(β)`. -/
noncomputable def gibbsProb [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) : ℝ :=
  boltzmannWeight G β s x / partitionFun G β s

/-- Definitional unfolding of `gibbsProb`. -/
theorem gibbsProb_def [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    gibbsProb G β s = fun x ↦ boltzmannWeight G β s x / partitionFun G β s := by rfl

/-- Pointwise evaluation of `gibbsProb`. -/
@[simp, grind =]
theorem gibbsProb_apply [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) :
    gibbsProb G β s x = boltzmannWeight G β s x / partitionFun G β s := by rfl

/-- Hard-constraint Gibbs probabilities are nonnegative. -/
theorem gibbsProb_nonneg [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) : 0 ≤ gibbsProb G β s x :=
  div_nonneg (boltzmannWeight_nonneg G β s x) (partitionFun_pos G β s).le

/-- Hard-constraint Gibbs probabilities are at most `1`. -/
theorem gibbsProb_le_one [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) : gibbsProb G β s x ≤ 1 := by
  rw [gibbsProb_apply, div_le_one (partitionFun_pos G β s), partitionFun_apply]
  exact Finset.single_le_sum (fun y _ ↦ boltzmannWeight_nonneg G β s y) (Finset.mem_univ x)

/-- Hard-constraint Gibbs probabilities sum to `1`. -/
theorem sum_gibbsProb [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    ∑ x : V → ZMod 2, gibbsProb G β s x = 1 := by
  have hZ : partitionFun G β s ≠ 0 := (partitionFun_pos G β s).ne'
  simp_rw [gibbsProb_apply, ← Finset.sum_div, ← partitionFun_apply]
  exact div_self hZ

/-- On codewords with `β > 0`, higher Gibbs probability is equivalent to lower energy. -/
theorem gibbsProb_le_iff [DecidableEq V] (G : TannerGraph V F) {β : ℝ} (hβ : 0 < β)
    (s : V → ℝ) {x x' : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) (hx' : x' ∈ G.toBinaryMatrix.checkedBy) :
    gibbsProb G β s x' ≤ gibbsProb G β s x ↔ xorsatEnergy s x ≤ xorsatEnergy s x' := by
  have hZ : 0 < partitionFun G β s := partitionFun_pos G β s
  rw [gibbsProb_apply, gibbsProb_apply, div_le_div_iff_of_pos_right hZ,
    boltzmannWeight_of_mem G β s hx, boltzmannWeight_of_mem G β s hx', Real.exp_le_exp]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- On codewords with `β > 0` and source fields `s_i = (-1)^{y_i}`, maximizing `gibbsProb` is
equivalent to minimizing Hamming distance to `y`. -/
theorem gibbsProb_spinOfBit_le_iff [DecidableEq V] (G : TannerGraph V F) {β : ℝ} (hβ : 0 < β)
    (y : V → ZMod 2) {x x' : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) (hx' : x' ∈ G.toBinaryMatrix.checkedBy) :
    gibbsProb G β (fun i ↦ spinOfBit (y i)) x' ≤
        gibbsProb G β (fun i ↦ spinOfBit (y i)) x ↔
      hammingDist x y ≤ hammingDist x' y :=
  (gibbsProb_le_iff G hβ _ hx hx').trans (xorsatEnergy_spinOfBit_le_iff y x x')

/-- On codewords with `β > 0` and nonempty `V`, maximizing `gibbsProb` is equivalent to
minimizing normalized distortion `distortion · y`. -/
theorem gibbsProb_spinOfBit_le_iff_distortion [DecidableEq V] [Nonempty V]
    (G : TannerGraph V F) {β : ℝ} (hβ : 0 < β) (y : V → ZMod 2) {x x' : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) (hx' : x' ∈ G.toBinaryMatrix.checkedBy) :
    gibbsProb G β (fun i ↦ spinOfBit (y i)) x' ≤
        gibbsProb G β (fun i ↦ spinOfBit (y i)) x ↔
      distortion x y ≤ distortion x' y :=
  (gibbsProb_le_iff G hβ _ hx hx').trans (xorsatEnergy_spinOfBit_le_iff_distortion y x x')

end Gibbs

/-! ### 2. Softened Measure and the `J → ∞` Limit -/

section SoftGibbs

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Softened XORSAT energy `E_J(σ) = -J ∑_a (∏_{i ∈ ∂a} σ_i - 1) + E(σ)`. -/
def softEnergy (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) (x : V → ZMod 2) : ℝ :=
  -J * ∑ a : F, (checkProd G x a - 1) + xorsatEnergy s x

/-- Definitional unfolding of `softEnergy`. -/
theorem softEnergy_def (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) :
    softEnergy G J s = fun x ↦ -J * ∑ a : F, (checkProd G x a - 1) + xorsatEnergy s x := by rfl

/-- Pointwise evaluation of `softEnergy`. -/
@[simp, grind =]
theorem softEnergy_apply (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) (x : V → ZMod 2) :
    softEnergy G J s x = -J * ∑ a : F, (checkProd G x a - 1) + xorsatEnergy s x := by rfl

/-- On codewords, `softEnergy` agrees identically with `xorsatEnergy`. -/
theorem softEnergy_eq_of_mem_checkedBy (G : TannerGraph V F) (J : ℝ) (s : V → ℝ)
    {x : V → ZMod 2} (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    softEnergy G J s x = xorsatEnergy s x := by
  have hall : ∀ a : F, checkProd G x a = 1 :=
    (mem_checkedBy_iff_checkProd_eq_one G x).mp hx
  simp only [softEnergy_apply, hall, sub_self, Finset.sum_const_zero, mul_zero, zero_add]

/-- Each unsatisfied check adds an energetic penalty `2 * J` to `softEnergy`. -/
theorem softEnergy_eq_add_two_mul_card (G : TannerGraph V F) (J : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) :
    softEnergy G J s x =
      2 * J * ((Finset.univ.filter fun a : F ↦ ∑ i ∈ G.vnNeighbors a, x i ≠ 0).card : ℝ) +
        xorsatEnergy s x := by
  rw [softEnergy_apply, Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hterm : ∀ a : F, -(checkProd G x a - 1) =
      2 * (if ∑ i ∈ G.vnNeighbors a, x i ≠ 0 then (1 : ℝ) else 0) := fun a ↦ by
    by_cases ha : ∑ i ∈ G.vnNeighbors a, x i = 0
    · rw [(checkProd_eq_one_iff G x a).mpr ha]
      split_ifs with h
      · exact absurd ha h
      · norm_num
    · have ha1 : ∑ i ∈ G.vnNeighbors a, x i = 1 := (zmod2_cases _).resolve_left ha
      rw [(checkProd_eq_neg_one_iff G x a).mpr ha1]
      split_ifs with h
      · norm_num
      · exact absurd ha h
  have hsum : -(∑ a : F, (checkProd G x a - 1)) =
      2 * ∑ a : F, (if ∑ i ∈ G.vnNeighbors a, x i ≠ 0 then (1 : ℝ) else 0) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hterm a
  calc
    -J * ∑ a : F, (checkProd G x a - 1) + xorsatEnergy s x
      = J * (-(∑ a : F, (checkProd G x a - 1))) + xorsatEnergy s x := by ring
    _ = J * (2 * ∑ a : F, (if ∑ i ∈ G.vnNeighbors a, x i ≠ 0 then (1 : ℝ) else 0)) +
          xorsatEnergy s x := by rw [hsum]
    _ = 2 * J * (∑ a : F, (if ∑ i ∈ G.vnNeighbors a, x i ≠ 0 then (1 : ℝ) else 0)) +
          xorsatEnergy s x := by ring

/-- Outside `G.toBinaryMatrix.checkedBy` and for `0 ≤ J`, at least one clause is violated, so
`softEnergy` exceeds `xorsatEnergy` by at least `2 * J`. -/
theorem softEnergy_ge_of_not_mem (G : TannerGraph V F) {J : ℝ} (hJ : 0 ≤ J) (s : V → ℝ)
    {x : V → ZMod 2} (hx : x ∉ G.toBinaryMatrix.checkedBy) :
    xorsatEnergy s x + 2 * J ≤ softEnergy G J s x := by
  rw [softEnergy_eq_add_two_mul_card]
  rw [G.mem_checkedBy_toBinaryMatrix_iff, not_forall] at hx
  obtain ⟨a, ha⟩ := hx
  have hcard : (1 : ℝ) ≤
      ((Finset.univ.filter fun a' : F ↦ ∑ i ∈ G.vnNeighbors a', x i ≠ 0).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have h2J : 2 * J ≤ 2 * J *
      ((Finset.univ.filter fun a' : F ↦ ∑ i ∈ G.vnNeighbors a', x i ≠ 0).card : ℝ) := by
    nlinarith
  linarith

/-- Factorization of `exp (-β E_J(σ))` into clause factors `exp (β J (∏_{i ∈ ∂a} σ_i - 1))`. -/
theorem exp_neg_mul_softEnergy_eq_prod (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) :
    Real.exp (-β * softEnergy G J s x) =
      (∏ a : F, Real.exp (β * J * (checkProd G x a - 1))) *
        Real.exp (-β * xorsatEnergy s x) := by
  have hexp : -β * softEnergy G J s x =
      (∑ a : F, β * J * (checkProd G x a - 1)) + (-β * xorsatEnergy s x) := by
    rw [softEnergy_apply, ← Finset.mul_sum]; ring
  rw [hexp, Real.exp_add, Real.exp_sum]

/-- Partition function `Z(β, J)` of the softened Gibbs measure. -/
noncomputable def softPartitionFun [DecidableEq V] (G : TannerGraph V F) (β J : ℝ)
    (s : V → ℝ) : ℝ :=
  ∑ x : V → ZMod 2, Real.exp (-β * softEnergy G J s x)

/-- Definitional unfolding of `softPartitionFun`. -/
theorem softPartitionFun_def [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) :
    softPartitionFun G β J = fun s ↦ ∑ x : V → ZMod 2, Real.exp (-β * softEnergy G J s x) :=
  by rfl

/-- Pointwise evaluation of `softPartitionFun`. -/
@[simp, grind =]
theorem softPartitionFun_apply [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ) :
    softPartitionFun G β J s = ∑ x : V → ZMod 2, Real.exp (-β * softEnergy G J s x) := by rfl

/-- The soft partition function is strictly positive. -/
theorem softPartitionFun_pos [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ) :
    0 < softPartitionFun G β J s := by
  rw [softPartitionFun_apply]
  exact Finset.sum_pos' (fun x _ ↦ (Real.exp_pos _).le) ⟨0, Finset.mem_univ 0, Real.exp_pos _⟩

/-- Softened Gibbs probability law `μ_J(σ) = exp (-β E_J(σ)) / Z(β, J)`. -/
noncomputable def softGibbsProb [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) : ℝ :=
  Real.exp (-β * softEnergy G J s x) / softPartitionFun G β J s

/-- Definitional unfolding of `softGibbsProb`. -/
theorem softGibbsProb_def [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ) :
    softGibbsProb G β J s =
      fun x ↦ Real.exp (-β * softEnergy G J s x) / softPartitionFun G β J s := by rfl

/-- Pointwise evaluation of `softGibbsProb`. -/
@[simp, grind =]
theorem softGibbsProb_apply [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) :
    softGibbsProb G β J s x = Real.exp (-β * softEnergy G J s x) / softPartitionFun G β J s :=
  by rfl

/-- Softened Gibbs probabilities are strictly positive. -/
theorem softGibbsProb_pos [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) : 0 < softGibbsProb G β J s x :=
  div_pos (Real.exp_pos _) (softPartitionFun_pos G β J s)

/-- Softened Gibbs probabilities sum to `1`. -/
theorem sum_softGibbsProb [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ) :
    ∑ x : V → ZMod 2, softGibbsProb G β J s x = 1 := by
  have hZ : softPartitionFun G β J s ≠ 0 := (softPartitionFun_pos G β J s).ne'
  simp_rw [softGibbsProb_apply, ← Finset.sum_div, ← softPartitionFun_apply]
  exact div_self hZ

private lemma tendsto_exp_neg_softEnergy_atTop (G : TannerGraph V F) {β : ℝ} (hβ : 0 < β)
    (s : V → ℝ) (y : V → ZMod 2) :
    Tendsto (fun J ↦ Real.exp (-β * softEnergy G J s y)) atTop
      (𝓝 (boltzmannWeight G β s y)) := by
  by_cases hy : y ∈ G.toBinaryMatrix.checkedBy
  · have heq : (fun J ↦ Real.exp (-β * softEnergy G J s y)) =
        fun _ ↦ boltzmannWeight G β s y := by
      ext J
      rw [softEnergy_eq_of_mem_checkedBy G J s hy, boltzmannWeight_of_mem G β s hy]
    rw [heq]
    exact tendsto_const_nhds
  · rw [boltzmannWeight_of_not_mem G β s hy]
    have hupper : Tendsto (fun J ↦ Real.exp (-β * xorsatEnergy s y + -(2 * β) * J)) atTop
        (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hlin : Tendsto (fun J : ℝ ↦ 2 * β * J) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_id
      have hneg : Tendsto (fun J : ℝ ↦ -(2 * β * J)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hlin
      have heq' : (fun J : ℝ ↦ -β * xorsatEnergy s y + -(2 * β) * J) =
          fun J ↦ -β * xorsatEnergy s y + -(2 * β * J) := by
        ext J; ring
      rw [heq']
      exact tendsto_const_nhds.add_atBot hneg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun J ↦ (Real.exp_pos _).le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with J hJ
    rw [Real.exp_le_exp]
    have hge := softEnergy_ge_of_not_mem G hJ s hy
    nlinarith

/-- The softened partition function converges to `partitionFun G β s` as `J → ∞`. -/
theorem tendsto_softPartitionFun_atTop [DecidableEq V] (G : TannerGraph V F) {β : ℝ}
    (hβ : 0 < β) (s : V → ℝ) :
    Tendsto (fun J ↦ softPartitionFun G β J s) atTop (𝓝 (partitionFun G β s)) := by
  simp_rw [softPartitionFun_apply, partitionFun_apply]
  exact tendsto_finsetSum Finset.univ fun y _ ↦ tendsto_exp_neg_softEnergy_atTop G hβ s y

/-- Sending `J → ∞` recovers the hard-constraint Gibbs probability law `gibbsProb` for
`β > 0`. -/
theorem tendsto_softGibbsProb_atTop [DecidableEq V] (G : TannerGraph V F) {β : ℝ} (hβ : 0 < β)
    (s : V → ℝ) (x : V → ZMod 2) :
    Tendsto (fun J ↦ softGibbsProb G β J s x) atTop (𝓝 (gibbsProb G β s x)) := by
  simp_rw [softGibbsProb_apply, gibbsProb_apply]
  exact (tendsto_exp_neg_softEnergy_atTop G hβ s x).div
    (tendsto_softPartitionFun_atTop G hβ s) (partitionFun_pos G β s).ne'

end SoftGibbs

/-! ### 3. Ensemble Degree Profiles and Rate Identities -/

section DegreeProfiles

/-- Handshaking identity on any Tanner graph: sum of variable degrees equals sum of check
degrees. -/
theorem sum_vnDegree_eq_sum_checkDegree {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) :
    ∑ v : V, G.vnDegree v = ∑ a : F, G.checkDegree a := by
  rw [G.sum_vnDegree_eq_card_edgeFinset, G.sum_checkDegree_eq_card_edgeFinset]

/-- Empirical fraction `λ_d` of variable nodes of degree `d` in `G`. -/
noncomputable def vnDegreeFraction {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (d : ℕ) : ℝ :=
  ((Finset.univ.filter fun v : V ↦ G.vnDegree v = d).card : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `vnDegreeFraction`. -/
theorem vnDegreeFraction_def {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F) :
    vnDegreeFraction G = fun d ↦
      ((Finset.univ.filter fun v : V ↦ G.vnDegree v = d).card : ℝ) / (Fintype.card V : ℝ) :=
  by rfl

/-- Pointwise evaluation of `vnDegreeFraction`. -/
@[simp, grind =]
theorem vnDegreeFraction_apply {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (d : ℕ) :
    vnDegreeFraction G d =
      ((Finset.univ.filter fun v : V ↦ G.vnDegree v = d).card : ℝ) / (Fintype.card V : ℝ) :=
  by rfl

/-- Empirical fraction `p_k` of factor nodes of degree `k` in `G`. -/
noncomputable def checkDegreeFraction {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (k : ℕ) : ℝ :=
  ((Finset.univ.filter fun a : F ↦ G.checkDegree a = k).card : ℝ) / (Fintype.card F : ℝ)

/-- Definitional unfolding of `checkDegreeFraction`. -/
theorem checkDegreeFraction_def {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F) :
    checkDegreeFraction G = fun k ↦
      ((Finset.univ.filter fun a : F ↦ G.checkDegree a = k).card : ℝ) / (Fintype.card F : ℝ) :=
  by rfl

/-- Pointwise evaluation of `checkDegreeFraction`. -/
@[simp, grind =]
theorem checkDegreeFraction_apply {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (k : ℕ) :
    checkDegreeFraction G k =
      ((Finset.univ.filter fun a : F ↦ G.checkDegree a = k).card : ℝ) / (Fintype.card F : ℝ) :=
  by rfl

/-- Average degree `∑_{i=1}^{dMax} i w_i` associated with a degree profile `w : ℕ → ℝ`. -/
def profileAvgDeg (w : ℕ → ℝ) (dMax : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 dMax, (i : ℝ) * w i

/-- Definitional unfolding of `profileAvgDeg`. -/
theorem profileAvgDeg_def :
    profileAvgDeg = fun (w : ℕ → ℝ) (dMax : ℕ) ↦ ∑ i ∈ Finset.Icc 1 dMax, (i : ℝ) * w i :=
  by rfl

/-- Pointwise evaluation of `profileAvgDeg`. -/
@[simp, grind =]
theorem profileAvgDeg_apply (w : ℕ → ℝ) (dMax : ℕ) :
    profileAvgDeg w dMax = ∑ i ∈ Finset.Icc 1 dMax, (i : ℝ) * w i := by rfl

/-- Design rate `R = 1 - (∑_{i=1}^{dMax} i λ_i) / (∑_{i=1}^{kMax} i p_i)` of a degree profile
pair `(λ, p)`. -/
noncomputable def profileRate (lam p : ℕ → ℝ) (dMax kMax : ℕ) : ℝ :=
  1 - profileAvgDeg lam dMax / profileAvgDeg p kMax

/-- Definitional unfolding of `profileRate`. -/
theorem profileRate_def :
    profileRate = fun (lam p : ℕ → ℝ) (dMax kMax : ℕ) ↦
      1 - profileAvgDeg lam dMax / profileAvgDeg p kMax := by rfl

/-- Pointwise evaluation of `profileRate`. -/
@[simp, grind =]
theorem profileRate_apply (lam p : ℕ → ℝ) (dMax kMax : ℕ) :
    profileRate lam p dMax kMax = 1 - profileAvgDeg lam dMax / profileAvgDeg p kMax := by rfl

/-- Normalization of empirical variable-node degree fractions on `1..dMax`. -/
theorem sum_vnDegreeFraction_eq_one {V F : Type*} [Fintype V] [Fintype F] [Nonempty V]
    (G : TannerGraph V F) {dMax : ℕ} (hdeg : ∀ v : V, G.vnDegree v ∈ Finset.Icc 1 dMax) :
    ∑ d ∈ Finset.Icc 1 dMax, vnDegreeFraction G d = 1 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [vnDegreeFraction_apply, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hcard]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise
    (f := G.vnDegree) (s := Finset.univ) (t := Finset.Icc 1 dMax)
    (fun v _ ↦ hdeg v)).symm

/-- Normalization of empirical factor-node degree fractions on `1..kMax`. -/
theorem sum_checkDegreeFraction_eq_one {V F : Type*} [Fintype V] [Fintype F] [Nonempty F]
    (G : TannerGraph V F) {kMax : ℕ} (hdeg : ∀ a : F, G.checkDegree a ∈ Finset.Icc 1 kMax) :
    ∑ k ∈ Finset.Icc 1 kMax, checkDegreeFraction G k = 1 := by
  have hcard : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [checkDegreeFraction_apply, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hcard]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise
    (f := G.checkDegree) (s := Finset.univ) (t := Finset.Icc 1 kMax)
    (fun a _ ↦ hdeg a)).symm

/-- `n * ∑ i λ_i = |E|` for the empirical variable-node degree profile. -/
theorem card_mul_profileAvgDeg_vnDegreeFraction {V F : Type*} [Fintype V] [Fintype F]
    [Nonempty V] (G : TannerGraph V F) {dMax : ℕ}
    (hdeg : ∀ v : V, G.vnDegree v ∈ Finset.Icc 1 dMax) :
    (Fintype.card V : ℝ) * profileAvgDeg (vnDegreeFraction G) dMax = (G.edgeFinset.card : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hfib : ∑ d ∈ Finset.Icc 1 dMax,
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.vnDegree v = d), G.vnDegree v =
      ∑ v : V, G.vnDegree v :=
    Finset.sum_fiberwise_of_maps_to (fun v _ ↦ hdeg v) _
  have hnat : ∑ d ∈ Finset.Icc 1 dMax,
      d * (Finset.univ.filter fun v : V ↦ G.vnDegree v = d).card = G.edgeFinset.card := by
    rw [← G.sum_vnDegree_eq_card_edgeFinset, ← hfib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [profileAvgDeg_apply]
  simp_rw [vnDegreeFraction_apply, mul_div_assoc']
  rw [← Finset.sum_div, mul_div_cancel₀ _ hcard]
  exact_mod_cast hnat

/-- `m * ∑ i p_i = |E|` for the empirical check-node degree profile. -/
theorem card_mul_profileAvgDeg_checkDegreeFraction {V F : Type*} [Fintype V] [Fintype F]
    [Nonempty F] (G : TannerGraph V F) {kMax : ℕ}
    (hdeg : ∀ a : F, G.checkDegree a ∈ Finset.Icc 1 kMax) :
    (Fintype.card F : ℝ) * profileAvgDeg (checkDegreeFraction G) kMax =
      (G.edgeFinset.card : ℝ) := by
  have hcard : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hfib : ∑ k ∈ Finset.Icc 1 kMax,
      ∑ a ∈ Finset.univ.filter (fun a : F ↦ G.checkDegree a = k), G.checkDegree a =
      ∑ a : F, G.checkDegree a :=
    Finset.sum_fiberwise_of_maps_to (fun a _ ↦ hdeg a) _
  have hnat : ∑ k ∈ Finset.Icc 1 kMax,
      k * (Finset.univ.filter fun a : F ↦ G.checkDegree a = k).card = G.edgeFinset.card := by
    rw [← G.sum_checkDegree_eq_card_edgeFinset, ← hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun a ha ↦ (Finset.mem_filter.mp ha).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [profileAvgDeg_apply]
  simp_rw [checkDegreeFraction_apply, mul_div_assoc']
  rw [← Finset.sum_div, mul_div_cancel₀ _ hcard]
  exact_mod_cast hnat

/-- Empirical edge-count relation `m ∑ i p_i = n ∑ i λ_i` on a Tanner graph. -/
theorem card_check_mul_profileAvgDeg_eq {V F : Type*} [Fintype V] [Fintype F]
    [Nonempty V] [Nonempty F] (G : TannerGraph V F) {dMax kMax : ℕ}
    (hd : ∀ v : V, G.vnDegree v ∈ Finset.Icc 1 dMax)
    (hk : ∀ a : F, G.checkDegree a ∈ Finset.Icc 1 kMax) :
    (Fintype.card F : ℝ) * profileAvgDeg (checkDegreeFraction G) kMax =
      (Fintype.card V : ℝ) * profileAvgDeg (vnDegreeFraction G) dMax := by
  rw [card_mul_profileAvgDeg_checkDegreeFraction G hk,
    card_mul_profileAvgDeg_vnDegreeFraction G hd]

/-- Empirical design rate `(n - m) / n = 1 - m / n` equals `profileRate` of empirical degree
fractions whenever `G` has at least one edge. -/
theorem designRate_eq_profileRate {V F : Type*} [Fintype V] [Fintype F]
    [Nonempty V] [Nonempty F] (G : TannerGraph V F) {dMax kMax : ℕ}
    (hd : ∀ v : V, G.vnDegree v ∈ Finset.Icc 1 dMax)
    (hk : ∀ a : F, G.checkDegree a ∈ Finset.Icc 1 kMax)
    (hedge : G.edgeFinset.Nonempty) :
    ((Fintype.card V : ℝ) - (Fintype.card F : ℝ)) / (Fintype.card V : ℝ) =
      profileRate (vnDegreeFraction G) (checkDegreeFraction G) dMax kMax := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hE : (G.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hedge.card_pos.ne'
  have havgF : profileAvgDeg (checkDegreeFraction G) kMax ≠ 0 := by
    intro h0
    have hmul := card_mul_profileAvgDeg_checkDegreeFraction G hk
    rw [h0, mul_zero] at hmul
    exact hE hmul.symm
  have hrel := card_check_mul_profileAvgDeg_eq G hd hk
  rw [profileRate_apply, sub_div, div_self hn]
  have hdiv : (Fintype.card F : ℝ) / (Fintype.card V : ℝ) =
      profileAvgDeg (vnDegreeFraction G) dMax / profileAvgDeg (checkDegreeFraction G) kMax := by
    rw [div_eq_div_iff hn havgF]; linarith
  rw [hdiv]

/-- Counterexample on a concrete Tanner graph showing `(n - m) / m` differs from the
empirical design rate `profileRate`. -/
theorem exists_designRate_ne_sub_div_m :
    ∃ G : TannerGraph (Fin 3) (Fin 1),
      ((Fintype.card (Fin 3) : ℝ) - Fintype.card (Fin 1)) / Fintype.card (Fin 1) ≠
        profileRate (vnDegreeFraction G) (checkDegreeFraction G) 1 3 := by
  let G : TannerGraph (Fin 3) (Fin 1) := ⟨fun _ _ ↦ True⟩
  have hvn : ∀ v : Fin 3, G.vnDegree v ∈ Finset.Icc 1 1 := fun v ↦ by
    have h : G.vnDegree v = 1 := by
      rw [G.vnDegree_def]
      refine Finset.card_eq_one.mpr ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(G.mem_checkNeighbors v 0).mpr trivial, fun a _ ↦ Subsingleton.elim a 0⟩⟩
    simp [h]
  have hchk : ∀ a : Fin 1, G.checkDegree a ∈ Finset.Icc 1 3 := fun a ↦ by
    have h : G.checkDegree a = 3 := by
      rw [G.checkDegree_def]
      have huniv : G.vnNeighbors a = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun v ↦ (G.mem_vnNeighbors a v).mpr trivial
      rw [huniv, Finset.card_fin]
    simp [h]
  have hedge : G.edgeFinset.Nonempty := ⟨(0, 0), (G.mem_edgeFinset (0, 0)).mpr trivial⟩
  refine ⟨G, ?_⟩
  rw [← designRate_eq_profileRate G hvn hchk hedge]
  norm_num

private lemma sum_Icc_eq_single {dMax a : ℕ} (ha : a ∈ Finset.Icc 1 dMax) (w : ℕ → ℝ)
    (hzero : ∀ i ∈ Finset.Icc 1 dMax, i ≠ a → w i = 0) :
    ∑ i ∈ Finset.Icc 1 dMax, (i : ℝ) * w i = (a : ℝ) * w a := by
  refine Finset.sum_eq_single a (fun i hi hia ↦ by simp [hzero i hi hia]) (fun h ↦ absurd ha h)

private lemma sum_Icc_eq_add_pair {dMax a b : ℕ} (ha : a ∈ Finset.Icc 1 dMax)
    (hb : b ∈ Finset.Icc 1 dMax) (hab : a ≠ b) (w : ℕ → ℝ)
    (hzero : ∀ i ∈ Finset.Icc 1 dMax, i ≠ a → i ≠ b → w i = 0) :
    ∑ i ∈ Finset.Icc 1 dMax, (i : ℝ) * w i = (a : ℝ) * w a + (b : ℝ) * w b := by
  have hsub : ({a, b} : Finset ℕ) ⊆ Finset.Icc 1 dMax :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hsum : ∑ i ∈ Finset.Icc 1 dMax, (i : ℝ) * w i =
      ∑ i ∈ ({a, b} : Finset ℕ), (i : ℝ) * w i := by
    refine (Finset.sum_subset hsub ?_).symm
    intro i hi hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [hzero i hi hnot.1 hnot.2]
  rw [hsum, Finset.sum_pair hab]

/-- Degree-2 cycle code rate `R(k, p_{k+1}) = 1 - 2 / (k + p_{k+1})`. -/
theorem rate_deg2_profile {dMax kMax k : ℕ} (hd : 2 ≤ dMax) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ kMax)
    (lam p : ℕ → ℝ) (hlam2 : lam 2 = 1)
    (hlam0 : ∀ i ∈ Finset.Icc 1 dMax, i ≠ 2 → lam i = 0)
    (hp_sum : p k + p (k + 1) = 1)
    (hp0 : ∀ j ∈ Finset.Icc 1 kMax, j ≠ k → j ≠ k + 1 → p j = 0) :
    profileRate lam p dMax kMax = 1 - 2 / ((k : ℝ) + p (k + 1)) := by
  have havg_lam : profileAvgDeg lam dMax = 2 := by
    rw [profileAvgDeg_apply, sum_Icc_eq_single (Finset.mem_Icc.mpr ⟨by omega, hd⟩) lam hlam0,
      hlam2]
    norm_num
  have havg_p : profileAvgDeg p kMax = (k : ℝ) + p (k + 1) := by
    rw [profileAvgDeg_apply,
      sum_Icc_eq_add_pair (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, hk2⟩) (by omega) p hp0]
    push_cast
    linear_combination (k : ℝ) * hp_sum
  rw [profileRate_apply, havg_lam, havg_p]

/-- For `k ≥ 2` and `0 ≤ p_{k+1}`, the degree-2 cycle code rate lies in `[0, 1]`. -/
theorem rate_deg2_mem_Icc {dMax kMax k : ℕ} (hd : 2 ≤ dMax) (hk : 2 ≤ k) (hk2 : k + 1 ≤ kMax)
    (lam p : ℕ → ℝ) (hlam2 : lam 2 = 1)
    (hlam0 : ∀ i ∈ Finset.Icc 1 dMax, i ≠ 2 → lam i = 0)
    (hp_sum : p k + p (k + 1) = 1)
    (hp0 : ∀ j ∈ Finset.Icc 1 kMax, j ≠ k → j ≠ k + 1 → p j = 0)
    (hp_nonneg : 0 ≤ p (k + 1)) :
    profileRate lam p dMax kMax ∈ Set.Icc 0 1 := by
  rw [rate_deg2_profile hd (by omega) hk2 lam p hlam2 hlam0 hp_sum hp0]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 2 ≤ (k : ℝ) + p (k + 1) := by linarith
  have hpos : 0 < (k : ℝ) + p (k + 1) := by linarith
  exact ⟨by linarith [(div_le_one hpos).mpr hden],
    by linarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hpos.le]⟩

/-- `{2, 3}`-variable-degree / `3`-check-regular rate `R(λ_3) = (1 - λ_3) / 3`. -/
theorem rate_deg23_profile {dMax kMax : ℕ} (hd : 3 ≤ dMax) (hk : 3 ≤ kMax) (lam p : ℕ → ℝ)
    (hlam_sum : lam 2 + lam 3 = 1)
    (hlam0 : ∀ i ∈ Finset.Icc 1 dMax, i ≠ 2 → i ≠ 3 → lam i = 0)
    (hp3 : p 3 = 1) (hp0 : ∀ j ∈ Finset.Icc 1 kMax, j ≠ 3 → p j = 0) :
    profileRate lam p dMax kMax = (1 - lam 3) / 3 := by
  have havg_lam : profileAvgDeg lam dMax = 2 + lam 3 := by
    rw [profileAvgDeg_apply,
      sum_Icc_eq_add_pair (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, hd⟩) (by omega) lam hlam0]
    norm_num
    linear_combination 2 * hlam_sum
  have havg_p : profileAvgDeg p kMax = 3 := by
    rw [profileAvgDeg_apply, sum_Icc_eq_single (Finset.mem_Icc.mpr ⟨by omega, hk⟩) p hp0, hp3]
    norm_num
  rw [profileRate_apply, havg_lam, havg_p]
  ring

/-- For `λ_3 ∈ [0, 1]`, the `{2, 3}`-variable-degree / `3`-check-regular rate lies in
`[0, 1 / 3]`. -/
theorem rate_deg23_mem_Icc {dMax kMax : ℕ} (hd : 3 ≤ dMax) (hk : 3 ≤ kMax) (lam p : ℕ → ℝ)
    (hlam_sum : lam 2 + lam 3 = 1)
    (hlam0 : ∀ i ∈ Finset.Icc 1 dMax, i ≠ 2 → i ≠ 3 → lam i = 0)
    (hp3 : p 3 = 1) (hp0 : ∀ j ∈ Finset.Icc 1 kMax, j ≠ 3 → p j = 0)
    (h0 : 0 ≤ lam 3) (h1 : lam 3 ≤ 1) :
    profileRate lam p dMax kMax ∈ Set.Icc 0 (1 / 3) := by
  rw [rate_deg23_profile hd hk lam p hlam_sum hlam0 hp3 hp0]
  exact ⟨by linarith, by linarith⟩

/-- `{1, 2}`-variable-degree / `3`-check-regular rate `R(λ_1) = (1 + λ_1) / 3`. -/
theorem rate_deg12_profile {dMax kMax : ℕ} (hd : 2 ≤ dMax) (hk : 3 ≤ kMax) (lam p : ℕ → ℝ)
    (hlam_sum : lam 1 + lam 2 = 1)
    (hlam0 : ∀ i ∈ Finset.Icc 1 dMax, i ≠ 1 → i ≠ 2 → lam i = 0)
    (hp3 : p 3 = 1) (hp0 : ∀ j ∈ Finset.Icc 1 kMax, j ≠ 3 → p j = 0) :
    profileRate lam p dMax kMax = (1 + lam 1) / 3 := by
  have havg_lam : profileAvgDeg lam dMax = 2 - lam 1 := by
    rw [profileAvgDeg_apply,
      sum_Icc_eq_add_pair (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, hd⟩) (by omega) lam hlam0]
    norm_num
    linear_combination 2 * hlam_sum
  have havg_p : profileAvgDeg p kMax = 3 := by
    rw [profileAvgDeg_apply, sum_Icc_eq_single (Finset.mem_Icc.mpr ⟨by omega, hk⟩) p hp0, hp3]
    norm_num
  rw [profileRate_apply, havg_lam, havg_p]
  ring

/-- For `λ_1 ∈ [0, 1]`, the `{1, 2}`-variable-degree / `3`-check-regular rate lies in
`[1 / 3, 2 / 3]`. -/
theorem rate_deg12_mem_Icc {dMax kMax : ℕ} (hd : 2 ≤ dMax) (hk : 3 ≤ kMax) (lam p : ℕ → ℝ)
    (hlam_sum : lam 1 + lam 2 = 1)
    (hlam0 : ∀ i ∈ Finset.Icc 1 dMax, i ≠ 1 → i ≠ 2 → lam i = 0)
    (hp3 : p 3 = 1) (hp0 : ∀ j ∈ Finset.Icc 1 kMax, j ≠ 3 → p j = 0)
    (h0 : 0 ≤ lam 1) (h1 : lam 1 ≤ 1) :
    profileRate lam p dMax kMax ∈ Set.Icc (1 / 3) (2 / 3) := by
  rw [rate_deg12_profile hd hk lam p hlam_sum hlam0 hp3 hp0]
  exact ⟨by linarith, by linarith⟩

end DegreeProfiles

/-! ### 4. Base-2 Binary Entropy and Planted Bound -/

section EntropyAndPlanted

/-- Base-2 binary entropy `H(p) = -p log₂(p) - (1 - p) log₂(1 - p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

/-- Definitional unfolding of `binaryEntropy`. -/
theorem binaryEntropy_def :
    binaryEntropy = fun p : ℝ ↦ -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by rfl

/-- Pointwise evaluation of `binaryEntropy`. -/
@[simp, grind =]
theorem binaryEntropy_apply (p : ℝ) :
    binaryEntropy p = -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by rfl

/-- Base-2 binary entropy equals Mathlib's `Real.binEntropy` divided by `Real.log 2`. -/
theorem binaryEntropy_eq_binEntropy_div_log_two (p : ℝ) :
    binaryEntropy p = Real.binEntropy p / Real.log 2 := by
  rw [binaryEntropy_apply, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def, Real.logb, Real.logb]
  dsimp only
  ring

/-- `binaryEntropy 0 = 0`. -/
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by simp [binaryEntropy_apply]

/-- `binaryEntropy 1 = 0`. -/
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by simp [binaryEntropy_apply]

/-- `binaryEntropy (1 / 2) = 1`. -/
theorem binaryEntropy_one_half : binaryEntropy (1 / 2) = 1 := by
  rw [binaryEntropy_eq_binEntropy_div_log_two, one_div, Real.binEntropy_two_inv,
    div_self (Real.log_pos (by norm_num)).ne']

/-- Symmetry `H(1 - p) = H(p)`. -/
theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  rw [binaryEntropy_eq_binEntropy_div_log_two, binaryEntropy_eq_binEntropy_div_log_two,
    Real.binEntropy_one_sub]

/-- Nonnegativity of `binaryEntropy` on `[0, 1]`. -/
theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binaryEntropy p := by
  rw [binaryEntropy_eq_binEntropy_div_log_two]
  exact div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

/-- Strict positivity of `binaryEntropy` on `(0, 1)`. -/
theorem binaryEntropy_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binaryEntropy p := by
  rw [binaryEntropy_eq_binEntropy_div_log_two]
  exact div_pos (Real.binEntropy_pos hp0 hp1) (Real.log_pos (by norm_num))

/-- `binaryEntropy p ≤ 1` for all `p : ℝ`. -/
theorem binaryEntropy_le_one (p : ℝ) : binaryEntropy p ≤ 1 := by
  rw [binaryEntropy_eq_binEntropy_div_log_two, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

/-- `binaryEntropy` is strictly increasing on `[0, 1/2]`. -/
theorem binaryEntropy_strictMonoOn :
    StrictMonoOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [binaryEntropy_eq_binEntropy_div_log_two, binaryEntropy_eq_binEntropy_div_log_two]
  refine div_lt_div_of_pos_right ?_ (Real.log_pos (by norm_num))
  rw [one_div] at hx hy
  exact Real.binEntropy_strictMonoOn hx hy hxy

/-- `binaryEntropy` is strictly decreasing on `[1/2, 1]`. -/
theorem binaryEntropy_strictAntiOn :
    StrictAntiOn binaryEntropy (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [binaryEntropy_eq_binEntropy_div_log_two, binaryEntropy_eq_binEntropy_div_log_two]
  refine div_lt_div_of_pos_right ?_ (Real.log_pos (by norm_num))
  rw [one_div] at hx hy
  exact Real.binEntropy_strictAntiOn hx hy hxy

/-- Minimum Hamming distance from `y : V → ZMod 2` to a binary linear code `C`. -/
noncomputable def minHammingDist {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode (ZMod 2) V) (y : V → ZMod 2) : ℕ :=
  sInf {k : ℕ | ∃ x ∈ C, hammingDist x y = k}

/-- Definitional unfolding of `minHammingDist`. -/
theorem minHammingDist_def {V : Type*} [Fintype V] (C : TauCeti.LinearCode (ZMod 2) V) :
    minHammingDist C = fun y ↦ sInf {k : ℕ | ∃ x ∈ C, hammingDist x y = k} := by rfl

/-- Pointwise evaluation of `minHammingDist`. -/
@[simp, grind =]
theorem minHammingDist_apply {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode (ZMod 2) V) (y : V → ZMod 2) :
    minHammingDist C y = sInf {k : ℕ | ∃ x ∈ C, hammingDist x y = k} := by rfl

/-- Minimum normalized distortion from `y : V → ZMod 2` to a binary linear code `C`. -/
noncomputable def minDistortion {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode (ZMod 2) V) (y : V → ZMod 2) : ℝ :=
  (minHammingDist C y : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `minDistortion`. -/
theorem minDistortion_def {V : Type*} [Fintype V] (C : TauCeti.LinearCode (ZMod 2) V) :
    minDistortion C = fun y ↦ (minHammingDist C y : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- Pointwise evaluation of `minDistortion`. -/
@[simp, grind =]
theorem minDistortion_apply {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode (ZMod 2) V) (y : V → ZMod 2) :
    minDistortion C y = (minHammingDist C y : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- Every linear code `C` contains a codeword attaining `minHammingDist C y`. -/
theorem exists_mem_hammingDist_eq_minHammingDist {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode (ZMod 2) V) (y : V → ZMod 2) :
    ∃ x ∈ C, hammingDist x y = minHammingDist C y := by
  have hne : ({k : ℕ | ∃ x ∈ C, hammingDist x y = k}).Nonempty :=
    ⟨hammingDist 0 y, 0, C.zero_mem, rfl⟩
  exact Nat.sInf_mem hne

/-- `minHammingDist C y` is bounded above by the distance to any codeword `x₀ ∈ C`. -/
theorem minHammingDist_le_of_mem {V : Type*} [Fintype V]
    {C : TauCeti.LinearCode (ZMod 2) V} {x₀ y : V → ZMod 2} (hx₀ : x₀ ∈ C) :
    minHammingDist C y ≤ hammingDist x₀ y :=
  Nat.sInf_le ⟨x₀, hx₀, rfl⟩

/-- `minDistortion C y` is bounded above by the distortion of any codeword `x₀ ∈ C`. -/
theorem minDistortion_le_of_mem {V : Type*} [Fintype V]
    {C : TauCeti.LinearCode (ZMod 2) V} {x₀ y : V → ZMod 2} (hx₀ : x₀ ∈ C) :
    minDistortion C y ≤ distortion x₀ y := by
  rw [minDistortion_apply, distortion_apply]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast minHammingDist_le_of_mem hx₀

/-- Planted codeword bound: if `x₀ ∈ G.toBinaryMatrix.checkedBy` lies at Hamming distance at
most `K` from `y`, then the closest codeword is at distance at most `K` and
`minHammingDist ≤ K`. -/
theorem planted_min_hammingDist_le {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) {x₀ y : V → ZMod 2} {K : ℕ}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) (hdist : hammingDist x₀ y ≤ K) :
    minHammingDist G.toBinaryMatrix.checkedBy y ≤ K ∧
      ∃ x ∈ G.toBinaryMatrix.checkedBy, hammingDist x y ≤ K :=
  ⟨(minHammingDist_le_of_mem hx₀).trans hdist, x₀, hx₀, hdist⟩

/-- Planted normalized distortion bound: if a codeword `x₀` satisfies `distortion x₀ y ≤ ε`, then
`minDistortion G.toBinaryMatrix.checkedBy y ≤ ε`. -/
theorem planted_minDistortion_le {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) {x₀ y : V → ZMod 2} {ε : ℝ}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) (hdist : distortion x₀ y ≤ ε) :
    minDistortion G.toBinaryMatrix.checkedBy y ≤ ε :=
  (minDistortion_le_of_mem hx₀).trans hdist

end EntropyAndPlanted

end Papers.arxiv_2207_00504
