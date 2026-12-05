module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import PaperLib.Probability.GraphicalModel.MinSum
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2207_00504.Model
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extension to `GF(2^k)`, Bit-Packing, Gibbs Measure, and Normalized Max-Sum

Formalizes Appendix A (`sec:gfq`, `sections/gfq.tex:1-26`) and the Shannon rate-distortion
inverse bound (`sections/introduction.tex:25-31`, Eq. `(1)`) of `arXiv:2207.00504v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Shannon bound (`shannonDistortionBound`)**: Continuity/strict concavity of `binaryEntropy`,
   unique inverse `D ∈ [0, 1 / 2]` of `1 - R` (`R ∈ [0, 1]`), and `< (1 - R) / 2` on `(0, 1)`.
2. **`GF(2^k)` binary representation (`gf2PowEquivBits`, `gfHammingDist`)**: `ZMod 2`-linear
   isomorphism `GaloisField 2 k ≃ₗ[ZMod 2] (Fin k → ZMod 2)` for `k ≠ 0`, XOR addition, and
   metric/translation-invariance laws for `gfHammingDist`.
3. **Bit-packing & code unwrapping (`packBitsEquiv`, `unwrapGF2PowCode`)**: Distance-preserving
   linear equivalence `(Fin n → GaloisField 2 k) ≃ₗ[ZMod 2] (Fin (n * k) → ZMod 2)`, binary
   dimension `k * (n - H.rank)`, rate, and minimum distortion preservation.
4. **`GF(2^k)` Gibbs measure (`gfGibbsWeight`, `gfPartitionFun`, `gfGibbsProb`)**: Boltzmann law
   `(9)`, normalization, and equivalence (`β > 0`) with minimizing total Hamming distortion.
5. **Normalized Max-Sum `(17)-(18)` (`gfFactorGraph`, `IsGFNormalizedMSFixedPoint`,
   `gfTreeVarToFactorMsg`, `gfTreeFactorToVarMsg`, `gfMSBelief_lt_of_unique_isMin`)**: Exact
   embedding into `DiscreteFactorGraph`, shift invariance, unique tree solution under
   `HasFeasibleCheckExtensions`, and strict variable-wise optimality on acyclic graphs.
6. **Non-vacuity (`gf4ChainMatrix`, `gf4Chain_gfMSBelief_lt`)**: 3-variable, 2-check chain code
   over `GF(4) = GaloisField 2 2`.

## Source correspondence & notation notes

* `sections/introduction.tex:25-31`: Eq. `(1)` (`shannonDistortionBound`).
* `sections/gfq.tex:4-13`: `gf2PowEquivBits`, `gfHammingDist`, `gfGibbsProb` `(9)` (requires
  `k ≠ 0` since `Nat.card (GaloisField 2 0) ≠ 2 ^ 0`; `s_i` in `(9)` aligns with `y_i` in `(18)`).
* `sections/gfq.tex:14-21`: `(17)-(18)` (`IsGFNormalizedMSFixedPoint`,
  `gfMSBelief_lt_of_unique_isMin`; `\underline{x}_{a \setminus i}` denotes
  `\underline{x}_{\partial a \setminus \{i\}}`).
* `sections/gfq.tex:23-25`: `packBitsEquiv`, `unwrapGF2PowCode`.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset Matrix ProbabilityTheory

private lemma mulVec_apply_eq_vnNeighbors_sum {V F : Type*} [Fintype V] [Fintype F] (k : ℕ)
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k))
    (hsupp : ∀ i a, H a i ≠ 0 → G.adj i a) (x : V → GaloisField 2 k) (a : F) :
    (H *ᵥ x) a = ∑ j ∈ G.vnNeighbors a, H a j * x j := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_subset (Finset.subset_univ (G.vnNeighbors a)) fun j _ hj ↦ ?_).symm
  simp [not_not.mp fun h ↦ (fun h' ↦ hj ((G.mem_vnNeighbors a j).mpr h')) (hsupp j a h)]

/-! ### 1. Shannon Rate-Information Inverse Bound -/

section ShannonBound

/-- Base-2 binary entropy `binaryEntropy` is continuous everywhere on `ℝ`. -/
theorem binaryEntropy_continuous : Continuous binaryEntropy := by
  rw [show binaryEntropy = _ from funext binaryEntropy_eq_binEntropy_div_log_two]
  exact Real.binEntropy_continuous.div_const (Real.log 2)

/-- Base-2 binary entropy `binaryEntropy` is strictly concave on `[0, 1]`. -/
theorem binaryEntropy_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, binaryEntropy_eq_binEntropy_div_log_two]
  have hlt := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlt
  rw [show a * (Real.binEntropy x / Real.log 2) + b * (Real.binEntropy y / Real.log 2) =
    (a * Real.binEntropy x + b * Real.binEntropy y) / Real.log 2 by ring]
  exact div_lt_div_of_pos_right hlt hlog

/-- For every rate `R ∈ [0, 1]`, there exists a unique distortion `D ∈ [0, 1 / 2]` solving
`binaryEntropy D = 1 - R`. -/
theorem existsUnique_binaryEntropy_eq_one_sub {R : ℝ} (hR : R ∈ Set.Icc 0 1) :
    ∃! D : ℝ, D ∈ Set.Icc 0 (1 / 2) ∧ binaryEntropy D = 1 - R := by
  have hmem : 1 - R ∈ Set.Icc (binaryEntropy 0) (binaryEntropy (1 / 2)) := by
    rw [binaryEntropy_zero, binaryEntropy_one_half]; exact ⟨by linarith [hR.2], by linarith [hR.1]⟩
  obtain ⟨D, hDmem, hDeq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    binaryEntropy_continuous.continuousOn hmem
  exact ⟨D, ⟨hDmem, hDeq⟩, fun D' ⟨hD'mem, hD'eq⟩ ↦
    binaryEntropy_strictMonoOn.injOn hD'mem hDmem (hD'eq.trans hDeq.symm)⟩

/-- Shannon rate-information distortion bound `D = H⁻¹(1 - R)` on `[0, 1]` (`0` outside). -/
noncomputable def shannonDistortionBound (R : ℝ) : ℝ :=
  if h : R ∈ Set.Icc 0 1 then
    Classical.choose (existsUnique_binaryEntropy_eq_one_sub h).exists
  else 0

/-- Definitional unfolding of `shannonDistortionBound`. -/
theorem shannonDistortionBound_def :
    shannonDistortionBound = fun R : ℝ ↦ if h : R ∈ Set.Icc 0 1 then
      Classical.choose (existsUnique_binaryEntropy_eq_one_sub h).exists else 0 := by rfl

/-- Pointwise evaluation of `shannonDistortionBound` on `[0, 1]` via uniqueness. -/
theorem shannonDistortionBound_eq_of_mem_Icc {R D : ℝ} (hR : R ∈ Set.Icc 0 1)
    (hD : D ∈ Set.Icc 0 (1 / 2)) (hH : binaryEntropy D = 1 - R) :
    shannonDistortionBound R = D := by
  rw [shannonDistortionBound_def]; simp only [hR, ↓reduceDIte]
  exact (existsUnique_binaryEntropy_eq_one_sub hR).unique
    (Classical.choose_spec (existsUnique_binaryEntropy_eq_one_sub hR).exists) ⟨hD, hH⟩

/-- For `R ∈ [0, 1]`, `shannonDistortionBound R ∈ [0, 1 / 2]` and
`binaryEntropy (shannonDistortionBound R) = 1 - R`. -/
theorem shannonDistortionBound_spec {R : ℝ} (hR : R ∈ Set.Icc 0 1) :
    shannonDistortionBound R ∈ Set.Icc 0 (1 / 2) ∧
      binaryEntropy (shannonDistortionBound R) = 1 - R := by
  rw [shannonDistortionBound_def]; simp only [hR, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_binaryEntropy_eq_one_sub hR).exists

/-- Characterization of `shannonDistortionBound R = D` on `[0, 1]`. -/
theorem shannonDistortionBound_eq_iff {R D : ℝ} (hR : R ∈ Set.Icc 0 1)
    (hD : D ∈ Set.Icc 0 (1 / 2)) : shannonDistortionBound R = D ↔ binaryEntropy D = 1 - R :=
  ⟨fun h ↦ h ▸ (shannonDistortionBound_spec hR).2, shannonDistortionBound_eq_of_mem_Icc hR hD⟩

/-- At rate `0`, `shannonDistortionBound 0 = 1 / 2`. -/
theorem shannonDistortionBound_zero : shannonDistortionBound 0 = 1 / 2 :=
  shannonDistortionBound_eq_of_mem_Icc ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    (by rw [binaryEntropy_one_half]; norm_num)

/-- At rate `1`, the Shannon distortion bound is `0`. -/
theorem shannonDistortionBound_one : shannonDistortionBound 1 = 0 :=
  shannonDistortionBound_eq_of_mem_Icc ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
    (by rw [binaryEntropy_zero]; norm_num)

/-- `shannonDistortionBound` is strictly decreasing on `[0, 1]`. -/
theorem shannonDistortionBound_strictAntiOn :
    StrictAntiOn shannonDistortionBound (Set.Icc 0 1) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  obtain ⟨hD₁, hH₁⟩ := shannonDistortionBound_spec hR₁
  obtain ⟨hD₂, hH₂⟩ := shannonDistortionBound_spec hR₂
  by_contra hle; push Not at hle
  have := binaryEntropy_strictMonoOn.monotoneOn hD₁ hD₂ hle; linarith

private lemma two_mul_lt_binaryEntropy_of_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    2 * p < binaryEntropy p := by
  have hsc := binaryEntropy_strictConcaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
    (show 0 < 1 - 2 * p by linarith) (show 0 < 2 * p by linarith) (by ring)
  rw [show (1 - 2 * p) • (0 : ℝ) + (2 * p) • (1 / 2 : ℝ) = p by simp only [smul_eq_mul]; ring,
    smul_eq_mul, smul_eq_mul, binaryEntropy_zero, binaryEntropy_one_half] at hsc
  linarith

/-- The Shannon rate-information bound never exceeds `(1 - R) / 2` for `R ∈ [0, 1]`. -/
theorem shannonDistortionBound_le_naive {R : ℝ} (hR : R ∈ Set.Icc 0 1) :
    shannonDistortionBound R ≤ (1 - R) / 2 := by
  obtain ⟨hD, hH⟩ := shannonDistortionBound_spec hR
  rcases hD.1.eq_or_lt with h0 | hpos
  · rw [← h0]; linarith [hR.2]
  · rcases hD.2.eq_or_lt with hhalf | hlt
    · rw [hhalf, binaryEntropy_one_half] at hH; linarith [hhalf]
    · linarith [two_mul_lt_binaryEntropy_of_Ioo hpos hlt]

/-- On `(0, 1)`, the Shannon bound strictly beats naive truncation `(1 - R) / 2`. -/
theorem shannonDistortionBound_lt_naive {R : ℝ} (hR : R ∈ Set.Ioo 0 1) :
    shannonDistortionBound R < (1 - R) / 2 := by
  obtain ⟨hD, hH⟩ := shannonDistortionBound_spec ⟨hR.1.le, hR.2.le⟩
  have hpos : 0 < shannonDistortionBound R :=
    lt_of_le_of_ne hD.1 fun h0 ↦ by rw [← h0, binaryEntropy_zero] at hH; linarith [hR.2]
  have hlt : shannonDistortionBound R < 1 / 2 :=
    lt_of_le_of_ne hD.2 fun hh ↦ by rw [hh, binaryEntropy_one_half] at hH; linarith [hR.1]
  linarith [two_mul_lt_binaryEntropy_of_Ioo hpos hlt]

end ShannonBound

/-! ### 2. `GF(2^k)` Binary Representation and Hamming Distance -/

section GF2PowRepresentation

/-- Boundary check for `k = 0`: `GaloisField 2 0` is a field (`0 ≠ 1`), so its cardinality
differs from `2 ^ 0 = 1`. -/
theorem gf2Pow_card_zero_ne : Nat.card (GaloisField 2 0) ≠ 2 ^ 0 := by
  have := Finite.one_lt_card (α := GaloisField 2 0); simp only [pow_zero]; omega

/-- Canonical `ZMod 2`-linear isomorphism between `GaloisField 2 k` (`k ≠ 0`) and `k`-bit
vectors `Fin k → ZMod 2`, identifying `GF(2^k)` addition with bitwise XOR. -/
noncomputable def gf2PowEquivBits (k : ℕ) (hk : k ≠ 0) :
    GaloisField 2 k ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
  ((Module.finBasis (ZMod 2) (GaloisField 2 k)).reindex
    (finCongr (GaloisField.finrank 2 hk))).equivFun

/-- Definitional unfolding of `gf2PowEquivBits`. -/
theorem gf2PowEquivBits_def (k : ℕ) (hk : k ≠ 0) :
    gf2PowEquivBits k hk = ((Module.finBasis (ZMod 2) (GaloisField 2 k)).reindex
      (finCongr (GaloisField.finrank 2 hk))).equivFun := by rfl

/-- Addition in `GaloisField 2 k` corresponds to pointwise XOR in `Fin k → ZMod 2`. -/
theorem gf2PowEquivBits_add (k : ℕ) (hk : k ≠ 0) (x y : GaloisField 2 k) :
    gf2PowEquivBits k hk (x + y) = gf2PowEquivBits k hk x + gf2PowEquivBits k hk y :=
  (gf2PowEquivBits k hk).map_add x y

/-- Subtraction in `GaloisField 2 k` coincides with addition (characteristic `2`). -/
theorem gf2PowEquivBits_sub (k : ℕ) (hk : k ≠ 0) (x y : GaloisField 2 k) :
    gf2PowEquivBits k hk (x - y) = gf2PowEquivBits k hk x + gf2PowEquivBits k hk y := by
  rw [CharTwo.sub_eq_add, gf2PowEquivBits_add]

/-- Scalar bitwise Hamming distance `d_H(x, y)` on `GaloisField 2 k` (`k ≠ 0`). -/
noncomputable def gfHammingDist (k : ℕ) (hk : k ≠ 0) (x y : GaloisField 2 k) : ℕ :=
  hammingDist (gf2PowEquivBits k hk x) (gf2PowEquivBits k hk y)

/-- Definitional unfolding of `gfHammingDist`. -/
theorem gfHammingDist_def (k : ℕ) (hk : k ≠ 0) :
    gfHammingDist k hk =
      fun x y ↦ hammingDist (gf2PowEquivBits k hk x) (gf2PowEquivBits k hk y) := by rfl

/-- Pointwise evaluation of `gfHammingDist`. -/
@[simp, grind =]
theorem gfHammingDist_apply (k : ℕ) (hk : k ≠ 0) (x y : GaloisField 2 k) :
    gfHammingDist k hk x y =
      hammingDist (gf2PowEquivBits k hk x) (gf2PowEquivBits k hk y) := by rfl

private lemma zmod2_ne_zero_iff_eq_one (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by revert z; decide

/-- `gfHammingDist k hk x y` equals the Hamming weight of `x + y` in `Fin k → ZMod 2`. -/
theorem gfHammingDist_eq_hammingNorm_add (k : ℕ) (hk : k ≠ 0) (x y : GaloisField 2 k) :
    gfHammingDist k hk x y = hammingNorm (gf2PowEquivBits k hk (x + y)) := by
  rw [gfHammingDist_apply, hammingDist_eq_hammingNorm, gf2PowEquivBits_add]
  congr 1; ext j; simp [CharTwo.neg_eq]

/-- `gfHammingDist k hk x y` equals the number of `1`s in the binary representation of
`x + y` (`sections/gfq.tex:11`). -/
theorem gfHammingDist_eq_card_ones_add (k : ℕ) (hk : k ≠ 0) (x y : GaloisField 2 k) :
    gfHammingDist k hk x y =
      (Finset.univ.filter fun j : Fin k ↦ gf2PowEquivBits k hk (x + y) j = 1).card := by
  rw [gfHammingDist_eq_hammingNorm_add, hammingNorm]
  congr 1; ext j; simp [zmod2_ne_zero_iff_eq_one]

/-- Self-distance is zero. -/
theorem gfHammingDist_self (k : ℕ) (hk : k ≠ 0) (x : GaloisField 2 k) :
    gfHammingDist k hk x x = 0 := by simp

/-- Symmetry of `gfHammingDist`. -/
theorem gfHammingDist_comm (k : ℕ) (hk : k ≠ 0) (x y : GaloisField 2 k) :
    gfHammingDist k hk x y = gfHammingDist k hk y x := by simp [hammingDist_comm]

/-- `gfHammingDist k hk x y = 0` iff `x = y`. -/
theorem gfHammingDist_eq_zero (k : ℕ) (hk : k ≠ 0) {x y : GaloisField 2 k} :
    gfHammingDist k hk x y = 0 ↔ x = y := by
  rw [gfHammingDist_apply, hammingDist_eq_zero, (gf2PowEquivBits k hk).injective.eq_iff]

/-- `0 < gfHammingDist k hk x y` iff `x ≠ y`. -/
theorem gfHammingDist_pos_iff (k : ℕ) (hk : k ≠ 0) {x y : GaloisField 2 k} :
    0 < gfHammingDist k hk x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, gfHammingDist_eq_zero]

/-- Triangle inequality for `gfHammingDist`. -/
theorem gfHammingDist_triangle (k : ℕ) (hk : k ≠ 0) (x y z : GaloisField 2 k) :
    gfHammingDist k hk x z ≤ gfHammingDist k hk x y + gfHammingDist k hk y z := by
  simp only [gfHammingDist_apply]; exact hammingDist_triangle _ _ _

/-- Upper bound `gfHammingDist k hk x y ≤ k`. -/
theorem gfHammingDist_le (k : ℕ) (hk : k ≠ 0) (x y : GaloisField 2 k) :
    gfHammingDist k hk x y ≤ k := by
  simpa [gfHammingDist_apply] using hammingDist_le_card_fintype (x := gf2PowEquivBits k hk x)

/-- Right translation invariance of `gfHammingDist`. -/
theorem gfHammingDist_add_right (k : ℕ) (hk : k ≠ 0) (x y z : GaloisField 2 k) :
    gfHammingDist k hk (x + z) (y + z) = gfHammingDist k hk x y := by
  rw [gfHammingDist_eq_hammingNorm_add, gfHammingDist_eq_hammingNorm_add, add_add_add_comm,
    CharTwo.add_self_eq_zero, add_zero]

/-- Left translation invariance of `gfHammingDist`. -/
theorem gfHammingDist_add_left (k : ℕ) (hk : k ≠ 0) (z x y : GaloisField 2 k) :
    gfHammingDist k hk (z + x) (z + y) = gfHammingDist k hk x y := by
  rw [add_comm z x, add_comm z y, gfHammingDist_add_right]

/-- For `k = 1`, `gfHammingDist 1` equals `1` on distinct elements. -/
theorem gfHammingDist_one_eq_one {x y : GaloisField 2 1} (h : x ≠ y) :
    gfHammingDist 1 one_ne_zero x y = 1 := by
  have := (gfHammingDist_pos_iff 1 one_ne_zero).mpr h
  have := gfHammingDist_le 1 one_ne_zero x y; omega

end GF2PowRepresentation

/-! ### 3. Bit-Packing Equivalence and Unwrapping `GF(2^k)` Linear Codes -/

section BitPacking

/-- Explicit `ZMod 2`-linear isomorphism between `GF(2^k)^n` and `{0, 1}^{n k}` obtained by
unwrapping each `GF(2^k)` coordinate into `k` bits via `finProdFinEquiv`. -/
noncomputable def packBitsEquiv (n k : ℕ) (hk : k ≠ 0) :
    (Fin n → GaloisField 2 k) ≃ₗ[ZMod 2] (Fin (n * k) → ZMod 2) :=
  ((LinearEquiv.piCongrRight fun _ : Fin n ↦ gf2PowEquivBits k hk).trans
    (LinearEquiv.curry (ZMod 2) (ZMod 2) (Fin n) (Fin k)).symm).trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) finProdFinEquiv.symm)

/-- Definitional unfolding of `packBitsEquiv`. -/
theorem packBitsEquiv_def (n k : ℕ) (hk : k ≠ 0) : packBitsEquiv n k hk =
    ((LinearEquiv.piCongrRight fun _ : Fin n ↦ gf2PowEquivBits k hk).trans
      (LinearEquiv.curry (ZMod 2) (ZMod 2) (Fin n) (Fin k)).symm).trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) finProdFinEquiv.symm) := by rfl

/-- Coordinatewise evaluation of `packBitsEquiv`. -/
@[simp, grind =]
theorem packBitsEquiv_apply (n k : ℕ) (hk : k ≠ 0) (x : Fin n → GaloisField 2 k)
    (idx : Fin (n * k)) :
    packBitsEquiv n k hk x idx =
      gf2PowEquivBits k hk (x (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := by rfl

/-- Evaluation of `packBitsEquiv` at `finProdFinEquiv (i, j)`. -/
theorem packBitsEquiv_finProdFinEquiv (n k : ℕ) (hk : k ≠ 0) (x : Fin n → GaloisField 2 k)
    (i : Fin n) (j : Fin k) :
    packBitsEquiv n k hk x (finProdFinEquiv (i, j)) = gf2PowEquivBits k hk (x i) j := by
  rw [packBitsEquiv_apply, Equiv.symm_apply_apply]

/-- Exact Hamming distance preservation under `packBitsEquiv`. -/
theorem sum_gfHammingDist_eq_hammingDist_packBitsEquiv (n k : ℕ) (hk : k ≠ 0)
    (x y : Fin n → GaloisField 2 k) :
    ∑ i : Fin n, gfHammingDist k hk (x i) (y i) =
      hammingDist (packBitsEquiv n k hk x) (packBitsEquiv n k hk y) := by
  classical
  simp only [gfHammingDist_apply, hammingDist, Finset.card_filter]
  rw [(Fintype.sum_prod_type fun p : Fin n × Fin k ↦
    if gf2PowEquivBits k hk (x p.1) p.2 ≠ gf2PowEquivBits k hk (y p.1) p.2 then 1 else 0).symm]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ by simp [packBitsEquiv_apply]

/-- Exact normalized distortion preservation between `GF(2^k)^n` and `{0, 1}^{n k}`. -/
theorem gfDistortion_eq_distortion_packBitsEquiv (n k : ℕ) (hk : k ≠ 0)
    (x y : Fin n → GaloisField 2 k) :
    ((∑ i : Fin n, gfHammingDist k hk (x i) (y i) : ℕ) : ℝ) / ((n * k : ℕ) : ℝ) =
      distortion (packBitsEquiv n k hk x) (packBitsEquiv n k hk y) := by
  rw [distortion_apply, Fintype.card_fin, sum_gfHammingDist_eq_hammingDist_packBitsEquiv]

/-- Unwrapping a `GF(2^k)` linear code `H.checkedBy`
(`H : Matrix (Fin m) (Fin n) (GaloisField 2 k)`) into a binary linear code in
`Fin (n * k) → ZMod 2` via `ZMod 2` scalar restriction. -/
noncomputable def unwrapGF2PowCode (n m k : ℕ) (hk : k ≠ 0)
    (H : Matrix (Fin m) (Fin n) (GaloisField 2 k)) :
    TauCeti.LinearCode (ZMod 2) (Fin (n * k)) :=
  (H.checkedBy.restrictScalars (ZMod 2)).map (packBitsEquiv n k hk).toLinearMap

/-- Definitional unfolding of `unwrapGF2PowCode`. -/
theorem unwrapGF2PowCode_def (n m k : ℕ) (hk : k ≠ 0)
    (H : Matrix (Fin m) (Fin n) (GaloisField 2 k)) : unwrapGF2PowCode n m k hk H =
    (H.checkedBy.restrictScalars (ZMod 2)).map (packBitsEquiv n k hk).toLinearMap := by rfl

/-- Membership characterization for `unwrapGF2PowCode`. -/
theorem mem_unwrapGF2PowCode_iff (n m k : ℕ) (hk : k ≠ 0)
    (H : Matrix (Fin m) (Fin n) (GaloisField 2 k)) (u : Fin (n * k) → ZMod 2) :
    u ∈ unwrapGF2PowCode n m k hk H ↔ H *ᵥ (packBitsEquiv n k hk).symm u = 0 := by
  rw [unwrapGF2PowCode_def, Submodule.mem_map]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun h ↦ ⟨(packBitsEquiv n k hk).symm u,
    H.mem_checkedBy_iff.mpr h, (packBitsEquiv n k hk).apply_symm_apply u⟩⟩
  rw [← heq, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact H.mem_checkedBy_iff.mp hx

/-- A `GF(2^k)` vector `x` lies in `H.checkedBy` iff its bit-unwrapping lies in
`unwrapGF2PowCode`. -/
theorem packBitsEquiv_mem_unwrapGF2PowCode_iff (n m k : ℕ) (hk : k ≠ 0)
    (H : Matrix (Fin m) (Fin n) (GaloisField 2 k)) (x : Fin n → GaloisField 2 k) :
    packBitsEquiv n k hk x ∈ unwrapGF2PowCode n m k hk H ↔ x ∈ H.checkedBy := by
  rw [mem_unwrapGF2PowCode_iff, LinearEquiv.symm_apply_apply, H.mem_checkedBy_iff]

/-- The binary dimension of `unwrapGF2PowCode` equals `k * (n - H.rank)`. -/
theorem finrank_unwrapGF2PowCode (n m k : ℕ) (hk : k ≠ 0)
    (H : Matrix (Fin m) (Fin n) (GaloisField 2 k)) :
    Module.finrank (ZMod 2) (unwrapGF2PowCode n m k hk H) = k * (n - H.rank) := by
  rw [unwrapGF2PowCode_def, LinearEquiv.finrank_map_eq]
  have hmul := Module.finrank_mul_finrank (ZMod 2) (GaloisField 2 k) H.checkedBy
  change Module.finrank (ZMod 2) (GaloisField 2 k) *
      Module.finrank (GaloisField 2 k) H.checkedBy =
    Module.finrank (ZMod 2) (H.checkedBy.restrictScalars (ZMod 2)) at hmul
  rw [GaloisField.finrank 2 hk, Matrix.finrank_checkedBy, Fintype.card_fin] at hmul
  exact hmul.symm

/-- Unwrapping preserves the linear-code rate `(n - H.rank) / n` when `n ≠ 0` and `k ≠ 0`. -/
theorem rate_unwrapGF2PowCode (n m k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0)
    (H : Matrix (Fin m) (Fin n) (GaloisField 2 k)) :
    (Module.finrank (ZMod 2) (unwrapGF2PowCode n m k hk H) : ℝ) / ((n * k : ℕ) : ℝ) =
      ((n - H.rank : ℕ) : ℝ) / (n : ℝ) := by
  rw [finrank_unwrapGF2PowCode]; push_cast
  field_simp [Nat.cast_ne_zero.mpr hk, Nat.cast_ne_zero.mpr hn]

/-- Minimum `GF(2^k)` bitwise Hamming distance from `y` to `H.checkedBy` equals
`minHammingDist` of the unwrapped binary linear code `unwrapGF2PowCode`. -/
theorem minHammingDist_unwrapGF2PowCode_eq (n m k : ℕ) (hk : k ≠ 0)
    (H : Matrix (Fin m) (Fin n) (GaloisField 2 k)) (y : Fin n → GaloisField 2 k) :
    sInf {d : ℕ | ∃ x ∈ H.checkedBy, ∑ i : Fin n, gfHammingDist k hk (x i) (y i) = d} =
      minHammingDist (unwrapGF2PowCode n m k hk H) (packBitsEquiv n k hk y) := by
  rw [minHammingDist_apply]; congr 1; ext d; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hxEq⟩ ↦ ⟨packBitsEquiv n k hk x,
    (packBitsEquiv_mem_unwrapGF2PowCode_iff n m k hk H x).mpr hx,
    hxEq ▸ (sum_gfHammingDist_eq_hammingDist_packBitsEquiv n k hk x y).symm⟩,
    fun ⟨u, hu, huEq⟩ ↦ ⟨(packBitsEquiv n k hk).symm u,
      H.mem_checkedBy_iff.mpr ((mem_unwrapGF2PowCode_iff n m k hk H u).mp hu), ?_⟩⟩
  rw [sum_gfHammingDist_eq_hammingDist_packBitsEquiv, LinearEquiv.apply_symm_apply, huEq]

end BitPacking

/-! ### 4. `GF(2^k)` Gibbs Measure `(9)` -/

section GFGibbs

variable {V F : Type*} [Fintype V]

/-- Total `GF(2^k)` Hamming distance `∑ i, d_H(x_i, y_i)` between two `GF(2^k)^V` vectors. -/
noncomputable def gfTotalHammingDist (k : ℕ) (hk : k ≠ 0) (x y : V → GaloisField 2 k) : ℕ :=
  ∑ i : V, gfHammingDist k hk (x i) (y i)

/-- Definitional unfolding of `gfTotalHammingDist`. -/
theorem gfTotalHammingDist_def (k : ℕ) (hk : k ≠ 0) : (gfTotalHammingDist (V := V) k hk) =
    fun x y ↦ ∑ i : V, gfHammingDist k hk (x i) (y i) := by rfl

/-- Pointwise evaluation of `gfTotalHammingDist`. -/
@[simp, grind =]
theorem gfTotalHammingDist_apply (k : ℕ) (hk : k ≠ 0) (x y : V → GaloisField 2 k) :
    gfTotalHammingDist k hk x y = ∑ i : V, gfHammingDist k hk (x i) (y i) := by rfl

/-- Unnormalized `GF(2^k)` Boltzmann weight `(9)` at inverse temperature `β` and source `y`:
`I[H *ᵥ x = 0] * exp (-β ∑ i, d_H(x_i, y_i))`. -/
noncomputable def gfGibbsWeight (k : ℕ) (hk : k ≠ 0) (H : Matrix F V (GaloisField 2 k))
    (β : ℝ) (y x : V → GaloisField 2 k) : ℝ :=
  Set.indicator (H.checkedBy : Set (V → GaloisField 2 k))
    (fun x ↦ Real.exp (-β * (gfTotalHammingDist k hk x y : ℝ))) x

/-- Definitional unfolding of `gfGibbsWeight`. -/
theorem gfGibbsWeight_def (k : ℕ) (hk : k ≠ 0) (H : Matrix F V (GaloisField 2 k))
    (β : ℝ) (y : V → GaloisField 2 k) : gfGibbsWeight k hk H β y =
    Set.indicator (H.checkedBy : Set (V → GaloisField 2 k))
      (fun x ↦ Real.exp (-β * (gfTotalHammingDist k hk x y : ℝ))) := by rfl

/-- Pointwise evaluation of `gfGibbsWeight`. -/
@[simp, grind =]
theorem gfGibbsWeight_apply (k : ℕ) (hk : k ≠ 0) (H : Matrix F V (GaloisField 2 k))
    (β : ℝ) (y x : V → GaloisField 2 k) : gfGibbsWeight k hk H β y x =
    Set.indicator (H.checkedBy : Set (V → GaloisField 2 k))
      (fun x ↦ Real.exp (-β * (gfTotalHammingDist k hk x y : ℝ))) x := by rfl

/-- On a codeword `x ∈ H.checkedBy`, `gfGibbsWeight` equals `exp (-β ∑ i, d_H(x_i, y_i))`. -/
theorem gfGibbsWeight_of_mem (k : ℕ) (hk : k ≠ 0) (H : Matrix F V (GaloisField 2 k))
    (β : ℝ) (y : V → GaloisField 2 k) {x : V → GaloisField 2 k} (hx : x ∈ H.checkedBy) :
    gfGibbsWeight k hk H β y x = Real.exp (-β * (gfTotalHammingDist k hk x y : ℝ)) := by
  simp [hx]

/-- Outside `H.checkedBy`, `gfGibbsWeight` vanishes. -/
theorem gfGibbsWeight_of_not_mem (k : ℕ) (hk : k ≠ 0) (H : Matrix F V (GaloisField 2 k))
    (β : ℝ) (y : V → GaloisField 2 k) {x : V → GaloisField 2 k} (hx : x ∉ H.checkedBy) :
    gfGibbsWeight k hk H β y x = 0 := by simp [hx]

/-- Product-of-indicators form `(9)` of `gfGibbsWeight` when `H` is supported on `G`. -/
theorem gfGibbsWeight_eq_prod_indicator [Fintype F] (k : ℕ) (hk : k ≠ 0)
    [DecidableEq (GaloisField 2 k)] (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k))
    (hsupp : ∀ i a, H a i ≠ 0 → G.adj i a) (β : ℝ) (y x : V → GaloisField 2 k) :
    gfGibbsWeight k hk H β y x =
      (∏ a : F, if ∑ j ∈ G.vnNeighbors a, H a j * x j = 0 then (1 : ℝ) else 0) *
      Real.exp (-β * ∑ i : V, (gfHammingDist k hk (x i) (y i) : ℝ)) := by
  have hmem : x ∈ H.checkedBy ↔ ∀ a : F, ∑ j ∈ G.vnNeighbors a, H a j * x j = 0 := by
    rw [H.mem_checkedBy_iff, funext_iff]
    simp_rw [Pi.zero_apply, mulVec_apply_eq_vnNeighbors_sum k G H hsupp x]
  by_cases hx : x ∈ H.checkedBy
  · rw [gfGibbsWeight_of_mem k hk H β y hx, gfTotalHammingDist_apply, Nat.cast_sum]
    simp [hmem.mp hx]
  · obtain ⟨a, ha⟩ := not_forall.mp (mt hmem.mpr hx)
    rw [gfGibbsWeight_of_not_mem k hk H β y hx, Finset.prod_eq_zero (Finset.mem_univ a)
      (by simp [ha]), zero_mul]

/-- `gfGibbsWeight` is nonnegative everywhere. -/
theorem gfGibbsWeight_nonneg (k : ℕ) (hk : k ≠ 0) (H : Matrix F V (GaloisField 2 k))
    (β : ℝ) (y x : V → GaloisField 2 k) : 0 ≤ gfGibbsWeight k hk H β y x := by
  rcases Classical.em (x ∈ H.checkedBy) with hx | hx <;> simp [hx, (Real.exp_pos _).le]

/-- `gfGibbsWeight` is strictly positive on every valid codeword. -/
theorem gfGibbsWeight_pos_of_mem (k : ℕ) (hk : k ≠ 0) (H : Matrix F V (GaloisField 2 k))
    (β : ℝ) (y : V → GaloisField 2 k) {x : V → GaloisField 2 k} (hx : x ∈ H.checkedBy) :
    0 < gfGibbsWeight k hk H β y x := by simp [hx, Real.exp_pos]

/-- Partition function `Z` of the `GF(2^k)` Gibbs measure `(9)`. -/
noncomputable def gfPartitionFun [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    (H : Matrix F V (GaloisField 2 k)) (β : ℝ) (y : V → GaloisField 2 k) : ℝ := by
  let _ := Fintype.ofFinite (GaloisField 2 k)
  exact ∑ x : V → GaloisField 2 k, gfGibbsWeight k hk H β y x

/-- Pointwise evaluation of `gfPartitionFun` with any `Fintype (GaloisField 2 k)` instance. -/
theorem gfPartitionFun_apply [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    [inst : Fintype (GaloisField 2 k)] (H : Matrix F V (GaloisField 2 k)) (β : ℝ)
    (y : V → GaloisField 2 k) :
    gfPartitionFun k hk H β y = ∑ x : V → GaloisField 2 k, gfGibbsWeight k hk H β y x :=
  congrArg (fun i : Fintype (GaloisField 2 k) ↦
    ∑ x ∈ @Finset.univ (V → GaloisField 2 k) (@Pi.instFintype V _ _ _ fun _ ↦ i),
      gfGibbsWeight k hk H β y x) (Subsingleton.elim _ inst)

/-- `gfPartitionFun` is strictly positive because `0` is always a valid codeword. -/
theorem gfPartitionFun_pos [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    (H : Matrix F V (GaloisField 2 k)) (β : ℝ) (y : V → GaloisField 2 k) :
    0 < gfPartitionFun k hk H β y := by
  let _ := Fintype.ofFinite (GaloisField 2 k); rw [gfPartitionFun_apply]
  exact Finset.sum_pos' (fun x _ ↦ gfGibbsWeight_nonneg k hk H β y x)
    ⟨0, Finset.mem_univ 0, gfGibbsWeight_pos_of_mem k hk H β y H.checkedBy.zero_mem⟩

/-- `GF(2^k)` Boltzmann/Gibbs probability distribution `(9)`. -/
noncomputable def gfGibbsProb [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    (H : Matrix F V (GaloisField 2 k)) (β : ℝ) (y x : V → GaloisField 2 k) : ℝ :=
  gfGibbsWeight k hk H β y x / gfPartitionFun k hk H β y

/-- Definitional unfolding of `gfGibbsProb`. -/
theorem gfGibbsProb_def [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    (H : Matrix F V (GaloisField 2 k)) (β : ℝ) (y : V → GaloisField 2 k) :
    gfGibbsProb k hk H β y =
      fun x ↦ gfGibbsWeight k hk H β y x / gfPartitionFun k hk H β y := by rfl

/-- Pointwise evaluation of `gfGibbsProb`. -/
@[simp, grind =]
theorem gfGibbsProb_apply [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    (H : Matrix F V (GaloisField 2 k)) (β : ℝ) (y x : V → GaloisField 2 k) :
    gfGibbsProb k hk H β y x =
      gfGibbsWeight k hk H β y x / gfPartitionFun k hk H β y := by rfl

/-- `gfGibbsProb` lies in `[0, 1]`. -/
theorem gfGibbsProb_mem_Icc [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    (H : Matrix F V (GaloisField 2 k)) (β : ℝ) (y x : V → GaloisField 2 k) :
    gfGibbsProb k hk H β y x ∈ Set.Icc 0 1 := by
  let _ := Fintype.ofFinite (GaloisField 2 k); have hpos := gfPartitionFun_pos k hk H β y
  refine ⟨div_nonneg (gfGibbsWeight_nonneg k hk H β y x) hpos.le, ?_⟩
  rw [gfGibbsProb_apply, div_le_one hpos, gfPartitionFun_apply]
  exact Finset.single_le_sum (fun z _ ↦ gfGibbsWeight_nonneg k hk H β y z) (Finset.mem_univ x)

/-- `gfGibbsProb` sums to `1` over `V → GaloisField 2 k`. -/
theorem sum_gfGibbsProb [DecidableEq V] (k : ℕ) (hk : k ≠ 0) [Fintype (GaloisField 2 k)]
    (H : Matrix F V (GaloisField 2 k)) (β : ℝ) (y : V → GaloisField 2 k) :
    ∑ x : V → GaloisField 2 k, gfGibbsProb k hk H β y x = 1 := by
  simp_rw [gfGibbsProb_apply, div_eq_mul_inv, ← Finset.sum_mul, ← gfPartitionFun_apply]
  exact mul_inv_cancel₀ (gfPartitionFun_pos k hk H β y).ne'

/-- On codewords with `β > 0`, maximizing `gfGibbsProb` is equivalent to minimizing total
`GF(2^k)` Hamming distortion `gfTotalHammingDist`. -/
theorem gfGibbsProb_le_iff [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    (H : Matrix F V (GaloisField 2 k)) {β : ℝ} (hβ : 0 < β) (y : V → GaloisField 2 k)
    {x x' : V → GaloisField 2 k} (hx : x ∈ H.checkedBy) (hx' : x' ∈ H.checkedBy) :
    gfGibbsProb k hk H β y x' ≤ gfGibbsProb k hk H β y x ↔
      gfTotalHammingDist k hk x y ≤ gfTotalHammingDist k hk x' y := by
  rw [gfGibbsProb_apply, gfGibbsProb_apply,
    div_le_div_iff_of_pos_right (gfPartitionFun_pos k hk H β y),
    gfGibbsWeight_of_mem k hk H β y hx, gfGibbsWeight_of_mem k hk H β y hx', Real.exp_le_exp,
    mul_le_mul_left_of_neg (neg_lt_zero.mpr hβ), Nat.cast_le]

end GFGibbs

/-! ### 5. `GF(2^k)` Factor Graph and Normalized Max-Sum Equations `(17)-(18)` -/

section GFMaxSum

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Factor graph encoding the `GF(2^k)` CVP optimization problem for Tanner graph `G`,
parity-check matrix `H`, and source vector `y`, with unary costs `d_H(x_i, y_i)` and hard
zero-or-`⊤` parity checks on `G.vnNeighbors a`. -/
noncomputable def gfFactorGraph (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k) :
    DiscreteFactorGraph V F (fun _ ↦ GaloisField 2 k) where
  adj := G.adj
  unary i s := ((gfHammingDist k hk s (y i) : ℕ) : ℝ)
  factor a x := by
    classical
    exact if ∑ j ∈ G.vnNeighbors a, H a j * x j = 0 then (0 : WithTop ℝ) else ⊤
  factor_local a x₁ x₂ hxy := by
    classical
    simp [Finset.sum_congr rfl fun j hj ↦
      congrArg (H a j * ·) (hxy j ((G.mem_vnNeighbors a j).mp hj))]

/-- Incidence in `gfFactorGraph` coincides with `G.adj`. -/
@[simp, grind =]
theorem gfFactorGraph_adj (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k) (i : V) (a : F) :
    (gfFactorGraph k hk G H y).adj i a ↔ G.adj i a := Iff.rfl

/-- Unary cost in `gfFactorGraph` at `(i, s)` is `d_H(s, y_i)`. -/
@[simp, grind =]
theorem gfFactorGraph_unary (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k) (i : V)
    (s : GaloisField 2 k) :
    (gfFactorGraph k hk G H y).unary i s = ((gfHammingDist k hk s (y i) : ℕ) : ℝ) := by rfl

/-- Pointwise evaluation of the parity-check factor in `gfFactorGraph`. -/
theorem gfFactorGraph_factor (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k) (a : F)
    (x : V → GaloisField 2 k) [Decidable (∑ j ∈ G.vnNeighbors a, H a j * x j = 0)] :
    (gfFactorGraph k hk G H y).factor a x =
      if ∑ j ∈ G.vnNeighbors a, H a j * x j = 0 then (0 : WithTop ℝ) else ⊤ := by
  dsimp only [gfFactorGraph]; split_ifs <;> rfl

/-- Energy of `x ∈ H.checkedBy` in `gfFactorGraph` equals `gfTotalHammingDist k hk x y`. -/
theorem gfFactorGraph_energy_of_mem (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (hsupp : ∀ i a, H a i ≠ 0 → G.adj i a)
    (y : V → GaloisField 2 k) {x : V → GaloisField 2 k} (hx : x ∈ H.checkedBy) :
    (gfFactorGraph k hk G H y).energy x = ((gfTotalHammingDist k hk x y : ℕ) : ℝ) := by
  classical
  have hall : ∀ a : F, (gfFactorGraph k hk G H y).factor a x = 0 := fun a ↦ by
    have h0 : ∑ j ∈ G.vnNeighbors a, H a j * x j = 0 := by
      rw [← mulVec_apply_eq_vnNeighbors_sum k G H hsupp x a]
      simpa using congrFun (H.mem_checkedBy_iff.mp hx) a
    rw [gfFactorGraph_factor]; simp [h0]
  rw [DiscreteFactorGraph.energy_def]
  simp only [hall, Finset.sum_const_zero, add_zero, gfFactorGraph_unary, gfTotalHammingDist_apply,
    Nat.cast_sum]
  exact (WithTop.coe_sum Finset.univ (fun i ↦ (gfHammingDist k hk (x i) (y i) : ℝ))).symm

/-- Any non-codeword `x ∉ H.checkedBy` has infinite (`⊤`) energy in `gfFactorGraph`. -/
theorem gfFactorGraph_energy_of_not_mem (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (hsupp : ∀ i a, H a i ≠ 0 → G.adj i a)
    (y : V → GaloisField 2 k) {x : V → GaloisField 2 k} (hx : x ∉ H.checkedBy) :
    (gfFactorGraph k hk G H y).energy x = ⊤ := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : F, ∑ j ∈ G.vnNeighbors a, H a j * x j ≠ 0 := by
    by_contra hall; push Not at hall; apply hx; rw [H.mem_checkedBy_iff]; ext a
    rw [mulVec_apply_eq_vnNeighbors_sum k G H hsupp x a]; exact hall a
  have htop : (gfFactorGraph k hk G H y).factor a x = ⊤ := by rw [gfFactorGraph_factor]; simp [ha]
  rw [DiscreteFactorGraph.energy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    htop, top_add, add_top]

/-- Unconditional tree/forest exactness in `WithTop ℝ`: on any acyclic `gfFactorGraph`, if
`xStar ∈ H.checkedBy` is the unique closest codeword to `y`, then `minSumBelief` strictly prefers
`xStar i` at every variable `i`. -/
theorem gfFactorGraph_minSumBelief_lt_of_unique_isMin (k : ℕ) (hk : k ≠ 0)
    [Fintype (GaloisField 2 k)] (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k))
    (hsupp : ∀ i a, H a i ≠ 0 → G.adj i a) (y : V → GaloisField 2 k)
    (hacyc : (gfFactorGraph k hk G H y).IsAcyclic) {xStar : V → GaloisField 2 k}
    (hxStar : xStar ∈ H.checkedBy)
    (hmin : ∀ x ∈ H.checkedBy, gfTotalHammingDist k hk xStar y ≤ gfTotalHammingDist k hk x y)
    (huniq : ∀ x ∈ H.checkedBy, gfTotalHammingDist k hk x y = gfTotalHammingDist k hk xStar y →
      x = xStar)
    (i : V) {s : GaloisField 2 k} (hs : s ≠ xStar i) :
    (gfFactorGraph k hk G H y).minSumBelief i (xStar i) <
      (gfFactorGraph k hk G H y).minSumBelief i s := by
  refine DiscreteFactorGraph.minSumBelief_lt_of_unique_isMin _ hacyc ?_ ?_ i hs
  · intro x; rw [gfFactorGraph_energy_of_mem k hk G H hsupp y hxStar]
    by_cases hx : x ∈ H.checkedBy
    · rw [gfFactorGraph_energy_of_mem k hk G H hsupp y hx, WithTop.coe_le_coe]
      exact Nat.cast_le.mpr (hmin x hx)
    · rw [gfFactorGraph_energy_of_not_mem k hk G H hsupp y hx]; exact le_top
  · intro x heq; by_cases hx : x ∈ H.checkedBy
    · rw [gfFactorGraph_energy_of_mem k hk G H hsupp y hx,
        gfFactorGraph_energy_of_mem k hk G H hsupp y hxStar, WithTop.coe_inj] at heq
      exact huniq x hx (Nat.cast_injective heq)
    · rw [gfFactorGraph_energy_of_not_mem k hk G H hsupp y hx,
        gfFactorGraph_energy_of_mem k hk G H hsupp y hxStar] at heq; nomatch heq

/-- Feasible neighbor assignments on `(G.vnNeighbors a).erase i` matching `x_i = s` at check
node `a`: `{ z | H_{ai} s + ∑_{j ∈ ∂a \ i} H_{aj} z_j = 0 }`. -/
noncomputable def gfCheckFiber [DecidableEq V] (k : ℕ) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (a : F) (i : V) (s : GaloisField 2 k) :
    Finset (((G.vnNeighbors a).erase i) → GaloisField 2 k) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 k)
  exact Finset.univ.filter fun z ↦
    H a i * s + ∑ j : ((G.vnNeighbors a).erase i), H a j.1 * z j = 0

/-- Membership characterization of `gfCheckFiber`. -/
@[simp, grind =]
theorem mem_gfCheckFiber_iff [DecidableEq V] (k : ℕ) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (a : F) (i : V) (s : GaloisField 2 k)
    (z : ((G.vnNeighbors a).erase i) → GaloisField 2 k) :
    z ∈ gfCheckFiber k G H a i s ↔
      H a i * s + ∑ j : ((G.vnNeighbors a).erase i), H a j.1 * z j = 0 := by
  classical
  simp only [gfCheckFiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Non-degeneracy condition ensuring every check `a` adjacent to `i` admits a feasible
extension for every value `s : GaloisField 2 k`: either `H_{ai} = 0` or `a` has another nonzero
variable neighbor `j ≠ i`. -/
def HasFeasibleCheckExtensions (k : ℕ) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) : Prop :=
  ∀ i : V, ∀ a : F, G.adj i a → H a i = 0 ∨ ∃ j ∈ G.vnNeighbors a, j ≠ i ∧ H a j ≠ 0

/-- Definitional unfolding of `HasFeasibleCheckExtensions`. -/
theorem hasFeasibleCheckExtensions_def (k : ℕ) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) :
    HasFeasibleCheckExtensions k G H ↔ ∀ i : V, ∀ a : F, G.adj i a →
      H a i = 0 ∨ ∃ j ∈ G.vnNeighbors a, j ≠ i ∧ H a j ≠ 0 := Iff.rfl

/-- Under `HasFeasibleCheckExtensions`, `gfCheckFiber k G H a i s` is nonempty for every adjacent
pair `G.adj i a` and every state `s`. -/
theorem gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions [DecidableEq V] (k : ℕ)
    {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hfeas : HasFeasibleCheckExtensions k G H) {i : V} {a : F} (hadj : G.adj i a)
    (s : GaloisField 2 k) : (gfCheckFiber k G H a i s).Nonempty := by
  classical
  rcases hfeas i a hadj with h0 | ⟨j₀, hj₀mem, hj₀ne, hHj₀⟩
  · exact ⟨fun _ ↦ 0, (mem_gfCheckFiber_iff k G H a i s _).mpr (by simp [h0])⟩
  · let j₀' : ↥((G.vnNeighbors a).erase i) := ⟨j₀, Finset.mem_erase.mpr ⟨hj₀ne, hj₀mem⟩⟩
    refine ⟨fun j ↦ if j = j₀' then (H a j₀)⁻¹ * (H a i * s) else 0,
      (mem_gfCheckFiber_iff k G H a i s _).mpr ?_⟩
    rw [Finset.sum_eq_single j₀' (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, j₀']; rw [← mul_assoc, mul_inv_cancel₀ hHj₀, one_mul,
      CharTwo.add_self_eq_zero]

/-- Any parity-check matrix `H` whose Tanner graph `TannerGraph.ofMatrix H` has check degrees
at least `2` satisfies `HasFeasibleCheckExtensions`. -/
theorem hasFeasibleCheckExtensions_ofMatrix_of_two_le_checkDegree (k : ℕ)
    [DecidableEq (GaloisField 2 k)] (H : Matrix F V (GaloisField 2 k))
    (hdeg : ∀ a : F, 2 ≤ (TannerGraph.ofMatrix H).checkDegree a) :
    HasFeasibleCheckExtensions k (TannerGraph.ofMatrix H) H := by
  classical
  intro i a hadj; right
  have himem := ((TannerGraph.ofMatrix H).mem_vnNeighbors a i).mpr hadj
  have hcard : 2 ≤ ((TannerGraph.ofMatrix H).vnNeighbors a).card := by
    simpa [TannerGraph.checkDegree_def] using hdeg a
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem himem]; omega :
    0 < (((TannerGraph.ofMatrix H).vnNeighbors a).erase i).card)
  rw [Finset.mem_erase] at hj
  exact ⟨j, hj.2, hj.1,
    (TannerGraph.ofMatrix_adj H j a).mp (((TannerGraph.ofMatrix H).mem_vnNeighbors a j).mp hj.2)⟩

/-- Normalizing constant `C_{i→a}` ensuring `max_{x_i} h_{i→a}(x_i) = 0`. -/
noncomputable def gfVarNormConst (k : ℕ) (hk : k ≠ 0) [DecidableEq F] (G : TannerGraph V F)
    (y : V → GaloisField 2 k) (u : F → V → GaloisField 2 k → ℝ) (i : V) (a : F) : ℝ := by
  let _ := Fintype.ofFinite (GaloisField 2 k)
  exact Finset.univ.sup' Finset.univ_nonempty fun s : GaloisField 2 k ↦
    (∑ b ∈ (G.checkNeighbors i).erase a, u b i s) - (gfHammingDist k hk s (y i) : ℝ)

/-- Pointwise evaluation of `gfVarNormConst` with any `Fintype (GaloisField 2 k)` instance. -/
theorem gfVarNormConst_apply (k : ℕ) (hk : k ≠ 0) [DecidableEq F]
    [inst : Fintype (GaloisField 2 k)] (G : TannerGraph V F) (y : V → GaloisField 2 k)
    (u : F → V → GaloisField 2 k → ℝ) (i : V) (a : F) :
    gfVarNormConst k hk G y u i a = Finset.univ.sup' Finset.univ_nonempty fun s ↦
      (∑ b ∈ (G.checkNeighbors i).erase a, u b i s) - (gfHammingDist k hk s (y i) : ℝ) :=
  congrArg (fun i' : Fintype (GaloisField 2 k) ↦ by
    let _ := i'; exact Finset.univ.sup' Finset.univ_nonempty fun s ↦
      (∑ b ∈ (G.checkNeighbors i).erase a, u b i s) - (gfHammingDist k hk s (y i) : ℝ))
    (Subsingleton.elim _ inst)

/-- Normalizing constant `\hat{C}_{a→i}` ensuring `max_{x_i} u_{a→i}(x_i) = 0`. -/
noncomputable def gfFactorNormConst [DecidableEq V] (k : ℕ) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (h : V → F → GaloisField 2 k → ℝ) (a : F) (i : V) :
    ℝ := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 k)
  exact Finset.univ.sup' Finset.univ_nonempty fun s : GaloisField 2 k ↦
    if hne : (gfCheckFiber k G H a i s).Nonempty then
      (gfCheckFiber k G H a i s).sup' hne fun z ↦
        ∑ j : ↥((G.vnNeighbors a).erase i), h j.1 a (z j)
    else 0

/-- Evaluation of `gfFactorNormConst` on adjacent edges under `HasFeasibleCheckExtensions`. -/
theorem gfFactorNormConst_eq_of_feasible [DecidableEq V] (k : ℕ)
    [inst : Fintype (GaloisField 2 k)] {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hfeas : HasFeasibleCheckExtensions k G H) (h : V → F → GaloisField 2 k → ℝ) {a : F}
    {i : V} (hadj : G.adj i a) :
    gfFactorNormConst k G H h a i = Finset.univ.sup' Finset.univ_nonempty fun s ↦
      (gfCheckFiber k G H a i s).sup'
        (gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s)
        fun z ↦ ∑ j : ↥((G.vnNeighbors a).erase i), h j.1 a (z j) := by
  dsimp only [gfFactorNormConst]
  rw [congrArg (fun i' : Fintype (GaloisField 2 k) ↦
    @Finset.univ _ i' |>.sup' (@Finset.univ_nonempty _ i' _) fun s ↦
      if hne : (gfCheckFiber k G H a i s).Nonempty then
        (gfCheckFiber k G H a i s).sup' hne fun z ↦
          ∑ j : ↥((G.vnNeighbors a).erase i), h j.1 a (z j)
      else 0) (Subsingleton.elim _ inst)]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun s ↦ ?_)
  simp [gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s]

/-- Normalized variable-to-factor Max-Sum update `(18)`. -/
noncomputable def gfMSVarStep (k : ℕ) (hk : k ≠ 0) [DecidableEq F] (G : TannerGraph V F)
    (y : V → GaloisField 2 k) (u : F → V → GaloisField 2 k → ℝ) (i : V) (a : F)
    (s : GaloisField 2 k) : ℝ :=
  (∑ b ∈ (G.checkNeighbors i).erase a, u b i s) - (gfHammingDist k hk s (y i) : ℝ) -
    gfVarNormConst k hk G y u i a

/-- Pointwise evaluation of `gfMSVarStep`. -/
@[simp, grind =]
theorem gfMSVarStep_apply (k : ℕ) (hk : k ≠ 0) [DecidableEq F] (G : TannerGraph V F)
    (y : V → GaloisField 2 k) (u : F → V → GaloisField 2 k → ℝ) (i : V) (a : F)
    (s : GaloisField 2 k) : gfMSVarStep k hk G y u i a s =
    (∑ b ∈ (G.checkNeighbors i).erase a, u b i s) - (gfHammingDist k hk s (y i) : ℝ) -
      gfVarNormConst k hk G y u i a := by rfl

/-- Normalized factor-to-variable Max-Sum update `(17)`. -/
noncomputable def gfMSFactorStep [DecidableEq V] (k : ℕ) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (h : V → F → GaloisField 2 k → ℝ) (a : F) (i : V)
    (s : GaloisField 2 k) : ℝ := by
  classical
  exact (if hne : (gfCheckFiber k G H a i s).Nonempty then
      (gfCheckFiber k G H a i s).sup' hne fun z ↦
        ∑ j : ↥((G.vnNeighbors a).erase i), h j.1 a (z j)
    else 0) - gfFactorNormConst k G H h a i

/-- Evaluation of `gfMSFactorStep` on adjacent edges under `HasFeasibleCheckExtensions`. -/
theorem gfMSFactorStep_eq_of_feasible [DecidableEq V] (k : ℕ)
    {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hfeas : HasFeasibleCheckExtensions k G H) (h : V → F → GaloisField 2 k → ℝ) {a : F}
    {i : V} (hadj : G.adj i a) (s : GaloisField 2 k) :
    gfMSFactorStep k G H h a i s =
      (gfCheckFiber k G H a i s).sup'
        (gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s)
        (fun z ↦ ∑ j : ↥((G.vnNeighbors a).erase i), h j.1 a (z j)) -
        gfFactorNormConst k G H h a i := by
  dsimp only [gfMSFactorStep]
  simp only [gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s, ↓reduceDIte]

private lemma sup'_sub_const {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) (c : ℝ) :
    S.sup' hS (fun x ↦ f x - c) = S.sup' hS f - c := by
  refine le_antisymm (Finset.sup'_le hS _ fun x hx ↦ sub_le_sub_right (Finset.le_sup' f hx) c) ?_
  obtain ⟨x₀, hx₀, heq⟩ := Finset.exists_mem_eq_sup' hS f
  exact heq ▸ Finset.le_sup' (fun x ↦ f x - c) hx₀

private lemma sup'_sub_sup'_eq_zero {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    S.sup' hS (fun x ↦ f x - S.sup' hS f) = 0 := by rw [sup'_sub_const, sub_self]

private lemma inf'_const_sub {α : Type*} (S : Finset α) (hS : S.Nonempty) (c : ℝ) (f : α → ℝ) :
    S.inf' hS (fun x ↦ c - f x) = c - S.sup' hS f := by
  refine le_antisymm ?_ (Finset.le_inf' hS _ fun x hx ↦ sub_le_sub_left (Finset.le_sup' f hx) c)
  obtain ⟨x₀, hx₀, heq⟩ := Finset.exists_mem_eq_sup' hS f
  exact heq ▸ Finset.inf'_le (fun x ↦ c - f x) hx₀

private lemma sup'_eq_zero_iff_le_zero_and_exists_eq_zero {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = 0 ↔ (∀ s, f s ≤ 0) ∧ ∃ s, f s = 0 := by
  refine ⟨fun h ↦ ⟨fun s ↦ h ▸ Finset.le_sup' f (Finset.mem_univ s), ?_⟩, fun ⟨hle, s₀, hs₀⟩ ↦
    le_antisymm (Finset.sup'_le _ _ fun s _ ↦ hle s) (hs₀ ▸ Finset.le_sup' f (Finset.mem_univ s₀))⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨s, (h.symm.trans hs).symm⟩

/-- Shifted `GF(2^k)` Max-Sum fixed-point equations `(17)-(18)` with arbitrary `x_i`-independent
additive constants `C_{i→a}` and `\hat{C}_{a→i}`. -/
def IsGFShiftedMSFixedPoint [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k)
    (h : V → F → GaloisField 2 k → ℝ) (u : F → V → GaloisField 2 k → ℝ) : Prop :=
  (∃ C : V → F → ℝ, ∀ i a, G.adj i a → ∀ s : GaloisField 2 k,
    h i a s = (∑ b ∈ (G.checkNeighbors i).erase a, u b i s) -
      (gfHammingDist k hk s (y i) : ℝ) - C i a) ∧
  (∃ C_hat : F → V → ℝ, ∀ a i, G.adj i a → ∀ s : GaloisField 2 k,
    ∀ hne : (gfCheckFiber k G H a i s).Nonempty,
      u a i s = (gfCheckFiber k G H a i s).sup' hne
        (fun z ↦ ∑ j : ((G.vnNeighbors a).erase i), h j.1 a (z j)) - C_hat a i)

/-- Definitional unfolding of `IsGFShiftedMSFixedPoint`. -/
theorem isGFShiftedMSFixedPoint_def [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k)
    (h : V → F → GaloisField 2 k → ℝ) (u : F → V → GaloisField 2 k → ℝ) :
    IsGFShiftedMSFixedPoint k hk G H y h u ↔
      (∃ C : V → F → ℝ, ∀ i a, G.adj i a → ∀ s : GaloisField 2 k,
        h i a s = (∑ b ∈ (G.checkNeighbors i).erase a, u b i s) -
          (gfHammingDist k hk s (y i) : ℝ) - C i a) ∧
      (∃ C_hat : F → V → ℝ, ∀ a i, G.adj i a → ∀ s : GaloisField 2 k,
        ∀ hne : (gfCheckFiber k G H a i s).Nonempty,
          u a i s = (gfCheckFiber k G H a i s).sup' hne
            (fun z ↦ ∑ j : ((G.vnNeighbors a).erase i), h j.1 a (z j)) - C_hat a i) := Iff.rfl

/-- Normalized `GF(2^k)` Max-Sum fixed-point equations `(17)-(18)` requiring additionally that
all edge messages are normalized to have maximum `0` (`∀ s, m s ≤ 0` and `∃ s, m s = 0`). -/
def IsGFNormalizedMSFixedPoint [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k)
    (h : V → F → GaloisField 2 k → ℝ) (u : F → V → GaloisField 2 k → ℝ) : Prop :=
  IsGFShiftedMSFixedPoint k hk G H y h u ∧
  (∀ i a, G.adj i a → (∀ s, h i a s ≤ 0) ∧ ∃ s, h i a s = 0) ∧
  (∀ a i, G.adj i a → (∀ s, u a i s ≤ 0) ∧ ∃ s, u a i s = 0)

/-- Definitional unfolding of `IsGFNormalizedMSFixedPoint`. -/
theorem isGFNormalizedMSFixedPoint_def [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k)
    (h : V → F → GaloisField 2 k → ℝ) (u : F → V → GaloisField 2 k → ℝ) :
    IsGFNormalizedMSFixedPoint k hk G H y h u ↔
      IsGFShiftedMSFixedPoint k hk G H y h u ∧
      (∀ i a, G.adj i a → (∀ s, h i a s ≤ 0) ∧ ∃ s, h i a s = 0) ∧
      (∀ a i, G.adj i a → (∀ s, u a i s ≤ 0) ∧ ∃ s, u a i s = 0) := Iff.rfl

/-- A pair `(h, u)` is a normalized `GF(2^k)` Max-Sum fixed point iff it satisfies the normalized
update operators `gfMSVarStep` and `gfMSFactorStep` under `HasFeasibleCheckExtensions`. -/
theorem isGFNormalizedMSFixedPoint_iff_step [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hfeas : HasFeasibleCheckExtensions k G H) (y : V → GaloisField 2 k)
    (h : V → F → GaloisField 2 k → ℝ) (u : F → V → GaloisField 2 k → ℝ) :
    IsGFNormalizedMSFixedPoint k hk G H y h u ↔
      (∀ i a, G.adj i a → ∀ s, h i a s = gfMSVarStep k hk G y u i a s) ∧
      (∀ a i, G.adj i a → ∀ s, u a i s = gfMSFactorStep k G H h a i s) := by
  let _ := Fintype.ofFinite (GaloisField 2 k)
  constructor
  · rintro ⟨⟨⟨C, hC⟩, ⟨C_hat, hCh⟩⟩, hsupH, hsupU⟩
    refine ⟨fun i a hadj s ↦ ?_, fun a i hadj s ↦ ?_⟩
    · have h0 := (sup'_eq_zero_iff_le_zero_and_exists_eq_zero (h i a)).mpr (hsupH i a hadj)
      have hfn : h i a = fun t ↦ (∑ b ∈ (G.checkNeighbors i).erase a, u b i t) -
          (gfHammingDist k hk t (y i) : ℝ) - C i a := funext (hC i a hadj)
      rw [hfn, sup'_sub_const, ← gfVarNormConst_apply] at h0
      rw [gfMSVarStep_apply, hC i a hadj s]; linarith
    · have h0 := (sup'_eq_zero_iff_le_zero_and_exists_eq_zero (u a i)).mpr (hsupU a i hadj)
      have hfn : u a i = fun t ↦ (gfCheckFiber k G H a i t).sup'
          (gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj t)
          (fun z ↦ ∑ j : ↥((G.vnNeighbors a).erase i), h j.1 a (z j)) - C_hat a i :=
        funext fun t ↦ hCh a i hadj t _
      rw [hfn, sup'_sub_const, ← gfFactorNormConst_eq_of_feasible k hfeas h hadj] at h0
      rw [gfMSFactorStep_eq_of_feasible k hfeas h hadj s,
        hCh a i hadj s (gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s)]
      linarith
  · rintro ⟨hh, hu⟩
    refine ⟨⟨⟨gfVarNormConst k hk G y u, hh⟩,
      ⟨gfFactorNormConst k G H h, fun a i hadj s _ ↦ ?_⟩⟩, fun i a hadj ↦ ?_, fun a i hadj ↦ ?_⟩
    · rw [hu a i hadj s, gfMSFactorStep_eq_of_feasible k hfeas h hadj s]
    · rw [show h i a = gfMSVarStep k hk G y u i a from funext (hh i a hadj),
        ← sup'_eq_zero_iff_le_zero_and_exists_eq_zero]
      simp_rw [gfMSVarStep_apply]; rw [sup'_sub_const, gfVarNormConst_apply, sub_self]
    · rw [show u a i = gfMSFactorStep k G H h a i from funext (hu a i hadj),
        ← sup'_eq_zero_iff_le_zero_and_exists_eq_zero]
      simp_rw [gfMSFactorStep_eq_of_feasible k hfeas h hadj]
      rw [sup'_sub_const, gfFactorNormConst_eq_of_feasible k hfeas h hadj, sub_self]

/-- `GF(2^k)` Max-Sum belief `h_i(x_i) = ∑_{a ∈ ∂i} u_{a→i}(x_i) - d_H(x_i, y_i)` at `(i, s)`. -/
noncomputable def gfMSBelief (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (y : V → GaloisField 2 k) (u : F → V → GaloisField 2 k → ℝ)
    (i : V) (s : GaloisField 2 k) : ℝ :=
  (∑ a ∈ G.checkNeighbors i, u a i s) - (gfHammingDist k hk s (y i) : ℝ)

/-- Definitional unfolding of `gfMSBelief`. -/
theorem gfMSBelief_def (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (y : V → GaloisField 2 k) (u : F → V → GaloisField 2 k → ℝ) : gfMSBelief k hk G y u =
    fun i s ↦ (∑ a ∈ G.checkNeighbors i, u a i s) - (gfHammingDist k hk s (y i) : ℝ) := by rfl

/-- Pointwise evaluation of `gfMSBelief`. -/
@[simp, grind =]
theorem gfMSBelief_apply (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (y : V → GaloisField 2 k) (u : F → V → GaloisField 2 k → ℝ) (i : V)
    (s : GaloisField 2 k) : gfMSBelief k hk G y u i s =
    (∑ a ∈ G.checkNeighbors i, u a i s) - (gfHammingDist k hk s (y i) : ℝ) := by rfl

private lemma withTop_inf'_ite_zero_top_add {β : Type*} (S : Finset β) (hS : S.Nonempty)
    (P : β → Prop) [DecidablePred P] (hP : (S.filter P).Nonempty) (f : β → ℝ) :
    S.inf' hS (fun x ↦ (if P x then (0 : WithTop ℝ) else ⊤) + (f x : WithTop ℝ)) =
      (((S.filter P).inf' hP f : ℝ) : WithTop ℝ) := by
  refine le_antisymm ?_ (Finset.le_inf' hS _ fun x hx ↦ ?_)
  · obtain ⟨x₀, hx₀, heq⟩ := Finset.exists_mem_eq_inf' hP f
    have hx₀m := Finset.mem_filter.mp hx₀
    exact (Finset.inf'_le _ hx₀m.1).trans_eq (by simp only [hx₀m.2, ↓reduceIte, zero_add, heq])
  · by_cases hxP : P x
    · simp only [hxP, ↓reduceIte, zero_add, WithTop.coe_le_coe]
      exact Finset.inf'_le f (Finset.mem_filter.mpr ⟨hx, hxP⟩)
    · simp [hxP]

private def fgAdjEraseEquiv [DecidableEq V] (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k) (a : F) (i : V) :
    {j : V // (gfFactorGraph k hk G H y).adj j a ∧ j ≠ i} ≃ ↥((G.vnNeighbors a).erase i) :=
  Equiv.subtypeEquivRight fun j ↦ by simp [G.mem_vnNeighbors, and_comm]

private def fgAdjPiEquiv [DecidableEq V] (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k) (a : F) (i : V) :
    ({j : V // (gfFactorGraph k hk G H y).adj j a ∧ j ≠ i} → GaloisField 2 k) ≃
      (↥((G.vnNeighbors a).erase i) → GaloisField 2 k) :=
  Equiv.piCongrLeft' (fun _ ↦ GaloisField 2 k) (fgAdjEraseEquiv k hk G H y a i)

private lemma fgAdjPiEquiv_symm_apply [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k)
    (a : F) (i : V) (z : ↥((G.vnNeighbors a).erase i) → GaloisField 2 k)
    (j : {j : V // (gfFactorGraph k hk G H y).adj j a ∧ j ≠ i}) :
    (fgAdjPiEquiv k hk G H y a i).symm z j = z (fgAdjEraseEquiv k hk G H y a i j) := rfl

private lemma inf'_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [LinearOrder γ] (e : α ≃ β) (f : β → γ) :
    Finset.univ.inf' Finset.univ_nonempty (fun x : α ↦ f (e x)) =
      Finset.univ.inf' Finset.univ_nonempty f :=
  le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun y _ ↦
      (Finset.inf'_le (fun x : α ↦ f (e x)) (Finset.mem_univ (e.symm y))).trans_eq (by simp))
    (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ Finset.inf'_le f (Finset.mem_univ (e x)))

private noncomputable def subtreeVertsCard (k : ℕ)
    (FG : DiscreteFactorGraph V F (fun _ ↦ GaloisField 2 k)) (u v : V ⊕ F) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : V ⊕ F ↦ w ∈ subtreeVerts FG.bipartiteGraph u v).card

private lemma subtreeVertsCard_lt_of_adj (k : ℕ)
    {FG : DiscreteFactorGraph V F (fun _ ↦ GaloisField 2 k)} (hacyc : FG.IsAcyclic)
    {u v w : V ⊕ F} (huv : FG.bipartiteGraph.Adj u v) (hvw : FG.bipartiteGraph.Adj v w)
    (hwu : w ≠ u) : subtreeVertsCard k FG v w < subtreeVertsCard k FG u v := by
  classical
  have hss : Finset.univ.filter (fun z : V ⊕ F ↦ z ∈ subtreeVerts FG.bipartiteGraph v w) ⊆
      Finset.univ.filter (fun z : V ⊕ F ↦ z ∈ subtreeVerts FG.bipartiteGraph u v) := by
    intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [subtreeVerts_eq_insert_biUnion hacyc huv]; refine Set.mem_insert_of_mem _ ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]; exact ⟨w, ⟨hvw, hwu⟩, hz⟩
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hss).mpr ⟨v, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact mem_subtreeVerts_self _ _ _
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact notMem_subtreeVerts_left hacyc hvw

private lemma gfFactorGraph_extendAdjConfig_sum [DecidableEq V]
    (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k))
    (y : V → GaloisField 2 k) {i : V} {a : F} (hadj : G.adj i a) (s : GaloisField 2 k)
    (z : ↥((G.vnNeighbors a).erase i) → GaloisField 2 k) :
    ∑ j ∈ G.vnNeighbors a, H a j * (gfFactorGraph k hk G H y).extendAdjConfig i s a
        ((fgAdjPiEquiv k hk G H y a i).symm z) j =
      H a i * s + ∑ j : ↥((G.vnNeighbors a).erase i), H a j.1 * z j := by
  rw [← Finset.add_sum_erase (G.vnNeighbors a) _ ((G.mem_vnNeighbors a i).mpr hadj),
    DiscreteFactorGraph.extendAdjConfig_self, ← Finset.sum_coe_sort ((G.vnNeighbors a).erase i)]
  refine congrArg (H a i * s + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj := Finset.mem_erase.mp j.2
  rw [DiscreteFactorGraph.extendAdjConfig_of_adj_ne _ i s a _
    ((gfFactorGraph_adj k hk G H y j.1 a).mpr ((G.mem_vnNeighbors a j.1).mp hj.2)) hj.1,
    fgAdjPiEquiv_symm_apply]; rfl

private lemma gfFactorGraph_msgs_ne_top (k : ℕ) (hk : k ≠ 0) [Fintype (GaloisField 2 k)]
    {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hfeas : HasFeasibleCheckExtensions k G H) (y : V → GaloisField 2 k)
    (hacyc : (gfFactorGraph k hk G H y).IsAcyclic) :
    (∀ i a, G.adj i a → ∀ s : GaloisField 2 k,
      (gfFactorGraph k hk G H y).varToFactorMsg i a s ≠ ⊤) ∧
    (∀ a i, G.adj i a → ∀ s : GaloisField 2 k,
      (gfFactorGraph k hk G H y).factorToVarMsg a i s ≠ ⊤) := by
  classical
  suffices hN : ∀ N : ℕ,
      (∀ i a, G.adj i a → subtreeVertsCard k (gfFactorGraph k hk G H y) (.inr a) (.inl i) ≤ N →
        ∀ s : GaloisField 2 k, (gfFactorGraph k hk G H y).varToFactorMsg i a s ≠ ⊤) ∧
      (∀ a i, G.adj i a → subtreeVertsCard k (gfFactorGraph k hk G H y) (.inl i) (.inr a) ≤ N →
        ∀ s : GaloisField 2 k, (gfFactorGraph k hk G H y).factorToVarMsg a i s ≠ ⊤) from
    ⟨fun i a hadj s ↦ (hN _).1 i a hadj le_rfl s, fun a i hadj s ↦ (hN _).2 a i hadj le_rfl s⟩
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    refine ⟨fun i a hadj hcard s htop ↦ ?_, fun a i hadj hcard s htop ↦ ?_⟩
    · rw [(gfFactorGraph k hk G H y).varToFactorMsg_eq hacyc hadj s, WithTop.add_eq_top] at htop
      rcases htop with h1 | h2
      · rw [gfFactorGraph_unary] at h1; exact WithTop.coe_ne_top h1
      · rw [WithTop.sum_eq_top] at h2; obtain ⟨b, hb, hbtop⟩ := h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, gfFactorGraph_adj] at hb
        have hlt := subtreeVertsCard_lt_of_adj k hacyc
          ((DiscreteFactorGraph.bipartiteGraph_adj_inr_inl _ a i).mpr hadj)
          ((DiscreteFactorGraph.bipartiteGraph_adj_inl_inr _ i b).mpr hb.1)
          (fun h ↦ hb.2 (Sum.inr.inj h))
        exact (ih (N - 1) (by omega)).2 b i hb.1 (by omega) s hbtop
    · rw [(gfFactorGraph k hk G H y).factorToVarMsg_eq hacyc hadj s] at htop
      obtain ⟨z₀, hz₀⟩ := gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s
      let y₀ := (fgAdjPiEquiv k hk G H y a i).symm z₀
      have hle := Finset.inf'_le (fun z ↦
        (gfFactorGraph k hk G H y).factor a ((gfFactorGraph k hk G H y).extendAdjConfig i s a z) +
        ∑ j : {j : V // (gfFactorGraph k hk G H y).adj j a ∧ j ≠ i},
          (gfFactorGraph k hk G H y).varToFactorMsg j.1 a (z j)) (Finset.mem_univ y₀)
      have hfac0 : (gfFactorGraph k hk G H y).factor a
          ((gfFactorGraph k hk G H y).extendAdjConfig i s a y₀) = 0 := by
        rw [gfFactorGraph_factor, gfFactorGraph_extendAdjConfig_sum k hk G H y hadj s z₀]
        simp only [(mem_gfCheckFiber_iff k G H a i s z₀).mp hz₀, ↓reduceIte]
      rw [htop, hfac0, zero_add, top_le_iff, WithTop.sum_eq_top] at hle
      obtain ⟨j, -, hjtop⟩ := hle
      have hGj : G.adj j.1 a := (gfFactorGraph_adj k hk G H y j.1 a).mp j.2.1
      have hlt := subtreeVertsCard_lt_of_adj k hacyc
        ((DiscreteFactorGraph.bipartiteGraph_adj_inl_inr _ i a).mpr hadj)
        ((DiscreteFactorGraph.bipartiteGraph_adj_inr_inl _ a j.1).mpr hGj)
        (fun h ↦ j.2.2 (Sum.inl.inj h))
      exact (ih (N - 1) (by omega)).1 j.1 a hGj (by omega) (y₀ j) hjtop

private lemma gfFactorGraph_factorToVarMsg_eq_sub_sup' [DecidableEq V] (k : ℕ) (hk : k ≠ 0)
    [Fintype (GaloisField 2 k)] {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hfeas : HasFeasibleCheckExtensions k G H) (y : V → GaloisField 2 k)
    (hacyc : (gfFactorGraph k hk G H y).IsAcyclic) {a : F} {i : V} (hadj : G.adj i a)
    (s : GaloisField 2 k) (K : {j : V // G.adj j a ∧ j ≠ i} → ℝ)
    (f : V → F → GaloisField 2 k → ℝ)
    (hf : ∀ j : {j : V // G.adj j a ∧ j ≠ i}, ∀ t : GaloisField 2 k,
      (gfFactorGraph k hk G H y).varToFactorMsg j.1 a t = ((K j - f j.1 a t : ℝ) : WithTop ℝ)) :
    (gfFactorGraph k hk G H y).factorToVarMsg a i s =
      (((∑ j : {j : V // G.adj j a ∧ j ≠ i}, K j) -
        (gfCheckFiber k G H a i s).sup'
          (gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s)
          (fun z ↦ ∑ j : ↥((G.vnNeighbors a).erase i), f j.1 a (z j)) : ℝ) :
        WithTop ℝ) := by
  classical
  let eAdj : {j : V // (gfFactorGraph k hk G H y).adj j a ∧ j ≠ i} ≃
      {j : V // G.adj j a ∧ j ≠ i} := Equiv.subtypeEquivRight fun _ ↦ by simp
  have hfilt : Finset.univ.filter (fun z : ↥((G.vnNeighbors a).erase i) → GaloisField 2 k ↦
      H a i * s + ∑ j : ↥((G.vnNeighbors a).erase i), H a j.1 * z j = 0) =
      gfCheckFiber k G H a i s := by
    ext z; rw [Finset.mem_filter, mem_gfCheckFiber_iff]; exact and_iff_right (Finset.mem_univ z)
  rw [(gfFactorGraph k hk G H y).factorToVarMsg_eq hacyc hadj s,
    ← inf'_comp_equiv (fgAdjPiEquiv k hk G H y a i).symm]
  conv_rhs => arg 1; rw [← inf'_const_sub]; simp only [← hfilt]
  rw [← withTop_inf'_ite_zero_top_add Finset.univ Finset.univ_nonempty _
    (hfilt.symm ▸ gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s)]
  refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun z ↦ ?_)
  rw [gfFactorGraph_factor, gfFactorGraph_extendAdjConfig_sum k hk G H y hadj s z]; congr 1
  rw [Fintype.sum_equiv eAdj _ (fun j ↦ ((K j - f j.1 a
      (z (fgAdjEraseEquiv k hk G H y a i (eAdj.symm j))) : ℝ) : WithTop ℝ))
    (fun j ↦ by rw [fgAdjPiEquiv_symm_apply, Equiv.symm_apply_apply]; exact hf (eAdj j) _)]
  rw [← WithTop.coe_sum, WithTop.coe_inj, Finset.sum_sub_distrib]; congr 1
  exact Fintype.sum_equiv (eAdj.symm.trans (fgAdjEraseEquiv k hk G H y a i)) _ _ fun _ ↦ rfl

private lemma gfFactorGraph_varToFactorMsg_eq_sub [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    [Fintype (GaloisField 2 k)] (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k))
    (y : V → GaloisField 2 k) (hacyc : (gfFactorGraph k hk G H y).IsAcyclic) {i : V} {a : F}
    (hadj : G.adj i a) (s : GaloisField 2 k) (K : ↥((G.checkNeighbors i).erase a) → ℝ)
    (u : F → V → GaloisField 2 k → ℝ)
    (hu : ∀ b : ↥((G.checkNeighbors i).erase a), ∀ t : GaloisField 2 k,
      (gfFactorGraph k hk G H y).factorToVarMsg b.1 i t = ((K b - u b.1 i t : ℝ) : WithTop ℝ)) :
    (gfFactorGraph k hk G H y).varToFactorMsg i a s =
      (((∑ b : ↥((G.checkNeighbors i).erase a), K b) -
        ((∑ b ∈ (G.checkNeighbors i).erase a, u b i s) -
          (gfHammingDist k hk s (y i) : ℝ)) : ℝ) : WithTop ℝ) := by
  classical
  rw [(gfFactorGraph k hk G H y).varToFactorMsg_eq hacyc hadj s, gfFactorGraph_unary,
    show Finset.univ.filter (fun b : F ↦ (gfFactorGraph k hk G H y).adj i b ∧ b ≠ a) =
      (G.checkNeighbors i).erase a from by ext b; simp [G.mem_checkNeighbors, and_comm],
    ← Finset.sum_coe_sort ((G.checkNeighbors i).erase a),
    Finset.sum_congr rfl (fun b _ ↦ hu b s), ← WithTop.coe_sum, ← WithTop.coe_add,
    WithTop.coe_inj, Finset.sum_sub_distrib,
    Finset.sum_coe_sort ((G.checkNeighbors i).erase a) (fun b ↦ u b i s)]; ring

/-- Canonical normalized variable-to-factor Max-Sum messages `(18)` induced by `gfFactorGraph`. -/
noncomputable def gfTreeVarToFactorMsg (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k) (i : V) (a : F)
    (s : GaloisField 2 k) : ℝ := by
  let _ := Fintype.ofFinite (GaloisField 2 k)
  let raw : GaloisField 2 k → ℝ :=
    fun t ↦ -((gfFactorGraph k hk G H y).varToFactorMsg i a t).untopD 0
  exact raw s - Finset.univ.sup' Finset.univ_nonempty raw

/-- Pointwise evaluation of `gfTreeVarToFactorMsg` for any `Fintype (GaloisField 2 k)`. -/
theorem gfTreeVarToFactorMsg_apply (k : ℕ) (hk : k ≠ 0) [inst : Fintype (GaloisField 2 k)]
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k)
    (i : V) (a : F) (s : GaloisField 2 k) :
    gfTreeVarToFactorMsg k hk G H y i a s =
      -((gfFactorGraph k hk G H y).varToFactorMsg i a s).untopD 0 -
        Finset.univ.sup' Finset.univ_nonempty
          (fun t ↦ -((gfFactorGraph k hk G H y).varToFactorMsg i a t).untopD 0) :=
  congrArg (fun i' : Fintype (GaloisField 2 k) ↦ by
    let _ := i'; exact -((gfFactorGraph k hk G H y).varToFactorMsg i a s).untopD 0 -
      Finset.univ.sup' Finset.univ_nonempty
        (fun t ↦ -((gfFactorGraph k hk G H y).varToFactorMsg i a t).untopD 0))
    (Subsingleton.elim _ inst)

/-- Canonical normalized factor-to-variable Max-Sum messages `(17)` induced by `gfFactorGraph`. -/
noncomputable def gfTreeFactorToVarMsg (k : ℕ) (hk : k ≠ 0) (G : TannerGraph V F)
    (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k) (a : F) (i : V)
    (s : GaloisField 2 k) : ℝ := by
  let _ := Fintype.ofFinite (GaloisField 2 k)
  let raw : GaloisField 2 k → ℝ :=
    fun t ↦ -((gfFactorGraph k hk G H y).factorToVarMsg a i t).untopD 0
  exact raw s - Finset.univ.sup' Finset.univ_nonempty raw

/-- Pointwise evaluation of `gfTreeFactorToVarMsg` for any `Fintype (GaloisField 2 k)`. -/
theorem gfTreeFactorToVarMsg_apply (k : ℕ) (hk : k ≠ 0) [inst : Fintype (GaloisField 2 k)]
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k)) (y : V → GaloisField 2 k)
    (a : F) (i : V) (s : GaloisField 2 k) :
    gfTreeFactorToVarMsg k hk G H y a i s =
      -((gfFactorGraph k hk G H y).factorToVarMsg a i s).untopD 0 -
        Finset.univ.sup' Finset.univ_nonempty
          (fun t ↦ -((gfFactorGraph k hk G H y).factorToVarMsg a i t).untopD 0) :=
  congrArg (fun i' : Fintype (GaloisField 2 k) ↦ by
    let _ := i'; exact -((gfFactorGraph k hk G H y).factorToVarMsg a i s).untopD 0 -
      Finset.univ.sup' Finset.univ_nonempty
        (fun t ↦ -((gfFactorGraph k hk G H y).factorToVarMsg a i t).untopD 0))
    (Subsingleton.elim _ inst)

/-- On any acyclic factor graph with `HasFeasibleCheckExtensions`, the canonical tree messages
`gfTreeVarToFactorMsg` and `gfTreeFactorToVarMsg` are normalized to have maximum `0` and solve
the normalized Max-Sum fixed-point equations `(17)-(18)`. -/
theorem isGFNormalizedMSFixedPoint_gfTree [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    (G : TannerGraph V F) (H : Matrix F V (GaloisField 2 k))
    (hfeas : HasFeasibleCheckExtensions k G H) (y : V → GaloisField 2 k)
    (hacyc : (gfFactorGraph k hk G H y).IsAcyclic) :
    IsGFNormalizedMSFixedPoint k hk G H y
      (gfTreeVarToFactorMsg k hk G H y) (gfTreeFactorToVarMsg k hk G H y) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 k)
  obtain ⟨hv_fin, hf_fin⟩ := gfFactorGraph_msgs_ne_top k hk hfeas y hacyc
  let Kh : V → F → ℝ := fun i a ↦ -Finset.univ.sup' Finset.univ_nonempty
    (fun t : GaloisField 2 k ↦ -((gfFactorGraph k hk G H y).varToFactorMsg i a t).untopD 0)
  let Ku : F → V → ℝ := fun a i ↦ -Finset.univ.sup' Finset.univ_nonempty
    (fun t : GaloisField 2 k ↦ -((gfFactorGraph k hk G H y).factorToVarMsg a i t).untopD 0)
  have hvar_eq : ∀ i a, G.adj i a → ∀ s : GaloisField 2 k,
      (gfFactorGraph k hk G H y).varToFactorMsg i a s =
        ((Kh i a - gfTreeVarToFactorMsg k hk G H y i a s : ℝ) : WithTop ℝ) := fun i a h s ↦ by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hv_fin i a h s)
    rw [← hr, WithTop.coe_inj, gfTreeVarToFactorMsg_apply]
    simp only [Kh, ← hr, WithTop.untopD_coe]; ring
  have hfac_eq : ∀ a i, G.adj i a → ∀ s : GaloisField 2 k,
      (gfFactorGraph k hk G H y).factorToVarMsg a i s =
        ((Ku a i - gfTreeFactorToVarMsg k hk G H y a i s : ℝ) : WithTop ℝ) := fun a i h s ↦ by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hf_fin a i h s)
    rw [← hr, WithTop.coe_inj, gfTreeFactorToVarMsg_apply]
    simp only [Ku, ← hr, WithTop.untopD_coe]; ring
  refine ⟨⟨⟨fun i a ↦ (∑ b : ↥((G.checkNeighbors i).erase a), Ku b.1 i) - Kh i a,
      fun i a hadj s ↦ ?_⟩,
      ⟨fun a i ↦ (∑ j : {j : V // G.adj j a ∧ j ≠ i}, Kh j.1 a) - Ku a i,
      fun a i hadj s hne ↦ ?_⟩⟩, fun i a _ ↦ ?_, fun a i _ ↦ ?_⟩
  · have h1 := gfFactorGraph_varToFactorMsg_eq_sub k hk G H y hacyc hadj s (fun b ↦ Ku b.1 i)
      (gfTreeFactorToVarMsg k hk G H y)
      (fun b t ↦ hfac_eq b.1 i ((G.mem_checkNeighbors i b.1).mp (Finset.mem_erase.mp b.2).2) t)
    rw [hvar_eq i a hadj s, WithTop.coe_inj] at h1; linarith
  · have h1 := gfFactorGraph_factorToVarMsg_eq_sub_sup' k hk hfeas y hacyc hadj s
      (fun j ↦ Kh j.1 a) (gfTreeVarToFactorMsg k hk G H y) (fun j t ↦ hvar_eq j.1 a j.2.1 t)
    rw [hfac_eq a i hadj s, WithTop.coe_inj] at h1
    change _ = _ - (gfCheckFiber k G H a i s).sup' hne _ at h1; linarith
  · simp_rw [← sup'_eq_zero_iff_le_zero_and_exists_eq_zero, gfTreeVarToFactorMsg_apply]
    exact sup'_sub_sup'_eq_zero Finset.univ Finset.univ_nonempty _
  · simp_rw [← sup'_eq_zero_iff_le_zero_and_exists_eq_zero, gfTreeFactorToVarMsg_apply]
    exact sup'_sub_sup'_eq_zero Finset.univ Finset.univ_nonempty _

private lemma gfFactorGraph_shiftedFixedPoint_sub_const [DecidableEq V] [DecidableEq F]
    (k : ℕ) (hk : k ≠ 0) [Fintype (GaloisField 2 k)] {G : TannerGraph V F}
    {H : Matrix F V (GaloisField 2 k)} (hfeas : HasFeasibleCheckExtensions k G H)
    (y : V → GaloisField 2 k) (hacyc : (gfFactorGraph k hk G H y).IsAcyclic)
    {h : V → F → GaloisField 2 k → ℝ} {u : F → V → GaloisField 2 k → ℝ}
    (hfp : IsGFShiftedMSFixedPoint k hk G H y h u) :
    (∀ i a, G.adj i a → ∃ K : ℝ, ∀ s : GaloisField 2 k,
      (gfFactorGraph k hk G H y).varToFactorMsg i a s = ((K - h i a s : ℝ) : WithTop ℝ)) ∧
    (∀ a i, G.adj i a → ∃ K_hat : ℝ, ∀ s : GaloisField 2 k,
      (gfFactorGraph k hk G H y).factorToVarMsg a i s = ((K_hat - u a i s : ℝ) : WithTop ℝ)) := by
  classical
  rcases hfp with ⟨⟨C, hC⟩, ⟨C_hat, hCh⟩⟩
  suffices hN : ∀ N : ℕ,
      (∀ i a, G.adj i a → subtreeVertsCard k (gfFactorGraph k hk G H y) (.inr a) (.inl i) ≤ N →
        ∃ K : ℝ, ∀ s, (gfFactorGraph k hk G H y).varToFactorMsg i a s =
          ((K - h i a s : ℝ) : WithTop ℝ)) ∧
      (∀ a i, G.adj i a → subtreeVertsCard k (gfFactorGraph k hk G H y) (.inl i) (.inr a) ≤ N →
        ∃ K_hat : ℝ, ∀ s, (gfFactorGraph k hk G H y).factorToVarMsg a i s =
          ((K_hat - u a i s : ℝ) : WithTop ℝ)) from
    ⟨fun i a hadj ↦ (hN _).1 i a hadj le_rfl, fun a i hadj ↦ (hN _).2 a i hadj le_rfl⟩
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    refine ⟨fun i a hadj hcard ↦ ?_, fun a i hadj hcard ↦ ?_⟩
    · have hch : ∀ b : ↥((G.checkNeighbors i).erase a), ∃ K_b : ℝ, ∀ s,
          (gfFactorGraph k hk G H y).factorToVarMsg b.1 i s =
            ((K_b - u b.1 i s : ℝ) : WithTop ℝ) := fun b ↦ by
        have hb' := Finset.mem_erase.mp b.2
        have hbadj : G.adj i b.1 := (G.mem_checkNeighbors i b.1).mp hb'.2
        have hlt := subtreeVertsCard_lt_of_adj k hacyc
          ((DiscreteFactorGraph.bipartiteGraph_adj_inr_inl _ a i).mpr hadj)
          ((DiscreteFactorGraph.bipartiteGraph_adj_inl_inr _ i b.1).mpr hbadj)
          (fun heq ↦ hb'.1 (Sum.inr.inj heq))
        exact (ih (N - 1) (by omega)).2 b.1 i hbadj (by omega)
      choose K_b hK_b using hch
      refine ⟨(∑ b : ↥((G.checkNeighbors i).erase a), K_b b) - C i a, fun s ↦ ?_⟩
      rw [gfFactorGraph_varToFactorMsg_eq_sub k hk G H y hacyc hadj s K_b u hK_b, WithTop.coe_inj]
      linarith [hC i a hadj s]
    · have hch : ∀ j : {j : V // G.adj j a ∧ j ≠ i}, ∃ K_j : ℝ, ∀ s,
          (gfFactorGraph k hk G H y).varToFactorMsg j.1 a s =
            ((K_j - h j.1 a s : ℝ) : WithTop ℝ) := fun j ↦ by
        have hlt := subtreeVertsCard_lt_of_adj k hacyc
          ((DiscreteFactorGraph.bipartiteGraph_adj_inl_inr _ i a).mpr hadj)
          ((DiscreteFactorGraph.bipartiteGraph_adj_inr_inl _ a j.1).mpr j.2.1)
          (fun heq ↦ j.2.2 (Sum.inl.inj heq))
        exact (ih (N - 1) (by omega)).1 j.1 a j.2.1 (by omega)
      choose K_j hK_j using hch
      refine ⟨(∑ j : {j : V // G.adj j a ∧ j ≠ i}, K_j j) - C_hat a i, fun s ↦ ?_⟩
      rw [gfFactorGraph_factorToVarMsg_eq_sub_sup' k hk hfeas y hacyc hadj s K_j h hK_j,
        WithTop.coe_inj]
      linarith [hCh a i hadj s
        (gfCheckFiber_nonempty_of_hasFeasibleCheckExtensions k hfeas hadj s)]

private lemma eq_of_sub_const_eq_of_max_zero {α : Type*} {f g : α → ℝ} {K₁ K₂ : ℝ}
    (hdiff : ∀ s, K₁ - f s = K₂ - g s)
    (hf : (∀ s, f s ≤ 0) ∧ ∃ s, f s = 0) (hg : (∀ s, g s ≤ 0) ∧ ∃ s, g s = 0) : f = g := by
  have h1 : ∀ s, f s = g s + (K₁ - K₂) := fun s ↦ by linarith [hdiff s]
  obtain ⟨sf, hsf⟩ := hf.2; obtain ⟨sg, hsg⟩ := hg.2
  have hK : K₁ - K₂ = 0 :=
    le_antisymm (by linarith [hf.1 sg, h1 sg]) (by linarith [hg.1 sf, h1 sf])
  ext s; linarith [h1 s]

/-- **Uniqueness of Normalized `GF(2^k)` Max-Sum Fixed Points on Acyclic Graphs**: on any acyclic
factor graph with `HasFeasibleCheckExtensions`, any normalized Max-Sum fixed point `(h, u)`
agrees identically on all edges with `(gfTreeVarToFactorMsg, gfTreeFactorToVarMsg)`. -/
theorem isGFNormalizedMSFixedPoint_eq_gfTree [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hfeas : HasFeasibleCheckExtensions k G H) (y : V → GaloisField 2 k)
    (hacyc : (gfFactorGraph k hk G H y).IsAcyclic)
    {h : V → F → GaloisField 2 k → ℝ} {u : F → V → GaloisField 2 k → ℝ}
    (hfp : IsGFNormalizedMSFixedPoint k hk G H y h u) :
    (∀ i a, G.adj i a → h i a = gfTreeVarToFactorMsg k hk G H y i a) ∧
    (∀ a i, G.adj i a → u a i = gfTreeFactorToVarMsg k hk G H y a i) := by
  let _ := Fintype.ofFinite (GaloisField 2 k)
  have htr := isGFNormalizedMSFixedPoint_gfTree k hk G H hfeas y hacyc
  obtain ⟨hv_fp, hf_fp⟩ := gfFactorGraph_shiftedFixedPoint_sub_const k hk hfeas y hacyc hfp.1
  obtain ⟨hv_tr, hf_tr⟩ := gfFactorGraph_shiftedFixedPoint_sub_const k hk hfeas y hacyc htr.1
  refine ⟨fun i a hadj ↦ ?_, fun a i hadj ↦ ?_⟩
  · obtain ⟨K₁, hK₁⟩ := hv_fp i a hadj; obtain ⟨K₂, hK₂⟩ := hv_tr i a hadj
    exact eq_of_sub_const_eq_of_max_zero
      (fun s ↦ WithTop.coe_inj.mp ((hK₁ s).symm.trans (hK₂ s)))
      (hfp.2.1 i a hadj) (htr.2.1 i a hadj)
  · obtain ⟨K₁, hK₁⟩ := hf_fp a i hadj; obtain ⟨K₂, hK₂⟩ := hf_tr a i hadj
    exact eq_of_sub_const_eq_of_max_zero
      (fun s ↦ WithTop.coe_inj.mp ((hK₁ s).symm.trans (hK₂ s)))
      (hfp.2.2 a i hadj) (htr.2.2 a i hadj)

/-- **Additive-Shift Exact Bridge**: on any acyclic factor graph with
`HasFeasibleCheckExtensions`, for any shifted (or normalized) Max-Sum fixed point `(h, u)`,
`minSumBelief` at `(i, s)` equals `K_i - gfMSBelief i s` for a constant `K_i` independent of
`s`. -/
theorem minSumBelief_eq_const_sub_gfMSBelief [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    [Fintype (GaloisField 2 k)] {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hfeas : HasFeasibleCheckExtensions k G H) (y : V → GaloisField 2 k)
    (hacyc : (gfFactorGraph k hk G H y).IsAcyclic)
    {h : V → F → GaloisField 2 k → ℝ} {u : F → V → GaloisField 2 k → ℝ}
    (hfp : IsGFShiftedMSFixedPoint k hk G H y h u) (i : V) :
    ∃ K : ℝ, ∀ s : GaloisField 2 k,
      (gfFactorGraph k hk G H y).minSumBelief i s =
        ((K - gfMSBelief k hk G y u i s : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨_, hf⟩ := gfFactorGraph_shiftedFixedPoint_sub_const k hk hfeas y hacyc hfp
  choose K_a hK_a using fun a : ↥(G.checkNeighbors i) ↦
    hf a.1 i ((G.mem_checkNeighbors i a.1).mp a.2)
  refine ⟨∑ a : ↥(G.checkNeighbors i), K_a a, fun s ↦ ?_⟩
  rw [DiscreteFactorGraph.minSumBelief_def, gfFactorGraph_unary,
    show Finset.univ.filter (fun a : F ↦ (gfFactorGraph k hk G H y).adj i a) =
      G.checkNeighbors i from by ext a; simp [G.mem_checkNeighbors]]
  have hsum : ∑ a ∈ G.checkNeighbors i, (gfFactorGraph k hk G H y).factorToVarMsg a i s =
      ((∑ a : ↥(G.checkNeighbors i), (K_a a - u a.1 i s) : ℝ) : WithTop ℝ) := by
    rw [← Finset.sum_coe_sort (G.checkNeighbors i), WithTop.coe_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hK_a a s
  rw [hsum, ← WithTop.coe_add, WithTop.coe_inj, Finset.sum_sub_distrib,
    Finset.sum_coe_sort (G.checkNeighbors i) (fun a ↦ u a i s), gfMSBelief_apply]; ring

/-- **Exactness of `GF(2^k)` Max-Sum on Acyclic Factor Graphs**: on any acyclic factor graph
`(G, H)` with `HasFeasibleCheckExtensions`, if `xStar ∈ H.checkedBy` is the unique closest
codeword to `y`, then for every shifted (or normalized) Max-Sum fixed point `(h, u)`, every
variable `i`, and every `s ≠ xStar i`,
`gfMSBelief k hk G y u i s < gfMSBelief k hk G y u i (xStar i)`. -/
theorem gfMSBelief_lt_of_unique_isMin [DecidableEq V] [DecidableEq F] (k : ℕ) (hk : k ≠ 0)
    {G : TannerGraph V F} {H : Matrix F V (GaloisField 2 k)}
    (hsupp : ∀ i a, H a i ≠ 0 → G.adj i a) (hfeas : HasFeasibleCheckExtensions k G H)
    (y : V → GaloisField 2 k) (hacyc : (gfFactorGraph k hk G H y).IsAcyclic)
    {xStar : V → GaloisField 2 k} (hxStar : xStar ∈ H.checkedBy)
    (hmin : ∀ x ∈ H.checkedBy, gfTotalHammingDist k hk xStar y ≤ gfTotalHammingDist k hk x y)
    (huniq : ∀ x ∈ H.checkedBy, gfTotalHammingDist k hk x y = gfTotalHammingDist k hk xStar y →
      x = xStar)
    {h : V → F → GaloisField 2 k → ℝ} {u : F → V → GaloisField 2 k → ℝ}
    (hfp : IsGFShiftedMSFixedPoint k hk G H y h u) (i : V) {s : GaloisField 2 k}
    (hs : s ≠ xStar i) :
    gfMSBelief k hk G y u i s < gfMSBelief k hk G y u i (xStar i) := by
  let _ := Fintype.ofFinite (GaloisField 2 k)
  obtain ⟨K, hK⟩ := minSumBelief_eq_const_sub_gfMSBelief k hk hfeas y hacyc hfp i
  have hlt := gfFactorGraph_minSumBelief_lt_of_unique_isMin k hk G H hsupp y hacyc hxStar hmin
    huniq i hs
  rw [hK (xStar i), hK s, WithTop.coe_lt_coe] at hlt; linarith

end GFMaxSum

/-! ### 6. Concrete `GF(4)` Chain Code Non-Vacuity Witness -/

section ConcreteWitness

/-- Parity-check matrix `H : Matrix (Fin 2) (Fin 3) (GaloisField 2 2)` defining the 3-variable,
2-check chain code `x₀ + x₁ = 0`, `x₁ + x₂ = 0` over `GF(4) = GaloisField 2 2`. -/
noncomputable def gf4ChainMatrix : Matrix (Fin 2) (Fin 3) (GaloisField 2 2) :=
  Matrix.of fun a i ↦ if (a = 0 ∧ (i = 0 ∨ i = 1)) ∨ (a = 1 ∧ (i = 1 ∨ i = 2)) then 1 else 0

/-- Tanner graph of `gf4ChainMatrix`: `a = 0` connects `0, 1` and `a = 1` connects `1, 2`. -/
def gf4ChainGraph : TannerGraph (Fin 3) (Fin 2) where
  adj i a := (a = 0 ∧ (i = 0 ∨ i = 1)) ∨ (a = 1 ∧ (i = 1 ∨ i = 2))

/-- `gf4ChainGraph` has the exact nonzero support of `gf4ChainMatrix`. -/
theorem gf4ChainGraph_adj_iff_ne_zero (i : Fin 3) (a : Fin 2) :
    gf4ChainGraph.adj i a ↔ gf4ChainMatrix a i ≠ 0 := by
  fin_cases i <;> fin_cases a <;> simp [gf4ChainGraph, gf4ChainMatrix]

/-- Source vector `(1, 1, 0) : Fin 3 → GaloisField 2 2`. -/
noncomputable def gf4ChainSource : Fin 3 → GaloisField 2 2
  | 0 => 1 | 1 => 1 | 2 => 0

/-- Unique closest nonzero codeword `(1, 1, 1) : Fin 3 → GaloisField 2 2`. -/
noncomputable def gf4ChainMinCodeword : Fin 3 → GaloisField 2 2
  | 0 => 1 | 1 => 1 | 2 => 1

private def gf4ChainEmbed : Fin 3 ⊕ Fin 2 → Fin 5
  | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3 | .inl 2 => 4

private lemma gf4ChainEmbed_injective : Function.Injective gf4ChainEmbed := by decide

private def gf4ChainHom (y : Fin 3 → GaloisField 2 2) :
    (gfFactorGraph 2 two_ne_zero gf4ChainGraph gf4ChainMatrix y).bipartiteGraph →g
      SimpleGraph.pathGraph 5 where
  toFun := gf4ChainEmbed
  map_rel' {u v} hadj := by
    rcases u with i | a <;> rcases v with j | b <;> simp at hadj
    · fin_cases i <;> fin_cases b <;>
        simp [gf4ChainGraph, gf4ChainEmbed, SimpleGraph.pathGraph_adj] at hadj ⊢
    · fin_cases a <;> fin_cases j <;>
        simp [gf4ChainGraph, gf4ChainEmbed, SimpleGraph.pathGraph_adj] at hadj ⊢

/-- `gfFactorGraph` for `gf4ChainGraph` is acyclic (isomorphic to a path of length 4). -/
theorem gf4Chain_isAcyclic (y : Fin 3 → GaloisField 2 2) :
    (gfFactorGraph 2 two_ne_zero gf4ChainGraph gf4ChainMatrix y).IsAcyclic :=
  (SimpleGraph.isAcyclic_pathGraph 5).comap (gf4ChainHom y) gf4ChainEmbed_injective

private lemma gf4Chain_mem_checkedBy_iff (x : Fin 3 → GaloisField 2 2) :
    x ∈ gf4ChainMatrix.checkedBy ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  rw [Matrix.mem_checkedBy_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h12⟩ ↦ ?_⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gf4ChainMatrix, Matrix.of_apply,
      Pi.zero_apply] at h0 h1; norm_num at h0 h1
    exact ⟨CharTwo.add_eq_zero.mp h0, CharTwo.add_eq_zero.mp h1⟩
  · ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gf4ChainMatrix,
      h01, h12, CharTwo.add_self_eq_zero]

/-- `gf4ChainMinCodeword` is a nonzero codeword in `gf4ChainMatrix.checkedBy`. -/
theorem gf4ChainMinCodeword_mem_checkedBy :
    gf4ChainMinCodeword ∈ gf4ChainMatrix.checkedBy ∧ gf4ChainMinCodeword ≠ 0 :=
  ⟨(gf4Chain_mem_checkedBy_iff gf4ChainMinCodeword).mpr ⟨rfl, rfl⟩,
    fun h ↦ by have h0 := congrFun h 0; simp [gf4ChainMinCodeword] at h0⟩

private lemma gf4Chain_hasFeasible :
    HasFeasibleCheckExtensions 2 gf4ChainGraph gf4ChainMatrix := by
  intro i a hadj; right; fin_cases i <;> fin_cases a <;> simp [gf4ChainGraph] at hadj
  · exact ⟨1, by simp [gf4ChainGraph], by decide, by simp [gf4ChainMatrix]⟩
  · exact ⟨0, by simp [gf4ChainGraph], by decide, by simp [gf4ChainMatrix]⟩
  · exact ⟨2, by simp [gf4ChainGraph], by decide, by simp [gf4ChainMatrix]⟩
  · exact ⟨1, by simp [gf4ChainGraph], by decide, by simp [gf4ChainMatrix]⟩

private lemma gf4Chain_strict_lt {x : Fin 3 → GaloisField 2 2}
    (hx : x ∈ gf4ChainMatrix.checkedBy) (hne : x ≠ gf4ChainMinCodeword) :
    gfTotalHammingDist 2 two_ne_zero gf4ChainMinCodeword gf4ChainSource <
      gfTotalHammingDist 2 two_ne_zero x gf4ChainSource := by
  have hd_min : gfTotalHammingDist 2 two_ne_zero gf4ChainMinCodeword gf4ChainSource =
      gfHammingDist 2 two_ne_zero (1 : GaloisField 2 2) 0 := by
    simp [gfTotalHammingDist_apply, Fin.sum_univ_three, gf4ChainMinCodeword, gf4ChainSource]
  obtain ⟨h01, h12⟩ := (gf4Chain_mem_checkedBy_iff x).mp hx
  have hx1 : x 0 ≠ 1 := fun hc ↦ hne (by
    ext i; fin_cases i <;> simp [gf4ChainMinCodeword, hc, ← h01, ← h12])
  have hx_dist : gfTotalHammingDist 2 two_ne_zero x gf4ChainSource =
      gfHammingDist 2 two_ne_zero (x 0) 1 + gfHammingDist 2 two_ne_zero (x 0) 1 +
        gfHammingDist 2 two_ne_zero (x 0) 0 := by
    simp [gfTotalHammingDist_apply, Fin.sum_univ_three, gf4ChainSource, h01, h12, add_assoc]
  rw [hd_min, hx_dist]
  have := gfHammingDist_le 2 two_ne_zero (1 : GaloisField 2 2) 0
  have := (gfHammingDist_pos_iff 2 two_ne_zero).mpr (one_ne_zero (α := GaloisField 2 2))
  by_cases hc0 : x 0 = 0
  · rw [hc0, gfHammingDist_self, gfHammingDist_comm 2 two_ne_zero 0 1]; omega
  · have := (gfHammingDist_pos_iff 2 two_ne_zero).mpr hx1
    have := (gfHammingDist_pos_iff 2 two_ne_zero).mpr hc0; omega

/-- Concrete non-vacuity witness on `gf4ChainGraph` over `GF(4)`: the canonical normalized
tree Max-Sum solution exists, satisfies `IsGFNormalizedMSFixedPoint`, and strictly selects
`gf4ChainMinCodeword = (1, 1, 1)` at every variable over all other `s ∈ GF(4)`. -/
theorem gf4Chain_gfMSBelief_lt :
    IsGFNormalizedMSFixedPoint 2 two_ne_zero gf4ChainGraph gf4ChainMatrix gf4ChainSource
      (gfTreeVarToFactorMsg 2 two_ne_zero gf4ChainGraph gf4ChainMatrix gf4ChainSource)
      (gfTreeFactorToVarMsg 2 two_ne_zero gf4ChainGraph gf4ChainMatrix gf4ChainSource) ∧
    (∀ i : Fin 3, ∀ s : GaloisField 2 2, s ≠ gf4ChainMinCodeword i →
      gfMSBelief 2 two_ne_zero gf4ChainGraph gf4ChainSource
        (gfTreeFactorToVarMsg 2 two_ne_zero gf4ChainGraph gf4ChainMatrix gf4ChainSource) i s <
      gfMSBelief 2 two_ne_zero gf4ChainGraph gf4ChainSource
        (gfTreeFactorToVarMsg 2 two_ne_zero gf4ChainGraph gf4ChainMatrix gf4ChainSource) i
        (gf4ChainMinCodeword i)) := by
  classical
  have hfp := isGFNormalizedMSFixedPoint_gfTree 2 two_ne_zero gf4ChainGraph gf4ChainMatrix
    gf4Chain_hasFeasible gf4ChainSource (gf4Chain_isAcyclic gf4ChainSource)
  refine ⟨hfp, fun i s hs ↦ gfMSBelief_lt_of_unique_isMin 2 two_ne_zero
    (fun i a h ↦ (gf4ChainGraph_adj_iff_ne_zero i a).mpr h) gf4Chain_hasFeasible gf4ChainSource
    (gf4Chain_isAcyclic gf4ChainSource) gf4ChainMinCodeword_mem_checkedBy.1
    (fun x hx ↦ if h : x = gf4ChainMinCodeword then h ▸ le_rfl else (gf4Chain_strict_lt hx h).le)
    (fun x hx heq ↦ by_contra fun hne ↦ absurd heq (gf4Chain_strict_lt hx hne).ne') hfp.1 i hs⟩

end ConcreteWitness

end Papers.arxiv_2207_00504
