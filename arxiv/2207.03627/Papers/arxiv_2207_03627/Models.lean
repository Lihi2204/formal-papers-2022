module

/- Source paper attribution (adapted work):
   Adapted from: Brett Leroux, Luis Rademacher, "Expansion of random 0/1 polytopes",
   arXiv:2207.03627 (https://arxiv.org/abs/2207.03627; published in Random Structures &
   Algorithms, 2023, https://doi.org/10.1002/rsa.21184). Copyright © 2022–2023 Brett Leroux
   and Luis Rademacher, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.ConvexEquivalence
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2207_03627.Polytope

import PaperLib.Probability.Combinatorics.SchwartzJanson
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random $0/1$ Polytope Models and Coordinate-Prefix Projection Concentration Bounds

The three random $0/1$ polytope models (balls-into-bins, binomial, and uniform), the canonical
coordinate-prefix projection dimension `projDim` and its explicit lower bound `kMin`, the
coordinate-prefix covering (`CoversPrefixCube`) and fiber-load (`FiberCardLe`) events and their
order-convexity, elementary decay-constant bounds, and quantitative probabilistic tail bounds
supporting the high-probability expansion theorems for all three random models.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2207_03627`:

- **Random $0/1$ polytope models**: `ballsIntoBinsMeasure`,
  `ballsIntoBinsMeasure_def`, `isProbabilityMeasure_ballsIntoBinsMeasure`,
  `ballsIntoBinsMeasure_eq_pi`, `ballsIntoBinsPolytope`,
  `ballsIntoBinsPolytope_def`, `isPolytope_ballsIntoBinsPolytope`,
  `binomialCubeMeasure`, `binomialCubeMeasure_def`,
  `isProbabilityMeasure_binomialCubeMeasure`, `uniformCubeMeasure`,
  `uniformCubeMeasure_def`, `isProbabilityMeasure_uniformCubeMeasure`.
- **Coordinate-prefix projection dimension and events**: `projDim`, `projDim_def`,
  `projDim_mul_two_pow_le`, `lt_succ_projDim_mul_two_pow`,
  `projDim_lt_of_lt`, `projDim_lt_of_le_two_pow`, `projDim_floor_lt`,
  `one_le_projDim_of_two_le`, `kMin`, `kMin_def`,
  `kMin_le_projDim_of_le`, `kMin_le_projDim`, `kMin_le_self`,
  `tendsto_kMin_atTop`, `CoversPrefixCube`, `coversPrefixCube_def`,
  `FiberCardLe`, `fiberCardLe_def`, `isUpperSet_coversPrefixCube`,
  `isLowerSet_fiberCardLe`,
  `isConvexProperty_coversPrefixCube_and_fiberCardLe`.
- **Elementary decay constants**: `two_div_exp_one_lt_one`,
  `two_mul_exp_two_div_27_lt_one`, `two_mul_exp_neg_five_sixths_lt_one`,
  `two_mul_exp_neg_bennettRate_three_halves_lt_one`.
- **Probabilistic tail bounds**: `ballsIntoBins_fullCube_compl_le`,
  `ballsIntoBins_proj_bad_le`, `binomialCube_small_p_bad_le`,
  `binomialCube_large_p_covers_compl_le`, `binomialCube_large_p_fiber_compl_le`,
  `binomialCube_large_p_proj_bad_le`, `uniformCube_proj_bad_le`.

## Source correspondence

- `main.tex` (`arXiv:2207.03627`):
  -  (three random $0/1$ polytope models):
    `ballsIntoBinsMeasure`, `ballsIntoBinsPolytope`,
    `binomialCubeMeasure`, `uniformCubeMeasure`.
  -  (balls-into-bins model, large-$n$ coupon-collector and intermediate-$n$
    Claims 1 and 2): `projDim`, `kMin`, `CoversPrefixCube`,
    `FiberCardLe`, `ballsIntoBins_fullCube_compl_le`,
    `ballsIntoBins_proj_bad_le`.
  -  (binomial model, small-$p$ vertex-count bound and large-$p$ Claims 1 and 2):
    `binomialCube_small_p_bad_le`, `binomialCube_large_p_covers_compl_le`,
    `binomialCube_large_p_fiber_compl_le`, `binomialCube_large_p_proj_bad_le`.
  -  (uniform model via convex-property equivalence to the binomial model):
    `isUpperSet_coversPrefixCube`, `isLowerSet_fiberCardLe`,
    `isConvexProperty_coversPrefixCube_and_fiberCardLe`,
    `uniformCube_proj_bad_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Convex
open scoped ProbabilityTheory unitInterval ENNReal

namespace Papers.arxiv_2207_03627

/-! ### 1. The three random $0/1$ polytope models -/

section RandomModels

/-- The **balls-into-bins** probability measure on `Fin n → (Fin d → Bool)`, choosing `n` vertices
of the $d$-cube independently and uniformly at random (with repetition). -/
noncomputable def ballsIntoBinsMeasure (d n : ℕ) : Measure (Fin n → (Fin d → Bool)) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `ballsIntoBinsMeasure`. -/
theorem ballsIntoBinsMeasure_def (d n : ℕ) :
    ballsIntoBinsMeasure d n = ProbabilityTheory.uniformOn Set.univ := rfl

/-- `ballsIntoBinsMeasure d n` is a probability measure for all `d, n : ℕ`. -/
theorem isProbabilityMeasure_ballsIntoBinsMeasure (d n : ℕ) :
    IsProbabilityMeasure (ballsIntoBinsMeasure d n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite Set.univ) Set.univ_nonempty

/-- `ballsIntoBinsMeasure d n` is the `n`-fold independent uniform product measure on
`Fin d → Bool`, matching the independent uniform sampling of `n` vertices with repetition. -/
theorem ballsIntoBinsMeasure_eq_pi (d n : ℕ) :
    ballsIntoBinsMeasure d n =
      Measure.pi
        (fun _ : Fin n ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → Bool))) := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [ballsIntoBinsMeasure_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
    one_div, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, one_div,
    Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ENNReal.inv_pow]

/-- The random $0/1$ polytope generated by an `n`-tuple `ω : Fin n → (Fin d → Bool)` in the
balls-into-bins model, defined as `zeroOnePolytope (Set.range ω)`. -/
def ballsIntoBinsPolytope {d n : ℕ} (ω : Fin n → (Fin d → Bool)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  zeroOnePolytope (Set.range ω)

/-- Definitional unfolding of `ballsIntoBinsPolytope`. -/
theorem ballsIntoBinsPolytope_def {d n : ℕ} (ω : Fin n → (Fin d → Bool)) :
    ballsIntoBinsPolytope ω = zeroOnePolytope (Set.range ω) := rfl

/-- Every realization `ballsIntoBinsPolytope ω` is a convex polytope. -/
theorem isPolytope_ballsIntoBinsPolytope {d n : ℕ} (ω : Fin n → (Fin d → Bool)) :
    IsPolytope (ballsIntoBinsPolytope ω) :=
  isPolytope_zeroOnePolytope (Set.range ω)

/-- The **binomial** probability measure on `Set (Fin d → Bool)`, including each vertex of the
$d$-cube independently with probability `p`. -/
noncomputable def binomialCubeMeasure (d : ℕ) (p : unitInterval) : Measure (Set (Fin d → Bool)) :=
  setBer((Set.univ : Set (Fin d → Bool)), p)

/-- Definitional unfolding of `binomialCubeMeasure`. -/
theorem binomialCubeMeasure_def (d : ℕ) (p : unitInterval) :
    binomialCubeMeasure d p = setBer((Set.univ : Set (Fin d → Bool)), p) := rfl

/-- `binomialCubeMeasure d p` is a probability measure for all `d : ℕ` and `p : unitInterval`. -/
theorem isProbabilityMeasure_binomialCubeMeasure (d : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (binomialCubeMeasure d p) := by
  rw [binomialCubeMeasure_def]
  infer_instance

/-- The **uniform** probability measure on `n`-element subsets of `Fin d → Bool`. -/
noncomputable def uniformCubeMeasure (d n : ℕ) : Measure (Set (Fin d → Bool)) :=
  ProbabilityTheory.uniformSetMeasure (Fin d → Bool) n

/-- Definitional unfolding of `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (d n : ℕ) :
    uniformCubeMeasure d n = ProbabilityTheory.uniformSetMeasure (Fin d → Bool) n := rfl

/-- Whenever `n ≤ 2 ^ d`, `uniformCubeMeasure d n` is a probability measure. -/
theorem isProbabilityMeasure_uniformCubeMeasure {d n : ℕ} (hn : n ≤ 2 ^ d) :
    IsProbabilityMeasure (uniformCubeMeasure d n) := by
  rw [uniformCubeMeasure_def]
  refine ProbabilityTheory.isProbabilityMeasure_uniformSetMeasure ?_
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hn

end RandomModels

/-! ### 2. Projection dimension `projDim`, lower bound `kMin`, and projection events -/

section ProjectionDimAndEvents

/-- The canonical coordinate-prefix projection dimension `projDim m`, defined as the largest natural
number `k ≤ m` satisfying `k * 2 ^ k ≤ m`. -/
def projDim (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sup (fun k ↦ if k * 2 ^ k ≤ m then k else 0)

/-- Definitional unfolding of `projDim`. -/
theorem projDim_def (m : ℕ) :
    projDim m = (Finset.range (m + 1)).sup (fun k ↦ if k * 2 ^ k ≤ m then k else 0) := rfl

private lemma mul_two_pow_mono {a b : ℕ} (h : a ≤ b) : a * 2 ^ a ≤ b * 2 ^ b :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) h)

/-- `projDim m` satisfies `projDim m * 2 ^ projDim m ≤ m`. -/
theorem projDim_mul_two_pow_le (m : ℕ) : projDim m * 2 ^ projDim m ≤ m := by
  have hle : ∀ k ∈ Finset.range (m + 1),
      (if k * 2 ^ k ≤ m then k else 0) * 2 ^ (if k * 2 ^ k ≤ m then k else 0) ≤ m := fun k _ ↦ by
    split_ifs with h
    · exact h
    · simp
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    Finset.exists_mem_eq_sup (Finset.range (m + 1)) hne (fun k ↦ if k * 2 ^ k ≤ m then k else 0)
  rw [projDim_def, hk_eq]
  exact hle k hk_mem

private lemma le_projDim_of_mul_two_pow_le {m k : ℕ} (hk : k * 2 ^ k ≤ m) : k ≤ projDim m := by
  have hk_le_m : k ≤ m := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * 2 ^ k := Nat.mul_le_mul_left k hpow
      _ ≤ m := hk
  have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_m)
  have hsup := Finset.le_sup (f := fun j ↦ if j * 2 ^ j ≤ m then j else 0) hk_mem
  simpa [projDim_def, hk] using hsup

/-- `projDim m` is maximal: `m < (projDim m + 1) * 2 ^ (projDim m + 1)`. -/
theorem lt_succ_projDim_mul_two_pow (m : ℕ) : m < (projDim m + 1) * 2 ^ (projDim m + 1) := by
  by_contra h
  have hle : (projDim m + 1) * 2 ^ (projDim m + 1) ≤ m := Nat.le_of_not_lt h
  have hsucc := le_projDim_of_mul_two_pow_le hle
  omega

/-- If `m < d * 2 ^ d`, then `projDim m < d`. -/
theorem projDim_lt_of_lt {m d : ℕ} (h : m < d * 2 ^ d) : projDim m < d := by
  by_contra hge
  have hle : d ≤ projDim m := Nat.le_of_not_lt hge
  have h1 := (mul_two_pow_mono hle).trans (projDim_mul_two_pow_le m)
  omega

/-- For `2 ≤ d` and `n ≤ 2 ^ d`, we have `projDim n < d`. -/
theorem projDim_lt_of_le_two_pow {d n : ℕ} (hd : 2 ≤ d) (hn : n ≤ 2 ^ d) : projDim n < d := by
  refine projDim_lt_of_lt ?_
  have hpos : 0 < 2 ^ d := Nat.pos_of_ne_zero (by positivity)
  calc n ≤ 2 ^ d := hn
    _ = 1 * 2 ^ d := (Nat.one_mul _).symm
    _ < d * 2 ^ d := Nat.mul_lt_mul_of_pos_right (by omega) hpos

/-- For `2 ≤ d` and `p : unitInterval`, `projDim ⌊p * 2 ^ d⌋₊ < d`. -/
theorem projDim_floor_lt {d : ℕ} (hd : 2 ≤ d) (p : unitInterval) :
    projDim (Nat.floor ((p : ℝ) * (2 : ℝ) ^ d)) < d := by
  refine projDim_lt_of_le_two_pow hd ?_
  have hle_real : (p : ℝ) * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ d := by
    have h1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith
  exact Nat.floor_le_of_le (by exact_mod_cast hle_real)

/-- Whenever `2 ≤ m`, we have `1 ≤ projDim m`. -/
theorem one_le_projDim_of_two_le {m : ℕ} (hm : 2 ≤ m) : 1 ≤ projDim m :=
  le_projDim_of_mul_two_pow_le (by simpa using hm)

/-- Explicit lower bound `kMin d = (Nat.log 2 d - 1) / 2` on `projDim m` for `d ≤ m`. -/
def kMin (d : ℕ) : ℕ :=
  (Nat.log 2 d - 1) / 2

/-- Definitional unfolding of `kMin`. -/
theorem kMin_def (d : ℕ) : kMin d = (Nat.log 2 d - 1) / 2 := rfl

private lemma succ_le_two_pow_succ (k : ℕ) : k + 1 ≤ 2 ^ (k + 1) :=
  (Nat.lt_two_pow_self (n := k + 1)).le

/-- For all `d ≤ m`, `kMin d ≤ projDim m`. -/
theorem kMin_le_projDim_of_le {d m : ℕ} (hdm : d ≤ m) : kMin d ≤ projDim m := by
  rw [kMin_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hlog_le : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 hd.ne'
    have hlt_mul : m < (projDim m + 1) * 2 ^ (projDim m + 1) := lt_succ_projDim_mul_two_pow m
    have hmul_le : (projDim m + 1) * 2 ^ (projDim m + 1) ≤ 2 ^ (2 * projDim m + 2) := by
      calc (projDim m + 1) * 2 ^ (projDim m + 1)
          ≤ 2 ^ (projDim m + 1) * 2 ^ (projDim m + 1) :=
            Nat.mul_le_mul_right _ (succ_le_two_pow_succ (projDim m))
        _ = 2 ^ ((projDim m + 1) + (projDim m + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (2 * projDim m + 2) := by ring_nf
    have hpow_lt : 2 ^ Nat.log 2 d < 2 ^ (2 * projDim m + 2) :=
      lt_of_le_of_lt (hlog_le.trans hdm) (lt_of_lt_of_le hlt_mul hmul_le)
    have hlog_lt : Nat.log 2 d < 2 * projDim m + 2 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega

/-- For all `d < m`, `kMin d ≤ projDim m`. -/
theorem kMin_le_projDim {d m : ℕ} (hdm : d < m) : kMin d ≤ projDim m :=
  kMin_le_projDim_of_le hdm.le

/-- `kMin d ≤ d` for every `d : ℕ`. -/
theorem kMin_le_self (d : ℕ) : kMin d ≤ d := by
  rw [kMin_def]
  have hlog : Nat.log 2 d ≤ d := Nat.log_le_self 2 d
  omega

/-- `kMin d → ∞` as `d → ∞`. -/
theorem tendsto_kMin_atTop : Filter.Tendsto kMin Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ (2 * b + 1), fun d hd ↦ ?_⟩
  rw [kMin_def]
  have hlog : 2 * b + 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) hd
  omega

/-- **Claim 1 (prefix-cube covering)**: a subset `S ⊆ (Fin d → Bool)` covers the
`k`-dimensional prefix cube (`k ≤ d`) if every `u : Fin k → Bool` is the prefix
`v ∘ Fin.castLE hkd` of some `v ∈ S`. -/
def CoversPrefixCube {d k : ℕ} (hkd : k ≤ d) (S : Set (Fin d → Bool)) : Prop :=
  ∀ u : Fin k → Bool, ∃ v ∈ S, v ∘ Fin.castLE hkd = u

/-- Definitional unfolding of `CoversPrefixCube`. -/
theorem coversPrefixCube_def {d k : ℕ} (hkd : k ≤ d) (S : Set (Fin d → Bool)) :
    CoversPrefixCube hkd S = (∀ u : Fin k → Bool, ∃ v ∈ S, v ∘ Fin.castLE hkd = u) := rfl

/-- **Claim 2 (prefix-fiber cardinality bound)**: every coordinate-prefix fiber
`{v ∈ S | v ∘ Fin.castLE hkd = u}` has cardinality at most `c`. -/
def FiberCardLe {d k : ℕ} (hkd : k ≤ d) (c : ℝ) (S : Set (Fin d → Bool)) : Prop :=
  ∀ u : Fin k → Bool, ({v ∈ S | v ∘ Fin.castLE hkd = u}.ncard : ℝ) ≤ c

/-- Definitional unfolding of `FiberCardLe`. -/
theorem fiberCardLe_def {d k : ℕ} (hkd : k ≤ d) (c : ℝ) (S : Set (Fin d → Bool)) :
    FiberCardLe hkd c S =
      (∀ u : Fin k → Bool, ({v ∈ S | v ∘ Fin.castLE hkd = u}.ncard : ℝ) ≤ c) := rfl

/-- `CoversPrefixCube hkd` is an upper-closed (increasing) subset property. -/
theorem isUpperSet_coversPrefixCube {d k : ℕ} (hkd : k ≤ d) :
    IsUpperSet {S : Set (Fin d → Bool) | CoversPrefixCube hkd S} := by
  intro S T hST hS u
  obtain ⟨v, hvS, hvu⟩ := hS u
  exact ⟨v, hST hvS, hvu⟩

/-- `FiberCardLe hkd c` is a lower-closed (decreasing) subset property. -/
theorem isLowerSet_fiberCardLe {d k : ℕ} (hkd : k ≤ d) (c : ℝ) :
    IsLowerSet {S : Set (Fin d → Bool) | FiberCardLe hkd c S} := by
  intro S T hTS hS u
  have hsub : {v ∈ T | v ∘ Fin.castLE hkd = u} ⊆ {v ∈ S | v ∘ Fin.castLE hkd = u} :=
    fun v ⟨hvT, hvu⟩ ↦ ⟨hTS hvT, hvu⟩
  have hcard : ({v ∈ T | v ∘ Fin.castLE hkd = u}.ncard : ℝ) ≤
      ({v ∈ S | v ∘ Fin.castLE hkd = u}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
  exact hcard.trans (hS u)

/-- The conjunction `CoversPrefixCube hkd S ∧ FiberCardLe hkd c S` is a convex subset property. -/
theorem isConvexProperty_coversPrefixCube_and_fiberCardLe {d k : ℕ} (hkd : k ≤ d) (c : ℝ) :
    ProbabilityTheory.IsConvexProperty
      {S : Set (Fin d → Bool) | CoversPrefixCube hkd S ∧ FiberCardLe hkd c S} := by
  have heq : {S : Set (Fin d → Bool) | CoversPrefixCube hkd S ∧ FiberCardLe hkd c S} =
      {S : Set (Fin d → Bool) | CoversPrefixCube hkd S} ∩
        {S : Set (Fin d → Bool) | FiberCardLe hkd c S} := rfl
  rw [heq]
  exact (ProbabilityTheory.isConvexProperty_of_isUpperSet (isUpperSet_coversPrefixCube hkd)).inter
    (ProbabilityTheory.isConvexProperty_of_isLowerSet (isLowerSet_fiberCardLe hkd c))

end ProjectionDimAndEvents

/-! ### 3. Elementary numeric decay constants -/

section DecayConstants

/-- `2 / Real.exp 1 < 1`. -/
theorem two_div_exp_one_lt_one : 2 / Real.exp 1 < 1 := by
  rw [div_lt_one (Real.exp_pos 1)]
  linarith [Real.exp_one_gt_d9]

/-- `2 * (Real.exp 2 / 27) < 1`. -/
theorem two_mul_exp_two_div_27_lt_one : 2 * (Real.exp 2 / 27) < 1 := by
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [hexp2]
  nlinarith

/-- `2 * Real.exp (-(5 / 6 : ℝ)) < 1`. -/
theorem two_mul_exp_neg_five_sixths_lt_one : 2 * Real.exp (-(5 / 6 : ℝ)) < 1 := by
  have hexp_pos : 0 < Real.exp (5 / 6 : ℝ) := Real.exp_pos _
  have h2_lt : (2 : ℝ) < Real.exp (5 / 6 : ℝ) := by
    have hpow : (2 : ℝ) ^ (6 : ℕ) < Real.exp 1 ^ (5 : ℕ) := by
      have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hnum : (2 : ℝ) ^ (6 : ℕ) < (2.7182818283 : ℝ) ^ (5 : ℕ) := by norm_num
      have hmono : (2.7182818283 : ℝ) ^ (5 : ℕ) < Real.exp 1 ^ (5 : ℕ) :=
        pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      exact hnum.trans hmono
    have heq : Real.exp (5 / 6 : ℝ) ^ (6 : ℕ) = Real.exp 1 ^ (5 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; ring
    have hpow' : (2 : ℝ) ^ (6 : ℕ) < Real.exp (5 / 6 : ℝ) ^ (6 : ℕ) := heq ▸ hpow
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ hexp_pos.le hge 6
    linarith
  rw [Real.exp_neg]
  calc 2 * (Real.exp (5 / 6 : ℝ))⁻¹ = 2 / Real.exp (5 / 6 : ℝ) := by ring
    _ < 1 := (div_lt_one hexp_pos).mpr h2_lt

/-- `2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ)) < 1`. -/
theorem two_mul_exp_neg_bennettRate_three_halves_lt_one :
    2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ)) < 1 := by
  have h_eq : Real.exp (2 * ProbabilityTheory.bennettRate (3 / 2 : ℝ)) =
      (5 / 2 : ℝ) ^ (5 : ℕ) / Real.exp 3 := by
    rw [ProbabilityTheory.bennettRate_def]
    have h15 : (1 : ℝ) + 3 / 2 = 5 / 2 := by norm_num
    rw [h15]
    have hmul : 2 * ((5 / 2 : ℝ) * Real.log (5 / 2 : ℝ) - 3 / 2) =
        (5 : ℕ) * Real.log (5 / 2 : ℝ) - 3 := by norm_num; ring
    rw [hmul, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2)]
  have hexp3 : Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4_lt : (4 : ℝ) < Real.exp (2 * ProbabilityTheory.bennettRate (3 / 2 : ℝ)) := by
    rw [h_eq, lt_div_iff₀ (Real.exp_pos 3), hexp3]
    have hpow : Real.exp 1 ^ (3 : ℕ) < (2.7182818286 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
    have hnum : (4 : ℝ) * (2.7182818286 : ℝ) ^ (3 : ℕ) < (5 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
    linarith
  have h2_lt : (2 : ℝ) < Real.exp (ProbabilityTheory.bennettRate (3 / 2 : ℝ)) := by
    have hsq : Real.exp (ProbabilityTheory.bennettRate (3 / 2 : ℝ)) ^ 2 =
        Real.exp (2 * ProbabilityTheory.bennettRate (3 / 2 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpos : 0 < Real.exp (ProbabilityTheory.bennettRate (3 / 2 : ℝ)) := Real.exp_pos _
    nlinarith
  rw [Real.exp_neg]
  calc 2 * (Real.exp (ProbabilityTheory.bennettRate (3 / 2 : ℝ)))⁻¹
      = 2 / Real.exp (ProbabilityTheory.bennettRate (3 / 2 : ℝ)) := by ring
    _ < 1 := (div_lt_one (Real.exp_pos _)).mpr h2_lt

end DecayConstants

/-! ### 4. Probabilistic tail bounds for all three random models -/

section TailBounds

private lemma card_fin_bool (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by
  simp [Fintype.card_bool, Fintype.card_fin]

private lemma card_prefix_fiber {d k : ℕ} (hkd : k ≤ d) (u : Fin k → Bool) :
    (Finset.univ.filter (fun v : Fin d → Bool ↦ v ∘ Fin.castLE hkd = u)).card = 2 ^ (d - k) := by
  let e : {v : Fin d → Bool // v ∘ Fin.castLE hkd = u} ≃ (Fin (d - k) → Bool) :=
    { toFun := fun v j ↦ v.1 ⟨k + j.1, by omega⟩
      invFun := fun w ↦
        ⟨fun i ↦ if h : i.1 < k then u ⟨i.1, h⟩ else w ⟨i.1 - k, by omega⟩, by
          funext j; simp [Fin.castLE]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; funext i; dsimp only
        split_ifs with h
        · exact (congrFun v.2 ⟨i.1, h⟩).symm
        · exact congrArg v.1 (Fin.ext (by dsimp only; omega))
      right_inv := fun w ↦ by
        funext j
        have hnot : ¬ (k + j.1 < k) := by omega
        simp [hnot] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, card_fin_bool]

private lemma map_prefix_ballsIntoBins {d k n : ℕ} (hkd : k ≤ d) :
    (ballsIntoBinsMeasure d n).map
        (fun (ω : Fin n → (Fin d → Bool)) (i : Fin n) ↦ ω i ∘ Fin.castLE hkd) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → (Fin k → Bool))) := by
  let proj : (Fin n → (Fin d → Bool)) → (Fin n → (Fin k → Bool)) :=
    fun ω i ↦ ω i ∘ Fin.castLE hkd
  have hmeas : Measurable proj := Measurable.of_discrete
  have hfiber_card : ∀ τ : Fin n → (Fin k → Bool),
      (Finset.univ.filter (fun ω : Fin n → (Fin d → Bool) ↦ proj ω = τ)).card =
        (2 ^ (d - k)) ^ n := by
    intro τ
    let S : Fin n → Finset (Fin d → Bool) :=
      fun i ↦ Finset.univ.filter (fun v : Fin d → Bool ↦ v ∘ Fin.castLE hkd = τ i)
    have hEq : Finset.univ.filter (fun ω : Fin n → (Fin d → Bool) ↦ proj ω = τ) =
        Fintype.piFinset S := by
      ext ω; simp [S, proj, Fintype.mem_piFinset, funext_iff]
    rw [hEq, Fintype.card_piFinset]
    have hconst : ∀ i : Fin n, (S i).card = 2 ^ (d - k) := fun i ↦ card_prefix_fiber hkd (τ i)
    simp [hconst]
  refine Measure.ext_of_singleton fun τ ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton τ), ballsIntoBinsMeasure_def,
    ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton]
  have hpre : proj ⁻¹' {τ} =
      ((Finset.univ.filter (fun ω : Fin n → (Fin d → Bool) ↦ proj ω = τ) :
        Finset (Fin n → (Fin d → Bool))) : Set _) := by
    ext ω; simp
  rw [hpre, Measure.count_apply_finset, hfiber_card τ]
  have hcard_d : (Fintype.card (Fin n → (Fin d → Bool)) : ℝ≥0∞) = ((2 ^ d) ^ n : ℕ) := by
    rw [Fintype.card_fun, card_fin_bool, Fintype.card_fin]
  have hcard_k : (Fintype.card (Fin n → (Fin k → Bool)) : ℝ≥0∞) = ((2 ^ k) ^ n : ℕ) := by
    rw [Fintype.card_fun, card_fin_bool, Fintype.card_fin]
  rw [hcard_d, hcard_k]
  have hsplit : (2 ^ d) ^ n = (2 ^ (d - k)) ^ n * (2 ^ k) ^ n := by
    rw [← Nat.mul_pow, ← Nat.pow_add, Nat.sub_add_cancel hkd]
  have hc0 : (((2 ^ (d - k)) ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hctop : (((2 ^ (d - k)) ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hsplit, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), mul_comm ((_ : ℝ≥0∞)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel hc0 hctop, mul_one]

/-- **Balls-into-bins full-cube covering bound**: when `d * 2 ^ d ≤ n`, the probability that
`Set.range ω ≠ Set.univ` under `ballsIntoBinsMeasure d n` is at most `(2 / Real.exp 1) ^ d`. -/
theorem ballsIntoBins_fullCube_compl_le {d n : ℕ} (hdn : d * 2 ^ d ≤ n) :
    (ballsIntoBinsMeasure d n).real {ω : Fin n → (Fin d → Bool) | Set.range ω ≠ Set.univ} ≤
      (2 / Real.exp 1) ^ d := by
  have heq : {ω : Fin n → (Fin d → Bool) | Set.range ω ≠ Set.univ} =
      {ω : Fin n → (Fin d → Bool) | ∃ b : Fin d → Bool, ∀ i : Fin n, ω i ≠ b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ne_eq, Set.eq_univ_iff_forall, not_forall, Set.mem_range,
      not_exists]
  rw [ballsIntoBinsMeasure_def, heq]
  have hbound := ProbabilityTheory.uniformOn_exists_empty_bin_le (B := Fin d → Bool) n
  rw [card_fin_bool] at hbound
  refine hbound.trans ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hdiv : (d : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ d := by
    rw [le_div_iff₀ hpos]
    exact_mod_cast hdn
  have hexp_le : Real.exp (-(n : ℝ) / (2 : ℝ) ^ d) ≤ Real.exp (-(d : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hneg : -(n : ℝ) / (2 : ℝ) ^ d = -((n : ℝ) / (2 : ℝ) ^ d) := by ring
    linarith
  calc ((2 ^ d : ℕ) : ℝ) * Real.exp (-(n : ℝ) / ((2 ^ d : ℕ) : ℝ))
      = (2 : ℝ) ^ d * Real.exp (-(n : ℝ) / (2 : ℝ) ^ d) := by push_cast; rfl
    _ ≤ (2 : ℝ) ^ d * Real.exp (-(d : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ d * (Real.exp (-1)) ^ d := by
        rw [← Real.exp_nat_mul]; congr 2; ring
    _ = (2 * Real.exp (-1)) ^ d := (mul_pow _ _ d).symm
    _ = (2 / Real.exp 1) ^ d := by rw [Real.exp_neg, div_eq_mul_inv]

/-- **Balls-into-bins coordinate-prefix projection bound (Claims 1 & 2)**: for `n < d * 2 ^ d`
and `k = projDim n` (so `k < d`), the probability under `ballsIntoBinsMeasure d n` that
`Set.range ω` fails either `CoversPrefixCube` or `FiberCardLe (6 * d)` is at most
`(2 / Real.exp 1) ^ k + (2 * (Real.exp 2 / 27)) ^ k`. -/
theorem ballsIntoBins_proj_bad_le {d n : ℕ} (hnd : n < d * 2 ^ d) :
    let k := projDim n
    let hkd : k ≤ d := (projDim_lt_of_lt hnd).le
    (ballsIntoBinsMeasure d n).real
        {ω : Fin n → (Fin d → Bool) |
          ¬ (CoversPrefixCube hkd (Set.range ω) ∧ FiberCardLe hkd (6 * d : ℝ) (Set.range ω))} ≤
      (2 / Real.exp 1) ^ k + (2 * (Real.exp 2 / 27)) ^ k := by
  intro k hkd
  have hprob : IsProbabilityMeasure (ballsIntoBinsMeasure d n) :=
    isProbabilityMeasure_ballsIntoBinsMeasure d n
  let proj : (Fin n → (Fin d → Bool)) → (Fin n → (Fin k → Bool)) :=
    fun ω i ↦ ω i ∘ Fin.castLE hkd
  have hmeas : Measurable proj := Measurable.of_discrete
  have hmap : (ballsIntoBinsMeasure d n).map proj =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → (Fin k → Bool))) :=
    map_prefix_ballsIntoBins hkd
  have hk_lt_d : k < d := projDim_lt_of_lt hnd
  have hk_le_n : k * 2 ^ k ≤ n := projDim_mul_two_pow_le n
  have hn_lt_succ : n < (k + 1) * 2 ^ (k + 1) := lt_succ_projDim_mul_two_pow n
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv_ge : (k : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ h2k_pos]
    exact_mod_cast hk_le_n
  have hdiv_lt : 3 * ((n : ℝ) / (2 : ℝ) ^ k) < (6 * d : ℝ) := by
    have hn_real : (n : ℝ) < ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn_lt_succ
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_lt_d
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have hratio : (n : ℝ) / (2 : ℝ) ^ k < 2 * (d : ℝ) := by
      rw [div_lt_iff₀ h2k_pos]; nlinarith
    linarith
  have hclaim1 : (ballsIntoBinsMeasure d n).real
      {ω : Fin n → (Fin d → Bool) | ¬ CoversPrefixCube hkd (Set.range ω)} ≤
      (2 / Real.exp 1) ^ k := by
    have hsub : {ω : Fin n → (Fin d → Bool) | ¬ CoversPrefixCube hkd (Set.range ω)} =
        proj ⁻¹' {τ : Fin n → (Fin k → Bool) | ∃ u : Fin k → Bool, ∀ i : Fin n, τ i ≠ u} := by
      ext ω
      simp only [Set.mem_ofPred_eq, coversPrefixCube_def, not_forall, not_exists, Set.mem_preimage,
        Set.mem_range, proj]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, fun i hi ↦ hu (ω i) ⟨⟨i, rfl⟩, hi⟩⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
      rintro v ⟨⟨i, rfl⟩, hi⟩
      exact hu i hi
    rw [hsub, ← map_measureReal_apply hmeas (Set.toFinite _).measurableSet, hmap]
    have hb := ProbabilityTheory.uniformOn_exists_empty_bin_le (B := Fin k → Bool) n
    rw [card_fin_bool] at hb
    refine hb.trans ?_
    have hexp_le : Real.exp (-(n : ℝ) / (2 : ℝ) ^ k) ≤ Real.exp (-(k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hneg : -(n : ℝ) / (2 : ℝ) ^ k = -((n : ℝ) / (2 : ℝ) ^ k) := by ring
      linarith
    calc ((2 ^ k : ℕ) : ℝ) * Real.exp (-(n : ℝ) / ((2 ^ k : ℕ) : ℝ))
        = (2 : ℝ) ^ k * Real.exp (-(n : ℝ) / (2 : ℝ) ^ k) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ k * Real.exp (-(k : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ k * (Real.exp (-1)) ^ k := by rw [← Real.exp_nat_mul]; congr 2; ring
      _ = (2 * Real.exp (-1)) ^ k := (mul_pow _ _ k).symm
      _ = (2 / Real.exp 1) ^ k := by rw [Real.exp_neg, div_eq_mul_inv]
  have hclaim2 : (ballsIntoBinsMeasure d n).real
      {ω : Fin n → (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) (Set.range ω)} ≤
      (2 * (Real.exp 2 / 27)) ^ k := by
    have hsub : {ω : Fin n → (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) (Set.range ω)} ⊆
        proj ⁻¹' {τ : Fin n → (Fin k → Bool) |
          ∃ u : Fin k → Bool,
            3 * ((n : ℝ) / Fintype.card (Fin k → Bool)) ≤
              ((Finset.univ.filter (fun i : Fin n ↦ τ i = u)).card : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, fiberCardLe_def, not_forall, not_le] at hω
      obtain ⟨u, hu⟩ := hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, card_fin_bool, proj]
      refine ⟨u, ?_⟩
      have hcard_le : {v ∈ Set.range ω | v ∘ Fin.castLE hkd = u}.ncard ≤
          (Finset.univ.filter (fun i : Fin n ↦ ω i ∘ Fin.castLE hkd = u)).card := by
        have himg : {v ∈ Set.range ω | v ∘ Fin.castLE hkd = u} =
            ω '' ((Finset.univ.filter (fun i : Fin n ↦ ω i ∘ Fin.castLE hkd = u) :
              Finset (Fin n)) : Set (Fin n)) := by
          ext v
          simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨i, hi⟩, hvu⟩ ↦ ⟨i, hi.symm ▸ hvu, hi⟩,
            fun ⟨i, hi, hiv⟩ ↦ ⟨⟨i, hiv⟩, hiv ▸ hi⟩⟩
        rw [himg]
        exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset])
      have hcard_real : ({v ∈ Set.range ω | v ∘ Fin.castLE hkd = u}.ncard : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin n ↦ ω i ∘ Fin.castLE hkd = u)).card : ℝ) := by
        exact_mod_cast hcard_le
      have h3 : 3 * ((n : ℝ) / ((2 ^ k : ℕ) : ℝ)) < (6 * d : ℝ) := by simpa using hdiv_lt
      linarith
    have hmon := measureReal_mono (μ := ballsIntoBinsMeasure d n) hsub
    rw [← map_measureReal_apply hmeas (Set.toFinite _).measurableSet, hmap] at hmon
    have hb := ProbabilityTheory.uniformOn_exists_binLoad_ge_three_mul_le (B := Fin k → Bool) n
    have hle := hmon.trans hb
    rw [card_fin_bool] at hle
    refine hle.trans ?_
    have hbase_pos : 0 < Real.exp 2 / 27 := by positivity
    have hbase_le : Real.exp 2 / 27 ≤ 1 := by linarith [two_mul_exp_two_div_27_lt_one]
    have hrpow : (Real.exp 2 / 27) ^ ((n : ℝ) / (2 : ℝ) ^ k) ≤ (Real.exp 2 / 27) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hdiv_ge
    calc ((2 ^ k : ℕ) : ℝ) * (Real.exp 2 / 27) ^ ((n : ℝ) / ((2 ^ k : ℕ) : ℝ))
        = (2 : ℝ) ^ k * (Real.exp 2 / 27) ^ ((n : ℝ) / (2 : ℝ) ^ k) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ k * (Real.exp 2 / 27) ^ (k : ℝ) := by gcongr
      _ = (2 : ℝ) ^ k * (Real.exp 2 / 27) ^ k := by rw [Real.rpow_natCast]
      _ = (2 * (Real.exp 2 / 27)) ^ k := (mul_pow _ _ k).symm
  have hunion :
      {ω : Fin n → (Fin d → Bool) |
          ¬ (CoversPrefixCube hkd (Set.range ω) ∧ FiberCardLe hkd (6 * d : ℝ) (Set.range ω))} =
        {ω : Fin n → (Fin d → Bool) | ¬ CoversPrefixCube hkd (Set.range ω)} ∪
          {ω : Fin n → (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) (Set.range ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [hunion]
  exact (measureReal_union_le _ _).trans (add_le_add hclaim1 hclaim2)

/-- **Binomial small-`p` cardinality tail bound**: whenever `p * 2 ^ d ≤ d`, the probability under
`binomialCubeMeasure d p` that `3 * d ≤ S.ncard` is at most `(Real.exp 2 / 27) ^ d`. -/
theorem binomialCube_small_p_bad_le {d : ℕ} {p : unitInterval}
    (hp : (p : ℝ) * (2 : ℝ) ^ d ≤ d) :
    (binomialCubeMeasure d p).real {S : Set (Fin d → Bool) | (3 * d : ℝ) ≤ (S.ncard : ℝ)} ≤
      (Real.exp 2 / 27) ^ d := by
  have hlaw_nat : HasLaw (Set.ncard : Set (Fin d → Bool) → ℕ) Bin(2 ^ d, p)
      (binomialCubeMeasure d p) := by
    rw [binomialCubeMeasure_def]
    simpa only [card_fin_bool] using
      ProbabilityTheory.hasLaw_ncard_setBernoulli (ι := Fin d → Bool) p
  have hlaw_real : HasLaw (fun S : Set (Fin d → Bool) ↦ (S.ncard : ℝ)) Bin(ℝ, 2 ^ d, p)
      (binomialCubeMeasure d p) :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, 2 ^ d, p) Bin(2 ^ d, p)).fun_comp hlaw_nat
  have hprob : IsProbabilityMeasure (binomialCubeMeasure d p) :=
    isProbabilityMeasure_binomialCubeMeasure d p
  let t : ℝ := Real.log 3
  have ht : 0 ≤ t := Real.log_nonneg (by norm_num)
  have hint := ProbabilityTheory.integrable_exp_mul_of_hasLaw_map_cast_binomial hlaw_real t
  have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf (3 * d : ℝ) ht hint
  have hmgf := ProbabilityTheory.mgf_le_exp_of_hasLaw_map_cast_binomial hlaw_real t
  have hexp_t : Real.exp t = 3 := Real.exp_log (by norm_num : (0 : ℝ) < 3)
  have hmgf_le : mgf (fun S : Set (Fin d → Bool) ↦ (S.ncard : ℝ)) (binomialCubeMeasure d p) t ≤
      Real.exp (2 * (d : ℝ)) := by
    refine hmgf.trans (Real.exp_le_exp.mpr ?_)
    rw [hexp_t]
    have hpow : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by push_cast; rfl
    rw [hpow]
    linarith
  have hcombine :
      Real.exp (-t * (3 * (d : ℝ))) * Real.exp (2 * (d : ℝ)) = (Real.exp 2 / 27) ^ d := by
    rw [← Real.exp_add]
    have h27 : Real.log (27 : ℝ) = 3 * t := by
      dsimp only [t]
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hexp_base : Real.exp (2 - 3 * t) = Real.exp 2 / 27 := by
      rw [Real.exp_sub, ← h27, Real.exp_log (by norm_num : (0 : ℝ) < 27)]
    rw [show -t * (3 * (d : ℝ)) + 2 * (d : ℝ) = (d : ℝ) * (2 - 3 * t) by ring,
      Real.exp_nat_mul, hexp_base]
  calc (binomialCubeMeasure d p).real {S : Set (Fin d → Bool) | (3 * d : ℝ) ≤ (S.ncard : ℝ)}
      ≤ Real.exp (-t * (3 * (d : ℝ))) *
          mgf (fun S : Set (Fin d → Bool) ↦ (S.ncard : ℝ)) (binomialCubeMeasure d p) t := hmarkov
    _ ≤ Real.exp (-t * (3 * (d : ℝ))) * Real.exp (2 * (d : ℝ)) := by gcongr
    _ = (Real.exp 2 / 27) ^ d := hcombine

private lemma binomialCube_covers_compl_le_of_mean_ge {d k : ℕ} (hkd : k ≤ d)
    {p : unitInterval} {r : ℝ} (hr : r * (k : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ (d - k)) :
    (binomialCubeMeasure d p).real {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} ≤
      (2 * Real.exp (-r)) ^ k := by
  have h1 : ∀ u : Fin k → Bool,
      (binomialCubeMeasure d p).real
          {S : Set (Fin d → Bool) | ∀ v ∈ S, v ∘ Fin.castLE hkd ≠ u} ≤
        Real.exp (-r) ^ k := by
    intro u
    let F : Finset (Fin d → Bool) :=
      Finset.univ.filter (fun v : Fin d → Bool ↦ v ∘ Fin.castLE hkd = u)
    have hset : {S : Set (Fin d → Bool) | ∀ v ∈ S, v ∘ Fin.castLE hkd ≠ u} =
        {S : Set (Fin d → Bool) | Disjoint (F : Set (Fin d → Bool)) S} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.disjoint_left, Finset.mem_coe, F, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h v hv hvS ↦ h v hvS hv, fun h v hvS hvu ↦ h hvu hvS⟩
    rw [binomialCubeMeasure_def, hset,
      ProbabilityTheory.setBernoulli_real_disjoint_finset p (Set.subset_univ _),
      card_prefix_fiber hkd u]
    have hnn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
    have hstep : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by linarith [Real.add_one_le_exp (-(p : ℝ))]
    calc (1 - (p : ℝ)) ^ (2 ^ (d - k))
        ≤ Real.exp (-(p : ℝ)) ^ (2 ^ (d - k)) := pow_le_pow_left₀ hnn hstep _
      _ = Real.exp (-((p : ℝ) * (2 : ℝ) ^ (d - k))) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (-(r * (k : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-r) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hunion : {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} =
      ⋃ u ∈ (Finset.univ : Finset (Fin k → Bool)),
        {S : Set (Fin d → Bool) | ∀ v ∈ S, v ∘ Fin.castLE hkd ≠ u} := by
    ext S
    simp [coversPrefixCube_def]
  rw [hunion]
  calc (binomialCubeMeasure d p).real
        (⋃ u ∈ (Finset.univ : Finset (Fin k → Bool)),
          {S : Set (Fin d → Bool) | ∀ v ∈ S, v ∘ Fin.castLE hkd ≠ u})
      ≤ ∑ u ∈ (Finset.univ : Finset (Fin k → Bool)),
          (binomialCubeMeasure d p).real
            {S : Set (Fin d → Bool) | ∀ v ∈ S, v ∘ Fin.castLE hkd ≠ u} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin k → Bool)), Real.exp (-r) ^ k :=
        Finset.sum_le_sum fun u _ ↦ h1 u
    _ = (2 : ℝ) ^ k * Real.exp (-r) ^ k := by simp
    _ = (2 * Real.exp (-r)) ^ k := (mul_pow _ _ k).symm

private lemma binomialCube_fiber_compl_le_of_chernoff {d k : ℕ} (hkd : k ≤ d)
    {p : unitInterval} {c δ : ℝ} (hδ : 0 ≤ δ)
    (hmean_ge : (k : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ (d - k))
    (hc_ge : (1 + δ) * ((p : ℝ) * (2 : ℝ) ^ (d - k)) ≤ c) :
    (binomialCubeMeasure d p).real {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd c S} ≤
      (2 * Real.exp (-ProbabilityTheory.bennettRate δ)) ^ k := by
  have hprob : IsProbabilityMeasure (binomialCubeMeasure d p) :=
    isProbabilityMeasure_binomialCubeMeasure d p
  have h1 : ∀ u : Fin k → Bool,
      (binomialCubeMeasure d p).real
          {S : Set (Fin d → Bool) | c < ({v ∈ S | v ∘ Fin.castLE hkd = u}.ncard : ℝ)} ≤
        Real.exp (-ProbabilityTheory.bennettRate δ) ^ k := by
    intro u
    let F : Finset (Fin d → Bool) :=
      Finset.univ.filter (fun v : Fin d → Bool ↦ v ∘ Fin.castLE hkd = u)
    have hlaw : HasLaw (fun S : Set (Fin d → Bool) ↦ (S ∩ (F : Set (Fin d → Bool))).ncard)
        Bin(2 ^ (d - k), p) (binomialCubeMeasure d p) := by
      rw [binomialCubeMeasure_def]
      simpa only [F, card_prefix_fiber hkd u] using
        ProbabilityTheory.hasLaw_ncard_inter_setBernoulli p
          (Set.subset_univ (F : Set (Fin d → Bool)))
    have hchernoff :=
      ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial hlaw hδ
    have hsub : {S : Set (Fin d → Bool) | c < ({v ∈ S | v ∘ Fin.castLE hkd = u}.ncard : ℝ)} ⊆
        {S : Set (Fin d → Bool) |
          (1 + δ) * ((p : ℝ) * ((2 ^ (d - k) : ℕ) : ℝ)) ≤
            ((S ∩ (F : Set (Fin d → Bool))).ncard : ℝ)} := by
      intro S hS
      simp only [Set.mem_ofPred_eq] at hS ⊢
      have hset_eq : {v ∈ S | v ∘ Fin.castLE hkd = u} = S ∩ (F : Set (Fin d → Bool)) := by
        ext v; simp [F]
      rw [hset_eq] at hS
      have hpow : ((2 ^ (d - k) : ℕ) : ℝ) = (2 : ℝ) ^ (d - k) := by push_cast; rfl
      rw [hpow]; linarith
    refine (measureReal_mono hsub).trans (hchernoff.trans ?_)
    have hrate_nn : 0 ≤ ProbabilityTheory.bennettRate δ := ProbabilityTheory.bennettRate_nonneg hδ
    have hpow : ((2 ^ (d - k) : ℕ) : ℝ) = (2 : ℝ) ^ (d - k) := by push_cast; rfl
    rw [hpow]
    calc Real.exp (-((p : ℝ) * (2 : ℝ) ^ (d - k)) * ProbabilityTheory.bennettRate δ)
        ≤ Real.exp (-(k : ℝ) * ProbabilityTheory.bennettRate δ) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-ProbabilityTheory.bennettRate δ) ^ k := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hunion : {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd c S} =
      ⋃ u ∈ (Finset.univ : Finset (Fin k → Bool)),
        {S : Set (Fin d → Bool) | c < ({v ∈ S | v ∘ Fin.castLE hkd = u}.ncard : ℝ)} := by
    ext S; simp [fiberCardLe_def]
  rw [hunion]
  calc (binomialCubeMeasure d p).real
        (⋃ u ∈ (Finset.univ : Finset (Fin k → Bool)),
          {S : Set (Fin d → Bool) | c < ({v ∈ S | v ∘ Fin.castLE hkd = u}.ncard : ℝ)})
      ≤ ∑ u ∈ (Finset.univ : Finset (Fin k → Bool)),
          (binomialCubeMeasure d p).real
            {S : Set (Fin d → Bool) | c < ({v ∈ S | v ∘ Fin.castLE hkd = u}.ncard : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin k → Bool)),
          Real.exp (-ProbabilityTheory.bennettRate δ) ^ k :=
        Finset.sum_le_sum fun u _ ↦ h1 u
    _ = (2 : ℝ) ^ k * Real.exp (-ProbabilityTheory.bennettRate δ) ^ k := by simp
    _ = (2 * Real.exp (-ProbabilityTheory.bennettRate δ)) ^ k := (mul_pow _ _ k).symm

private lemma binomial_floor_mean_bounds {d : ℕ} (hd : 2 ≤ d) (p : unitInterval) :
    let m := Nat.floor ((p : ℝ) * (2 : ℝ) ^ d)
    let k := projDim m
    (k : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ (d - k) ∧
      (p : ℝ) * (2 : ℝ) ^ (d - k) < 2 * ((k + 1 : ℕ) : ℝ) := by
  intro m k
  have hk_lt_d : k < d := projDim_floor_lt hd p
  have hkd : k ≤ d := hk_lt_d.le
  have hnn : 0 ≤ (p : ℝ) * (2 : ℝ) ^ d := mul_nonneg (unitInterval.nonneg p) (by positivity)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsplit : (2 : ℝ) ^ d = (2 : ℝ) ^ k * (2 : ℝ) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkd]
  have hmul : (p : ℝ) * (2 : ℝ) ^ d = ((p : ℝ) * (2 : ℝ) ^ (d - k)) * (2 : ℝ) ^ k := by
    rw [hsplit]; ring
  constructor
  · have h1 : (k : ℝ) * (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast projDim_mul_two_pow_le m
    have h2 : (m : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ d := Nat.floor_le hnn
    exact le_of_mul_le_mul_right (by linarith) h2k_pos
  · have hsucc_le : m + 1 ≤ (k + 1) * 2 ^ (k + 1) :=
      Nat.succ_le_of_lt (lt_succ_projDim_mul_two_pow m)
    have h1 : (p : ℝ) * (2 : ℝ) ^ d < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (m : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by exact_mod_cast hsucc_le
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    exact lt_of_mul_lt_mul_right (by nlinarith) h2k_pos.le

/-- **Binomial large-`p` Claim 1 bound**: for `2 ≤ d` and `p : unitInterval`, setting
`m = ⌊p * 2 ^ d⌋₊` and `k = projDim m` (so `k < d`), the probability under `binomialCubeMeasure d p`
that `CoversPrefixCube` fails is at most `(2 / Real.exp 1) ^ k`. -/
theorem binomialCube_large_p_covers_compl_le {d : ℕ} (hd : 2 ≤ d) (p : unitInterval) :
    let m := Nat.floor ((p : ℝ) * (2 : ℝ) ^ d)
    let k := projDim m
    let hkd : k ≤ d := (projDim_floor_lt hd p).le
    (binomialCubeMeasure d p).real {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} ≤
      (2 / Real.exp 1) ^ k := by
  intro m k hkd
  have hmean := (binomial_floor_mean_bounds hd p).1
  have hbound := binomialCube_covers_compl_le_of_mean_ge hkd (r := 1) (by simpa using hmean)
  simpa only [Real.exp_neg, div_eq_mul_inv] using hbound

/-- **Binomial large-`p` Claim 2 bound**: for `2 ≤ d` and `p : unitInterval`, setting
`m = ⌊p * 2 ^ d⌋₊` and `k = projDim m` (so `k < d`), the probability under `binomialCubeMeasure d p`
that `FiberCardLe (6 * d)` fails is at most `(2 * (Real.exp 2 / 27)) ^ k`. -/
theorem binomialCube_large_p_fiber_compl_le {d : ℕ} (hd : 2 ≤ d) (p : unitInterval) :
    let m := Nat.floor ((p : ℝ) * (2 : ℝ) ^ d)
    let k := projDim m
    let hkd : k ≤ d := (projDim_floor_lt hd p).le
    (binomialCubeMeasure d p).real {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) S} ≤
      (2 * (Real.exp 2 / 27)) ^ k := by
  intro m k hkd
  have hk_lt_d : k < d := projDim_floor_lt hd p
  have ⟨hlo, hhi⟩ := binomial_floor_mean_bounds hd p
  have hk1_le_d : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_lt_d
  have hc_ge : (1 + (2 : ℝ)) * ((p : ℝ) * (2 : ℝ) ^ (d - k)) ≤ (6 * d : ℝ) := by linarith
  have hbound := binomialCube_fiber_compl_le_of_chernoff hkd (δ := 2) (by norm_num) hlo hc_ge
  have hrate : Real.exp (-ProbabilityTheory.bennettRate 2) = Real.exp 2 / 27 := by
    simpa using ProbabilityTheory.exp_neg_mul_bennettRate_two 1
  simpa only [hrate] using hbound

/-- **Binomial large-`p` combined projection bound (Claims 1 & 2)**: for `2 ≤ d` and
`p : unitInterval`, setting `m = ⌊p * 2 ^ d⌋₊` and `k = projDim m` (so `k < d`), the probability
under `binomialCubeMeasure d p` that either `CoversPrefixCube` or `FiberCardLe (6 * d)` fails is at
most `(2 / Real.exp 1) ^ k + (2 * (Real.exp 2 / 27)) ^ k`. -/
theorem binomialCube_large_p_proj_bad_le {d : ℕ} (hd : 2 ≤ d) (p : unitInterval) :
    let m := Nat.floor ((p : ℝ) * (2 : ℝ) ^ d)
    let k := projDim m
    let hkd : k ≤ d := (projDim_floor_lt hd p).le
    (binomialCubeMeasure d p).real
        {S : Set (Fin d → Bool) | ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} ≤
      (2 / Real.exp 1) ^ k + (2 * (Real.exp 2 / 27)) ^ k := by
  intro m k hkd
  have hunion :
      {S : Set (Fin d → Bool) | ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} =
        {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} ∪
          {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) S} := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [hunion]
  exact (measureReal_union_le _ _).trans
    (add_le_add (binomialCube_large_p_covers_compl_le hd p)
      (binomialCube_large_p_fiber_compl_le hd p))

/-- **Uniform model coordinate-prefix projection bound (Claims 1 & 2)**: for `14 ≤ d`, `24 * d < n`,
and `n ≤ 2 ^ d`, setting `k = projDim n` (so `k < d`), the probability under
`uniformCubeMeasure d n` that either `CoversPrefixCube` or `FiberCardLe (6 * d)` fails is at most
`2 * (2 * Real.exp (-(5 / 6))) ^ k + 2 * (2 * Real.exp (-bennettRate (3 / 2))) ^ k`. -/
theorem uniformCube_proj_bad_le {d n : ℕ} (hd : 14 ≤ d) (hlo : 24 * d < n) (hhi : n ≤ 2 ^ d) :
    let k := projDim n
    let hkd : k ≤ d := (projDim_lt_of_le_two_pow (by omega) hhi).le
    (uniformCubeMeasure d n).real
        {S : Set (Fin d → Bool) | ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} ≤
      2 * (2 * Real.exp (-(5 / 6 : ℝ))) ^ k +
        2 * (2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ))) ^ k := by
  intro k hkd
  have hk_lt_d : k < d := projDim_lt_of_le_two_pow (by omega) hhi
  have hn1 : 1 ≤ n := by omega
  have hn_card : n ≤ Fintype.card (Fin d → Bool) := by rwa [card_fin_bool]
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsplit : (2 : ℝ) ^ d = (2 : ℝ) ^ k * (2 : ℝ) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkd]
  have hn_le_2d : (n : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hhi
  have h3sqrt : 3 * Real.sqrt n ≤ (n : ℝ) / 6 := by
    have hn_real : (324 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 324 ≤ n)
    have h18 : (18 : ℝ) ≤ Real.sqrt n := by
      have h324 : (18 : ℝ) = Real.sqrt 324 := by
        rw [show (324 : ℝ) = 18 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h324]; exact Real.sqrt_le_sqrt hn_real
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    nlinarith [Real.sqrt_nonneg n]
  let p₁ : unitInterval :=
    ⟨((n : ℝ) - 3 * Real.sqrt n) / (2 : ℝ) ^ d,
      div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) h2d_pos.le,
      (div_le_one h2d_pos).mpr (by linarith [Real.sqrt_nonneg n])⟩
  let p₂ : unitInterval :=
    ⟨min 1 (((n : ℝ) + 3 * Real.sqrt n) / (2 : ℝ) ^ d),
      le_min (by norm_num) (div_nonneg (by positivity) h2d_pos.le), min_le_left _ _⟩
  have hp1_mul_2d : (p₁ : ℝ) * (2 : ℝ) ^ d = (n : ℝ) - 3 * Real.sqrt n :=
    div_mul_cancel₀ _ h2d_pos.ne'
  have hp2_mul_2d : (p₂ : ℝ) * (2 : ℝ) ^ d = min ((2 : ℝ) ^ d) ((n : ℝ) + 3 * Real.sqrt n) := by
    dsimp only [p₂]
    rw [min_mul_of_nonneg _ _ h2d_pos.le, one_mul, div_mul_cancel₀ _ h2d_pos.ne']
  have hcard_cast : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
    rw [card_fin_bool]; push_cast; rfl
  have hhalf1 : (1 / 2 : ℝ) ≤ Bin(Fintype.card (Fin d → Bool), p₁).real {j : ℕ | j ≤ n} :=
    ProbabilityTheory.half_le_binomial_real_le_of_mean_le hn1 hn_card
      (by rw [hcard_cast, hp1_mul_2d]; exact le_max_right _ _)
  have hhalf2 : (1 / 2 : ℝ) ≤ Bin(Fintype.card (Fin d → Bool), p₂).real {j : ℕ | n ≤ j} :=
    ProbabilityTheory.half_le_binomial_real_ge_of_mean_ge hn1 hn_card
      (by rw [hcard_cast, hp2_mul_2d])
  have hk_le : (k : ℝ) * (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast projDim_mul_two_pow_le n
  have hclaim1 : (uniformCubeMeasure d n).real
      {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} ≤
      2 * (2 * Real.exp (-(5 / 6 : ℝ))) ^ k := by
    have hjlr := ProbabilityTheory.uniformSetMeasure_real_compl_mul_binomial_le_of_isUpperSet
      (isUpperSet_coversPrefixCube hkd) hn_card p₁
    have hmean1 : (5 / 6 : ℝ) * (k : ℝ) ≤ (p₁ : ℝ) * (2 : ℝ) ^ (d - k) := by
      have h1 : ((p₁ : ℝ) * (2 : ℝ) ^ (d - k)) * (2 : ℝ) ^ k = (n : ℝ) - 3 * Real.sqrt n := by
        rw [← hp1_mul_2d, hsplit]; ring
      exact le_of_mul_le_mul_right (by linarith) h2k_pos
    have hbin1 := binomialCube_covers_compl_le_of_mean_ge hkd hmean1
    rw [uniformCubeMeasure_def]
    rw [binomialCubeMeasure_def] at hbin1
    have hnn : 0 ≤ (ProbabilityTheory.uniformSetMeasure (Fin d → Bool) n).real
        {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} := measureReal_nonneg
    change Bin(Fintype.card (Fin d → Bool), p₁).real {j : ℕ | j ≤ n} *
        (ProbabilityTheory.uniformSetMeasure (Fin d → Bool) n).real
          {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} ≤
        (setBer((Set.univ : Set (Fin d → Bool)), p₁)).real
          {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} at hjlr
    nlinarith
  have hclaim2 : (uniformCubeMeasure d n).real
      {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) S} ≤
      2 * (2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ))) ^ k := by
    have hjlr := ProbabilityTheory.uniformSetMeasure_real_compl_mul_binomial_le_of_isLowerSet
      (isLowerSet_fiberCardLe hkd (6 * d : ℝ)) hn_card p₂
    have hp2_mul : ((p₂ : ℝ) * (2 : ℝ) ^ (d - k)) * (2 : ℝ) ^ k =
        min ((2 : ℝ) ^ d) ((n : ℝ) + 3 * Real.sqrt n) := by
      rw [← hp2_mul_2d, hsplit]; ring
    have hmean2_lo : (k : ℝ) ≤ (p₂ : ℝ) * (2 : ℝ) ^ (d - k) := by
      have hn_le_min : (n : ℝ) ≤ min ((2 : ℝ) ^ d) ((n : ℝ) + 3 * Real.sqrt n) :=
        le_min hn_le_2d (by linarith [Real.sqrt_nonneg n])
      exact le_of_mul_le_mul_right (by linarith) h2k_pos
    have hmean2_hi : (1 + (3 / 2 : ℝ)) * ((p₂ : ℝ) * (2 : ℝ) ^ (d - k)) ≤ (6 * d : ℝ) := by
      have hmin_le : ((p₂ : ℝ) * (2 : ℝ) ^ (d - k)) * (2 : ℝ) ^ k ≤ (7 / 6 : ℝ) * (n : ℝ) := by
        rw [hp2_mul]; exact (min_le_right _ _).trans (by linarith)
      have hn_lt : (n : ℝ) < ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast lt_succ_projDim_mul_two_pow n
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_lt_d
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      have hmu_le : (p₂ : ℝ) * (2 : ℝ) ^ (d - k) ≤ (7 / 3 : ℝ) * (d : ℝ) :=
        le_of_mul_le_mul_right (by nlinarith) h2k_pos
      linarith
    have hbin2 := binomialCube_fiber_compl_le_of_chernoff hkd (δ := 3 / 2)
      (by norm_num) hmean2_lo hmean2_hi
    rw [uniformCubeMeasure_def]
    rw [binomialCubeMeasure_def] at hbin2
    have hnn : 0 ≤ (ProbabilityTheory.uniformSetMeasure (Fin d → Bool) n).real
        {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) S} := measureReal_nonneg
    change Bin(Fintype.card (Fin d → Bool), p₂).real {j : ℕ | n ≤ j} *
        (ProbabilityTheory.uniformSetMeasure (Fin d → Bool) n).real
          {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) S} ≤
        (setBer((Set.univ : Set (Fin d → Bool)), p₂)).real
          {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) S} at hjlr
    nlinarith
  have hunion :
      {S : Set (Fin d → Bool) | ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} =
        {S : Set (Fin d → Bool) | ¬ CoversPrefixCube hkd S} ∪
          {S : Set (Fin d → Bool) | ¬ FiberCardLe hkd (6 * d : ℝ) S} := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [hunion]
  exact (measureReal_union_le _ _).trans (add_le_add hclaim1 hclaim2)

end TailBounds

end Papers.arxiv_2207_03627

