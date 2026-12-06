module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernst Schulte-Geers and Bo Waggoner, "Balls and Bins - Simple Concentration Bounds",
arXiv:2205.14494, https://arxiv.org/abs/2205.14494. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2205_14494.Defs

/-!
# Uniform Distributions, Load Norms, Critical Thresholds, and Witnesses

This module establishes the analytic load-norm and threshold machinery for `arXiv:2205.14494`:

- **Uniform distributions and `ℓ^k` load norms**: `Papers.«arxiv-2205.14494».uniformSimplex`,
  `Papers.«arxiv-2205.14494».loadNormIn`, `Papers.«arxiv-2205.14494».loadNorm`, and
  `Papers.«arxiv-2205.14494».pmfLoadNorm`, with positivity, `[0, 1]` bounds for `1 ≤ k`, antitone
  dependence on `k`, and finite-exhaustion convergence.
- **Control parameter and critical thresholds**: `Papers.«arxiv-2205.14494».ballsBinsRho`
  (`ρ_{m, k} = m * ‖p‖_k / k`), `Papers.«arxiv-2205.14494».criticalBalls` (`m^* = k / ‖p‖_k`), and
  `Papers.«arxiv-2205.14494».criticalLoad` (`k^* ∈ [1, ∞)` solving `k^* / ‖p‖_{k^*} = m` for `1 ≤
  m`).
- **Non-vacuity witnesses**: concrete non-uniform simplex (`Fin 3`) and infinite-support `PMF ℕ`
  witnesses (`Papers.«arxiv-2205.14494».exists_fin3_nonuniform_simplex_witness` and
  `Papers.«arxiv-2205.14494».exists_pmf_infinite_support_witness`).

## Main declarations

* `Papers.«arxiv-2205.14494».uniformSimplex`, `Papers.«arxiv-2205.14494».loadNormIn`,
  `Papers.«arxiv-2205.14494».loadNorm`, `Papers.«arxiv-2205.14494».pmfLoadNorm`
* `Papers.«arxiv-2205.14494».ballsBinsRho`, `Papers.«arxiv-2205.14494».criticalBalls`,
  `Papers.«arxiv-2205.14494».criticalLoad`
* `Papers.«arxiv-2205.14494».exists_fin3_nonuniform_simplex_witness`,
  `Papers.«arxiv-2205.14494».exists_pmf_infinite_support_witness`

## Source correspondence

Formalizes the load norms, control parameter, critical load/balls thresholds, and uniform
calculations of `arXiv:2205.14494` (`max-loaded-bin_fin.tex`):

* Section 1 (lines 72–87, Equation (1)): `Papers.«arxiv-2205.14494».loadNorm`,
  `Papers.«arxiv-2205.14494».ballsBinsRho`, `Papers.«arxiv-2205.14494».criticalLoad`,
  `Papers.«arxiv-2205.14494».criticalBalls`.
* Section 1.1 (lines 126–147, 195–196): `Papers.«arxiv-2205.14494».uniformSimplex`,
  `Papers.«arxiv-2205.14494».loadNorm_uniformSimplex`,
  `Papers.«arxiv-2205.14494».ballsBinsRho_uniformSimplex`.
* Section 6 (lines 574–601): `Papers.«arxiv-2205.14494».loadNormIn`,
  `Papers.«arxiv-2205.14494».pmfLoadNorm`,
  `Papers.«arxiv-2205.14494».tendsto_pmfLoadNorm_exhaustion`.

-/

public section

noncomputable section

open Convexity Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14494

/-! ### Uniform distribution and load norms -/

section LoadNorm

variable {ι : Type*}

/-- The uniform probability distribution on `Fin n` (for `n ≥ 1`) in `StdSimplex ℝ≥0 (Fin n)`. -/
def uniformSimplex (n : ℕ) [NeZero n] : Convexity.StdSimplex ℝ≥0 (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (n : ℝ≥0)⁻¹
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [NeZero.ne n]

/-- Each coordinate weight of `uniformSimplex n` is `(n : ℝ≥0)⁻¹`. -/
@[simp, grind =]
theorem uniformSimplex_weights_apply (n : ℕ) [NeZero n] (i : Fin n) :
    (uniformSimplex n).weights i = (n : ℝ≥0)⁻¹ := by
  simp [uniformSimplex]

/-- Each coordinate weight of `uniformSimplex n` coerced to `ℝ` is `(n : ℝ)⁻¹`. -/
theorem uniformSimplex_weights_coe_real (n : ℕ) [NeZero n] (i : Fin n) :
    ((uniformSimplex n).weights i : ℝ) = (n : ℝ)⁻¹ := by
  simp

/-- The `k`-norm of a probability vector restricted to a finite subset of bins `S`:
`(∑ i ∈ S, (p.weights i : ℝ) ^ k) ^ (1 / k)`. -/
def loadNormIn (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) (k : ℝ) : ℝ :=
  (∑ i ∈ S, (p.weights i : ℝ) ^ k) ^ (1 / k)

/-- Unfolding formula for `loadNormIn`. -/
theorem loadNormIn_def (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) (k : ℝ) :
    loadNormIn p S k = (∑ i ∈ S, (p.weights i : ℝ) ^ k) ^ (1 / k) := (rfl)

/-- On the empty bin set, `loadNormIn` vanishes for `0 < k`. -/
@[simp, grind =]
theorem loadNormIn_empty (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ} (hk : 0 < k) :
    loadNormIn p ∅ k = 0 := by
  rw [loadNormIn_def, Finset.sum_empty, Real.zero_rpow (one_div_pos.mpr hk).ne']

/-- `loadNormIn` is always nonnegative. -/
theorem loadNormIn_nonneg (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) (k : ℝ) :
    0 ≤ loadNormIn p S k :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (p.weights _).coe_nonneg _) _

/-- For `0 < k`, `loadNormIn p S k` is strictly positive iff `S` contains a bin with positive
weight. -/
theorem loadNormIn_pos_iff (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) {k : ℝ} (hk : 0 < k) :
    0 < loadNormIn p S k ↔ ∃ i ∈ S, 0 < p.weights i := by
  have hsum_pos : 0 < ∑ i ∈ S, (p.weights i : ℝ) ^ k ↔ ∃ i ∈ S, 0 < p.weights i := by
    rw [Finset.sum_pos_iff_of_nonneg fun i _ ↦ Real.rpow_nonneg (p.weights i).coe_nonneg _]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra h0
      have h0' : (p.weights i : ℝ) = 0 := le_antisymm (not_lt.mp (by exact_mod_cast h0))
        (p.weights i).coe_nonneg
      rw [h0', Real.zero_rpow hk.ne'] at h
      exact lt_irrefl 0 h
    · exact Real.rpow_pos_of_pos (by exact_mod_cast h) _
  refine ⟨fun h ↦ hsum_pos.mp ?_, fun h ↦ Real.rpow_pos_of_pos (hsum_pos.mpr h) _⟩
  by_contra hle
  have h0 : ∑ i ∈ S, (p.weights i : ℝ) ^ k = 0 := le_antisymm (not_lt.mp hle)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (p.weights _).coe_nonneg _)
  rw [loadNormIn_def, h0, Real.zero_rpow (one_div_pos.mpr hk).ne'] at h
  exact lt_irrefl 0 h

/-- Raising `loadNormIn p S k` to the real power `k` (for `0 < k`) recovers the `k`-th power sum. -/
theorem loadNormIn_rpow (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) {k : ℝ} (hk : 0 < k) :
    loadNormIn p S k ^ k = ∑ i ∈ S, (p.weights i : ℝ) ^ k := by
  rw [loadNormIn_def, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (p.weights _).coe_nonneg _), one_div_mul_cancel hk.ne', Real.rpow_one]

/-- Raising `loadNormIn p S k` to the natural power `k` (for `1 ≤ k`) recovers the `k`-th power
sum. -/
theorem loadNormIn_pow (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) {k : ℕ} (hk : 1 ≤ k) :
    loadNormIn p S k ^ k = ∑ i ∈ S, (p.weights i : ℝ) ^ k := by
  simpa only [← Real.rpow_natCast] using loadNormIn_rpow p S (Nat.cast_pos.mpr hk)

private lemma sum_simplex_weights_le_one (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) :
    ∑ i ∈ S, (p.weights i : ℝ) ≤ 1 := by
  classical
  have hle : ∑ i ∈ S, p.weights i ≤ ∑ i ∈ S ∪ p.weights.support, p.weights i :=
    Finset.sum_le_sum_of_subset Finset.subset_union_left
  have htot : ∑ i ∈ S ∪ p.weights.support, p.weights i = 1 := by
    rw [← p.total, Finsupp.sum]
    symm
    exact Finset.sum_subset Finset.subset_union_right fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi
  exact_mod_cast hle.trans_eq htot

/-- For `1 ≤ k`, `loadNormIn p S k ≤ 1`. -/
theorem loadNormIn_le_one (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) {k : ℝ} (hk : 1 ≤ k) :
    loadNormIn p S k ≤ 1 := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hsum_le : ∑ i ∈ S, (p.weights i : ℝ) ^ k ≤ 1 := by
    calc
      ∑ i ∈ S, (p.weights i : ℝ) ^ k ≤ ∑ i ∈ S, (p.weights i : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hw1 : (p.weights i : ℝ) ≤ 1 := by exact_mod_cast p.weights_apply_le_one i
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (p.weights i).coe_nonneg hw1 zero_le_one hk
      _ ≤ 1 := sum_simplex_weights_le_one p S
  exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (p.weights _).coe_nonneg _)
    hsum_le (one_div_pos.mpr hk_pos).le

/-- `loadNormIn p S` is antitone in `k` on `(0, ∞)`. -/
theorem loadNormIn_antitone (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) : loadNormIn p S k₂ ≤ loadNormIn p S k₁ := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  rcases (loadNormIn_nonneg p S k₂).eq_or_lt with h0 | hpos
  · exact h0 ▸ loadNormIn_nonneg p S k₁
  set M : ℝ := loadNormIn p S k₂
  have hM_sum : ∑ i ∈ S, (p.weights i : ℝ) ^ k₂ = M ^ k₂ := (loadNormIn_rpow p S hk₂).symm
  have hle_M : ∀ i ∈ S, (p.weights i : ℝ) ≤ M := fun i hi ↦
    (Real.rpow_le_rpow_iff (p.weights i).coe_nonneg hpos.le hk₂).mp
      (hM_sum ▸ Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (p.weights j).coe_nonneg _) hi)
  have hdiv : 1 ≤ (∑ i ∈ S, (p.weights i : ℝ) ^ k₁) / M ^ k₁ := calc
    1 = ∑ i ∈ S, ((p.weights i : ℝ) / M) ^ k₂ := by
      simp_rw [Real.div_rpow (p.weights _).coe_nonneg hpos.le, ← Finset.sum_div, hM_sum,
        div_self (Real.rpow_pos_of_pos hpos k₂).ne']
    _ ≤ ∑ i ∈ S, ((p.weights i : ℝ) / M) ^ k₁ := Finset.sum_le_sum fun i hi ↦
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (p.weights i).coe_nonneg hpos.le)
        ((div_le_one hpos).mpr (hle_M i hi)) hk₁.le hk
    _ = (∑ i ∈ S, (p.weights i : ℝ) ^ k₁) / M ^ k₁ := by
      simp_rw [Real.div_rpow (p.weights _).coe_nonneg hpos.le, ← Finset.sum_div]
  have hsum_le : M ^ k₁ ≤ ∑ i ∈ S, (p.weights i : ℝ) ^ k₁ :=
    (one_le_div (Real.rpow_pos_of_pos hpos k₁)).mp hdiv
  calc
    M = (M ^ k₁) ^ (1 / k₁) := by
      rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hk₁.ne', Real.rpow_one]
    _ ≤ loadNormIn p S k₁ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hsum_le (one_div_pos.mpr hk₁).le

/-- For `0 < k`, `loadNormIn` is monotone in the subset `S`. -/
theorem loadNormIn_mono_set (p : Convexity.StdSimplex ℝ≥0 ι) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂)
    {k : ℝ} (hk : 0 < k) : loadNormIn p S₁ k ≤ loadNormIn p S₂ k :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (p.weights _).coe_nonneg _)
    (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦
      Real.rpow_nonneg (p.weights _).coe_nonneg _) (one_div_pos.mpr hk).le

/-- Every weight in `S` is bounded above by `loadNormIn p S k` for `0 < k`. -/
theorem le_loadNormIn_of_mem (p : Convexity.StdSimplex ℝ≥0 ι) {S : Finset ι} {i : ι}
    (hi : i ∈ S) {k : ℝ} (hk : 0 < k) : (p.weights i : ℝ) ≤ loadNormIn p S k := by
  have hle : (p.weights i : ℝ) ^ k ≤ ∑ j ∈ S, (p.weights j : ℝ) ^ k :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (p.weights j).coe_nonneg _) hi
  calc
    (p.weights i : ℝ) = ((p.weights i : ℝ) ^ k) ^ (1 / k) := by
      rw [← Real.rpow_mul (p.weights i).coe_nonneg, mul_one_div_cancel hk.ne', Real.rpow_one]
    _ ≤ loadNormIn p S k :=
      Real.rpow_le_rpow (Real.rpow_nonneg (p.weights i).coe_nonneg _) hle (one_div_pos.mpr hk).le

/-- Bundle `loadNormIn p S k` as a `unitInterval` parameter for `1 ≤ k`. -/
@[expose] def loadNormInToUnitInterval (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι)
    (k : ℝ) (hk : 1 ≤ k) : unitInterval :=
  ⟨loadNormIn p S k, loadNormIn_nonneg p S k, loadNormIn_le_one p S hk⟩

/-- The real value of `loadNormInToUnitInterval` is `loadNormIn`. -/
@[simp, grind =]
theorem coe_loadNormInToUnitInterval (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι)
    (k : ℝ) (hk : 1 ≤ k) : (loadNormInToUnitInterval p S k hk : ℝ) = loadNormIn p S k := (rfl)

/-- The `k`-norm `‖p‖_k := (∑ i, p_i ^ k) ^ (1 / k)` of a probability vector `p` over `ι`. -/
def loadNorm [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) : ℝ :=
  loadNormIn p Finset.univ k

/-- Unfolding formula for `loadNorm`. -/
theorem loadNorm_def [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) :
    loadNorm p k = loadNormIn p Finset.univ k := (rfl)

/-- `loadNorm p k` is always nonnegative. -/
theorem loadNorm_nonneg [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) :
    0 ≤ loadNorm p k :=
  loadNormIn_nonneg p Finset.univ k

/-- For `0 < k`, `loadNorm p k` is strictly positive for every `p : Convexity.StdSimplex ℝ≥0 ι`. -/
theorem loadNorm_pos [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ} (hk : 0 < k) :
    0 < loadNorm p k := by
  rw [loadNorm_def, loadNormIn_pos_iff p Finset.univ hk]
  by_contra h0
  push Not at h0
  have hsum : ∑ i : ι, p.weights i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i (Finset.mem_univ i)) bot_le
  rw [p.total_of_fintype] at hsum
  exact one_ne_zero hsum

/-- At `k = 1`, `loadNorm p 1 = 1`. -/
@[simp, grind =]
theorem loadNorm_one [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) : loadNorm p 1 = 1 := by
  have hsum : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  simp [loadNorm_def, loadNormIn_def, hsum]

/-- Raising `loadNorm p k` to `k` (`0 < k`) recovers `∑ i, (p.weights i : ℝ) ^ k`. -/
theorem loadNorm_rpow [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ} (hk : 0 < k) :
    loadNorm p k ^ k = ∑ i : ι, (p.weights i : ℝ) ^ k :=
  loadNormIn_rpow p Finset.univ hk

/-- Raising `loadNorm p k` to `k : ℕ` (`1 ≤ k`) recovers `∑ i, (p.weights i : ℝ) ^ k`. -/
theorem loadNorm_pow [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℕ} (hk : 1 ≤ k) :
    loadNorm p k ^ k = ∑ i : ι, (p.weights i : ℝ) ^ k :=
  loadNormIn_pow p Finset.univ hk

/-- For `1 ≤ k`, `loadNorm p k ≤ 1`. -/
theorem loadNorm_le_one [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ} (hk : 1 ≤ k) :
    loadNorm p k ≤ 1 :=
  loadNormIn_le_one p Finset.univ hk

/-- `loadNorm p` is antitone in `k` on `(0, ∞)`. -/
theorem loadNorm_antitone [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) : loadNorm p k₂ ≤ loadNorm p k₁ :=
  loadNormIn_antitone p Finset.univ hk₁ hk

/-- Every coordinate weight is bounded above by `loadNorm p k` for `0 < k`. -/
theorem le_loadNorm [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ} (hk : 0 < k) (i : ι) :
    (p.weights i : ℝ) ≤ loadNorm p k :=
  le_loadNormIn_of_mem p (Finset.mem_univ i) hk

/-- `loadNormIn p S k ≤ loadNorm p k` for `0 < k`. -/
theorem loadNormIn_le_loadNorm [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι)
    {k : ℝ} (hk : 0 < k) : loadNormIn p S k ≤ loadNorm p k :=
  loadNormIn_mono_set p (Finset.subset_univ S) hk

/-- Bundle `loadNorm p k` as a `unitInterval` parameter for `1 ≤ k`. -/
@[expose] def loadNormToUnitInterval [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι)
    (k : ℝ) (hk : 1 ≤ k) : unitInterval :=
  loadNormInToUnitInterval p Finset.univ k hk

/-- The real value of `loadNormToUnitInterval` is `loadNorm`. -/
@[simp, grind =]
theorem coe_loadNormToUnitInterval [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι)
    (k : ℝ) (hk : 1 ≤ k) : (loadNormToUnitInterval p k hk : ℝ) = loadNorm p k := (rfl)

/-- `loadNorm p` is continuous on `(0, ∞)`. -/
theorem continuousOn_loadNorm [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    ContinuousOn (loadNorm p) (Set.Ioi 0) := by
  have hsum : ContinuousOn (fun k : ℝ ↦ ∑ i : ι, (p.weights i : ℝ) ^ k) (Set.Ioi 0) :=
    continuousOn_finsetSum Finset.univ fun i _ _ hk ↦
      (Real.continuousAt_const_rpow' hk.ne').continuousWithinAt
  have hexp : ContinuousOn (fun k : ℝ ↦ 1 / k) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ hk ↦ hk.ne'
  refine hsum.rpow hexp fun k hk ↦ Or.inl ?_
  exact (loadNorm_rpow p hk ▸ Real.rpow_pos_of_pos (loadNorm_pos p hk) k).ne'

/-- For the uniform distribution on `n` bins (`n ≥ 1`),
`loadNorm (uniformSimplex n) k = n ^ (1 / k) / n` for `0 < k`. -/
theorem loadNorm_uniformSimplex (n : ℕ) [NeZero n] {k : ℝ} (hk : 0 < k) :
    loadNorm (uniformSimplex n) k = (n : ℝ) ^ (1 / k) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum : ∑ i : Fin n, ((uniformSimplex n).weights i : ℝ) ^ k = (n : ℝ) * ((n : ℝ) ^ k)⁻¹ := by
    simp [Real.inv_rpow hn.le]
  rw [loadNorm_def, loadNormIn_def, hsum,
    Real.mul_rpow hn.le (inv_nonneg.mpr (Real.rpow_nonneg hn.le k)),
    Real.inv_rpow (Real.rpow_nonneg hn.le k), ← Real.rpow_mul hn.le, mul_one_div_cancel hk.ne',
    Real.rpow_one, ← div_eq_mul_inv]

/-- Alternative exponent form for `loadNorm (uniformSimplex n) k = n ^ (1 / k - 1)`. -/
theorem loadNorm_uniformSimplex_rpow_sub (n : ℕ) [NeZero n] {k : ℝ} (hk : 0 < k) :
    loadNorm (uniformSimplex n) k = (n : ℝ) ^ (1 / k - 1) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [loadNorm_uniformSimplex n hk, Real.rpow_sub hn, Real.rpow_one]

/-- The real point masses of any `PMF ι` are summable. -/
theorem summable_pmf_toReal (p : PMF ι) : Summable fun i ↦ (p i).toReal := by
  refine summable_of_sum_le (c := 1) (fun _ ↦ ENNReal.toReal_nonneg) fun u ↦ ?_
  rw [← ENNReal.toReal_sum fun i _ ↦ p.apply_ne_top i]
  have hle : ∑ i ∈ u, p i ≤ 1 := (sum_le_tsum u).trans_eq p.tsum_coe
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

private lemma tsum_pmf_toReal (p : PMF ι) : ∑' i, (p i).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun i ↦ p.apply_ne_top i, p.tsum_coe, ENNReal.toReal_one]

/-- For `1 ≤ k`, the `k`-th powers of a `PMF`'s real point masses are summable. -/
theorem summable_pmf_rpow (p : PMF ι) {k : ℝ} (hk : 1 ≤ k) :
    Summable fun i ↦ ((p i).toReal) ^ k := by
  refine Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg ENNReal.toReal_nonneg k) (fun i ↦ ?_)
    (summable_pmf_toReal p)
  have hle1 : (p i).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one i)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' ENNReal.toReal_nonneg hle1 zero_le_one hk

/-- The `k`-norm of a `PMF ι` restricted to `S : Set ι`:
`(∑' i : S, ((p i).toReal) ^ k) ^ (1 / k)`. -/
def pmfLoadNorm (p : PMF ι) (S : Set ι) (k : ℝ) : ℝ :=
  (∑' i : S, ((p i.1).toReal) ^ k) ^ (1 / k)

/-- Unfolding formula for `pmfLoadNorm`. -/
theorem pmfLoadNorm_def (p : PMF ι) (S : Set ι) (k : ℝ) :
    pmfLoadNorm p S k = (∑' i : S, ((p i.1).toReal) ^ k) ^ (1 / k) := (rfl)

/-- `pmfLoadNorm` is always nonnegative. -/
theorem pmfLoadNorm_nonneg (p : PMF ι) (S : Set ι) (k : ℝ) : 0 ≤ pmfLoadNorm p S k :=
  Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) _

/-- For `1 ≤ k`, `pmfLoadNorm p S k ≤ 1`. -/
theorem pmfLoadNorm_le_one (p : PMF ι) (S : Set ι) {k : ℝ} (hk : 1 ≤ k) :
    pmfLoadNorm p S k ≤ 1 := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hsumm : Summable fun i ↦ ((p i).toReal) ^ k := summable_pmf_rpow p hk
  have hle_tot : ∑' i : S, ((p i.1).toReal) ^ k ≤ ∑' i : ι, ((p i).toReal) ^ k :=
    tsum_comp_le_tsum_of_inj hsumm (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      Subtype.val_injective
  have htot_le : ∑' i : ι, ((p i).toReal) ^ k ≤ 1 := by
    calc
      ∑' i : ι, ((p i).toReal) ^ k ≤ ∑' i : ι, (p i).toReal :=
        hsumm.tsum_le_tsum (fun i ↦ by
          have hle1 : (p i).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one i)
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' ENNReal.toReal_nonneg hle1 zero_le_one hk)
          (summable_pmf_toReal p)
      _ = 1 := tsum_pmf_toReal p
  exact Real.rpow_le_one (tsum_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (hle_tot.trans htot_le) (one_div_pos.mpr hk_pos).le

/-- Bundle `pmfLoadNorm p S k` as a `unitInterval` parameter for `1 ≤ k`. -/
@[expose] def pmfLoadNormToUnitInterval (p : PMF ι) (S : Set ι) (k : ℝ)
    (hk : 1 ≤ k) : unitInterval :=
  ⟨pmfLoadNorm p S k, pmfLoadNorm_nonneg p S k, pmfLoadNorm_le_one p S hk⟩

/-- The real value of `pmfLoadNormToUnitInterval` is `pmfLoadNorm`. -/
@[simp, grind =]
theorem coe_pmfLoadNormToUnitInterval (p : PMF ι) (S : Set ι) (k : ℝ) (hk : 1 ≤ k) :
    (pmfLoadNormToUnitInterval p S k hk : ℝ) = pmfLoadNorm p S k := (rfl)

/-- On a finite subset `(F : Set ι)`, `pmfLoadNorm p (F : Set ι) k` is the finite power sum
raised to `1 / k`. -/
theorem pmfLoadNorm_coe_finset (p : PMF ι) (F : Finset ι) (k : ℝ) :
    pmfLoadNorm p (F : Set ι) k = (∑ i ∈ F, ((p i).toReal) ^ k) ^ (1 / k) := by
  rw [pmfLoadNorm_def, tsum_fintype]
  congr 1
  exact Finset.sum_coe_sort F (fun i ↦ ((p i).toReal) ^ k)

/-- Raising `pmfLoadNorm p S k` to `k` (for `1 ≤ k`) recovers the `tsum` over `S`. -/
theorem pmfLoadNorm_rpow (p : PMF ι) (S : Set ι) {k : ℝ} (hk : 1 ≤ k) :
    pmfLoadNorm p S k ^ k = ∑' i : S, ((p i.1).toReal) ^ k := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [pmfLoadNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg
    ENNReal.toReal_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one]

/-- For `1 ≤ k`, `pmfLoadNorm` is monotone in the subset `S`. -/
theorem pmfLoadNorm_mono_set (p : PMF ι) {S₁ S₂ : Set ι} (hS : S₁ ⊆ S₂)
    {k : ℝ} (hk : 1 ≤ k) : pmfLoadNorm p S₁ k ≤ pmfLoadNorm p S₂ k := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hsumm2 : Summable fun i : S₂ ↦ ((p i.1).toReal) ^ k :=
    (summable_pmf_rpow p hk).comp_injective Subtype.val_injective
  have hle : ∑' i : S₁, ((p i.1).toReal) ^ k ≤ ∑' i : S₂, ((p i.1).toReal) ^ k :=
    tsum_comp_le_tsum_of_inj hsumm2 (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Set.inclusion_injective hS)
  exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
    hle (one_div_pos.mpr hk_pos).le

/-- For `1 ≤ k`, `0 < pmfLoadNorm p S k` iff `S` contains a bin with positive probability mass. -/
theorem pmfLoadNorm_pos_iff (p : PMF ι) (S : Set ι) {k : ℝ} (hk : 1 ≤ k) :
    0 < pmfLoadNorm p S k ↔ ∃ i ∈ S, p i ≠ 0 := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hsumm : Summable fun i : S ↦ ((p i.1).toReal) ^ k :=
    (summable_pmf_rpow p hk).comp_injective Subtype.val_injective
  have hpos_sum : 0 < ∑' i : S, ((p i.1).toReal) ^ k ↔ ∃ i ∈ S, p i ≠ 0 := ⟨fun h ↦ by
    by_contra h0; push Not at h0
    have hz : ∑' i : S, ((p i.1).toReal) ^ k = ∑' _i : S, (0 : ℝ) :=
      tsum_congr fun i ↦ by simp [h0 i.1 i.2, Real.zero_rpow hk_pos.ne']
    rw [hz, tsum_zero] at h; exact lt_irrefl 0 h,
    fun ⟨i, hiS, hi0⟩ ↦
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos hi0 (p.apply_ne_top i)) k).trans_le
        (hsumm.le_tsum ⟨i, hiS⟩ (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _))⟩
  refine ⟨fun h ↦ hpos_sum.mp ?_, fun h ↦ Real.rpow_pos_of_pos (hpos_sum.mpr h) _⟩
  by_contra hle
  have h0 : ∑' i : S, ((p i.1).toReal) ^ k = 0 := le_antisymm (not_lt.mp hle)
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [pmfLoadNorm_def, h0, Real.zero_rpow (one_div_pos.mpr hk_pos).ne'] at h
  exact lt_irrefl 0 h

/-- `pmfLoadNorm p S` is antitone in `k` on `[1, ∞)`. -/
theorem pmfLoadNorm_antitone (p : PMF ι) (S : Set ι) {k₁ k₂ : ℝ} (hk₁ : 1 ≤ k₁)
    (hk : k₁ ≤ k₂) : pmfLoadNorm p S k₂ ≤ pmfLoadNorm p S k₁ := by
  have hk₁_pos : 0 < k₁ := lt_of_lt_of_le zero_lt_one hk₁
  have hk₂ : 1 ≤ k₂ := hk₁.trans hk
  have hk₂_pos : 0 < k₂ := lt_of_lt_of_le zero_lt_one hk₂
  rcases (pmfLoadNorm_nonneg p S k₂).eq_or_lt with h0 | hpos
  · exact h0 ▸ pmfLoadNorm_nonneg p S k₁
  set M : ℝ := pmfLoadNorm p S k₂
  have hsumm1 : Summable fun i : S ↦ ((p i.1).toReal) ^ k₁ :=
    (summable_pmf_rpow p hk₁).comp_injective Subtype.val_injective
  have hsumm2 : Summable fun i : S ↦ ((p i.1).toReal) ^ k₂ :=
    (summable_pmf_rpow p hk₂).comp_injective Subtype.val_injective
  have hM_sum : ∑' i : S, ((p i.1).toReal) ^ k₂ = M ^ k₂ := (pmfLoadNorm_rpow p S hk₂).symm
  have hle_M : ∀ i : S, (p i.1).toReal ≤ M := fun i ↦
    (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg hpos.le hk₂_pos).mp
      (hM_sum ▸ hsumm2.le_tsum i (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hs2 : Summable fun i : S ↦ ((p i.1).toReal / M) ^ k₂ := by
    simpa [Real.div_rpow ENNReal.toReal_nonneg hpos.le] using hsumm2.div_const (M ^ k₂)
  have hs1 : Summable fun i : S ↦ ((p i.1).toReal / M) ^ k₁ := by
    simpa [Real.div_rpow ENNReal.toReal_nonneg hpos.le] using hsumm1.div_const (M ^ k₁)
  have hdiv : 1 ≤ (∑' i : S, ((p i.1).toReal) ^ k₁) / M ^ k₁ := calc
    1 = ∑' i : S, ((p i.1).toReal / M) ^ k₂ := by
      simp_rw [Real.div_rpow ENNReal.toReal_nonneg hpos.le, tsum_div_const, hM_sum,
        div_self (Real.rpow_pos_of_pos hpos k₂).ne']
    _ ≤ ∑' i : S, ((p i.1).toReal / M) ^ k₁ := hs2.tsum_le_tsum (fun i ↦
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ENNReal.toReal_nonneg hpos.le)
        ((div_le_one hpos).mpr (hle_M i)) hk₁_pos.le hk) hs1
    _ = (∑' i : S, ((p i.1).toReal) ^ k₁) / M ^ k₁ := by
      simp_rw [Real.div_rpow ENNReal.toReal_nonneg hpos.le, tsum_div_const]
  have hsum_le : M ^ k₁ ≤ ∑' i : S, ((p i.1).toReal) ^ k₁ :=
    (one_le_div (Real.rpow_pos_of_pos hpos k₁)).mp hdiv
  calc
    M = (M ^ k₁) ^ (1 / k₁) := by
      rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hk₁_pos.ne', Real.rpow_one]
    _ ≤ pmfLoadNorm p S k₁ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hsum_le (one_div_pos.mpr hk₁_pos).le

/-- Increasing finite exhaustion of `S` converges in `pmfLoadNorm` to `pmfLoadNorm p S k`. -/
theorem tendsto_pmfLoadNorm_exhaustion (p : PMF ι) (S : Set ι) {k : ℝ} (hk : 1 ≤ k)
    {F : ℕ → Finset ι} (hmono : Monotone F) (hsub : ∀ r, (F r : Set ι) ⊆ S)
    (hcover : S ⊆ ⋃ r, (F r : Set ι)) :
    Tendsto (fun r ↦ pmfLoadNorm p (F r : Set ι) k) atTop (𝓝 (pmfLoadNorm p S k)) := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hsumm : Summable fun i : S ↦ ((p i.1).toReal) ^ k :=
    (summable_pmf_rpow p hk).comp_injective Subtype.val_injective
  have hhas : Tendsto (fun u : Finset S ↦ ∑ i ∈ u, ((p i.1).toReal) ^ k) atTop
      (𝓝 (∑' i : S, ((p i.1).toReal) ^ k)) := hsumm.hasSum
  have hsum_tendsto : Tendsto (fun r ↦ ∑ i ∈ F r, ((p i).toReal) ^ k) atTop
      (𝓝 (∑' i : S, ((p i.1).toReal) ^ k)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atTop]
    obtain ⟨u, hu⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hhas ε hε)
    have hu' : ∀ i : u, ∃ r : ℕ, i.1.1 ∈ F r := fun i ↦ Set.mem_iUnion.mp (hcover i.1.2)
    choose r_of hr_of using hu'
    refine ⟨u.attach.sup r_of, fun r hr ↦ ?_⟩
    classical
    let G : Finset S := u ∪ (F r).preimage Subtype.val Subtype.val_injective.injOn
    have hGF : ∀ i ∈ G, i.1 ∈ F r := fun i hi ↦ by
      rcases Finset.mem_union.mp hi with hiu | hiF
      · exact hmono ((Finset.le_sup (Finset.mem_attach u ⟨i, hiu⟩)).trans hr) (hr_of ⟨i, hiu⟩)
      · exact Finset.mem_preimage.mp hiF
    have hFr_eq : ∑ i ∈ F r, ((p i).toReal) ^ k = ∑ i ∈ G, ((p i.1).toReal) ^ k := by
      symm
      exact Finset.sum_bij (fun i _ ↦ i.1) hGF (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, hsub r hi⟩, Finset.mem_union_right _ (Finset.mem_preimage.mpr hi), rfl⟩)
        (fun _ _ ↦ rfl)
    have hdist := hu G Finset.subset_union_left
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hG_le : ∑ i ∈ G, ((p i.1).toReal) ^ k ≤ ∑' i : S, ((p i.1).toReal) ^ k :=
      hsumm.sum_le_tsum G (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
    rw [hFr_eq]
    constructor <;> linarith
  have hcont : Continuous fun x : ℝ ↦ x ^ (1 / k) :=
    Real.continuous_rpow_const (one_div_pos.mpr hk_pos).le
  simp_rw [pmfLoadNorm_coe_finset]
  rw [pmfLoadNorm_def]
  exact (hcont.tendsto _).comp hsum_tendsto

end LoadNorm

/-! ### Control parameter `ρ`, critical balls, and critical load -/

section Critical

variable {ι : Type*} [Fintype ι]

/-- The key concentration control parameter `ρ_{m, k} := m * ‖p‖_k / k`. -/
def ballsBinsRho (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) : ℝ :=
  (m : ℝ) * loadNorm p k / k

/-- Unfolding formula for `ballsBinsRho`. -/
theorem ballsBinsRho_def (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) :
    ballsBinsRho m p k = (m : ℝ) * loadNorm p k / k := (rfl)

/-- `ballsBinsRho m p k` is nonnegative for `0 ≤ k`. -/
theorem ballsBinsRho_nonneg (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ ballsBinsRho m p k :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg m) (loadNorm_nonneg p k)) hk

/-- For `1 ≤ m` and `0 < k`, `ballsBinsRho m p k` is strictly positive. -/
theorem ballsBinsRho_pos {m : ℕ} (hm : 1 ≤ m) (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ}
    (hk : 0 < k) : 0 < ballsBinsRho m p k :=
  div_pos (mul_pos (Nat.cast_pos.mpr hm) (loadNorm_pos p hk)) hk

/-- `ballsBinsRho m p` is antitone on `(0, ∞)`. -/
theorem ballsBinsRho_antitone (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) : ballsBinsRho m p k₂ ≤ ballsBinsRho m p k₁ :=
  div_le_div₀ (mul_nonneg (Nat.cast_nonneg m) (loadNorm_nonneg p k₁))
    (mul_le_mul_of_nonneg_left (loadNorm_antitone p hk₁ hk) (Nat.cast_nonneg m)) hk₁ hk

/-- For `1 ≤ m`, `ballsBinsRho m p` is strictly decreasing on `(0, ∞)`. -/
theorem ballsBinsRho_strictAnti {m : ℕ} (hm : 1 ≤ m) (p : Convexity.StdSimplex ℝ≥0 ι)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) : ballsBinsRho m p k₂ < ballsBinsRho m p k₁ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [ballsBinsRho_def, ballsBinsRho_def, div_lt_div_iff₀ (hk₁.trans hk) hk₁]
  calc
    (m : ℝ) * loadNorm p k₂ * k₁ ≤ (m : ℝ) * loadNorm p k₁ * k₁ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (loadNorm_antitone p hk₁ hk.le) hm_pos.le) hk₁.le
    _ < (m : ℝ) * loadNorm p k₁ * k₂ :=
      mul_lt_mul_of_pos_left hk (mul_pos hm_pos (loadNorm_pos p hk₁))

/-- Evaluation of `ballsBinsRho` for the uniform distribution on `n` bins (`n ≥ 1`, `0 < k`). -/
theorem ballsBinsRho_uniformSimplex (m n : ℕ) [NeZero n] {k : ℝ} (hk : 0 < k) :
    ballsBinsRho m (uniformSimplex n) k = (m : ℝ) * (n : ℝ) ^ (1 / k) / ((n : ℝ) * k) := by
  rw [ballsBinsRho_def, loadNorm_uniformSimplex n hk, mul_div_assoc', div_div]

/-- The critical number of balls `m^* := k / ‖p‖_k` solving `ρ_{m^*, k} = 1`. -/
def criticalBalls (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) : ℝ :=
  k / loadNorm p k

/-- Unfolding formula for `criticalBalls`. -/
theorem criticalBalls_def (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) :
    criticalBalls p k = k / loadNorm p k := (rfl)

/-- Expressing `ballsBinsRho m p k` as `m / criticalBalls p k`. -/
theorem ballsBinsRho_eq_div_criticalBalls (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) :
    ballsBinsRho m p k = (m : ℝ) / criticalBalls p k := by
  rw [ballsBinsRho_def, criticalBalls_def, div_div_eq_mul_div]

/-- At `k = 1`, `criticalBalls p 1 = 1`. -/
@[simp, grind =]
theorem criticalBalls_one (p : Convexity.StdSimplex ℝ≥0 ι) : criticalBalls p 1 = 1 := by
  simp [criticalBalls_def]

/-- For `1 ≤ k`, `k ≤ criticalBalls p k`. -/
theorem le_criticalBalls (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ} (hk : 1 ≤ k) :
    k ≤ criticalBalls p k := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [criticalBalls_def, le_div_iff₀ (loadNorm_pos p hk_pos)]
  exact mul_le_of_le_one_right hk_pos.le (loadNorm_le_one p hk)

/-- For `1 ≤ k`, `1 ≤ criticalBalls p k`. -/
theorem one_le_criticalBalls (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℝ} (hk : 1 ≤ k) :
    1 ≤ criticalBalls p k :=
  hk.trans (le_criticalBalls p hk)

/-- `criticalBalls p` is strictly increasing on `(0, ∞)`. -/
theorem criticalBalls_strictMonoOn (p : Convexity.StdSimplex ℝ≥0 ι) :
    StrictMonoOn (criticalBalls p) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ _ hlt
  have h1 : 0 < loadNorm p k₁ := loadNorm_pos p hk₁
  rw [criticalBalls_def, criticalBalls_def, div_lt_div_iff₀ h1 (loadNorm_pos p (hk₁.trans hlt))]
  calc
    k₁ * loadNorm p k₂ ≤ k₁ * loadNorm p k₁ :=
      mul_le_mul_of_nonneg_left (loadNorm_antitone p hk₁ hlt.le) (le_of_lt hk₁)
    _ < k₂ * loadNorm p k₁ := mul_lt_mul_of_pos_right hlt h1

/-- `criticalBalls p` is continuous on `(0, ∞)`. -/
theorem continuousOn_criticalBalls (p : Convexity.StdSimplex ℝ≥0 ι) :
    ContinuousOn (criticalBalls p) (Set.Ioi 0) :=
  continuousOn_id.div (continuousOn_loadNorm p) fun _ hk ↦ (loadNorm_pos p hk).ne'

/-- The critical load threshold `k^* := sInf {k ≥ 1 | m ≤ k / ‖p‖_k}`, solving `k^* / ‖p‖_{k^*} = m`
for `1 ≤ m`. -/
def criticalLoad (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  sInf {k : ℝ | 1 ≤ k ∧ (m : ℝ) ≤ k / loadNorm p k}

/-- Unfolding formula for `criticalLoad`. -/
theorem criticalLoad_def (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    criticalLoad m p = sInf {k : ℝ | 1 ≤ k ∧ (m : ℝ) ≤ k / loadNorm p k} := (rfl)

private lemma criticalLoad_set_nonempty (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    {k : ℝ | 1 ≤ k ∧ (m : ℝ) ≤ k / loadNorm p k}.Nonempty := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, le_rfl, by simp⟩
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨m, hm1, by simpa [criticalBalls_def] using le_criticalBalls p hm1⟩

/-- The critical load satisfies `1 ≤ criticalLoad m p`. -/
theorem one_le_criticalLoad (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : 1 ≤ criticalLoad m p :=
  le_csInf (criticalLoad_set_nonempty m p) fun _ hk ↦ hk.1

/-- For `1 ≤ m`, `criticalLoad m p ≤ m`. -/
theorem criticalLoad_le_nat {m : ℕ} (hm : 1 ≤ m) (p : Convexity.StdSimplex ℝ≥0 ι) :
    criticalLoad m p ≤ m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact csInf_le ⟨1, fun _ hk ↦ hk.1⟩
    ⟨hm1, by simpa [criticalBalls_def] using le_criticalBalls p hm1⟩

/-- For `1 ≤ m`, `criticalLoad m p` solves `k^* / ‖p‖_{k^*} = m`. -/
theorem criticalLoad_div_loadNorm_eq {m : ℕ} (hm : 1 ≤ m) (p : Convexity.StdSimplex ℝ≥0 ι) :
    criticalLoad m p / loadNorm p (criticalLoad m p) = m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcont : ContinuousOn (criticalBalls p) (Set.Icc 1 (m : ℝ)) :=
    (continuousOn_criticalBalls p).mono fun _ hk ↦ lt_of_lt_of_le zero_lt_one hk.1
  obtain ⟨k₀, ⟨hk₀_1, _⟩, hk₀_eq⟩ :=
    intermediate_value_Icc hm1 hcont ⟨by simpa using hm1, le_criticalBalls p hm1⟩
  simp only [criticalBalls_def] at hk₀_eq
  have hk₀_pos : (0 : ℝ) < k₀ := lt_of_lt_of_le zero_lt_one hk₀_1
  have hset_eq : {k : ℝ | 1 ≤ k ∧ (m : ℝ) ≤ k / loadNorm p k} = Set.Ici k₀ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hk1, hmk⟩ ↦ ?_, fun hk ↦ ⟨hk₀_1.trans hk, ?_⟩⟩
    · by_contra hlt; push Not at hlt
      have hstrict := (criticalBalls_strictMonoOn p) (lt_of_lt_of_le zero_lt_one hk1) hk₀_pos hlt
      rw [criticalBalls_def, criticalBalls_def, hk₀_eq] at hstrict
      exact not_lt_of_ge hmk hstrict
    · have hmono := (criticalBalls_strictMonoOn p).monotoneOn hk₀_pos (hk₀_pos.trans_le hk) hk
      simpa [criticalBalls_def, hk₀_eq] using hmono
  have hcrit : criticalLoad m p = k₀ := by rw [criticalLoad_def, hset_eq, csInf_Ici]
  exact hcrit ▸ hk₀_eq

/-- Uniqueness of the critical load: any `k ≥ 1` solving `k / ‖p‖_k = m` equals `criticalLoad m p`.
-/
theorem criticalLoad_eq_of_eq {m : ℕ} (hm : 1 ≤ m) (p : Convexity.StdSimplex ℝ≥0 ι)
    {k : ℝ} (hk : 1 ≤ k) (heq : k / loadNorm p k = m) : criticalLoad m p = k :=
  (criticalBalls_strictMonoOn p).injOn
    (lt_of_lt_of_le zero_lt_one (one_le_criticalLoad m p))
    (lt_of_lt_of_le zero_lt_one hk)
    (by simp [criticalBalls_def, criticalLoad_div_loadNorm_eq hm p, heq])

/-- At `k^* = criticalLoad m p`, the control parameter `ρ_{m, k^*}` equals `1`. -/
theorem ballsBinsRho_criticalLoad_eq_one {m : ℕ} (hm : 1 ≤ m) (p : Convexity.StdSimplex ℝ≥0 ι) :
    ballsBinsRho m p (criticalLoad m p) = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [ballsBinsRho_eq_div_criticalBalls, criticalBalls_def, criticalLoad_div_loadNorm_eq hm p,
    div_self hm_ne]

/-- For `1 ≤ m` and any `k : ℝ`, `criticalLoad m p ≤ k` iff `(m : ℝ) ≤ k / loadNorm p k`. -/
theorem criticalLoad_le_iff {m : ℕ} (hm : 1 ≤ m) (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) :
    criticalLoad m p ≤ k ↔ (m : ℝ) ≤ k / loadNorm p k := by
  have hc_pos : 0 < criticalLoad m p := lt_of_lt_of_le zero_lt_one (one_le_criticalLoad m p)
  constructor
  · intro hk
    have hmono := (criticalBalls_strictMonoOn p).monotoneOn hc_pos (hc_pos.trans_le hk) hk
    simpa [criticalBalls_def, criticalLoad_div_loadNorm_eq hm p] using hmono
  · intro hmk
    have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hk1 : 1 ≤ k := by
      by_contra hlt; push Not at hlt
      rcases le_or_gt k 0 with hk0 | hk0
      · have hle0 : k / loadNorm p k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hk0 (loadNorm_nonneg p k)
        linarith
      · have hload : 1 ≤ loadNorm p k := by simpa using loadNorm_antitone p hk0 hlt.le
        have hle_k : k / loadNorm p k ≤ k := div_le_self hk0.le hload
        linarith
    exact csInf_le ⟨1, fun _ hx ↦ hx.1⟩ ⟨hk1, hmk⟩

/-- For `1 ≤ m` and any `k : ℝ`, `k ≤ criticalLoad m p` iff `k / loadNorm p k ≤ (m : ℝ)`. -/
theorem le_criticalLoad_iff {m : ℕ} (hm : 1 ≤ m) (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℝ) :
    k ≤ criticalLoad m p ↔ k / loadNorm p k ≤ (m : ℝ) := by
  have hc_pos : 0 < criticalLoad m p := lt_of_lt_of_le zero_lt_one (one_le_criticalLoad m p)
  constructor
  · intro hk
    rcases le_or_gt k 0 with hk0 | hk0
    · exact (div_nonpos_of_nonpos_of_nonneg hk0 (loadNorm_nonneg p k)).trans (Nat.cast_nonneg m)
    · have hmono := (criticalBalls_strictMonoOn p).monotoneOn hk0 hc_pos hk
      simpa [criticalBalls_def, criticalLoad_div_loadNorm_eq hm p] using hmono
  · intro hkm
    by_contra hlt; push Not at hlt
    have hstrict := (criticalBalls_strictMonoOn p) hc_pos (hc_pos.trans hlt) hlt
    rw [criticalBalls_def, criticalBalls_def, criticalLoad_div_loadNorm_eq hm p] at hstrict
    exact not_lt_of_ge hkm hstrict

end Critical

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Intended-domain witness on `Fin 3` with non-uniform weights `(1/2, 1/3, 1/6)` exhibiting
non-degeneracy of `loadNorm`, `criticalLoad`, and `ballsBinsRho`. -/
theorem exists_fin3_nonuniform_simplex_witness :
    ∃ p : Convexity.StdSimplex ℝ≥0 (Fin 3),
      p.weights 0 = 1 / 2 ∧ p.weights 1 = 1 / 3 ∧ p.weights 2 = 1 / 6 ∧
      p ≠ uniformSimplex 3 ∧ 0 < loadNorm p 2 ∧ loadNorm p 2 < 1 ∧
      1 ≤ criticalLoad 2 p ∧ ballsBinsRho 2 p (criticalLoad 2 p) = 1 := by
  let w : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 3, 1 / 6]
  let p : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm w
      nonneg := fun _ ↦ bot_le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_three, w]; norm_num }
  have hp0 : p.weights 0 = 1 / 2 := by simp [p, w]
  have hp1 : p.weights 1 = 1 / 3 := by simp [p, w]
  have hp2 : p.weights 2 = 1 / 6 := by simp [p, w]
  have hne : p ≠ uniformSimplex 3 := by
    intro h
    have h0 := congrArg (fun q : Convexity.StdSimplex ℝ≥0 (Fin 3) ↦ q.weights 0) h
    rw [hp0, uniformSimplex_weights_apply] at h0
    norm_num at h0
  have hlt1 : loadNorm p 2 < 1 := by
    have hpow : loadNorm p 2 ^ (2 : ℝ) = 7 / 18 := by
      rw [loadNorm_rpow p zero_lt_two, Fin.sum_univ_three]
      have h0 : (p.weights 0 : ℝ) = 1 / 2 := by rw [hp0]; norm_num
      have h1 : (p.weights 1 : ℝ) = 1 / 3 := by rw [hp1]; norm_num
      have h2 : (p.weights 2 : ℝ) = 1 / 6 := by rw [hp2]; norm_num
      rw [h0, h1, h2]; norm_num
    rw [Real.rpow_two] at hpow
    nlinarith [loadNorm_nonneg p 2]
  exact ⟨p, hp0, hp1, hp2, hne, loadNorm_pos p zero_lt_two, hlt1,
    one_le_criticalLoad 2 p, ballsBinsRho_criticalLoad_eq_one (by decide) p⟩

/-- Intended-domain witness on `ℕ` with geometric weights `(1 / 2) ^ (i + 1)`, infinite support,
and `pmfLoadNorm p Set.univ 2 ∈ (0, 1)`. -/
theorem exists_pmf_infinite_support_witness :
    ∃ p : PMF ℕ, (∀ i : ℕ, p i = (1 / 2 : ℝ≥0∞) ^ (i + 1)) ∧
      p.support.Infinite ∧ 0 < pmfLoadNorm p Set.univ 2 ∧ pmfLoadNorm p Set.univ 2 < 1 := by
  have hsum : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (i + 1)) 1 := by
    rw [CompleteLattice.summable.hasSum_iff, ENNReal.tsum_geometric_add_one, one_div,
      ENNReal.one_sub_inv_two]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  let p : PMF ℕ := ⟨fun i ↦ (1 / 2 : ℝ≥0∞) ^ (i + 1), hsum⟩
  have hp_apply : ∀ i : ℕ, p i = (1 / 2 : ℝ≥0∞) ^ (i + 1) := fun _ ↦ rfl
  have hsupp : p.support = Set.univ := by
    ext i; simp [hp_apply]
  have hinf : p.support.Infinite := hsupp ▸ Set.infinite_univ
  have hpos : 0 < pmfLoadNorm p Set.univ 2 := by
    rw [pmfLoadNorm_pos_iff p Set.univ one_le_two]
    exact ⟨0, Set.mem_univ 0, by simp [hp_apply]⟩
  have hlt1 : pmfLoadNorm p Set.univ 2 < 1 := by
    have hpow : pmfLoadNorm p Set.univ 2 ^ (2 : ℝ) < 1 := by
      rw [pmfLoadNorm_rpow p Set.univ one_le_two]
      have htsum : ∑' i : Set.univ, ((p i.1).toReal) ^ (2 : ℝ) = 1 / 3 := by
        rw [tsum_subtype (Set.univ : Set ℕ) (fun i ↦ ((p i).toReal) ^ (2 : ℝ))]
        simp only [Set.indicator_univ]
        have hterm : ∀ i : ℕ, ((p i).toReal) ^ (2 : ℝ) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i :=
          fun i ↦ by
            rw [hp_apply, ENNReal.toReal_pow, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
              Real.rpow_two, ← pow_mul, mul_comm (i + 1) 2, pow_mul, pow_succ']
            norm_num [mul_comm]
        simp_rw [hterm, tsum_mul_left]
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [htsum]; norm_num
    by_contra hge; push Not at hge
    have h1 : (1 : ℝ) ≤ pmfLoadNorm p Set.univ 2 ^ (2 : ℝ) := Real.one_le_rpow hge zero_le_two
    linarith
  exact ⟨p, hp_apply, hinf, hpos, hlt1⟩

end Witnesses

end Papers.arxiv_2205_14494
