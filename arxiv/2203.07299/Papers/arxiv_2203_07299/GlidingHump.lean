module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lang, Aleš Nekvinda, "Embedding between
   Lebesgue and weak Lebesgue sequence spaces is strictly singular", arXiv:2203.07299 (v1),
   https://arxiv.org/abs/2203.07299. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Truncations, Coordinate-Vanishing Subspaces, and the Gliding-Hump Block Lemma

This module formalizes the coordinate truncation operators, disjoint-support norm additivity,
absolute continuity of the $\ell_p$ norm, infinite dimensionality of coordinate-vanishing tail
subspaces, and the gliding-hump block construction on real $\ell_p$ sequence spaces (`1 ≤ p < ∞`)
from Section 2 of Jan Lang and Aleš Nekvinda, *Embedding between Lebesgue and weak Lebesgue
sequence spaces is strictly singular* (`arXiv:2203.07299v1`), under standard Lean axioms.

Sequences are indexed by `0`-based `ℕ`, so retaining the first `m` coordinates corresponds to the
prefix set `Set.Iio m = {0, …, m - 1}`, and the 1-based index block `{n + 1, …, m}` corresponds to
the half-open interval `Set.Ico n m`.

## Main declarations

* `Papers.arxiv_2203_07299.seqPrefix`, `Papers.arxiv_2203_07299.seqTail`: coordinate prefix
  truncation `P_m` and tail remainder `R_m = I - P_m` on real sequences `ℕ → ℝ`.
* `Papers.arxiv_2203_07299.lpPrefixCLM`, `Papers.arxiv_2203_07299.lpTailCLM`: bundled
  continuous linear operators `P_m` and `R_m` on `lp (fun _ : ℕ ↦ ℝ) p` for `1 ≤ p`.
* `Papers.arxiv_2203_07299.norm_sum_rpow_of_disjoint_support`,
  `Papers.arxiv_2203_07299.norm_sum_of_disjoint_support`,
  `Papers.arxiv_2203_07299.abs_sum_apply_le_of_disjoint_support`: exact $p$-norm additivity and
  uniform coordinate bounds for finite sums of pairwise disjointly supported vectors in $\ell_p$.
* `Papers.arxiv_2203_07299.tendsto_lpTailCLM_zero`: absolute continuity of the $\ell_p$ norm
  (`‖R_m u‖ → 0` as `m → ∞` for `1 ≤ p < ∞`).
* `Papers.arxiv_2203_07299.tailSubspace`,
  `Papers.arxiv_2203_07299.not_finite_tailSubspace`: the coordinate-vanishing subspace
  `X_n = {a ∈ X | ∀ i < n, a i = 0}` and preservation of infinite dimensionality.
* `Papers.arxiv_2203_07299.exists_gliding_hump_block`: the normalized gliding-hump block vector
  in `X_n` with prescribed support interval, arbitrarily small coordinates on `P_m u`, and
  arbitrarily small tail norm `‖R_m u‖ ≤ δ`.

## Source correspondence

Corresponds to `arXiv:2203.07299v1`, Section 2:
* `seqPrefix`, `seqTail`, `lpPrefixCLM`, `lpTailCLM` — equations for $P_m$ and $R_m$.
* `norm_sum_rpow_of_disjoint_support`, `norm_sum_of_disjoint_support` — disjoint-support $\ell_p$
  norm identity.
* `tendsto_lpTailCLM_zero` — Lemma 2.10, generalized from `1 < p < ∞` to `1 ≤ p < ∞`.
* `tailSubspace`, `not_finite_tailSubspace` — Lemma 2.11 (`\label{fvfvjpfvj}`), generalized to
  `1 ≤ p ≤ ∞`.
* `exists_gliding_hump_block` — Lemma 2.12 (`\label{adkcvhovfj}`), proved for arbitrary
  infinite-dimensional subspaces `X` of $\ell_p$ (`1 ≤ p < ∞`) without requiring closedness of `X`.
-/

public section

open scoped ENNReal Topology
open Filter

namespace Papers.arxiv_2203_07299

/-! ### Prefix truncation and tail remainder on real sequences -/

/-- Prefix truncation `P_m` of a real sequence `b : ℕ → ℝ`, retaining coordinates at indices
`i < m` and setting coordinates at indices `m ≤ i` to `0`. -/
def seqPrefix (m : ℕ) (b : ℕ → ℝ) : ℕ → ℝ :=
  fun i ↦ if i < m then b i else 0

/-- Tail remainder `R_m` of a real sequence `b : ℕ → ℝ`, defined by `b - seqPrefix m b`. -/
def seqTail (m : ℕ) (b : ℕ → ℝ) : ℕ → ℝ :=
  b - seqPrefix m b

/-- Definitional unfolding of `seqPrefix`. -/
theorem seqPrefix_def (m : ℕ) (b : ℕ → ℝ) :
    seqPrefix m b = fun i ↦ if i < m then b i else 0 := by
  rfl

/-- Definitional unfolding of `seqTail`. -/
theorem seqTail_def (m : ℕ) (b : ℕ → ℝ) :
    seqTail m b = b - seqPrefix m b := by
  rfl

/-- Coordinate evaluation of `seqPrefix`. -/
@[simp, grind =]
theorem seqPrefix_apply (m : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    seqPrefix m b i = if i < m then b i else 0 := by
  rfl

/-- Coordinate evaluation of `seqTail`. -/
@[simp, grind =]
theorem seqTail_apply (m : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    seqTail m b i = if i < m then 0 else b i := by
  simp only [seqTail, Pi.sub_apply, seqPrefix_apply]
  split_ifs <;> ring

/-- Decomposition of a sequence into its prefix truncation and tail remainder. -/
@[simp]
theorem seqPrefix_add_seqTail (m : ℕ) (b : ℕ → ℝ) :
    seqPrefix m b + seqTail m b = b := by
  exact add_sub_cancel _ _

/-- Prefix truncation of the zero sequence is zero. -/
@[simp]
theorem seqPrefix_zero (m : ℕ) : seqPrefix m 0 = 0 := by
  ext i
  simp

/-- Tail remainder of the zero sequence is zero. -/
@[simp]
theorem seqTail_zero (m : ℕ) : seqTail m 0 = 0 := by
  ext i
  simp

/-- Prefix truncation at cutoff `0` is identically zero. -/
@[simp]
theorem seqPrefix_zero_left (b : ℕ → ℝ) : seqPrefix 0 b = 0 := by
  ext i
  simp

/-- Tail remainder at cutoff `0` is the original sequence. -/
@[simp]
theorem seqTail_zero_left (b : ℕ → ℝ) : seqTail 0 b = b := by
  ext i
  simp

/-- Pointwise absolute value bound for `seqPrefix`. -/
theorem abs_seqPrefix_apply_le (m : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    |seqPrefix m b i| ≤ |b i| := by
  simp only [seqPrefix_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- Pointwise absolute value bound for `seqTail`. -/
theorem abs_seqTail_apply_le (m : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    |seqTail m b i| ≤ |b i| := by
  simp only [seqTail_apply]
  split_ifs
  · simp
  · exact le_rfl

/-- Exact support of `seqPrefix m b`. -/
theorem support_seqPrefix_eq (m : ℕ) (b : ℕ → ℝ) :
    Function.support (seqPrefix m b) = Function.support b ∩ Set.Iio m := by
  ext i
  simp only [Function.mem_support, seqPrefix_apply, Set.mem_inter_iff, Set.mem_Iio]
  split_ifs with hi <;> simp [hi]

/-- The support of `seqPrefix m b` is contained in `{0, …, m - 1}`. -/
theorem support_seqPrefix_subset (m : ℕ) (b : ℕ → ℝ) :
    Function.support (seqPrefix m b) ⊆ Set.Iio m := by
  rw [support_seqPrefix_eq]
  exact Set.inter_subset_right

/-- Exact support of `seqTail m b`. -/
theorem support_seqTail_eq (m : ℕ) (b : ℕ → ℝ) :
    Function.support (seqTail m b) = Function.support b ∩ Set.Ici m := by
  ext i
  simp only [Function.mem_support, seqTail_apply, Set.mem_inter_iff, Set.mem_Ici]
  split_ifs with hi
  · simp [not_le.mpr hi]
  · simp [not_lt.mp hi]

/-- The support of `seqTail m b` is contained in `{m, m + 1, …}`. -/
theorem support_seqTail_subset (m : ℕ) (b : ℕ → ℝ) :
    Function.support (seqTail m b) ⊆ Set.Ici m := by
  rw [support_seqTail_eq]
  exact Set.inter_subset_right

/-- If `b` is supported in `Set.Iio m`, then its `m`-tail remainder vanishes. -/
theorem seqTail_eq_zero_of_support_subset {m : ℕ} {b : ℕ → ℝ}
    (h : Function.support b ⊆ Set.Iio m) :
    seqTail m b = 0 := by
  ext i
  simp only [seqTail_apply, Pi.zero_apply, ite_eq_left_iff, not_lt]
  intro hi
  by_contra hbi
  exact not_lt_of_ge hi (h hbi)

/-- Composition law for two prefix truncations. -/
@[simp]
theorem seqPrefix_seqPrefix (m n : ℕ) (b : ℕ → ℝ) :
    seqPrefix m (seqPrefix n b) = seqPrefix (min m n) b := by
  ext i
  simp only [seqPrefix_apply, lt_min_iff]
  by_cases hm : i < m <;> by_cases hn : i < n <;> simp [hm, hn]

/-- Composition law for two tail remainders. -/
@[simp]
theorem seqTail_seqTail (m n : ℕ) (b : ℕ → ℝ) :
    seqTail m (seqTail n b) = seqTail (max m n) b := by
  ext i
  simp only [seqTail_apply, lt_max_iff]
  by_cases hm : i < m <;> by_cases hn : i < n <;> simp [hm, hn]

/-- A tail remainder at `m` annihilates any prefix truncation at `n ≤ m`. -/
theorem seqTail_seqPrefix_of_le {m n : ℕ} (h : n ≤ m) (b : ℕ → ℝ) :
    seqTail m (seqPrefix n b) = 0 :=
  seqTail_eq_zero_of_support_subset ((support_seqPrefix_subset n b).trans (Set.Iio_subset_Iio h))

/-- Orthogonality of `seqTail m` after `seqPrefix m`. -/
@[simp]
theorem seqTail_seqPrefix (m : ℕ) (b : ℕ → ℝ) :
    seqTail m (seqPrefix m b) = 0 :=
  seqTail_seqPrefix_of_le le_rfl b

/-- Orthogonality of `seqPrefix m` after `seqTail m`. -/
@[simp]
theorem seqPrefix_seqTail (m : ℕ) (b : ℕ → ℝ) :
    seqPrefix m (seqTail m b) = 0 := by
  ext i
  simp only [seqPrefix_apply, seqTail_apply, Pi.zero_apply]
  split_ifs <;> rfl

/-! ### Bundled continuous linear truncation operators on `lp` -/

private lemma memℓp_seqPrefix {p : ℝ≥0∞} (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) :
    Memℓp (seqPrefix m u) p :=
  (lp.memℓp u).mono' fun i ↦ by
    simpa only [Real.norm_eq_abs] using abs_seqPrefix_apply_le m u i

private def lpPrefixLinearMap (p : ℝ≥0∞) (m : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) p →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) p where
  toFun u := ⟨seqPrefix m u, memℓp_seqPrefix m u⟩
  map_add' u v := by
    ext i
    simp only [lp.coeFn_add, Pi.add_apply, seqPrefix_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext i
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, seqPrefix_apply]
    split_ifs <;> ring

/-- Bundled continuous linear prefix truncation operator `P_m` on `lp (fun _ : ℕ ↦ ℝ) p`. -/
noncomputable def lpPrefixCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p :=
  (lpPrefixLinearMap p m).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_seqPrefix_apply_le m u i

/-- Bundled continuous linear tail remainder operator `R_m = I - P_m` on `lp (fun _ : ℕ ↦ ℝ) p`. -/
noncomputable def lpTailCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p :=
  ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) p) - lpPrefixCLM p m

/-- Underlying sequence of `lpPrefixCLM p m u`. -/
theorem coeFn_lpPrefixCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) :
    (lpPrefixCLM p m u : ℕ → ℝ) = seqPrefix m u := by
  rfl

/-- Underlying sequence of `lpTailCLM p m u`. -/
theorem coeFn_lpTailCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) :
    (lpTailCLM p m u : ℕ → ℝ) = seqTail m u := by
  rfl

/-- Coordinate evaluation of `lpPrefixCLM`. -/
@[simp, grind =]
theorem lpPrefixCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) (i : ℕ) :
    lpPrefixCLM p m u i = if i < m then u i else 0 := by
  rfl

/-- Coordinate evaluation of `lpTailCLM`. -/
@[simp, grind =]
theorem lpTailCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) (i : ℕ) :
    lpTailCLM p m u i = if i < m then 0 else u i := by
  exact seqTail_apply m u i

/-- Expresses `lpTailCLM` as `u - lpPrefixCLM p m u`. -/
theorem lpTailCLM_eq_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) :
    lpTailCLM p m u = u - lpPrefixCLM p m u := by
  rfl

/-- Decomposition `P_m u + R_m u = u` in `lp`. -/
@[simp]
theorem lpPrefixCLM_add_lpTailCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (u : lp (fun _ : ℕ ↦ ℝ) p) :
    lpPrefixCLM p m u + lpTailCLM p m u = u := by
  exact add_sub_cancel _ _

/-- At cutoff `0`, `lpPrefixCLM` is the zero operator. -/
@[simp]
theorem lpPrefixCLM_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpPrefixCLM p 0 = 0 := by
  ext u i
  simp

/-- At cutoff `0`, `lpTailCLM` is the identity operator. -/
@[simp]
theorem lpTailCLM_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpTailCLM p 0 = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) p) := by
  ext u i
  simp

/-- Expansion of `lpPrefixCLM p m u` as a finite sum of coordinate vectors over `Finset.range m`. -/
theorem lpPrefixCLM_eq_sum_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (u : lp (fun _ : ℕ ↦ ℝ) p) :
    lpPrefixCLM p m u = ∑ i ∈ Finset.range m, lp.single p i (u i) := by
  rw [lp.ext_iff, lp.coeFn_sum]
  ext j
  simp only [coeFn_lpPrefixCLM, seqPrefix_apply, Finset.sum_apply, lp.coeFn_single,
    Finset.sum_pi_single, Finset.mem_range]

/-- Prefix truncation is contractive in the `ℓ_p` norm. -/
theorem norm_lpPrefixCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) :
    ‖lpPrefixCLM p m u‖ ≤ ‖u‖ := by
  refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ ?_
  simpa only [Real.norm_eq_abs, coeFn_lpPrefixCLM] using abs_seqPrefix_apply_le m u i

/-- Tail remainder is contractive in the `ℓ_p` norm. -/
theorem norm_lpTailCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) :
    ‖lpTailCLM p m u‖ ≤ ‖u‖ := by
  refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ ?_
  simpa only [Real.norm_eq_abs, coeFn_lpTailCLM] using abs_seqTail_apply_le m u i

/-- The support of `lpPrefixCLM p m u` is contained in `Set.Iio m`. -/
theorem support_lpPrefixCLM_subset {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
    (u : lp (fun _ : ℕ ↦ ℝ) p) :
    Function.support (lpPrefixCLM p m u : ℕ → ℝ) ⊆ Set.Iio m := by
  rw [coeFn_lpPrefixCLM]
  exact support_seqPrefix_subset m u

/-- The support of `lpTailCLM p m u` is contained in `Set.Ici m`. -/
theorem support_lpTailCLM_subset {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
    (u : lp (fun _ : ℕ ↦ ℝ) p) :
    Function.support (lpTailCLM p m u : ℕ → ℝ) ⊆ Set.Ici m := by
  rw [coeFn_lpTailCLM]
  exact support_seqTail_subset m u

/-- If `u` is supported in `Set.Iio m`, then `lpTailCLM p m u = 0`. -/
theorem lpTailCLM_eq_zero_of_support_subset {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {u : lp (fun _ : ℕ ↦ ℝ) p} (h : Function.support (u : ℕ → ℝ) ⊆ Set.Iio m) :
    lpTailCLM p m u = 0 := by
  rw [lp.ext_iff, coeFn_lpTailCLM]
  exact seqTail_eq_zero_of_support_subset h

/-- Exact $p$-power norm decomposition `‖P_m u‖^p + ‖R_m u‖^p = ‖u‖^p` for finite `p ≥ 1`. -/
theorem norm_lpPrefixCLM_rpow_add_norm_lpTailCLM_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p) :
    ‖lpPrefixCLM p m u‖ ^ p.toReal + ‖lpTailCLM p m u‖ ^ p.toReal = ‖u‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [lpTailCLM_eq_sub, lpPrefixCLM_eq_sum_single, lp.norm_sum_single hp0,
    lp.norm_compl_sum_single hp0]
  ring

/-! ### Disjoint-support `ℓ_p` norm additivity and pointwise bounds -/

private lemma sum_apply_eq_single_of_disjoint_support {ι : Type*} {p : ℝ≥0∞}
    {s : Finset ι} {v : ι → lp (fun _ : ℕ ↦ ℝ) p}
    (hdisj : (s : Set ι).PairwiseDisjoint fun j ↦ Function.support (v j : ℕ → ℝ))
    {j₀ : ι} (hj₀ : j₀ ∈ s) {i : ℕ} (hi : v j₀ i ≠ 0) :
    ∀ j ∈ s, j ≠ j₀ → v j i = 0 := by
  intro j hj hjne
  have hdisj' := hdisj hj₀ hj hjne.symm
  by_contra hji
  exact Set.disjoint_left.mp hdisj' hi hji

/-- Pointwise coordinate bound for a finite sum of pairwise disjointly supported sequences in `lp`:
if every summand has coordinates bounded by `M ≥ 0`, then so does their sum. -/
theorem abs_sum_apply_le_of_disjoint_support {ι : Type*} {p : ℝ≥0∞}
    {s : Finset ι} {v : ι → lp (fun _ : ℕ ↦ ℝ) p}
    (hdisj : (s : Set ι).PairwiseDisjoint fun j ↦ Function.support (v j : ℕ → ℝ))
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j ∈ s, ∀ i : ℕ, |v j i| ≤ M) (i : ℕ) :
    |(∑ j ∈ s, v j) i| ≤ M := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hex : ∃ j₀ ∈ s, v j₀ i ≠ 0
  · rcases hex with ⟨j₀, hj₀, hi₀⟩
    rw [Finset.sum_eq_single j₀ (sum_apply_eq_single_of_disjoint_support hdisj hj₀ hi₀)
      (fun hnot ↦ absurd hj₀ hnot)]
    exact hv j₀ hj₀ i
  · push Not at hex
    rw [Finset.sum_eq_zero hex, abs_zero]
    exact hM

/-- For finite `p ≥ 1`, the $p$-th power of the `ℓ_p` norm is additive across finite sums of
pairwise disjointly supported vectors. -/
theorem norm_sum_rpow_of_disjoint_support {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {s : Finset ι} {v : ι → lp (fun _ : ℕ ↦ ℝ) p}
    (hdisj : (s : Set ι).PairwiseDisjoint fun j ↦ Function.support (v j : ℕ → ℝ)) :
    ‖∑ j ∈ s, v j‖ ^ p.toReal = ∑ j ∈ s, ‖v j‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hcoord : ∀ i : ℕ, ‖(∑ j ∈ s, v j) i‖ ^ p.toReal = ∑ j ∈ s, ‖v j i‖ ^ p.toReal := by
    intro i
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hex : ∃ j₀ ∈ s, v j₀ i ≠ 0
    · rcases hex with ⟨j₀, hj₀, hi₀⟩
      have hzero := sum_apply_eq_single_of_disjoint_support hdisj hj₀ hi₀
      rw [Finset.sum_eq_single j₀ hzero (fun hnot ↦ absurd hj₀ hnot)]
      symm
      refine Finset.sum_eq_single j₀ (fun j hj hjne ↦ ?_) (fun hnot ↦ absurd hj₀ hnot)
      rw [hzero j hj hjne, norm_zero, Real.zero_rpow hp0.ne']
    · push Not at hex
      rw [Finset.sum_eq_zero hex, norm_zero, Real.zero_rpow hp0.ne',
        Finset.sum_eq_zero fun j hj ↦ by rw [hex j hj, norm_zero, Real.zero_rpow hp0.ne']]
  have hLHS := lp.hasSum_norm hp0 (∑ j ∈ s, v j)
  have hRHS : HasSum (fun i : ℕ ↦ ∑ j ∈ s, ‖v j i‖ ^ p.toReal) (∑ j ∈ s, ‖v j‖ ^ p.toReal) :=
    hasSum_sum fun j _ ↦ lp.hasSum_norm hp0 (v j)
  simp_rw [hcoord] at hLHS
  exact hLHS.unique hRHS

/-- For finite `p ≥ 1`, the `ℓ_p` norm of a finite sum of pairwise disjointly supported vectors is
the $(1 / p)$-th power of the sum of their $p$-th power norms. -/
theorem norm_sum_of_disjoint_support {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {s : Finset ι} {v : ι → lp (fun _ : ℕ ↦ ℝ) p}
    (hdisj : (s : Set ι).PairwiseDisjoint fun j ↦ Function.support (v j : ℕ → ℝ)) :
    ‖∑ j ∈ s, v j‖ = (∑ j ∈ s, ‖v j‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [← norm_sum_rpow_of_disjoint_support hp hdisj, ← Real.rpow_mul (lp.norm_nonneg' _),
    mul_one_div_cancel hp0.ne', Real.rpow_one]

/-! ### Absolute continuity of the `ℓ_p` norm -/

/-- For finite `p ≥ 1`, the prefix truncations `lpPrefixCLM p m u` converge to `u` in `ℓ_p` as
`m → ∞`. -/
theorem tendsto_lpPrefixCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : lp (fun _ : ℕ ↦ ℝ) p) :
    Tendsto (fun m ↦ lpPrefixCLM p m u) atTop (𝓝 u) := by
  simp_rw [lpPrefixCLM_eq_sum_single]
  exact (lp.hasSum_single hp u).tendsto_sum_nat

/-- For finite `p ≥ 1`, the tail remainders `lpTailCLM p m u` converge to `0` in `ℓ_p` as
`m → ∞`. -/
theorem tendsto_lpTailCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : lp (fun _ : ℕ ↦ ℝ) p) :
    Tendsto (fun m ↦ lpTailCLM p m u) atTop (𝓝 0) := by
  simp_rw [lpTailCLM_eq_sub]
  simpa only [sub_self] using (tendsto_const_nhds (x := u)).sub (tendsto_lpPrefixCLM hp u)

/-- Absolute continuity of the `ℓ_p` norm (`1 ≤ p < ∞`): for every `u ∈ ℓ_p`,
`‖lpTailCLM p m u‖ → 0` as `m → ∞`. -/
theorem tendsto_lpTailCLM_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : lp (fun _ : ℕ ↦ ℝ) p) :
    Tendsto (fun m ↦ ‖lpTailCLM p m u‖) atTop (𝓝 0) := by
  simpa only [norm_zero] using (tendsto_lpTailCLM hp u).norm

/-! ### Coordinate-vanishing tail subspaces -/

/-- The coordinate-vanishing tail subspace `X_n = {a ∈ X | ∀ i < n, a i = 0}` of a submodule
`X ⊆ ℓ_p`, realized as the intersection of `X` with `ker (lpPrefixCLM p n)`. -/
noncomputable def tailSubspace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (n : ℕ) :
    Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p) :=
  X ⊓ LinearMap.ker (lpPrefixCLM p n).toLinearMap

/-- Definitional unfolding of `tailSubspace`. -/
theorem tailSubspace_def {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (n : ℕ) :
    tailSubspace X n = X ⊓ LinearMap.ker (lpPrefixCLM p n).toLinearMap := by
  rfl

/-- Characterization of membership in `tailSubspace X n`: `a ∈ tailSubspace X n` if and only if
`a ∈ X` and `a i = 0` for all `i < n`. -/
@[simp, grind =]
theorem mem_tailSubspace_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {n : ℕ} {a : lp (fun _ : ℕ ↦ ℝ) p} :
    a ∈ tailSubspace X n ↔ a ∈ X ∧ ∀ i < n, a i = 0 := by
  rw [tailSubspace_def, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    lp.ext_iff]
  refine and_congr_right' ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hi' := congr_fun h i
    simpa only [lpPrefixCLM_apply, lp.coeFn_zero, Pi.zero_apply, hi, ↓reduceIte] using hi'
  · ext i
    simp only [lpPrefixCLM_apply, lp.coeFn_zero, Pi.zero_apply, ite_eq_right_iff]
    exact h i

/-- Every `tailSubspace X n` is contained in `X`. -/
theorem tailSubspace_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (n : ℕ) :
    tailSubspace X n ≤ X := by
  exact inf_le_left

/-- At `n = 0`, `tailSubspace X 0` is `X` itself. -/
@[simp]
theorem tailSubspace_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) :
    tailSubspace X 0 = X := by
  ext a
  simp

/-- The family `n ↦ tailSubspace X n` is antitone. -/
theorem tailSubspace_antitone {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) :
    Antitone (tailSubspace X) := by
  intro m n hmn a ha
  rw [mem_tailSubspace_iff] at ha ⊢
  exact ⟨ha.1, fun i hi ↦ ha.2 i (hi.trans_le hmn)⟩

/-- If `X` is a closed subspace of `ℓ_p`, then `tailSubspace X n` is also closed. -/
theorem isClosed_tailSubspace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)}
    (hX : IsClosed (X : Set (lp (fun _ : ℕ ↦ ℝ) p))) (n : ℕ) :
    IsClosed (tailSubspace X n : Set (lp (fun _ : ℕ ↦ ℝ) p)) := by
  have hset : (tailSubspace X n : Set (lp (fun _ : ℕ ↦ ℝ) p)) =
      (X : Set (lp (fun _ : ℕ ↦ ℝ) p)) ∩ (lpPrefixCLM p n) ⁻¹' {0} := by
    ext a
    simp [tailSubspace_def]
  rw [hset]
  exact hX.inter (isClosed_singleton.preimage (lpPrefixCLM p n).continuous)

/-- If `X` is an infinite-dimensional subspace of `ℓ_p`, then `tailSubspace X n` is also
infinite-dimensional for every `n : ℕ`. -/
theorem not_finite_tailSubspace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (hX : ¬ Module.Finite ℝ X) (n : ℕ) :
    ¬ Module.Finite ℝ (tailSubspace X n) := by
  intro hfin
  let res : X →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i ↦ (x : lp (fun _ : ℕ ↦ ℝ) p) i
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
  let incl : LinearMap.ker res →ₗ[ℝ] tailSubspace X n :=
    { toFun := fun x ↦ ⟨(x : X), mem_tailSubspace_iff.mpr ⟨(x : X).2, fun i hi ↦
        congr_fun x.2 ⟨i, hi⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hincl : Function.Injective incl := by
    intro x y hxy
    have hval : ((x : X) : lp (fun _ : ℕ ↦ ℝ) p) = ((y : X) : lp (fun _ : ℕ ↦ ℝ) p) :=
      congr_arg (fun z : tailSubspace X n ↦ (z : lp (fun _ : ℕ ↦ ℝ) p)) hxy
    exact Subtype.ext (Subtype.ext hval)
  have : Module.Finite ℝ (LinearMap.ker res) :=
    FiniteDimensional.of_injective incl hincl
  have hlift_inj : Function.Injective ((LinearMap.ker res).liftQ res le_rfl) :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot (LinearMap.ker res) res le_rfl le_rfl)
  have : Module.Finite ℝ (X ⧸ LinearMap.ker res) :=
    FiniteDimensional.of_injective ((LinearMap.ker res).liftQ res le_rfl) hlift_inj
  exact hX (Module.Finite.of_submodule_quotient (LinearMap.ker res))

/-- Every infinite-dimensional subspace of `ℓ_p` contains a unit vector. -/
theorem exists_mem_norm_eq_one_of_not_finite {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} (hZ : ¬ Module.Finite ℝ Z) :
    ∃ u ∈ Z, ‖u‖ = 1 := by
  have hne : ∃ y ∈ Z, y ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : Z = ⊥ := eq_bot_iff.mpr fun y hy ↦ by simp [h y hy]
    rw [hbot] at hZ
    exact hZ (Module.Finite.bot ℝ _)
  rcases hne with ⟨y, hyZ, hy0⟩
  have hynorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  refine ⟨‖y‖⁻¹ • y, Z.smul_mem ‖y‖⁻¹ hyZ, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), inv_mul_cancel₀ hynorm]

/-! ### Gliding-hump block construction -/

private lemma exists_next_hump {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (hX : ¬ Module.Finite ℝ X)
    (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (M' : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p),
      M < M' ∧ u ∈ tailSubspace X M ∧ ‖u‖ = 1 ∧ ‖lpTailCLM p M' u‖ ≤ η := by
  obtain ⟨u, huM, hunorm⟩ :=
    exists_mem_norm_eq_one_of_not_finite (not_finite_tailSubspace X hX M)
  have htend := (tendsto_lpTailCLM_zero hp u).eventually (gt_mem_nhds hη)
  rw [Filter.eventually_atTop] at htend
  rcases htend with ⟨M₀, hM₀⟩
  refine ⟨max (M + 1) M₀, u, ?_, huM, hunorm, (hM₀ _ (le_max_right _ _)).le⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)

private lemma sum_half_pow_eq (δ : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, δ / (2 : ℝ) ^ (j + 1) = δ * (1 - 1 / (2 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_half_pow_le {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    ∑ j ∈ Finset.range k, δ / (2 : ℝ) ^ (j + 1) ≤ δ := by
  rw [sum_half_pow_eq]
  have hpos : 0 ≤ δ * (1 / (2 : ℝ) ^ k) := by positivity
  linarith

/-- **Gliding-hump block lemma**: in any infinite-dimensional subspace `X ⊆ ℓ_p` (`1 ≤ p < ∞`),
for any `n, N : ℕ`, `ε > 0`, and `0 < δ < 1`, there exist a cutoff `m : ℕ` with `2 * n < m` and
`N ≤ m` and a unit vector `u ∈ tailSubspace X n` whose prefix truncation `v = lpPrefixCLM p m u`
is supported in `Set.Ico n m`, satisfies `|v j| ≤ ε` for every `j : ℕ` and `1 - δ ≤ ‖v‖ ≤ 1`, and
whose tail remainder `w = lpTailCLM p m u` satisfies `‖w‖ ≤ δ`. -/
theorem exists_gliding_hump_block {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (hX : ¬ Module.Finite ℝ X)
    (n N : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p),
      u ∈ tailSubspace X n ∧
      ‖u‖ = 1 ∧
      2 * n < m ∧
      N ≤ m ∧
      Function.support (lpPrefixCLM p m u : ℕ → ℝ) ⊆ Set.Ico n m ∧
      (∀ j : ℕ, |lpPrefixCLM p m u j| ≤ ε) ∧
      1 - δ ≤ ‖lpPrefixCLM p m u‖ ∧
      ‖lpPrefixCLM p m u‖ ≤ 1 ∧
      ‖lpTailCLM p m u‖ ≤ δ := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  -- Step 1: Inductively build `n = idx 0 < idx 1 < ...` and unit vectors `uSeq j`.
  have hstep : ∀ (j M : ℕ), ∃ (M' : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) p),
      M < M' ∧ u ∈ tailSubspace X M ∧ ‖u‖ = 1 ∧ ‖lpTailCLM p M' u‖ ≤ δ / (2 : ℝ) ^ (j + 1) :=
    fun j M ↦ exists_next_hump hp X hX M (by positivity)
  let idx : ℕ → ℕ := fun j ↦ Nat.rec n (fun i M ↦ (hstep i M).choose) j
  let uSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun j ↦ (hstep j (idx j)).choose_spec.choose
  have hidx_zero : idx 0 = n := rfl
  have hspec (j : ℕ) : idx j < idx (j + 1) ∧ uSeq j ∈ tailSubspace X (idx j) ∧
      ‖uSeq j‖ = 1 ∧ ‖lpTailCLM p (idx (j + 1)) (uSeq j)‖ ≤ δ / (2 : ℝ) ^ (j + 1) :=
    (hstep j (idx j)).choose_spec.choose_spec
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun j ↦ (hspec j).1
  have hidx_mono : Monotone idx := hidx_strict.monotone
  have hidx_ge (j : ℕ) : n + j ≤ idx j := by
    induction j with
    | zero => simp [hidx_zero]
    | succ j ih =>
      have hlt := (hspec j).1
      omega
  -- Decompose each `uSeq j` at cutoff `idx (j + 1)` into `vSeq j` and `wSeq j`.
  let vSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun j ↦ lpPrefixCLM p (idx (j + 1)) (uSeq j)
  let wSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun j ↦ lpTailCLM p (idx (j + 1)) (uSeq j)
  have huvw (j : ℕ) : uSeq j = vSeq j + wSeq j :=
    (lpPrefixCLM_add_lpTailCLM p (idx (j + 1)) (uSeq j)).symm
  have hv_supp (j : ℕ) :
      Function.support (vSeq j : ℕ → ℝ) ⊆ Set.Ico (idx j) (idx (j + 1)) := by
    intro i hi
    simp only [Function.mem_support, vSeq, lpPrefixCLM_apply] at hi
    split_ifs at hi with hlt
    · refine ⟨?_, hlt⟩
      by_contra hge
      exact hi ((mem_tailSubspace_iff.mp (hspec j).2.1).2 i (not_le.mp hge))
    · exact absurd rfl hi
  have hv_disj_lt : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ →
      Disjoint (Function.support (vSeq j₁ : ℕ → ℝ)) (Function.support (vSeq j₂ : ℕ → ℝ)) := by
    intro j₁ j₂ hlt
    refine Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have h1 := hv_supp j₁ hi₁
    have h2 := hv_supp j₂ hi₂
    have hle : idx (j₁ + 1) ≤ idx j₂ := hidx_mono (Nat.succ_le_of_lt hlt)
    exact not_lt_of_ge (hle.trans h2.1) h1.2
  have hv_disj (k : ℕ) :
      (Finset.range k : Set ℕ).PairwiseDisjoint fun j ↦ Function.support (vSeq j : ℕ → ℝ) := by
    intro j₁ _ j₂ _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hv_disj_lt hlt
    · exact (hv_disj_lt hlt).symm
  have hv_norm_lower (j : ℕ) : 1 - δ ≤ ‖vSeq j‖ := by
    have htri : ‖uSeq j‖ ≤ ‖vSeq j‖ + ‖wSeq j‖ := by
      rw [huvw j]
      exact norm_add_le _ _
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hdiv : δ / (2 : ℝ) ^ (j + 1) ≤ δ := div_le_self hδ0.le hpow
    linarith [(hspec j).2.2.1, (hspec j).2.2.2]
  have hv_abs_le (j i : ℕ) : |vSeq j i| ≤ 1 := by
    calc |vSeq j i| = ‖vSeq j i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖vSeq j‖ := lp.norm_apply_le_norm hp_ne_zero (vSeq j) i
      _ ≤ ‖uSeq j‖ := norm_lpPrefixCLM_le (idx (j + 1)) (uSeq j)
      _ = 1 := (hspec j).2.2.1
  -- Step 2: Estimate partial sums `y k = ∑_{j < k} uSeq j` and their norms `s k = ‖y k‖`.
  let y : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun k ↦ ∑ j ∈ Finset.range k, uSeq j
  let s : ℕ → ℝ := fun k ↦ ‖y k‖
  have hw_sum_le (k : ℕ) : ∑ j ∈ Finset.range k, ‖wSeq j‖ ≤ δ :=
    (Finset.sum_le_sum fun j _ ↦ (hspec j).2.2.2).trans (sum_half_pow_le hδ0.le k)
  have hs_lower (k : ℕ) : (1 - δ) * (k : ℝ) ^ (1 / p.toReal) - δ ≤ s k := by
    have hy_split : y k = (∑ j ∈ Finset.range k, vSeq j) + ∑ j ∈ Finset.range k, wSeq j := by
      simp_rw [y, huvw, Finset.sum_add_distrib]
    have hrev : ‖∑ j ∈ Finset.range k, vSeq j‖ - ‖∑ j ∈ Finset.range k, wSeq j‖ ≤ s k := by
      calc ‖∑ j ∈ Finset.range k, vSeq j‖ - ‖∑ j ∈ Finset.range k, wSeq j‖
          = ‖y k - ∑ j ∈ Finset.range k, wSeq j‖ - ‖∑ j ∈ Finset.range k, wSeq j‖ := by
              rw [hy_split, add_sub_cancel_right]
        _ ≤ (‖y k‖ + ‖∑ j ∈ Finset.range k, wSeq j‖) - ‖∑ j ∈ Finset.range k, wSeq j‖ :=
              sub_le_sub_right (norm_sub_le _ _) _
        _ = s k := add_sub_cancel_right _ _
    have hw_norm_sum : ‖∑ j ∈ Finset.range k, wSeq j‖ ≤ δ :=
      (norm_sum_le _ _).trans (hw_sum_le k)
    have hv_rpow :
        ((1 - δ) * (k : ℝ) ^ (1 / p.toReal)) ^ p.toReal ≤
          ‖∑ j ∈ Finset.range k, vSeq j‖ ^ p.toReal := by
      rw [norm_sum_rpow_of_disjoint_support hp (hv_disj k),
        Real.mul_rpow h1mδ.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg k),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_comm]
      calc (k : ℝ) * (1 - δ) ^ p.toReal
          = ∑ _j ∈ Finset.range k, (1 - δ) ^ p.toReal := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range k, ‖vSeq j‖ ^ p.toReal :=
            Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow h1mδ.le (hv_norm_lower j) hp_pos.le
    have hv_bound : (1 - δ) * (k : ℝ) ^ (1 / p.toReal) ≤ ‖∑ j ∈ Finset.range k, vSeq j‖ :=
      (Real.rpow_le_rpow_iff (by positivity) (lp.norm_nonneg' _) hp_pos).mp hv_rpow
    linarith
  -- Step 3: Choose `k` large enough that `1 ≤ s k`, `2 / s k ≤ ε`, `2 * n < idx k`, `N ≤ idx k`.
  let target : ℝ := max 1 (2 / ε)
  let R : ℝ := max 1 ((target + δ) / (1 - δ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (R ^ p.toReal)
  let k : ℕ := max K₀ (max (2 * n + 1) N)
  have hRk : R ≤ (k : ℝ) ^ (1 / p.toReal) := by
    have hkK₀ : R ^ p.toReal ≤ (k : ℝ) :=
      hK₀.trans (Nat.cast_le.mpr (le_max_left _ _))
    have hrpow := Real.rpow_le_rpow (by positivity) hkK₀ (one_div_nonneg.mpr hp_pos.le)
    rwa [← Real.rpow_mul hR_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
  have htarget_le : target ≤ s k := by
    have hdiv : (target + δ) / (1 - δ) ≤ R := le_max_right _ _
    have hmul : target + δ ≤ (1 - δ) * R := by
      have h := mul_le_mul_of_nonneg_left hdiv h1mδ.le
      rwa [mul_div_cancel₀ _ h1mδ.ne'] at h
    have hmul2 : (1 - δ) * R ≤ (1 - δ) * (k : ℝ) ^ (1 / p.toReal) :=
      mul_le_mul_of_nonneg_left hRk h1mδ.le
    linarith [hs_lower k]
  have hs1 : 1 ≤ s k := (le_max_left 1 (2 / ε)).trans htarget_le
  have hs_pos : 0 < s k := zero_lt_one.trans_le hs1
  have h2_div_s : 2 / s k ≤ ε := by
    have h2ε : 2 / ε ≤ s k := (le_max_right 1 (2 / ε)).trans htarget_le
    rw [div_le_iff₀ hs_pos]
    have h := mul_le_mul_of_nonneg_right h2ε hε.le
    rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at h
  -- Step 4: Set `m = idx k` and `u = (s k)⁻¹ • y k` and verify all conclusions.
  let m : ℕ := idx k
  let u : lp (fun _ : ℕ ↦ ℝ) p := (s k)⁻¹ • y k
  have hu_mem : u ∈ tailSubspace X n := by
    refine (tailSubspace X n).smul_mem (s k)⁻¹ (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact tailSubspace_antitone X (hidx_zero ▸ hidx_mono (Nat.zero_le j)) (hspec j).2.1
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
  have hm_gt : 2 * n < m := by
    have h1 : 2 * n + 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : k ≤ m := (Nat.le_add_left k n).trans (hidx_ge k)
    omega
  have hm_ge : N ≤ m := by
    have h1 : N ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    exact h1.trans ((Nat.le_add_left k n).trans (hidx_ge k))
  have hsupp : Function.support (lpPrefixCLM p m u : ℕ → ℝ) ⊆ Set.Ico n m := by
    intro i hi
    have hlt : i < m := support_lpPrefixCLM_subset m u hi
    refine ⟨?_, hlt⟩
    by_contra hge
    have hu0 : u i = 0 := (mem_tailSubspace_iff.mp hu_mem).2 i (not_le.mp hge)
    have hpre0 : lpPrefixCLM p m u i = 0 := by simp [hlt, hu0]
    exact hi hpre0
  have hcoord : ∀ i : ℕ, |lpPrefixCLM p m u i| ≤ ε := by
    intro i
    have hpre : |lpPrefixCLM p m u i| ≤ |u i| := abs_seqPrefix_apply_le m u i
    have hu_eq : u i = (s k)⁻¹ *
        ((∑ j ∈ Finset.range k, vSeq j) i + (∑ j ∈ Finset.range k, wSeq j) i) := by
      have hy_split : y k = (∑ j ∈ Finset.range k, vSeq j) + ∑ j ∈ Finset.range k, wSeq j := by
        simp_rw [y, huvw, Finset.sum_add_distrib]
      have hu_split : u = (s k)⁻¹ •
          ((∑ j ∈ Finset.range k, vSeq j) + ∑ j ∈ Finset.range k, wSeq j) := by
        dsimp [u]
        rw [hy_split]
      rw [hu_split]
      simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hv_i : |(∑ j ∈ Finset.range k, vSeq j) i| ≤ 1 :=
      abs_sum_apply_le_of_disjoint_support (hv_disj k) zero_le_one (fun j _ r ↦ hv_abs_le j r) i
    have hw_i : |(∑ j ∈ Finset.range k, wSeq j) i| ≤ 1 := by
      calc |(∑ j ∈ Finset.range k, wSeq j) i|
          = ‖(∑ j ∈ Finset.range k, wSeq j) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖∑ j ∈ Finset.range k, wSeq j‖ := lp.norm_apply_le_norm hp_ne_zero _ i
        _ ≤ ∑ j ∈ Finset.range k, ‖wSeq j‖ := norm_sum_le _ _
        _ ≤ δ := hw_sum_le k
        _ ≤ 1 := hδ1.le
    calc |lpPrefixCLM p m u i| ≤ |u i| := hpre
      _ = (s k)⁻¹ * |((∑ j ∈ Finset.range k, vSeq j) i + (∑ j ∈ Finset.range k, wSeq j) i)| := by
          rw [hu_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      _ ≤ (s k)⁻¹ * (|(∑ j ∈ Finset.range k, vSeq j) i| +
            |(∑ j ∈ Finset.range k, wSeq j) i|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hs_pos.le)
      _ ≤ (s k)⁻¹ * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hv_i hw_i) (inv_nonneg.mpr hs_pos.le)
      _ = 2 / s k := by ring
      _ ≤ ε := h2_div_s
  have htail_le : ‖lpTailCLM p m u‖ ≤ δ := by
    have htail_v : ∀ j ∈ Finset.range k, lpTailCLM p m (vSeq j) = 0 := by
      intro j hj
      have hj_le : idx (j + 1) ≤ m :=
        hidx_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      refine lpTailCLM_eq_zero_of_support_subset ((hv_supp j).trans ?_)
      intro r hr
      exact hr.2.trans_le hj_le
    have htail_y : lpTailCLM p m (y k) = ∑ j ∈ Finset.range k, lpTailCLM p m (wSeq j) := by
      simp only [y, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [huvw j, map_add, htail_v j hj, zero_add]
    have hinv_le_one : (s k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    calc ‖lpTailCLM p m u‖
        = ‖(s k)⁻¹ • lpTailCLM p m (y k)‖ := by rw [map_smul]
      _ = (s k)⁻¹ * ‖∑ j ∈ Finset.range k, lpTailCLM p m (wSeq j)‖ := by
          rw [htail_y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      _ ≤ (s k)⁻¹ * ∑ j ∈ Finset.range k, ‖lpTailCLM p m (wSeq j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hs_pos.le)
      _ ≤ (s k)⁻¹ * ∑ j ∈ Finset.range k, ‖wSeq j‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ norm_lpTailCLM_le m (wSeq j))
            (inv_nonneg.mpr hs_pos.le)
      _ ≤ (s k)⁻¹ * δ :=
          mul_le_mul_of_nonneg_left (hw_sum_le k) (inv_nonneg.mpr hs_pos.le)
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hinv_le_one hδ0.le
      _ = δ := one_mul δ
  have hpref_upper : ‖lpPrefixCLM p m u‖ ≤ 1 :=
    (norm_lpPrefixCLM_le m u).trans_eq hu_norm
  have hpref_lower : 1 - δ ≤ ‖lpPrefixCLM p m u‖ := by
    have htri : ‖u‖ ≤ ‖lpPrefixCLM p m u‖ + ‖lpTailCLM p m u‖ := by
      calc ‖u‖ = ‖lpPrefixCLM p m u + lpTailCLM p m u‖ := by rw [lpPrefixCLM_add_lpTailCLM]
        _ ≤ ‖lpPrefixCLM p m u‖ + ‖lpTailCLM p m u‖ := norm_add_le _ _
    linarith [hu_norm, htail_le]
  exact ⟨m, u, hu_mem, hu_norm, hm_gt, hm_ge, hsupp, hcoord, hpref_lower, hpref_upper, htail_le⟩

end Papers.arxiv_2203_07299
