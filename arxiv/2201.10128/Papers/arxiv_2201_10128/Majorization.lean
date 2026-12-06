module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Madrid, Barry Simon, Daniel R. Wells,
   "Comparison of Ising Models Under Change of Apriori Measure", arXiv:2201.10128 (v1),
   https://arxiv.org/abs/2201.10128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Majorization Bounds and Karamata's Inequality

This module formalizes Appendix A of José Madrid, Barry Simon, and Daniel R. Wells,
*Comparison of Ising Models Under Change of Apriori Measure* (`arXiv:2201.10128v1`),
developing majorization on $\mathbb{R}^n_{+,\ge}$, Karamata's inequality via convex slope
monotonicity and Abel summation by parts, a single-crossing majorization criterion, convex
symmetric pair bounds, and majorization inequalities for convex functions sampled on uniform
half-grids and symmetric grids.

## Main declarations

- `Papers.arxiv_2201_10128.IsNonnegSorted`: the cone $\mathbb{R}^n_{+,\ge}$ of non-increasing
  non-negative real $n$-tuples.
- `Papers.arxiv_2201_10128.partialSum`: prefix sum $S_k(\mathbf{x}) = \sum_{j < k} x_j$.
- `Papers.arxiv_2201_10128.Majorizes`: majorization $\mathbf{x} \succ \mathbf{y}$ on
  $\mathbb{R}^n_{+,\ge}$.
- `Papers.arxiv_2201_10128.karamata_inequality`: Karamata's inequality for convex functions on
  `[0, M]`.
- `Papers.arxiv_2201_10128.majorizes_of_single_crossing`: single-crossing sufficient condition
  for majorization.
- `Papers.arxiv_2201_10128.convex_symmetric_pair_le`: monotonicity and strictness of symmetric
  averages $\frac{1}{2}(\psi(a) + \psi(2c - a))$ for convex $\psi$ on $[0, 1]$.
- `Papers.arxiv_2201_10128.grid_average_bounds`: upper and lower bounds for the uniform grid
  average $\overline{\psi}$ and lower bound on the count of points below $\overline{\psi}$.
- `Papers.arxiv_2201_10128.majorization_bound_half_grid`: non-negativity of
  $\sum_{j=0}^N \Phi(\psi(j/N) - \overline{\psi})$ for odd convex $\Phi$ and monotone convex
  $\psi$ on $[0, 1]$.
- `Papers.arxiv_2201_10128.majorization_bound_symmetric_grid`: non-negativity of
  $\sum_{j=-N}^N \Phi(\psi(j/N) - \overline{\psi})$ for even convex $\psi$ on $[-1, 1]$ and
  odd convex $\Phi$ via the shift-zero construction.
- `Papers.arxiv_2201_10128.example_spin6_majorizes`: explicit majorization verification for the
  spin-$6$ difference vectors.

## Source correspondence

- Equations `(A.8)`–`(A.9)`: `IsNonnegSorted`, `partialSum`, `Majorizes`.
- Theorem `A.3`, equation `(A.10)`: `karamata_inequality`.
- Proposition `A.4`, equation `(A.11)`: `majorizes_of_single_crossing`.
- Lemma `A.5`, equations `(A.12)`–`(A.13)`: `convex_symmetric_pair_le`.
- Proposition `A.6`, equations `(A.15)`–`(A.16)`: `grid_average_bounds`,
  `grid_average_strict_bounds`.
- Theorem `A.1`, equations `(A.1)`–`(A.2)`: `majorization_bound_half_grid`,
  `majorization_bound_half_grid_pos`.
- Theorem `A.2`, equations `(A.3)`–`(A.6)`: `majorization_bound_symmetric_grid`.
- Example `A.7`, equation `(A.22)`: `spin6X`, `spin6Y`, `spin6W`, `example_spin6_majorizes`.

## Formalization Notes

- In Theorem `A.1` (`arXiv:2201.10128v1`, equation `(A.2)`), the lower index of summation is
  written as $j = 1$ rather than $j = 0$, although the proof (`(A.18)`–`(A.20)`) sums over all
  $N + 1$ points $j = 0, \dots, N$. Without assuming $\Phi \ge 0$ on $[0, M]$ (which holds in
  the paper's application $\Phi(y) = y^{2m+1}$), the sum starting at $j = 1$ can be strictly
  negative (e.g., $N = 1$, $\psi(x) = x$, $\Phi(t) = -t$; see
  `majorization_bound_half_grid_pos_counterexample`). Both the $(N+1)$-term bound and the
  repaired $N$-term bound assuming $\Phi \ge 0$ on $[0, M]$ are proved.
- In Theorem `A.2` (`arXiv:2201.10128v1`), the proof invokes the upper bound
  $\overline{\psi} \le \frac{1}{2}(\psi(0) + \psi(1))$ from `(A.16)` to deduce
  $w_1 = x_1 \ge y_1$. For the $(2N+1)$-point symmetric average `(A.3)`, where $\pm 1$ carry
  twice the weight of $0$, `(A.4)` alone does not imply
  $\overline{\psi} \le \frac{1}{2}(\psi(0) + \psi(1))$, and `(A.6)` can fail without it
  (e.g., $N = 2$, $\psi(x) = \max(\frac{4}{5}|x|, \frac{6}{5}|x| - \frac{1}{5})$,
  $\Phi(t) = t^5$; see `majorization_bound_symmetric_grid_counterexample`). Adding
  $2\overline{\psi} \le \psi(0) + \psi(1)$ (which holds in the paper's application
  $\psi(x) = (Sx)^2$ for all integers $S \ge 2$) repairs the proof.
-/

namespace Papers.arxiv_2201_10128

public section

/-! ### Majorization on $\mathbb{R}^n_{+,\ge}$ -/

/-- A finite tuple of non-negative real numbers arranged in non-increasing order, corresponding to
the cone $\mathbb{R}^n_{+,\ge}$. -/
def IsNonnegSorted {n : ℕ} (x : Fin n → ℝ) : Prop :=
  Antitone x ∧ ∀ i : Fin n, 0 ≤ x i

/-- Definitional characterization of `IsNonnegSorted`. -/
theorem IsNonnegSorted_iff {n : ℕ} (x : Fin n → ℝ) :
    IsNonnegSorted x ↔ Antitone x ∧ ∀ i : Fin n, 0 ≤ x i := by rfl

/-- The $k$-th prefix sum $S_k(\mathbf{x}) = \sum_{j < k} x_j$ of a tuple `x : Fin n → ℝ`. -/
def partialSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), x j

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    partialSum x k = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), x j := by rfl

/-- The zero-length prefix sum vanishes. -/
@[simp]
theorem partialSum_zero {n : ℕ} (x : Fin n → ℝ) : partialSum x 0 = 0 := by
  simp [partialSum]

/-- Advancing a prefix sum by one step within bounds adds the next coordinate. -/
theorem partialSum_succ {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    partialSum x (k + 1) = partialSum x k + x ⟨k, hk⟩ := by
  have hset :
      Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by simp
  rw [partialSum, hset, Finset.sum_insert hmem, add_comm, partialSum]

/-- Any prefix sum at index `k ≥ n` equals the total sum of all coordinates. -/
theorem partialSum_of_ge {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    partialSum x k = ∑ j : Fin n, x j := by
  have hset : Finset.univ.filter (fun j : Fin n ↦ j.val < k) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le j.isLt hk
  rw [partialSum, hset]

/-- Majorization on $\mathbb{R}^n_{+,\ge}$: `x` majorizes `y` if both tuples are non-negative and
non-increasing, have equal total sum, and every prefix sum of `x` dominates the corresponding
prefix sum of `y`. -/
def Majorizes {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  IsNonnegSorted x ∧ IsNonnegSorted y ∧
    (∑ j : Fin n, x j = ∑ j : Fin n, y j) ∧
    ∀ k : ℕ, k ≤ n → partialSum y k ≤ partialSum x k

/-- Majorization is reflexive on $\mathbb{R}^n_{+,\ge}$. -/
theorem majorizes_refl {n : ℕ} {x : Fin n → ℝ} (hx : IsNonnegSorted x) : Majorizes x x :=
  ⟨hx, hx, rfl, fun _ _ ↦ le_rfl⟩

/-- Majorization is transitive on $\mathbb{R}^n_{+,\ge}$. -/
theorem majorizes_trans {n : ℕ} {x y z : Fin n → ℝ} (hxy : Majorizes x y) (hyz : Majorizes y z) :
    Majorizes x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.1.trans hyz.2.2.1,
    fun k hk ↦ (hyz.2.2.2 k hk).trans (hxy.2.2.2 k hk)⟩

/-- Equivalence between `ℕ`-indexed prefix-sum dominance and `Fin n`-indexed prefix-sum
dominance in `Majorizes`. -/
theorem majorizes_iff_fin {n : ℕ} (x y : Fin n → ℝ) :
    Majorizes x y ↔
      IsNonnegSorted x ∧ IsNonnegSorted y ∧
        (∑ j : Fin n, x j = ∑ j : Fin n, y j) ∧
        ∀ k : Fin n, ∑ j ≤ k, y j ≤ ∑ j ≤ k, x j := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun k ↦ ?_⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun k hk ↦ ?_⟩⟩
  · have h1 := h.2.2.2 (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    have hset : ∀ f : Fin n → ℝ, partialSum f (k.val + 1) = ∑ j ≤ k, f j := by
      intro f
      unfold partialSum
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
      omega
    rwa [hset y, hset x] at h1
  · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · simp
    · have hklt : k - 1 < n := by omega
      have h1 := h.2.2.2 ⟨k - 1, hklt⟩
      have hset : ∀ f : Fin n → ℝ, partialSum f k = ∑ j ≤ (⟨k - 1, hklt⟩ : Fin n), f j := by
        intro f
        unfold partialSum
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
        omega
      rwa [hset y, hset x]

/-! ### Karamata's Inequality -/

private theorem convexOn_slope_le_of_le {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    {a₂ b₂ a₁ b₁ : ℝ} (ha₂ : a₂ ∈ s) (hb₂ : b₂ ∈ s) (ha₁ : a₁ ∈ s) (hb₁ : b₁ ∈ s)
    (hlt₂ : a₂ < b₂) (hlt₁ : a₁ < b₁) (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) :
    (φ b₂ - φ a₂) / (b₂ - a₂) ≤ (φ b₁ - φ a₁) / (b₁ - a₁) := by
  rcases eq_or_ne b₂ a₁ with rfl | hne
  · exact hφ.slope_mono_adjacent ha₂ hb₁ hlt₂ hlt₁
  · have hs1 := hφ.secant_mono hb₂ ha₂ ha₁ hlt₂.ne hne.symm ha
    have hs2 := hφ.secant_mono ha₁ hb₂ hb₁ hne hlt₁.ne' hb
    rw [← neg_div_neg_eq, neg_sub, neg_sub] at hs1 hs2
    linarith

private noncomputable def nextDiffSlope {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ)
    (k : ℕ) (fb : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℕ, k ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩ then
    let m₀ := Nat.find h
    have hm₀ : m₀ < n := (Nat.find_spec h).2.1
    (φ (x ⟨m₀, hm₀⟩) - φ (y ⟨m₀, hm₀⟩)) / (x ⟨m₀, hm₀⟩ - y ⟨m₀, hm₀⟩)
  else fb

private theorem nextDiffSlope_pos {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ) (k : ℕ) (fb : ℝ)
    (h : ∃ m : ℕ, k ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩) :
    nextDiffSlope x y φ k fb =
      let m₀ := Nat.find h
      have hm₀ : m₀ < n := (Nat.find_spec h).2.1
      (φ (x ⟨m₀, hm₀⟩) - φ (y ⟨m₀, hm₀⟩)) / (x ⟨m₀, hm₀⟩ - y ⟨m₀, hm₀⟩) := by
  unfold nextDiffSlope
  rw [dite_eq_left]

private theorem nextDiffSlope_neg {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ) (k : ℕ) (fb : ℝ)
    (hnot : ¬∃ m : ℕ, k ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩) :
    nextDiffSlope x y φ k fb = fb := by
  unfold nextDiffSlope
  rw [dite_eq_right]
  exact fun h ↦ False.elim (hnot h)

private noncomputable def karamataSlope {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ) : ℕ → ℝ
  | 0 => nextDiffSlope x y φ 0 0
  | k + 1 => nextDiffSlope x y φ (k + 1) (karamataSlope x y φ k)

private theorem karamataSlope_eq_nextDiffSlope {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ) (k : ℕ) :
    ∃ fb : ℝ, karamataSlope x y φ k = nextDiffSlope x y φ k fb := by
  cases k with
  | zero => exact ⟨0, rfl⟩
  | succ k => exact ⟨karamataSlope x y φ k, rfl⟩

private theorem karamataSlope_mul_applied {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ)
    {k : ℕ} (hk : k < n) :
    karamataSlope x y φ k * (x ⟨k, hk⟩ - y ⟨k, hk⟩) = φ (x ⟨k, hk⟩) - φ (y ⟨k, hk⟩) := by
  classical
  by_cases heq : x ⟨k, hk⟩ = y ⟨k, hk⟩
  · simp [heq]
  · have hex : ∃ m : ℕ, k ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩ :=
      ⟨k, le_rfl, hk, hk, heq⟩
    have hm₀_spec := Nat.find_spec hex
    have hfind : Nat.find hex = k :=
      le_antisymm (Nat.find_min' hex ⟨le_rfl, hk, hk, heq⟩) hm₀_spec.1
    obtain ⟨fb, hfb⟩ := karamataSlope_eq_nextDiffSlope x y φ k
    have hval : karamataSlope x y φ k =
        (φ (x ⟨k, hk⟩) - φ (y ⟨k, hk⟩)) / (x ⟨k, hk⟩ - y ⟨k, hk⟩) := by
      rw [hfb, nextDiffSlope_pos x y φ k fb hex]
      have hidx : (⟨Nat.find hex, hm₀_spec.2.1⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hfind
      dsimp only
      rw [hidx]
    rw [hval, div_mul_cancel₀ _ (sub_ne_zero.mpr heq)]

private theorem karamataSlope_antitone {n : ℕ} {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) {M : ℝ}
    (hx_mem : ∀ i : Fin n, x i ∈ Set.Icc 0 M) (hy_mem : ∀ i : Fin n, y i ∈ Set.Icc 0 M)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 M) φ) :
    Antitone (karamataSlope x y φ) := by
  classical
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hex1 : ∃ m : ℕ, k + 1 ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩
  · have hex0 : ∃ m : ℕ, k ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩ :=
      let ⟨m, hkm, hmn, hm, hne⟩ := hex1; ⟨m, Nat.le_of_succ_le hkm, hmn, hm, hne⟩
    set m₁ := Nat.find hex1
    set m₀ := Nat.find hex0
    have hm₁_spec := Nat.find_spec hex1
    have hm₀_spec := Nat.find_spec hex0
    have hidx_le : (⟨m₀, hm₀_spec.2.1⟩ : Fin n) ≤ ⟨m₁, hm₁_spec.2.1⟩ :=
      Nat.find_min' hex0 ⟨Nat.le_of_succ_le hm₁_spec.1, hm₁_spec.2.1, hm₁_spec.2.2⟩
    have hslope_eq : ∀ (i : Fin n) (hne : x i ≠ y i),
        (φ (x i) - φ (y i)) / (x i - y i) =
          (φ (max (x i) (y i)) - φ (min (x i) (y i))) / (max (x i) (y i) - min (x i) (y i)) := by
      intro i hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_right hlt.le, min_eq_left hlt.le, ← neg_div_neg_eq, neg_sub, neg_sub]
      · rw [max_eq_left hgt.le, min_eq_right hgt.le]
    obtain ⟨fb, hfb⟩ := karamataSlope_eq_nextDiffSlope x y φ k
    have hmin_mem : ∀ i : Fin n, min (x i) (y i) ∈ Set.Icc 0 M := fun i ↦
      ⟨le_min (hx_mem i).1 (hy_mem i).1, (min_le_left _ _).trans (hx_mem i).2⟩
    have hmax_mem : ∀ i : Fin n, max (x i) (y i) ∈ Set.Icc 0 M := fun i ↦
      ⟨(hx_mem i).1.trans (le_max_left _ _), max_le (hx_mem i).2 (hy_mem i).2⟩
    rw [karamataSlope, nextDiffSlope_pos x y φ (k + 1) _ hex1, hfb,
      nextDiffSlope_pos x y φ k fb hex0]
    dsimp only
    rw [hslope_eq _ hm₁_spec.2.2.2, hslope_eq _ hm₀_spec.2.2.2]
    exact convexOn_slope_le_of_le hφ (hmin_mem _) (hmax_mem _) (hmin_mem _) (hmax_mem _)
      (min_lt_max.mpr hm₁_spec.2.2.2) (min_lt_max.mpr hm₀_spec.2.2.2)
      (min_le_min (hx hidx_le) (hy hidx_le)) (max_le_max (hx hidx_le) (hy hidx_le))
  · rw [karamataSlope, nextDiffSlope_neg x y φ (k + 1) _ hex1]

private theorem abel_sum_diff {n : ℕ} (c : ℕ → ℝ) (x y : Fin n → ℝ) :
    ∑ j : Fin n, c j.val * (x j - y j) =
      (∑ j ∈ Finset.range (n - 1),
        (c j - c (j + 1)) * (partialSum x (j + 1) - partialSum y (j + 1))) +
        (if 0 < n then c (n - 1) * (partialSum x n - partialSum y n) else 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hpart_cast : ∀ (f : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m),
        partialSum (fun i : Fin m ↦ f i.castSucc) k = partialSum f k := by
      intro f k hk
      unfold partialSum
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ i.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro _ _ _ _ h; exact Fin.castSucc_inj.mp h
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, lt_of_lt_of_le hj hk⟩, by simp [hj], rfl⟩
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun i : Fin m ↦ x i.castSucc) (fun i : Fin m ↦ y i.castSucc)]
    simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, ↓reduceIte]
    have hlast : x (Fin.last m) - y (Fin.last m) =
        (partialSum x (m + 1) - partialSum y (m + 1)) -
          (partialSum x m - partialSum y m) := by
      have hx := partialSum_succ x (Nat.lt_succ_self m)
      have hy := partialSum_succ y (Nat.lt_succ_self m)
      change partialSum x (m + 1) = partialSum x m + x (Fin.last m) at hx
      change partialSum y (m + 1) = partialSum y m + y (Fin.last m) at hy
      linarith
    rw [hlast]
    cases m with
    | zero => simp
    | succ r =>
      have hr : 0 < r + 1 := Nat.zero_lt_succ r
      simp only [hr, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_range_succ]
      rw [hpart_cast x (r + 1) le_rfl, hpart_cast y (r + 1) le_rfl]
      have hcongr :
          ∑ j ∈ Finset.range r,
            (c j - c (j + 1)) *
              (partialSum (fun i : Fin (r + 1) ↦ x i.castSucc) (j + 1) -
                partialSum (fun i : Fin (r + 1) ↦ y i.castSucc) (j + 1)) =
          ∑ j ∈ Finset.range r,
            (c j - c (j + 1)) * (partialSum x (j + 1) - partialSum y (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j + 1 ≤ r + 1 := by simp only [Finset.mem_range] at hj; omega
        rw [hpart_cast x (j + 1) hj', hpart_cast y (j + 1) hj']
      rw [hcongr]
      ring

/-- Karamata's inequality: if `x` majorizes `y` in $\mathbb{R}^n_{+,\ge}$ and `φ` is convex on
`[0, M]` with all coordinates bounded above by `M`, then
$\sum_{j=0}^{n-1} \varphi(y_j) \le \sum_{j=0}^{n-1} \varphi(x_j)$. -/
theorem karamata_inequality {n : ℕ} {x y : Fin n → ℝ} (hxy : Majorizes x y)
    {M : ℝ} (hxM : ∀ i : Fin n, x i ≤ M) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 M) φ) :
    ∑ j : Fin n, φ (y j) ≤ ∑ j : Fin n, φ (x j) := by
  have hx_mem : ∀ i : Fin n, x i ∈ Set.Icc 0 M := fun i ↦ ⟨hxy.1.2 i, hxM i⟩
  have hy_mem : ∀ i : Fin n, y i ∈ Set.Icc 0 M := by
    intro i
    refine ⟨hxy.2.1.2 i, ?_⟩
    have hy0 : y i ≤ y ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := hxy.2.1.1 (Nat.zero_le _)
    have hp1 : partialSum y 1 ≤ partialSum x 1 :=
      hxy.2.2.2 1 (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
    rw [partialSum_succ y (Nat.zero_lt_of_lt i.isLt), partialSum_zero, zero_add,
      partialSum_succ x (Nat.zero_lt_of_lt i.isLt), partialSum_zero, zero_add] at hp1
    exact hy0.trans (hp1.trans (hxM _))
  set c := karamataSlope x y φ
  have hc_anti : Antitone c := karamataSlope_antitone hxy.1.1 hxy.2.1.1 hx_mem hy_mem hφ
  have hdiff : ∑ j : Fin n, (φ (x j) - φ (y j)) = ∑ j : Fin n, c j.val * (x j - y j) :=
    Finset.sum_congr rfl fun j _ ↦ (karamataSlope_mul_applied x y φ j.isLt).symm
  rw [← sub_nonneg, ← Finset.sum_sub_distrib, hdiff, abel_sum_diff c x y]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj_lt : j + 1 ≤ n := by simp only [Finset.mem_range] at hj; omega
    exact mul_nonneg (sub_nonneg.mpr (hc_anti (Nat.le_succ j)))
      (sub_nonneg.mpr (hxy.2.2.2 (j + 1) hj_lt))
  · split_ifs with hn
    · rw [partialSum_of_ge x le_rfl, partialSum_of_ge y le_rfl, hxy.2.2.1, sub_self, mul_zero]
    · exact le_rfl

/-! ### Single-Crossing Majorization Criterion -/

private theorem partialSum_le_of_single_crossing {n : ℕ} {x y : Fin n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hsum : ∑ j : Fin n, y j ≤ c + ∑ j : Fin n, x j) (l : ℕ)
    (hlt : ∀ j : Fin n, j.val < l → y j ≤ x j)
    (hge : ∀ j : Fin n, l ≤ j.val → x j ≤ y j) :
    ∀ k : ℕ, k ≤ n → partialSum y k ≤ c + partialSum x k := by
  intro k _
  by_cases hkl : k ≤ l
  · unfold partialSum
    have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), y j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), x j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hlt j (lt_of_lt_of_le hj hkl)
    linarith
  · push Not at hkl
    set tail : (Fin n → ℝ) → ℝ := fun f ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), f j
    have hcomp :
        Finset.univ.filter (fun j : Fin n ↦ ¬(j.val < k)) =
          Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val) := by ext j; simp
    have hsplit : ∀ f : Fin n → ℝ, ∑ j : Fin n, f j = partialSum f k + tail f := by
      intro f; unfold partialSum tail; rw [← hcomp]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < k) f).symm
    have htail : tail x ≤ tail y := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hge j (le_trans (le_of_lt hkl) hj)
    have h1 := hsplit x
    have h2 := hsplit y
    rw [h1, h2] at hsum
    linarith

/-- Single-crossing criterion: if `x, y` lie in $\mathbb{R}^n_{+,\ge}$ with equal total sum,
`y j ≤ x j` for `j < l`, and `x j ≤ y j` for `j ≥ l`, then `x` majorizes `y`. -/
theorem majorizes_of_single_crossing {n : ℕ} {x y : Fin n → ℝ}
    (hx : IsNonnegSorted x) (hy : IsNonnegSorted y)
    (hsum : ∑ j : Fin n, x j = ∑ j : Fin n, y j) (l : ℕ)
    (hlt : ∀ j : Fin n, j.val < l → y j ≤ x j)
    (hge : ∀ j : Fin n, l ≤ j.val → x j ≤ y j) :
    Majorizes x y :=
  ⟨hx, hy, hsum, fun k hk ↦ by
    have h := partialSum_le_of_single_crossing le_rfl (by linarith) l hlt hge k hk
    linarith⟩

private theorem partialSum_le_of_step_crossing {m : ℕ} {z u : Fin m → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hsum : ∑ i : Fin m, u i ≤ c + ∑ i : Fin m, z i)
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < m,
      z ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ u ⟨i, Nat.lt_of_succ_lt hi⟩ →
        z ⟨i + 1, hi⟩ ≤ u ⟨i + 1, hi⟩) :
    ∀ r : ℕ, r ≤ m → partialSum u r ≤ c + partialSum z r := by
  by_cases hcross : ∃ i : ℕ, ∃ hi : i < m, z ⟨i, hi⟩ ≤ u ⟨i, hi⟩
  · classical
    set l := Nat.find hcross
    have hl_spec := Nat.find_spec hcross
    have hlt_l : ∀ j : Fin m, j.val < l → u j ≤ z j := by
      intro j hjl; by_contra hnot; push Not at hnot
      exact Nat.find_min hcross hjl ⟨j.isLt, hnot.le⟩
    have hge_l : ∀ j : Fin m, l ≤ j.val → z j ≤ u j := by
      intro j hlj
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlj
      induction d generalizing j with
      | zero =>
        rw [show j = ⟨l, hl_spec.1⟩ from Fin.ext (by omega)]
        exact hl_spec.2
      | succ d ih =>
        have hprev := ih ⟨l + d, by omega⟩ (Nat.le_add_right l d) rfl
        rw [show j = ⟨l + d + 1, by omega⟩ from Fin.ext (by omega)]
        exact hstep (l + d) (by omega) hprev
    exact partialSum_le_of_single_crossing hc hsum l hlt_l hge_l
  · push Not at hcross
    intro r _
    have hle : partialSum u r ≤ partialSum z r := by
      unfold partialSum
      exact Finset.sum_le_sum fun j _ ↦ (hcross j.val j.isLt).le
    linarith

/-! ### Convex Symmetric Pair Bounds and Grid Averages -/

/-- For a convex function `ψ` on `[0, 1]`, the symmetric average
$\frac{1}{2}(\psi(a) + \psi(2c - a))$ increases as `a` moves outward from `c` toward `b`, and the
increase is strict unless `ψ'` is constant on `(2 * c - a, a)`. -/
theorem convex_symmetric_pair_le {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc 0 1) ψ)
    {a b c : ℝ} (hb0 : 0 ≤ 2 * c - b) (hba : 2 * c - b < 2 * c - a)
    (hac : 2 * c - a ≤ c) (hca : c ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ψ c ≤ (1 / 2 : ℝ) * (ψ a + ψ (2 * c - a)) ∧
      (1 / 2 : ℝ) * (ψ a + ψ (2 * c - a)) ≤ (1 / 2 : ℝ) * (ψ b + ψ (2 * c - b)) ∧
      ((¬ ∃ m : ℝ, ∀ x ∈ Set.Ioo (2 * c - a) a, HasDerivAt ψ m x) →
        (1 / 2 : ℝ) * (ψ a + ψ (2 * c - a)) < (1 / 2 : ℝ) * (ψ b + ψ (2 * c - b))) := by
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hb0, hba, hac], hb1⟩
  have hbt_mem : 2 * c - b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb0, by linarith only [hba, hac, hab, hb1]⟩
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hb0, hba, hac], by linarith only [hab, hb1]⟩
  have hat_mem : 2 * c - a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hb0, hba], by linarith only [hac, hab, hb1]⟩
  refine ⟨?_, ?_⟩
  · have hconv := hψ.2 ha_mem hat_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (2 * c - a) = c by simp [smul_eq_mul]; ring] at hconv
    simp only [smul_eq_mul] at hconv
    linarith
  · have hden : 0 < b - (2 * c - b) := by linarith only [hca, hab]
    set t := (a - (2 * c - b)) / (b - (2 * c - b))
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have h1t0 : 0 ≤ 1 - t := by have : t ≤ 1 := (div_le_one hden).mpr (by linarith); linarith
    have hconv1 := hψ.2 hb_mem hbt_mem ht0 h1t0 (by ring)
    have hconv2 := hψ.2 hb_mem hbt_mem h1t0 ht0 (by ring)
    have hpt1 : t • b + (1 - t) • (2 * c - b) = a := by
      simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
    have hpt2 : (1 - t) • b + t • (2 * c - b) = 2 * c - a := by
      simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
    rw [hpt1] at hconv1; rw [hpt2] at hconv2
    simp only [smul_eq_mul] at hconv1 hconv2
    have hle_ab : (1 / 2 : ℝ) * (ψ a + ψ (2 * c - a)) ≤
        (1 / 2 : ℝ) * (ψ b + ψ (2 * c - b)) := by linarith
    refine ⟨hle_ab, fun hnot ↦ ?_⟩
    by_contra hlt
    have heq : ψ a + ψ (2 * c - a) = ψ b + ψ (2 * c - b) := by linarith
    have hψa : ψ a = t * ψ b + (1 - t) * ψ (2 * c - b) := by linarith
    set m : ℝ := (ψ b - ψ (2 * c - b)) / (b - (2 * c - b))
    set k : ℝ := ψ (2 * c - b) - m * (2 * c - b)
    have hL_b : m * b + k = ψ b := by simp only [m, k]; field_simp [hden.ne']; ring
    have hL_bt : m * (2 * c - b) + k = ψ (2 * c - b) := by simp only [m, k]; ring
    have hL_a : m * a + k = ψ a := by
      have : m * a + k = t * (m * b + k) + (1 - t) * (m * (2 * c - b) + k) := by
        simp only [t]; field_simp [hden.ne']; ring
      rw [this, hL_b, hL_bt, hψa]
    have h_eq_on : ∀ y ∈ Set.Ioo (2 * c - a) a, ψ y = m * y + k := by
      intro y hy
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hb0, hba, hy.1], by linarith [hy.2, hab, hb1]⟩
      have hupper : ψ y ≤ m * y + k := by
        set u := (y - (2 * c - b)) / (b - (2 * c - b))
        have hu0 : 0 ≤ u := div_nonneg (by linarith [hba, hy.1]) hden.le
        have h1u0 : 0 ≤ 1 - u := by
          have : u ≤ 1 := (div_le_one hden).mpr (by linarith [hy.2, hab])
          linarith
        have hc := hψ.2 hb_mem hbt_mem hu0 h1u0 (by ring)
        have hpt : u • b + (1 - u) • (2 * c - b) = y := by
          simp only [smul_eq_mul, u]; field_simp [hden.ne']; ring
        rw [hpt] at hc
        simp only [smul_eq_mul] at hc
        have hL_y : m * y + k = u * ψ b + (1 - u) * ψ (2 * c - b) := by
          rw [← hL_b, ← hL_bt]; simp only [u]; field_simp [hden.ne']; ring
        linarith
      have hlower : m * y + k ≤ ψ y := by
        have hby : 0 < b - y := by linarith [hy.2, hab]
        set s := (b - a) / (b - y)
        have hs0 : 0 < s := div_pos (by linarith) hby
        have h1s0 : 0 ≤ 1 - s := by
          have : s ≤ 1 := (div_le_one hby).mpr (by linarith [hy.2])
          linarith
        have hc := hψ.2 hy_mem hb_mem hs0.le h1s0 (by ring)
        have hpt : s • y + (1 - s) • b = a := by
          simp only [smul_eq_mul, s]; field_simp [hby.ne']; ring
        rw [hpt] at hc
        simp only [smul_eq_mul] at hc
        have hL_comb : s * (m * y + k) + (1 - s) * ψ b = ψ a := by
          rw [← hL_b, ← hL_a]; simp only [s]; field_simp [hby.ne']; ring
        nlinarith
      exact le_antisymm hupper hlower
    apply hnot
    refine ⟨m, fun x hx ↦ ?_⟩
    have h_ev : ψ =ᶠ[nhds x] (fun y ↦ m * y + k) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) h_eq_on
    have hderiv : HasDerivAt (fun y : ℝ ↦ m * y + k) m x := by
      simpa using ((hasDerivAt_id x).const_mul m).add_const k
    exact hderiv.congr_of_eventuallyEq h_ev

/-- Uniform average of `ψ` over the `N + 1` grid points `j / N` for `j = 0, ..., N`. -/
noncomputable def halfGridAvg (ψ : ℝ → ℝ) (N : ℕ) : ℝ :=
  ((N + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (N + 1), ψ ((j : ℝ) / (N : ℝ))

/-- Definitional unfolding of `halfGridAvg`. -/
theorem halfGridAvg_def (ψ : ℝ → ℝ) (N : ℕ) :
    halfGridAvg ψ N =
      ((N + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (N + 1), ψ ((j : ℝ) / (N : ℝ)) := by rfl

private theorem symmetric_pair_on_unit {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc 0 1) ψ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ψ (1 / 2) ≤ (1 / 2 : ℝ) * (ψ x + ψ (1 - x)) ∧
      (1 / 2 : ℝ) * (ψ x + ψ (1 - x)) ≤ (1 / 2 : ℝ) * (ψ 0 + ψ 1) := by
  have h01_mid : ψ (1 / 2) ≤ (1 / 2 : ℝ) * (ψ 0 + ψ 1) := by
    have h := hψ.2 (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 by simp] at h
    simp only [smul_eq_mul] at h
    linarith
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · norm_num [h01_mid]
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · norm_num [add_comm (ψ 1) (ψ 0), h01_mid]
    · rcases le_total (1 / 2 : ℝ) x with hhalf | hhalf
      · have hpair := convex_symmetric_pair_le hψ (a := x) (b := 1) (c := 1 / 2)
          (by norm_num) (by linarith) (by linarith) hhalf hx1' le_rfl
        rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num,
          show 2 * (1 / 2 : ℝ) - x = 1 - x by ring, add_comm (ψ 1) (ψ 0)] at hpair
        exact ⟨hpair.1, hpair.2.1⟩
      · have hpair := convex_symmetric_pair_le hψ (a := 1 - x) (b := 1) (c := 1 / 2)
          (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
        rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num,
          show 2 * (1 / 2 : ℝ) - (1 - x) = x by ring,
          add_comm (ψ (1 - x)) (ψ x), add_comm (ψ 1) (ψ 0)] at hpair
        exact ⟨hpair.1, hpair.2.1⟩

private theorem half_grid_reflect_sum {N : ℕ} (hN : 1 ≤ N) (ψ : ℝ → ℝ) :
    ∑ j ∈ Finset.range (N + 1), ψ (1 - (j : ℝ) / (N : ℝ)) =
      ∑ j ∈ Finset.range (N + 1), ψ ((j : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  congr 1
  rw [show N + 1 - 1 - j = N - j by omega, Nat.cast_sub (by omega)]
  field_simp [hN_pos.ne']; ring

/-- Grid average bounds: for `N ≥ 1` and a monotone convex function `ψ` on `[0, 1]`,
`ψ (1 / 2) ≤ halfGridAvg ψ N ≤ (1 / 2) * (ψ 0 + ψ 1)` and at least `(N + 1) / 2` grid values
satisfy `ψ (j / N) ≤ halfGridAvg ψ N`. -/
theorem grid_average_bounds {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ → ℝ}
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 1)) (hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ) :
    ψ (1 / 2) ≤ halfGridAvg ψ N ∧
      halfGridAvg ψ N ≤ (1 / 2 : ℝ) * (ψ 0 + ψ 1) ∧
      ((N + 1 : ℝ) / 2 ≤
        (((Finset.range (N + 1)).filter
          (fun j : ℕ ↦ ψ ((j : ℝ) / (N : ℝ)) ≤ halfGridAvg ψ N)).card : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hreflect := half_grid_reflect_sum hN ψ
  have hpair_all : ∀ j ∈ Finset.range (N + 1),
      ψ (1 / 2) ≤ (1 / 2 : ℝ) * (ψ ((j : ℝ) / (N : ℝ)) + ψ (1 - (j : ℝ) / (N : ℝ))) ∧
        (1 / 2 : ℝ) * (ψ ((j : ℝ) / (N : ℝ)) + ψ (1 - (j : ℝ) / (N : ℝ))) ≤
          (1 / 2 : ℝ) * (ψ 0 + ψ 1) := by
    intro j hj
    refine symmetric_pair_on_unit hψ_conv (by positivity) ?_
    rw [div_le_one hN_pos]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlow := Finset.sum_le_sum (fun j hj ↦ (hpair_all j hj).1)
  have hhigh := Finset.sum_le_sum (fun j hj ↦ (hpair_all j hj).2)
  simp only [Finset.sum_const, Finset.card_range, Nat.cast_add, Nat.cast_one, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, hreflect] at hlow hhigh
  have hlow_avg : ψ (1 / 2) ≤ halfGridAvg ψ N := by
    unfold halfGridAvg; rw [le_inv_mul_iff₀ hNp1_pos]; linarith
  have hhigh_avg : halfGridAvg ψ N ≤ (1 / 2 : ℝ) * (ψ 0 + ψ 1) := by
    unfold halfGridAvg; rw [inv_mul_le_iff₀ hNp1_pos]; linarith
  refine ⟨hlow_avg, hhigh_avg, ?_⟩
  have hsub :
      Finset.range (N / 2 + 1) ⊆
        (Finset.range (N + 1)).filter
          (fun j : ℕ ↦ ψ ((j : ℝ) / (N : ℝ)) ≤ halfGridAvg ψ N) := by
    intro j hj
    simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
    refine ⟨by omega, ?_⟩
    have hjN : (j : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]; exact_mod_cast (by omega : j * 2 ≤ 1 * N)
    exact (hψ_mono ⟨by positivity, hjN.trans (by norm_num)⟩
      ⟨by norm_num, by norm_num⟩ hjN).trans hlow_avg
  have hcard : ((N / 2 + 1 : ℕ) : ℝ) ≤
      (((Finset.range (N + 1)).filter
        (fun j : ℕ ↦ ψ ((j : ℝ) / (N : ℝ)) ≤ halfGridAvg ψ N)).card : ℝ) := by
    have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; exact_mod_cast hc
  have hhalf_le : ((N : ℝ) + 1) / 2 ≤ ((N / 2 + 1 : ℕ) : ℝ) := by
    push_cast
    have hmod_r : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    linarith
  exact hhalf_le.trans hcard

/-- Strict grid average bounds when `N ≥ 2` and `ψ` is strictly convex at the midpoint
`ψ (1 / 2) < (1 / 2) * (ψ 0 + ψ 1)`. -/
theorem grid_average_strict_bounds {N : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ}
    (hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ)
    (hψ_not_aff : ψ (1 / 2) < (1 / 2 : ℝ) * (ψ 0 + ψ 1)) :
    ψ (1 / 2) < halfGridAvg ψ N ∧ halfGridAvg ψ N < (1 / 2 : ℝ) * (ψ 0 + ψ 1) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hreflect := half_grid_reflect_sum hN1 ψ
  have hpair_all : ∀ j ∈ Finset.range (N + 1),
      ψ (1 / 2) ≤ (1 / 2 : ℝ) * (ψ ((j : ℝ) / (N : ℝ)) + ψ (1 - (j : ℝ) / (N : ℝ))) ∧
        (1 / 2 : ℝ) * (ψ ((j : ℝ) / (N : ℝ)) + ψ (1 - (j : ℝ) / (N : ℝ))) ≤
          (1 / 2 : ℝ) * (ψ 0 + ψ 1) := by
    intro j hj
    refine symmetric_pair_on_unit hψ_conv (by positivity) ?_
    rw [div_le_one hN_pos]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hstrict1 :
      (1 / 2 : ℝ) * (ψ ((1 : ℕ) / (N : ℝ)) + ψ (1 - (1 : ℕ) / (N : ℝ))) <
        (1 / 2 : ℝ) * (ψ 0 + ψ 1) := by
    rcases eq_or_lt_of_le hN with rfl | hN3
    · norm_num at hψ_not_aff ⊢; linarith
    · have hN3_r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have hc1 := (hψ_conv.2) (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
        (a := 1 - 2 / (N : ℝ)) (b := 2 / (N : ℝ))
        (by rw [sub_nonneg, div_le_one hN_pos]; linarith) (by positivity) (by ring)
      have hc2 := (hψ_conv.2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
        (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
        (a := 2 / (N : ℝ)) (b := 1 - 2 / (N : ℝ))
        (by positivity) (by rw [sub_nonneg, div_le_one hN_pos]; linarith) (by ring)
      rw [show (1 - 2 / (N : ℝ)) • (0 : ℝ) + (2 / (N : ℝ)) • (1 / 2 : ℝ) = (1 : ℕ) / (N : ℝ) by
        simp; ring] at hc1
      rw [show (2 / (N : ℝ)) • (1 / 2 : ℝ) + (1 - 2 / (N : ℝ)) • (1 : ℝ) = 1 - (1 : ℕ) / (N : ℝ) by
        simp; ring] at hc2
      simp only [smul_eq_mul] at hc1 hc2
      have hmul : (4 / (N : ℝ)) * ψ (1 / 2) < (4 / (N : ℝ)) * ((1 / 2 : ℝ) * (ψ 0 + ψ 1)) :=
        mul_lt_mul_of_pos_left hψ_not_aff (by positivity)
      have hdiff :
          (ψ 0 + ψ 1) - ((1 - 2 / (N : ℝ)) * ψ 0 + (1 - 2 / (N : ℝ)) * ψ 1 +
            (4 / (N : ℝ)) * ψ (1 / 2)) =
            (4 / (N : ℝ)) * ((1 / 2 : ℝ) * (ψ 0 + ψ 1)) - (4 / (N : ℝ)) * ψ (1 / 2) := by ring
      have hadd : (2 / (N : ℝ)) * ψ (1 / 2) + (2 / (N : ℝ)) * ψ (1 / 2) =
          (4 / (N : ℝ)) * ψ (1 / 2) := by ring
      linarith
  have hsum_low := Finset.sum_lt_sum (fun j hj ↦ (hpair_all j hj).1)
    ⟨0, Finset.mem_range.mpr (by omega), by simpa using hψ_not_aff⟩
  have hsum_high := Finset.sum_lt_sum (fun j hj ↦ (hpair_all j hj).2)
    ⟨1, Finset.mem_range.mpr (by omega), hstrict1⟩
  simp only [Finset.sum_const, Finset.card_range, Nat.cast_add, Nat.cast_one, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, hreflect] at hsum_low hsum_high
  refine ⟨?_, ?_⟩
  · unfold halfGridAvg; rw [lt_inv_mul_iff₀ hNp1_pos]; linarith
  · unfold halfGridAvg; rw [inv_mul_lt_iff₀ hNp1_pos]; linarith

/-! ### Shared Grid Splitting Helpers -/

private theorem downward_closed_subset_range_eq {s : Finset ℕ}
    (hdown : ∀ i j : ℕ, i ≤ j → j ∈ s → i ∈ s) :
    s = Finset.range s.card := by
  have hsub2 : s ⊆ Finset.range s.card := by
    intro j hj
    simp only [Finset.mem_range]
    have hrange : Finset.range (j + 1) ⊆ s := by
      intro i hi; exact hdown i j (by simp only [Finset.mem_range] at hi; omega) hj
    have hcard := Finset.card_le_card hrange
    rw [Finset.card_range] at hcard; omega
  exact Finset.eq_of_subset_of_card_le hsub2 (by simp)

private theorem sum_range_ite_lt (f : ℕ → ℝ) {n q : ℕ} (hq : q ≤ n) :
    ∑ k ∈ Finset.range n, (if k < q then f k else 0) = ∑ k ∈ Finset.range q, f k := by
  rw [← Finset.sum_range_add_sum_Ico (fun k ↦ if k < q then f k else 0) hq]
  have h1 : ∑ k ∈ Finset.range q, (if k < q then f k else 0) = ∑ k ∈ Finset.range q, f k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  have h2 : ∑ k ∈ Finset.Ico q n, (if k < q then f k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_Ico] at hk; simp [show ¬(k < q) by omega]
  rw [h1, h2, add_zero]

private theorem partialSum_mono_of_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i : Fin n, 0 ≤ f i)
    {a b : ℕ} (hab : a ≤ b) : partialSum f a ≤ partialSum f b := by
  unfold partialSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hf j
  intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega

private theorem odd_apply_zero {Φ : ℝ → ℝ} (hΦ_odd : ∀ t : ℝ, Φ (-t) = -Φ t) : Φ 0 = 0 := by
  have h := hΦ_odd 0; rw [neg_zero] at h; linarith

private theorem convex_grid_step_mono {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ → ℝ}
    (hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ) {a b : ℕ} (hab : a ≤ b) (hbN : b + 1 ≤ N) :
    ψ (((a + 1 : ℕ) : ℝ) / (N : ℝ)) - ψ ((a : ℝ) / (N : ℝ)) ≤
      ψ (((b + 1 : ℕ) : ℝ) / (N : ℝ)) - ψ ((b : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmem : ∀ k : ℕ, k ≤ N → ((k : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk)⟩
  have hslope := convexOn_slope_le_of_le hψ_conv
    (hmem a (by omega)) (hmem (a + 1) (by omega)) (hmem b (by omega)) (hmem (b + 1) hbN)
    (by gcongr; exact Nat.lt_succ_self a) (by gcongr; exact Nat.lt_succ_self b)
    (by gcongr) (by gcongr)
  rw [show ((a + 1 : ℕ) : ℝ) / (N : ℝ) - (a : ℝ) / (N : ℝ) = (1 : ℝ) / (N : ℝ) by push_cast; ring,
    show ((b + 1 : ℕ) : ℝ) / (N : ℝ) - (b : ℝ) / (N : ℝ) = (1 : ℝ) / (N : ℝ) by push_cast; ring]
    at hslope
  exact (div_le_div_iff_of_pos_right (by positivity)).mp hslope

private theorem sorted_grid_split_props {N_tot n : ℕ} {v : ℕ → ℝ} {avg : ℝ}
    (hv_mono : ∀ i j : ℕ, i ≤ j → j < N_tot → v i ≤ v j)
    (hn_le : n ≤ N_tot) (hn_ge : N_tot ≤ 2 * n)
    (hle_iff : ∀ r : ℕ, r < N_tot → (v r ≤ avg ↔ r < n))
    (hsum_v : ∑ r ∈ Finset.range N_tot, (v r - avg) = 0) :
    let q := N_tot - n
    let y : Fin n → ℝ := fun j ↦ avg - v j.val
    let x : Fin n → ℝ := fun j ↦ if j.val < q then v (N_tot - 1 - j.val) - avg else 0
    IsNonnegSorted x ∧ IsNonnegSorted y ∧ (∑ j : Fin n, x j = ∑ j : Fin n, y j) := by
  intro q y x
  have hq_le_n : q ≤ n := by omega
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp only [x]
    split_ifs with hj hi
    · linarith [hv_mono (N_tot - 1 - j.val) (N_tot - 1 - i.val) (by omega) (by omega)]
    · exact False.elim (hi (lt_of_le_of_lt hij hj))
    · rw [sub_nonneg]
      by_contra hlt; push Not at hlt
      have := (hle_iff (N_tot - 1 - i.val) (by omega)).mp hlt.le; omega
    · exact le_rfl
  · simp only [x]
    split_ifs with hi
    · rw [sub_nonneg]
      by_contra hlt; push Not at hlt
      have := (hle_iff (N_tot - 1 - i.val) (by omega)).mp hlt.le; omega
    · exact le_rfl
  · simp only [y]; linarith [hv_mono i.val j.val hij (by omega)]
  · simp only [y, sub_nonneg]; exact (hle_iff i.val (by omega)).mpr i.isLt
  · have hx_sum : ∑ j : Fin n, x j = ∑ r ∈ Finset.Ico n N_tot, (v r - avg) := by
      have hcongr : ∑ j : Fin n, x j =
          ∑ k ∈ Finset.range n, (if k < q then v (N_tot - 1 - k) - avg else 0) := by
        simp only [x]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < q then v (N_tot - 1 - k) - avg else 0)]
      rw [hcongr, sum_range_ite_lt _ hq_le_n]
      refine Finset.sum_bij (fun k _ ↦ N_tot - 1 - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_range] at hk₁ hk₂; omega
      · intro r hr; simp only [Finset.mem_Ico] at hr
        exact ⟨N_tot - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
    have hy_sum : ∑ j : Fin n, y j = ∑ r ∈ Finset.range n, (avg - v r) := by
      simp only [y]; rw [Fin.sum_univ_eq_sum_range (fun r ↦ avg - v r)]
    rw [hx_sum, hy_sum]
    have hunion := Finset.sum_range_add_sum_Ico (fun r ↦ v r - avg) hn_le
    rw [hsum_v] at hunion
    have hneg : ∑ r ∈ Finset.range n, (avg - v r) = -∑ r ∈ Finset.range n, (v r - avg) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith

private theorem odd_sum_eq_karamata_diff {N_tot n : ℕ} {v : ℕ → ℝ} {avg : ℝ}
    (hn_le : n ≤ N_tot) (hn_ge : N_tot ≤ 2 * n)
    {Φ : ℝ → ℝ} (hΦ_odd : ∀ t : ℝ, Φ (-t) = -Φ t) :
    let q := N_tot - n
    let y : Fin n → ℝ := fun j ↦ avg - v j.val
    let x : Fin n → ℝ := fun j ↦ if j.val < q then v (N_tot - 1 - j.val) - avg else 0
    ∑ r ∈ Finset.range N_tot, Φ (v r - avg) = ∑ j : Fin n, Φ (x j) - ∑ j : Fin n, Φ (y j) := by
  intro q y x
  have hq_le_n : q ≤ n := by omega
  rw [← Finset.sum_range_add_sum_Ico (fun r ↦ Φ (v r - avg)) hn_le]
  have h1 : ∑ r ∈ Finset.range n, Φ (v r - avg) = -∑ j : Fin n, Φ (y j) := by
    simp only [y]
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ Φ (v r - avg)) n, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show v j.val - avg = -(avg - v j.val) by ring, hΦ_odd]
  have h2 : ∑ r ∈ Finset.Ico n N_tot, Φ (v r - avg) = ∑ j : Fin n, Φ (x j) := by
    have hcongr : ∑ j : Fin n, Φ (x j) =
        ∑ k ∈ Finset.range n, (if k < q then Φ (v (N_tot - 1 - k) - avg) else 0) := by
      simp only [x]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Φ (if k < q then v (N_tot - 1 - k) - avg else 0))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · rfl
      · exact odd_apply_zero hΦ_odd
    rw [hcongr, sum_range_ite_lt _ hq_le_n]
    refine Finset.sum_bij (fun r _ ↦ N_tot - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨N_tot - 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [Finset.mem_Ico] at hr
      rw [show N_tot - 1 - (N_tot - 1 - r) = r by omega]
  linarith

/-! ### Half-Grid Majorization Bound -/

/-- Half-grid majorization bound: for `N ≥ 1`, a monotone convex function `ψ` on `[0, 1]`, and an
odd function `Φ` convex on `[0, M]`, the sum of `Φ (ψ (j / N) - halfGridAvg ψ N)` over
`j = 0, ..., N` is non-negative. -/
theorem majorization_bound_half_grid {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ → ℝ}
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 1)) (hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ)
    {Φ : ℝ → ℝ} (hΦ_odd : ∀ t : ℝ, Φ (-t) = -Φ t) {M : ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Icc 0 M) Φ)
    (hM : ∀ j ∈ Finset.range (N + 1), |ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N| ≤ M) :
    0 ≤ ∑ j ∈ Finset.range (N + 1), Φ (ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set avg := halfGridAvg ψ N
  set v : ℕ → ℝ := fun j ↦ ψ ((j : ℝ) / (N : ℝ))
  have hv_mono : ∀ i j : ℕ, i ≤ j → j < N + 1 → v i ≤ v j := by
    intro i j hij hjN
    refine hψ_mono ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ (by gcongr)
    · rw [div_le_one hN_pos]; exact_mod_cast (by omega : i ≤ N)
    · rw [div_le_one hN_pos]; exact_mod_cast (by omega : j ≤ N)
  set S_le := (Finset.range (N + 1)).filter (fun j ↦ v j ≤ avg)
  set n := S_le.card
  have hS_eq : S_le = Finset.range n := by
    refine downward_closed_subset_range_eq fun i j hij hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, (hv_mono i j hij hj.1).trans hj.2⟩
  have hn_le : n ≤ N + 1 := by
    simpa [n, S_le] using Finset.card_le_card
      (Finset.filter_subset (fun j ↦ v j ≤ avg) (Finset.range (N + 1)))
  have hgrid := grid_average_bounds hN hψ_mono hψ_conv
  have hn_ge : N + 1 ≤ 2 * n := by
    have hcard_r : ((N : ℝ) + 1) / 2 ≤ (n : ℝ) := by simpa [n, S_le, avg, v] using hgrid.2.2
    have h2r : ((N + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2r
  have hle_iff : ∀ j : ℕ, j < N + 1 → (v j ≤ avg ↔ j < n) := by
    intro j hj
    have hmem : j ∈ S_le ↔ j ∈ Finset.range n := by rw [hS_eq]
    simpa [S_le, Finset.mem_filter, Finset.mem_range, hj] using hmem
  have hsum_v : ∑ j ∈ Finset.range (N + 1), (v j - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have havg : ((N : ℝ) + 1) * avg = ∑ j ∈ Finset.range (N + 1), v j := by
      unfold avg halfGridAvg v; rw [mul_inv_cancel_left₀ hNp1_pos.ne']
    linarith
  set q := N + 1 - n
  set y : Fin n → ℝ := fun j ↦ avg - v j.val
  set x : Fin n → ℝ := fun j ↦ if j.val < q then v (N + 1 - 1 - j.val) - avg else 0
  have hsplit_props := sorted_grid_split_props hv_mono hn_le hn_ge hle_iff hsum_v
  have hmaj : Majorizes x y := by
    have hstep_half : ∀ k : ℕ, ∀ hk : k + 1 < n,
        x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ y ⟨k, Nat.lt_of_succ_lt hk⟩ →
          x ⟨k + 1, hk⟩ ≤ y ⟨k + 1, hk⟩ := by
      intro k hk hle_k
      by_cases hkq : k + 1 < q
      · have hk_q : k < q := Nat.lt_of_succ_lt hkq
        have hconv_step := convex_grid_step_mono hN hψ_conv (a := k) (b := N - (k + 1))
          (by omega) (by omega)
        rw [show N - (k + 1) + 1 = N - k by omega] at hconv_step
        have hidx1 : N + 1 - 1 - k = N - k := by omega
        have hidx2 : N + 1 - 1 - (k + 1) = N - (k + 1) := by omega
        simp only [x, y, hk_q, hkq, ↓reduceIte, hidx1, hidx2] at hle_k ⊢
        linarith
      · simp only [x, y, hkq, ↓reduceIte, sub_nonneg]
        exact (hle_iff (k + 1) (by omega)).mpr hk
    have hpart_half := partialSum_le_of_step_crossing le_rfl
      (by linarith [hsplit_props.2.2]) hstep_half
    exact ⟨hsplit_props.1, hsplit_props.2.1, hsplit_props.2.2,
      fun r hr ↦ by linarith [hpart_half r hr]⟩
  have hxM : ∀ i : Fin n, x i ≤ M := by
    intro i; simp only [x]; split_ifs with hi
    · exact (le_abs_self _).trans (hM (N + 1 - 1 - i.val) (Finset.mem_range.mpr (by omega)))
    · exact (abs_nonneg _).trans (hM 0 (Finset.mem_range.mpr (by omega)))
  have hkar := karamata_inequality hmaj hxM hΦ_conv
  have hdecomp := odd_sum_eq_karamata_diff hn_le hn_ge hΦ_odd (v := v) (avg := avg)
  change ∑ j ∈ Finset.range (N + 1), Φ (v j - avg) =
    ∑ j : Fin n, Φ (x j) - ∑ j : Fin n, Φ (y j) at hdecomp
  rw [hdecomp]
  linarith

/-- Half-grid majorization bound summed over `j = 1, ..., N` when `Φ` is non-negative on
`[0, M]`. -/
theorem majorization_bound_half_grid_pos {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ → ℝ}
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 1)) (hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ)
    {Φ : ℝ → ℝ} (hΦ_odd : ∀ t : ℝ, Φ (-t) = -Φ t) {M : ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Icc 0 M) Φ)
    (hΦ_nonneg : ∀ t ∈ Set.Icc 0 M, 0 ≤ Φ t)
    (hM : ∀ j ∈ Finset.range (N + 1), |ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N| ≤ M) :
    0 ≤ ∑ j ∈ Finset.Icc 1 N, Φ (ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N) := by
  have hall := majorization_bound_half_grid hN hψ_mono hψ_conv hΦ_odd hΦ_conv hM
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hall
  have h0_le : ψ ((0 : ℕ) / (N : ℝ)) ≤ halfGridAvg ψ N := by
    have hmono := hψ_mono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa using hmono.trans (grid_average_bounds hN hψ_mono hψ_conv).1
  have hdiff_mem : halfGridAvg ψ N - ψ ((0 : ℕ) / (N : ℝ)) ∈ Set.Icc 0 M := by
    refine ⟨sub_nonneg.mpr h0_le, ?_⟩
    have hm0 := hM 0 (Finset.mem_range.mpr (by omega))
    rw [abs_sub_comm] at hm0
    exact (le_abs_self _).trans hm0
  have hphi0 : Φ (ψ ((0 : ℕ) / (N : ℝ)) - halfGridAvg ψ N) ≤ 0 := by
    rw [show ψ ((0 : ℕ) / (N : ℝ)) - halfGridAvg ψ N =
      -(halfGridAvg ψ N - ψ ((0 : ℕ) / (N : ℝ))) by ring, hΦ_odd]
    linarith [hΦ_nonneg _ hdiff_mem]
  linarith

/-- Counterexample showing that the `j = 1, ..., N` sum in the half-grid bound can be strictly
negative without assuming `Φ ≥ 0` on `[0, M]` (`N = 1`, `ψ(x) = x`, `Φ(t) = -t`). -/
theorem majorization_bound_half_grid_pos_counterexample :
    ∃ (N : ℕ) (ψ Φ : ℝ → ℝ) (M : ℝ),
      1 ≤ N ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ x) ∧
      Continuous ψ ∧
      StrictMonoOn ψ (Set.Icc 0 1) ∧
      ConvexOn ℝ (Set.Icc 0 1) ψ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |ψ x| ≤ M) ∧
      Continuous Φ ∧
      (∀ t : ℝ, Φ (-t) = -Φ t) ∧
      ConvexOn ℝ (Set.Icc 0 M) Φ ∧
      (∀ j ∈ Finset.range (N + 1), |ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N| ≤ M) ∧
      ∑ j ∈ Finset.Icc 1 N, Φ (ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N) < 0 := by
  have hΦ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ -t) :=
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul]; linarith⟩
  have havg : halfGridAvg id 1 = 1 / 2 := by unfold halfGridAvg; norm_num [Finset.sum_range_succ]
  refine ⟨1, id, fun t ↦ -t, 1, le_rfl, fun _ hx ↦ hx.1, continuous_id, strictMonoOn_id,
    convexOn_id (convex_Icc 0 1),
    fun x hx ↦ abs_le.mpr ⟨by simp only [id_eq]; linarith [hx.1], by simpa using hx.2⟩,
    continuous_neg, fun t ↦ by ring, hΦ_conv, ?_, ?_⟩
  · intro j hj; rw [havg]; simp only [Finset.mem_range] at hj
    interval_cases j <;> norm_num [abs_le]
  · rw [havg]; norm_num

/-! ### Symmetric-Grid Majorization Bound -/

/-- Uniform average of `ψ` over the `2N + 1` symmetric grid points `j / N` for `j = -N, ..., N`. -/
noncomputable def symGridAvg (ψ : ℝ → ℝ) (N : ℕ) : ℝ :=
  ((2 * (N : ℝ) + 1))⁻¹ * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ψ ((j : ℝ) / (N : ℝ))

/-- Definitional unfolding of `symGridAvg`. -/
theorem symGridAvg_def (ψ : ℝ → ℝ) (N : ℕ) :
    symGridAvg ψ N =
      ((2 * (N : ℝ) + 1))⁻¹ * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ψ ((j : ℝ) / (N : ℝ)) := by rfl

private theorem even_convexOn_monotoneOn_Icc {ψ : ℝ → ℝ}
    (hψ_even : ∀ t : ℝ, ψ (-t) = ψ t) (hψ_conv : ConvexOn ℝ (Set.Icc (-1) 1) ψ) :
    MonotoneOn ψ (Set.Icc 0 1) := by
  have hzero_le : ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → ψ 0 ≤ ψ b := by
    intro b hb
    have h := hψ_conv.2 (⟨by linarith [hb.1], hb.2⟩ : b ∈ Set.Icc (-1 : ℝ) 1)
      (⟨by linarith [hb.2], by linarith [hb.1]⟩ : -b ∈ Set.Icc (-1 : ℝ) 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • (-b) = 0 by simp, hψ_even] at h
    simp only [smul_eq_mul] at h; linarith
  intro a ha b hb hab
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · rw [le_antisymm hab ha.1]
  · have ht0 : 0 ≤ a / b := div_nonneg ha.1 hb0.le
    have h1t0 : 0 ≤ 1 - a / b := by have : a / b ≤ 1 := (div_le_one hb0).mpr hab; linarith
    have h := hψ_conv.2 (⟨by linarith [hb.1], hb.2⟩ : b ∈ Set.Icc (-1 : ℝ) 1)
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) ht0 h1t0 (by ring)
    rw [show (a / b) • b + (1 - a / b) • (0 : ℝ) = a by
      simp [smul_eq_mul, div_mul_cancel₀ a hb0.ne']] at h
    simp only [smul_eq_mul] at h
    have h0b := hzero_le b hb
    nlinarith

private theorem sym_grid_sum_folded {N : ℕ} {ψ : ℝ → ℝ}
    (hψ_even : ∀ t : ℝ, ψ (-t) = ψ t) (g : ℝ → ℝ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (ψ ((j : ℝ) / (N : ℝ))) =
      g (ψ 0) + 2 * ∑ m ∈ Finset.Icc 1 N, g (ψ ((m : ℝ) / (N : ℝ))) := by
  have hunion :
      Finset.Icc (-(N : ℤ)) N =
        insert 0 (Finset.Icc 1 (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj1 : (0 : ℤ) ∉ Finset.Icc 1 (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj2 : Disjoint (Finset.Icc 1 (N : ℤ)) (Finset.Icc (-(N : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
  rw [hunion, Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
  have hneg_sum :
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), g (ψ ((j : ℝ) / (N : ℝ))) =
        ∑ j ∈ Finset.Icc 1 (N : ℤ), g (ψ ((j : ℝ) / (N : ℝ))) := by
    refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg k⟩
    · intro j _; push_cast; rw [neg_div, hψ_even]
  have hnat_sum :
      ∑ j ∈ Finset.Icc 1 (N : ℤ), g (ψ ((j : ℝ) / (N : ℝ))) =
        ∑ m ∈ Finset.Icc 1 N, g (ψ ((m : ℝ) / (N : ℝ))) := by
    refine Finset.sum_bij (fun (j : ℤ) _ ↦ j.toNat) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨(m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast m⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      have hcast : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hcast]
  rw [hneg_sum, hnat_sum]; simp [two_mul]

private theorem sym_grid_sum_eq_sorted {N : ℕ} {ψ : ℝ → ℝ}
    (hψ_even : ∀ t : ℝ, ψ (-t) = ψ t) (g : ℝ → ℝ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (ψ ((j : ℝ) / (N : ℝ))) =
      ∑ r ∈ Finset.range (2 * N + 1), g (ψ ((((r + 1) / 2 : ℕ) : ℝ) / (N : ℝ))) := by
  rw [sym_grid_sum_folded hψ_even]
  have hsplit : Finset.range (2 * N + 1) = insert 0 (Finset.Ico 1 (2 * N + 1)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hzero_term : g (ψ ((((0 + 1) / 2 : ℕ) : ℝ) / (N : ℝ))) = g (ψ 0) := by simp
  rw [hzero_term]
  have hico : Finset.Ico 1 (2 * N + 1) =
      (Finset.Icc 1 N).biUnion (fun m ↦ {2 * m - 1, 2 * m}) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hr ↦ ⟨(r + 1) / 2, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
    rintro ⟨m, ⟨hm1, hm2⟩, hrm | hrm⟩ <;> omega
  rw [hico, Finset.sum_biUnion (fun m₁ hm₁ m₂ hm₂ hne ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
    omega)]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_Icc] at hm
  rw [Finset.sum_pair (by omega), show (2 * m - 1 + 1) / 2 = m by omega,
    show (2 * m + 1) / 2 = m by omega, two_mul]

/-- Symmetric-grid majorization bound: for `N ≥ 2`, an even convex function `ψ` on `[-1, 1]`
satisfying `(A.4)`, `2 * symGridAvg ψ N ≤ ψ 0 + ψ 1`, and `(A.5)` for odd `N`, and an odd
function `Φ` convex on `[0, M]`, the sum of `Φ (ψ (j / N) - symGridAvg ψ N)` over `j = -N, ..., N`
is non-negative. -/
theorem majorization_bound_symmetric_grid {N : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ}
    (hψ_even : ∀ t : ℝ, ψ (-t) = ψ t) (hψ_conv : ConvexOn ℝ (Set.Icc (-1) 1) ψ)
    (hcond1 : 5 * symGridAvg ψ N ≤ 2 * ψ 1 + ψ 0 + 2 * ψ (1 / (N : ℝ)))
    (hcond2 : 2 * symGridAvg ψ N ≤ ψ 0 + ψ 1)
    (hcond3 : Odd N → ψ (1 / 2 + 1 / (2 * (N : ℝ))) ≤ symGridAvg ψ N)
    {Φ : ℝ → ℝ} (hΦ_odd : ∀ t : ℝ, Φ (-t) = -Φ t) {M : ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Icc 0 M) Φ)
    (hM : ∀ j ∈ Finset.Icc (-(N : ℤ)) N, |ψ ((j : ℝ) / (N : ℝ)) - symGridAvg ψ N| ≤ M) :
    0 ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (ψ ((j : ℝ) / (N : ℝ)) - symGridAvg ψ N) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h2Np1_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := even_convexOn_monotoneOn_Icc hψ_even hψ_conv
  have hψ_conv01 : ConvexOn ℝ (Set.Icc 0 1) ψ :=
    hψ_conv.subset (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) (convex_Icc 0 1)
  set avg := symGridAvg ψ N
  set v : ℕ → ℝ := fun r ↦ ψ ((((r + 1) / 2 : ℕ) : ℝ) / (N : ℝ))
  have hv_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → r₂ < 2 * N + 1 → v r₁ ≤ v r₂ := by
    intro r₁ r₂ hr12 hr2
    refine hψ_mono ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
    · rw [div_le_one hN_pos]; exact_mod_cast (by omega : (r₁ + 1) / 2 ≤ N)
    · rw [div_le_one hN_pos]; exact_mod_cast (by omega : (r₂ + 1) / 2 ≤ N)
    · gcongr
  have havg_sum : (2 * (N : ℝ) + 1) * avg = ∑ r ∈ Finset.range (2 * N + 1), v r := by
    have heq := sym_grid_sum_eq_sorted hψ_even id (N := N)
    simp only [id_eq] at heq
    unfold avg symGridAvg v
    rw [mul_inv_cancel_left₀ h2Np1_pos.ne', heq]
  have hsum_v : ∑ r ∈ Finset.range (2 * N + 1), (v r - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; linarith
  set S_le := (Finset.range (2 * N + 1)).filter (fun r ↦ v r ≤ avg)
  set n := S_le.card
  have hS_eq : S_le = Finset.range n := by
    refine downward_closed_subset_range_eq fun r₁ r₂ hr12 hr2 ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hr2 ⊢
    exact ⟨by omega, (hv_mono r₁ r₂ hr12 hr2.1).trans hr2.2⟩
  have hn_le : n ≤ 2 * N + 1 := by
    simpa [n, S_le] using Finset.card_le_card
      (Finset.filter_subset (fun r ↦ v r ≤ avg) (Finset.range (2 * N + 1)))
  have hle_iff : ∀ r : ℕ, r < 2 * N + 1 → (v r ≤ avg ↔ r < n) := by
    intro r hr
    have hmem : r ∈ S_le ↔ r ∈ Finset.range n := by rw [hS_eq]
    simpa [S_le, Finset.mem_filter, Finset.mem_range, hr] using hmem
  have hvN_le : v N ≤ avg := by
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hidx : (N + 1) / 2 = k := by omega
      have hval : v N = ψ (1 / 2) := by
        simp only [v, hidx]; rw [hk]; congr 1; push_cast
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_ne]; ring
      rw [hval]
      have hhalf_grid := (grid_average_bounds hN1 hψ_mono hψ_conv01).1
      unfold halfGridAvg at hhalf_grid
      rw [le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)] at hhalf_grid
      have hrange_split :
          ∑ m ∈ Finset.range (N + 1), ψ ((m : ℝ) / (N : ℝ)) =
            ψ 0 + ∑ m ∈ Finset.Icc 1 N, ψ ((m : ℝ) / (N : ℝ)) := by
        have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hset, Finset.sum_insert (by simp)]; simp
      have h0_le_half : ψ 0 ≤ ψ (1 / 2) :=
        hψ_mono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      have htot : (2 * (N : ℝ) + 1) * ψ (1 / 2) ≤ (2 * (N : ℝ) + 1) * avg := by
        have hs := sym_grid_sum_eq_sorted hψ_even id (N := N)
        have hf := sym_grid_sum_folded hψ_even id (N := N)
        simp only [id_eq] at hs hf
        rw [havg_sum, ← hs, hf]; linarith
      exact le_of_mul_le_mul_left htot h2Np1_pos
    · have hidx : (N + 1) / 2 = k + 1 := by omega
      have hval : v N = ψ (1 / 2 + 1 / (2 * (N : ℝ))) := by
        simp only [v, hidx]; congr 1
        have hN_eq : (N : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        rw [hN_eq]; push_cast
        have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hval]; exact hcond3 ⟨k, hk⟩
  have hn_ge : N + 1 ≤ n := by have hlt := (hle_iff N (by omega)).mp hvN_le; omega
  have hM_sorted : ∀ r < 2 * N + 1, |v r - avg| ≤ M := by
    intro r hr
    have hmem := hM (((r + 1) / 2 : ℕ) : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simpa only [Int.cast_natCast] using hmem
  rw [sym_grid_sum_eq_sorted hψ_even (fun t ↦ Φ (t - avg))]
  rcases eq_or_lt_of_le hn_le with hn_eq | hn_lt
  · have hall_eq : ∀ r ∈ Finset.range (2 * N + 1), v r = avg := by
      have hle_all : ∀ r ∈ Finset.range (2 * N + 1), 0 ≤ avg - v r := by
        intro r hr
        have hr_lt := Finset.mem_range.mp hr
        exact sub_nonneg.mpr ((hle_iff r hr_lt).mpr (by omega))
      have hsum_zero : ∑ r ∈ Finset.range (2 * N + 1), (avg - v r) = 0 := by
        have hneg : ∑ r ∈ Finset.range (2 * N + 1), (avg - v r) =
            -∑ r ∈ Finset.range (2 * N + 1), (v r - avg) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hneg, hsum_v, neg_zero]
      have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hle_all).mp hsum_zero
      intro r hr; linarith [hzero_each r hr]
    exact le_of_eq (Finset.sum_eq_zero fun r hr ↦ by
      have hv_r : ψ ((((r + 1) / 2 : ℕ) : ℝ) / (N : ℝ)) = avg := hall_eq r hr
      rw [hv_r, sub_self, odd_apply_zero hΦ_odd]).symm
  · set q := 2 * N + 1 - n
    have hq_pos : 1 ≤ q := by omega
    have hq_le_N : q ≤ N := by omega
    have hn3 : 3 ≤ n := by omega
    set y : Fin n → ℝ := fun j ↦ avg - v j.val
    set x : Fin n → ℝ := fun j ↦ if j.val < q then v (2 * N + 1 - 1 - j.val) - avg else 0
    have hsplit_props := sorted_grid_split_props hv_mono hn_le (by omega) hle_iff hsum_v
    set w : Fin n → ℝ := fun j ↦
      if j.val < 2 then x j
      else if j.val = 2 then 0
      else x ⟨j.val - 1, by omega⟩
    have hw_part : ∀ k : ℕ, k ≤ n →
        partialSum w k = if k < 3 then partialSum x k else partialSum x (k - 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [partialSum_succ w (by omega), ih (Nat.le_of_succ_le hk)]
        rcases lt_trichotomy k 2 with hk2 | rfl | hk2
        · simp only [show k < 3 by omega, show k + 1 < 3 by omega, ↓reduceIte, w, hk2]
          rw [partialSum_succ x (by omega)]
        · simp only [show (2 : ℕ) < 3 by omega, show ¬((3 : ℕ) < 3) by omega, ↓reduceIte,
            w, lt_irrefl, add_zero]
        · have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
          simp only [show ¬(k < 3) by omega, show ¬(k + 1 < 3) by omega, ↓reduceIte,
            w, show ¬(k < 2) by omega, show k ≠ 2 by omega, hsub]
          rw [partialSum_succ x (by omega)]
    have hw_le_x : ∀ k : ℕ, k ≤ n → partialSum w k ≤ partialSum x k := by
      intro k hk; rw [hw_part k hk]; split_ifs with hk3
      · exact le_rfl
      · conv_rhs => rw [show k = (k - 1) + 1 by omega, partialSum_succ x (by omega)]
        linarith [hsplit_props.1.2 ⟨k - 1, by omega⟩]
    have hw_eq_x_n : partialSum w n = partialSum x n := by
      rw [hw_part n le_rfl, ite_eq_right]
      · have hxn : partialSum x n = partialSum x (n - 1) + x ⟨n - 1, by omega⟩ := by
          have h := partialSum_succ x (by omega : n - 1 < n)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
        have hx_last : x ⟨n - 1, by omega⟩ = 0 := by
          simp only [x, show ¬(n - 1 < q) by omega, ↓reduceIte]
        linarith
      · omega
    have hv0 : v 0 = ψ 0 := by simp [v]
    have hv1 : v 1 = ψ (1 / (N : ℝ)) := by simp [v]
    have hv2 : v 2 = ψ (1 / (N : ℝ)) := by simp [v]
    have hv2N : v (2 * N) = ψ 1 := by
      have hidx : (2 * N + 1) / 2 = N := by omega
      simp [v, hidx, div_self hN_pos.ne']
    have hv2Nm1 : v (2 * N - 1) = ψ 1 := by
      have hidx : (2 * N - 1 + 1) / 2 = N := by omega
      simp [v, hidx, div_self hN_pos.ne']
    have hy_le_w_3 : ∀ k : ℕ, k ≤ 3 → partialSum y k ≤ partialSum w k := by
      intro k hk
      by_cases hq1 : q = 1
      · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
        · simp
        · have hx0 : ∑ j : Fin n, x j = x ⟨0, by omega⟩ := by
            refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun j _ hj ↦ ?_)
              (fun h ↦ False.elim (h (Finset.mem_univ _)))
            simp only [x, hq1]; rw [ite_eq_right]; intro hj0
            exact False.elim (hj (Fin.ext (by simpa using hj0)))
          have hw_ge : x ⟨0, by omega⟩ ≤ partialSum w k := by
            have h1 : partialSum w 1 = x ⟨0, by omega⟩ := by
              rw [hw_part 1 (by omega), ite_eq_left, partialSum_succ x (by omega),
                partialSum_zero, zero_add]; omega
            rw [← h1]
            refine partialSum_mono_of_nonneg (fun j ↦ ?_) hk1
            simp only [w]
            split_ifs <;> [exact hsplit_props.1.2 _; exact le_rfl; exact hsplit_props.1.2 _]
          have hy_le : partialSum y k ≤ ∑ j : Fin n, y j := by
            rw [← partialSum_of_ge y le_rfl]
            exact partialSum_mono_of_nonneg hsplit_props.2.1.2 (hk.trans hn3)
          linarith [hsplit_props.2.2]
      · interval_cases k
        · simp
        · rw [hw_part 1 (by omega), ite_eq_left,
            partialSum_succ y (by omega), partialSum_zero, zero_add,
            partialSum_succ x (by omega), partialSum_zero, zero_add]
          · simp only [x, y, show (0 : ℕ) < q by omega, ↓reduceIte, Nat.add_sub_cancel,
              Nat.sub_zero, hv2N, hv0]; linarith
          · omega
        · rw [hw_part 2 (by omega), ite_eq_left,
            partialSum_succ y (by omega), partialSum_succ y (by omega), partialSum_zero, zero_add,
            partialSum_succ x (by omega), partialSum_succ x (by omega), partialSum_zero, zero_add]
          · simp only [x, y, show (0 : ℕ) < q by omega, show (1 : ℕ) < q by omega, ↓reduceIte,
              Nat.add_sub_cancel, Nat.sub_zero, hv2N, hv2Nm1, hv0, hv1]
            have h1_ge_0 : ψ 0 ≤ ψ (1 / (N : ℝ)) :=
              hψ_mono ⟨by norm_num, by norm_num⟩
                ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hN1)⟩ (by positivity)
            linarith
          · omega
        · rw [hw_part 3 hn3, ite_eq_right,
            partialSum_succ y (by omega), partialSum_succ y (by omega),
            partialSum_succ y (by omega), partialSum_zero, zero_add,
            partialSum_succ x (by omega), partialSum_succ x (by omega), partialSum_zero, zero_add]
          · simp only [x, y, show (0 : ℕ) < q by omega, show (1 : ℕ) < q by omega, ↓reduceIte,
              Nat.add_sub_cancel, Nat.sub_zero, hv2N, hv2Nm1, hv0, hv1, hv2]; linarith
          · omega
    have hy_le_w : ∀ k : ℕ, k ≤ n → partialSum y k ≤ partialSum w k := by
      intro k hk
      by_cases hk3 : k ≤ 3
      · exact hy_le_w_3 k hk3
      · push Not at hk3
        set m := n - 3
        set z : Fin m → ℝ := fun i ↦ x ⟨i.val + 2, by omega⟩
        set u : Fin m → ℝ := fun i ↦ y ⟨i.val + 3, by omega⟩
        have hpart_z : ∀ r : ℕ, r ≤ m →
            partialSum w (r + 3) = partialSum w 3 + partialSum z r := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ih =>
            rw [Nat.succ_add, partialSum_succ w (by omega), ih (Nat.le_of_succ_le hr),
              partialSum_succ z (by omega)]
            have hw_val : w ⟨r + 3, by omega⟩ = z ⟨r, by omega⟩ := by
              simp only [w, z, show ¬(r + 3 < 2) by omega, show r + 3 ≠ 2 by omega, ↓reduceIte]; rfl
            rw [hw_val]; ring
        have hpart_u : ∀ r : ℕ, r ≤ m →
            partialSum y (r + 3) = partialSum y 3 + partialSum u r := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ih =>
            rw [Nat.succ_add, partialSum_succ y (by omega), ih (Nat.le_of_succ_le hr),
              partialSum_succ u (by omega)]
            simp only [u, y]; ring
        have htail_sum_eq : ∑ i : Fin m, u i =
            (partialSum w 3 - partialSum y 3) + ∑ i : Fin m, z i := by
          have h1 := hpart_z m le_rfl; have h2 := hpart_u m le_rfl
          have hm3 : m + 3 = n := by omega
          rw [hm3, hw_eq_x_n, partialSum_of_ge x le_rfl, partialSum_of_ge z le_rfl] at h1
          rw [hm3, partialSum_of_ge y le_rfl, partialSum_of_ge u le_rfl] at h2
          linarith [hsplit_props.2.2]
        have hstep_zu : ∀ i : ℕ, ∀ hi : i + 1 < m,
            z ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ u ⟨i, Nat.lt_of_succ_lt hi⟩ →
              z ⟨i + 1, hi⟩ ≤ u ⟨i + 1, hi⟩ := by
          intro i hi hle_i
          by_cases hiq : i + 3 < q
          · have hi2q : i + 2 < q := by omega
            have hqN : q ≤ N := hq_le_N
            rcases Nat.even_or_odd i with ⟨b, hb⟩ | ⟨b, hb⟩
            · have hb' : i = 2 * b := by omega
              subst hb'
              have hbq : 2 * b + 3 < N := lt_of_lt_of_le hiq hqN
              have hz_eq : z ⟨2 * b + 1, hi⟩ = z ⟨2 * b, Nat.lt_of_succ_lt hi⟩ := by
                simp only [z, x, hi2q, hiq, ↓reduceIte, v]; congr 4; omega
              have hu_eq : u ⟨2 * b + 1, hi⟩ = u ⟨2 * b, Nat.lt_of_succ_lt hi⟩ := by
                simp only [u, y, v]; congr 4; omega
              linarith
            · have hb' : i = 2 * b + 1 := by omega
              subst hb'
              have ha_idx : (2 * b + 1 + 3 + 1) / 2 = b + 2 := by omega
              have ha_idx' : (2 * b + 1 + 1 + 3 + 1) / 2 = b + 3 := by omega
              have hb_idx : (2 * N + 1 - 1 - (2 * b + 1 + 3) + 1) / 2 = N - b - 2 := by omega
              have hb_idx' : (2 * N + 1 - 1 - (2 * b + 1 + 2) + 1) / 2 = N - b - 1 := by omega
              have hconv_step := convex_grid_step_mono hN1 hψ_conv01
                (a := b + 2) (b := N - b - 2) (by omega) (by omega)
              rw [show b + 2 + 1 = b + 3 by omega,
                show N - b - 2 + 1 = N - b - 1 by omega] at hconv_step
              have hz0 : z ⟨2 * b + 1, Nat.lt_of_succ_lt hi⟩ =
                  ψ (((N - b - 1 : ℕ) : ℝ) / (N : ℝ)) - avg := by
                simp only [z, x, hi2q, ↓reduceIte, v, hb_idx']
              have hz1 : z ⟨2 * b + 1 + 1, hi⟩ = ψ (((N - b - 2 : ℕ) : ℝ) / (N : ℝ)) - avg := by
                simp only [z, x, hiq, ↓reduceIte, v, hb_idx]
              have hu0 : u ⟨2 * b + 1, Nat.lt_of_succ_lt hi⟩ =
                  avg - ψ (((b + 2 : ℕ) : ℝ) / (N : ℝ)) := by
                simp only [u, y, v, ha_idx]
              have hu1 : u ⟨2 * b + 1 + 1, hi⟩ = avg - ψ (((b + 3 : ℕ) : ℝ) / (N : ℝ)) := by
                simp only [u, y, v, ha_idx']
              rw [hz0, hu0] at hle_i; rw [hz1, hu1]; linarith
          · simp only [z, u, x, y, hiq, ↓reduceIte, sub_nonneg]
            exact (hle_iff (i + 1 + 3) (by omega)).mpr (by omega)
        have hpart_zu := partialSum_le_of_step_crossing
          (by linarith [hy_le_w_3 3 le_rfl]) htail_sum_eq.le hstep_zu
        rw [show k = (k - 3) + 3 by omega, hpart_u (k - 3) (by omega), hpart_z (k - 3) (by omega)]
        linarith [hpart_zu (k - 3) (by omega)]
    have hmaj : Majorizes x y :=
      ⟨hsplit_props.1, hsplit_props.2.1, hsplit_props.2.2,
        fun k hk ↦ (hy_le_w k hk).trans (hw_le_x k hk)⟩
    have hxM : ∀ i : Fin n, x i ≤ M := by
      intro i; simp only [x]; split_ifs with hi
      · exact (le_abs_self _).trans (hM_sorted (2 * N + 1 - 1 - i.val) (by omega))
      · exact (abs_nonneg _).trans (hM_sorted 0 (by omega))
    have hkar := karamata_inequality hmaj hxM hΦ_conv
    have hdecomp := odd_sum_eq_karamata_diff hn_le (by omega) hΦ_odd (v := v) (avg := avg)
    change ∑ r ∈ Finset.range (2 * N + 1), Φ (v r - avg) =
      ∑ j : Fin n, Φ (x j) - ∑ j : Fin n, Φ (y j) at hdecomp
    rw [hdecomp]
    linarith

/-- Counterexample showing that the symmetric-grid majorization bound can fail without the upper
bound `2 * symGridAvg ψ N ≤ ψ 0 + ψ 1`, even when `(A.4)` and `(A.5)` hold (`N = 2`,
`ψ(x) = max((4/5)|x|, (6/5)|x| - 1/5)`, `Φ(t) = t^5`). -/
theorem majorization_bound_symmetric_grid_counterexample :
    ∃ (N : ℕ) (ψ Φ : ℝ → ℝ) (M : ℝ),
      2 ≤ N ∧
      (∀ t : ℝ, ψ (-t) = ψ t) ∧
      Continuous ψ ∧
      ConvexOn ℝ (Set.Icc (-1) 1) ψ ∧
      StrictMonoOn ψ (Set.Icc 0 1) ∧
      5 * symGridAvg ψ N ≤ 2 * ψ 1 + ψ 0 + 2 * ψ (1 / (N : ℝ)) ∧
      (Odd N → ψ (1 / 2 + 1 / (2 * (N : ℝ))) ≤ symGridAvg ψ N) ∧
      (∀ t : ℝ, Φ (-t) = -Φ t) ∧
      Continuous Φ ∧
      ConvexOn ℝ (Set.Icc 0 M) Φ ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |ψ x| ≤ M) ∧
      (∀ j ∈ Finset.Icc (-(N : ℤ)) N, |ψ ((j : ℝ) / (N : ℝ)) - symGridAvg ψ N| ≤ M) ∧
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (ψ ((j : ℝ) / (N : ℝ)) - symGridAvg ψ N) < 0 := by
  let ψ : ℝ → ℝ := fun x ↦ max ((4 / 5 : ℝ) * |x|) ((6 / 5 : ℝ) * |x| - 1 / 5)
  let Φ : ℝ → ℝ := fun t ↦ t ^ 5
  have hset : Finset.Icc (-(2 : ℕ) : ℤ) (2 : ℕ) = {-2, -1, 0, 1, 2} := by decide
  have hψ_even : ∀ t : ℝ, ψ (-t) = ψ t := fun t ↦ by simp [ψ]
  have hψ_cont : Continuous ψ :=
    ((continuous_const.mul continuous_abs).max
      ((continuous_const.mul continuous_abs).sub continuous_const))
  have hψ_conv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) ψ := by
    have habs_conv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) abs :=
      ⟨convex_Icc (-1) 1, fun x _ y _ a b ha hb _ ↦ by
        simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
          abs_add_le (a * x) (b * y)⟩
    convert (habs_conv.smul (by norm_num : (0 : ℝ) ≤ 4 / 5)).sup
      ((habs_conv.smul (by norm_num : (0 : ℝ) ≤ 6 / 5)).add_const (-1 / 5)) using 1
    ext x
    norm_num [ψ, sub_eq_add_neg]
  have hψ_mono : StrictMonoOn ψ (Set.Icc 0 1) := by
    intro a ha b hb hab
    dsimp only [ψ]
    rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1]
    exact max_lt_max (by linarith) (by linarith)
  have hvals : ψ 0 = 0 ∧ ψ (1 / 2) = 2 / 5 ∧ ψ 1 = 1 := by norm_num [ψ]
  have havg : symGridAvg ψ 2 = 14 / 25 := by
    unfold symGridAvg
    rw [hset]
    norm_num [ψ]
  have hΦ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Φ := by
    refine convexOn_of_slope_mono_adjacent (convex_Icc 0 1) fun {x y z} hx _ hxy hyz ↦ ?_
    simp only [Φ]
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hx0.trans hxy.le
    have hz0 : 0 ≤ z := hy0.trans hyz.le
    have h1 : (y ^ 5 - x ^ 5) / (y - x) =
        y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4 := by
      rw [show y ^ 5 - x ^ 5 =
          (y - x) * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) by ring,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr hxy.ne')]
    have h2 : (z ^ 5 - y ^ 5) / (z - y) =
        z ^ 4 + z ^ 3 * y + z ^ 2 * y ^ 2 + z * y ^ 3 + y ^ 4 := by
      rw [show z ^ 5 - y ^ 5 =
          (z - y) * (z ^ 4 + z ^ 3 * y + z ^ 2 * y ^ 2 + z * y ^ 3 + y ^ 4) by ring,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr hyz.ne')]
    rw [h1, h2]
    have hdiff : 0 ≤ (z - x) *
        (z ^ 3 + z ^ 2 * x + z * x ^ 2 + x ^ 3 + y * (z ^ 2 + z * x + x ^ 2) +
          y ^ 2 * (z + x) + y ^ 3) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hψ_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |ψ x| ≤ 1 := by
    intro x hx
    have habs : |x| ≤ 1 := abs_le.mpr hx
    have hnn : 0 ≤ ψ x := le_max_of_le_left (by positivity)
    rw [abs_of_nonneg hnn]
    exact max_le (by linarith [abs_nonneg x]) (by linarith [abs_nonneg x])
  refine ⟨2, ψ, Φ, 1, le_rfl, hψ_even, hψ_cont, hψ_conv, hψ_mono, ?_, ?_, ?_, ?_, hΦ_conv,
    hψ_bdd, ?_, ?_⟩
  · rw [havg, hvals.1, hvals.2.2, show ψ (1 / ((2 : ℕ) : ℝ)) = 2 / 5 by norm_num [hvals.2.1]]
    norm_num
  · rintro ⟨k, hk⟩; omega
  · intro t; simp only [Φ]; ring
  · exact continuous_pow 5
  · intro j hj
    rw [havg]
    rw [hset] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> norm_num [ψ, abs_le]
  · rw [havg, hset]
    norm_num [ψ, Φ]

/-! ### Spin-6 Shift-Zero Example -/

/-- The positive deviation vector $\mathbf{x} = (22, 22, 11, 11, 2, 2, 0)$ for spin $S = 6$. -/
def spin6X : Fin 7 → ℝ := ![22, 22, 11, 11, 2, 2, 0]

/-- Definitional unfolding of `spin6X`. -/
theorem spin6X_def : spin6X = ![22, 22, 11, 11, 2, 2, 0] := by rfl

/-- The negative deviation vector $\mathbf{y} = (14, 13, 13, 10, 10, 5, 5)$ for spin $S = 6$. -/
def spin6Y : Fin 7 → ℝ := ![14, 13, 13, 10, 10, 5, 5]

/-- Definitional unfolding of `spin6Y`. -/
theorem spin6Y_def : spin6Y = ![14, 13, 13, 10, 10, 5, 5] := by rfl

/-- The shift-zero intermediate vector $\mathbf{w} = (22, 22, 0, 11, 11, 2, 2)$ obtained by moving
the zero coordinate of `spin6X` to the third position. -/
def spin6W : Fin 7 → ℝ := ![22, 22, 0, 11, 11, 2, 2]

/-- Definitional unfolding of `spin6W`. -/
theorem spin6W_def : spin6W = ![22, 22, 0, 11, 11, 2, 2] := by rfl

/-- Verification that `spin6X` majorizes `spin6Y` via the intermediate prefix dominance of
`spin6W`. -/
theorem example_spin6_majorizes : Majorizes spin6X spin6Y := by
  have hx : IsNonnegSorted spin6X := ⟨fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [spin6X],
    fun i ↦ by fin_cases i <;> norm_num [spin6X]⟩
  have hy : IsNonnegSorted spin6Y := ⟨fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [spin6Y],
    fun i ↦ by fin_cases i <;> norm_num [spin6Y]⟩
  have hsum : ∑ j : Fin 7, spin6X j = ∑ j : Fin 7, spin6Y j := by
    norm_num [Fin.sum_univ_succ, spin6X, spin6Y]
  refine ⟨hx, hy, hsum, fun k hk ↦ ?_⟩
  have hyw : partialSum spin6Y k ≤ partialSum spin6W k := by
    interval_cases k <;>
      norm_num [partialSum, Finset.sum_filter, Fin.sum_univ_succ, spin6Y, spin6W]
  have hwx : partialSum spin6W k ≤ partialSum spin6X k := by
    interval_cases k <;>
      norm_num [partialSum, Finset.sum_filter, Fin.sum_univ_succ, spin6W, spin6X]
  exact hyw.trans hwx

end

end Papers.arxiv_2201_10128
