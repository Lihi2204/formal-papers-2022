module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alif Ahmed, Farzana Ahmed Siddique, Kevin
   Skadron, "GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates
   and Analysis", arXiv:2212.11935, https://arxiv.org/abs/2212.11935. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Dictionary.DoubleHashing
public import CslibFrontier.DataStructure.Dictionary.UniformProbing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GraphTango Cache-Friendly Probing and Uniform-Hashing Bounds

This module formalizes the two-level cache-friendly hashing scheme and the theoretical uniform-
hashing probe-distance analysis from Section 5.1 of Alif Ahmed, Farzana Ahmed Siddique, and Kevin
Skadron, *GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates and
Analysis* (`arXiv:2212.11935`, `main.tex:368-402`).

## Main definitions

* `Papers.arxiv_2212_11935.cacheFriendlyProbe` and `cacheFriendlyPerm`: the two-level probe
  function `h(key, i) = N * h₁(key, ⌊i / N⌋) + h₂(key, i mod N)` (`main.tex:389`) packaged as a
  full-table permutation `Equiv.Perm (Fin (M * N))`.
* `Papers.arxiv_2212_11935.touchedCacheLines`: distinct cache lines visited during the first `d`
  probes.
* `Papers.arxiv_2212_11935.linearOffsetPerm` and `graphTangoPerm`: the concrete power-of-two
  instantiation combining odd-stride double hashing
  (`Cslib.DataStructure.Dictionary.DoubleHashing.oddStridePerm`) for cache-line selection `h₁` with
  linear probing for intra-line offset `h₂` (`main.tex:393-395`).
* `Papers.arxiv_2212_11935.successfulProbeBound`: `(1 / α) * ln (1 / (1 - α))` (`main.tex:401`).

## Main results

* `cacheFriendlyProbe_div_eq`, `cacheFriendlyProbe_same_cacheLine`, `card_touchedCacheLines_eq`,
  `card_touchedCacheLines_eq_one`: every consecutive block of `N` probes stays inside one cache
  line, and `d` probes access exactly `⌈d / N⌉` cache lines (`1` cache line for `1 ≤ d ≤ N`).
* `unsuccessful_expected_probes_le`, `unsuccessful_expected_probes_half_load`,
  `unsuccessful_expected_probes_table_half_load`: unsuccessful-search expected probe bounds
  `≤ 1 / (1 - α)` and `≤ 2` at `α ≤ 0.5` (`main.tex:401` (i)), reusing
  `Cslib.DataStructure.Dictionary.UniformProbing`.
* `successful_expected_probes_le_log`, `successfulProbeBound_half_bounds`,
  `successful_expected_probes_half_load_lt`: uniform-key-averaged successful-search expected probe
  bound `≤ (1 / α) * ln (1 / (1 - α))` and `< 1.39` at `α ≤ 0.5` (`main.tex:401` (ii)).
-/

public section

namespace Papers.arxiv_2212_11935

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.UniformProbing
open Cslib.DataStructure.Dictionary.DoubleHashing
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Two-level cache-friendly probe permutation (`main.tex:385-396`) -/

private theorem div_lt_of_lt_mul_right {M N : ℕ} {i : ℕ} (hi : i < M * N) : i / N < M :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hi)

private theorem mod_lt_of_lt_mul_right {M N : ℕ} {i : ℕ} (hi : i < M * N) : i % N < N :=
  Nat.mod_lt i (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi))

private theorem two_level_lt_mul {M N : ℕ} (q : Fin M) (r : Fin N) :
    N * q.val + r.val < M * N := by
  have h1 : N * (q.val + 1) ≤ N * M := Nat.mul_le_mul_left N q.isLt
  have h2 : N * (q.val + 1) = N * q.val + N := Nat.mul_succ N q.val
  have h3 : N * M = M * N := Nat.mul_comm N M
  have hr : r.val < N := r.isLt
  omega

/-- The two-level cache-friendly probe map `h(i) = N * h₁(⌊i / N⌋) + h₂(i mod N)` (`main.tex:389`)
for a hash table of `M` cache lines each holding `N` key-value slots. -/
def cacheFriendlyProbe {M N : ℕ} (h1 : Fin M → Fin M) (h2 : Fin N → Fin N)
    (i : Fin (M * N)) : Fin (M * N) :=
  let q : Fin M := ⟨i.val / N, div_lt_of_lt_mul_right i.isLt⟩
  let r : Fin N := ⟨i.val % N, mod_lt_of_lt_mul_right i.isLt⟩
  ⟨N * (h1 q).val + (h2 r).val, two_level_lt_mul (h1 q) (h2 r)⟩

/-- Explicit arithmetic value of `cacheFriendlyProbe` (`main.tex:389`). -/
theorem val_cacheFriendlyProbe {M N : ℕ} (h1 : Fin M → Fin M) (h2 : Fin N → Fin N)
    (i : Fin (M * N)) :
    (cacheFriendlyProbe h1 h2 i).val =
      N * (h1 ⟨i.val / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ i.isLt)⟩).val +
        (h2 ⟨i.val % N, Nat.mod_lt i.val
          (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt))⟩).val := by
  rfl

/-- **Cache-line selection identity (`main.tex:392`)**: the cache-line index of the `i`-th probe is
determined solely by `h₁(⌊i / N⌋)`. -/
theorem cacheFriendlyProbe_div_eq {M N : ℕ} (h1 : Fin M → Fin M) (h2 : Fin N → Fin N)
    (i : Fin (M * N)) :
    (cacheFriendlyProbe h1 h2 i).val / N =
      (h1 ⟨i.val / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ i.isLt)⟩).val := by
  have hN : 0 < N := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  rw [val_cacheFriendlyProbe, Nat.mul_add_div hN, Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]

/-- **Intra-line offset identity (`main.tex:392`)**: the offset within the selected cache line is
determined solely by `h₂(i mod N)`. -/
theorem cacheFriendlyProbe_mod_eq {M N : ℕ} (h1 : Fin M → Fin M) (h2 : Fin N → Fin N)
    (i : Fin (M * N)) :
    (cacheFriendlyProbe h1 h2 i).val % N =
      (h2 ⟨i.val % N, Nat.mod_lt i.val
        (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt))⟩).val := by
  rw [val_cacheFriendlyProbe, Nat.mul_add_mod, Nat.mod_eq_of_lt (Fin.isLt _)]

/-- **Cache-line confinement (`main.tex:392`)**: any two probes in the same consecutive block of `N`
probes (`⌊i / N⌋ = ⌊j / N⌋`) access the exact same cache line. -/
theorem cacheFriendlyProbe_same_cacheLine {M N : ℕ} (h1 : Fin M → Fin M) (h2 : Fin N → Fin N)
    {i j : Fin (M * N)} (hblk : i.val / N = j.val / N) :
    (cacheFriendlyProbe h1 h2 i).val / N = (cacheFriendlyProbe h1 h2 j).val / N := by
  rw [cacheFriendlyProbe_div_eq, cacheFriendlyProbe_div_eq]
  exact congrArg (fun x => (h1 x).val) (Fin.ext hblk)

/-- **Full-table permutation (`main.tex:392`)**: composing a cache-line permutation
`p₁ : Equiv.Perm (Fin M)` with an intra-line permutation `p₂ : Equiv.Perm (Fin N)` yields a
full-table permutation on `Fin (M * N)`. -/
def cacheFriendlyPerm {M N : ℕ} (p1 : Equiv.Perm (Fin M)) (p2 : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (M * N)) where
  toFun := cacheFriendlyProbe p1 p2
  invFun := cacheFriendlyProbe p1.symm p2.symm
  left_inv i := by
    apply Fin.ext
    rw [val_cacheFriendlyProbe]
    have hq : (⟨(cacheFriendlyProbe p1 p2 i).val / N,
        div_lt_of_lt_mul_right (cacheFriendlyProbe p1 p2 i).isLt⟩ : Fin M) =
        p1 ⟨i.val / N, div_lt_of_lt_mul_right i.isLt⟩ :=
      Fin.ext (cacheFriendlyProbe_div_eq p1 p2 i)
    have hr : (⟨(cacheFriendlyProbe p1 p2 i).val % N,
        mod_lt_of_lt_mul_right (cacheFriendlyProbe p1 p2 i).isLt⟩ : Fin N) =
        p2 ⟨i.val % N, mod_lt_of_lt_mul_right i.isLt⟩ :=
      Fin.ext (cacheFriendlyProbe_mod_eq p1 p2 i)
    rw [hq, hr, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Nat.div_add_mod i.val N
  right_inv i := by
    apply Fin.ext
    rw [val_cacheFriendlyProbe]
    have hq : (⟨(cacheFriendlyProbe p1.symm p2.symm i).val / N,
        div_lt_of_lt_mul_right (cacheFriendlyProbe p1.symm p2.symm i).isLt⟩ : Fin M) =
        p1.symm ⟨i.val / N, div_lt_of_lt_mul_right i.isLt⟩ :=
      Fin.ext (cacheFriendlyProbe_div_eq p1.symm p2.symm i)
    have hr : (⟨(cacheFriendlyProbe p1.symm p2.symm i).val % N,
        mod_lt_of_lt_mul_right (cacheFriendlyProbe p1.symm p2.symm i).isLt⟩ : Fin N) =
        p2.symm ⟨i.val % N, mod_lt_of_lt_mul_right i.isLt⟩ :=
      Fin.ext (cacheFriendlyProbe_mod_eq p1.symm p2.symm i)
    rw [hq, hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Nat.div_add_mod i.val N

/-- `cacheFriendlyPerm` evaluates to `cacheFriendlyProbe`. -/
@[simp]
theorem cacheFriendlyPerm_apply {M N : ℕ} (p1 : Equiv.Perm (Fin M)) (p2 : Equiv.Perm (Fin N))
    (i : Fin (M * N)) :
    cacheFriendlyPerm p1 p2 i = cacheFriendlyProbe p1 p2 i := by
  rfl

/-- Bijectivity of `cacheFriendlyProbe` for arbitrary bijective `h₁` and `h₂` (`main.tex:392`). -/
theorem bijective_cacheFriendlyProbe {M N : ℕ} {h1 : Fin M → Fin M} {h2 : Fin N → Fin N}
    (hb1 : Function.Bijective h1) (hb2 : Function.Bijective h2) :
    Function.Bijective (cacheFriendlyProbe h1 h2) := by
  let p1 := Equiv.ofBijective h1 hb1
  let p2 := Equiv.ofBijective h2 hb2
  have heq : cacheFriendlyProbe h1 h2 = (cacheFriendlyPerm p1 p2 : Fin (M * N) → Fin (M * N)) :=
    rfl
  rw [heq]
  exact (cacheFriendlyPerm p1 p2).bijective

/-- The set of distinct cache-line indices accessed during the first `d` probes of
`cacheFriendlyPerm p1 p2`. -/
def touchedCacheLines {M N : ℕ} (p1 : Equiv.Perm (Fin M)) (p2 : Equiv.Perm (Fin N))
    (d : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin (M * N))).filter fun i => i.val < d).image
    fun i => (cacheFriendlyPerm p1 p2 i).val / N

/-- **Exact cache-line fetch count (`main.tex:392, 401`)**: the first `d ≤ M * N` probes touch
exactly `⌈d / N⌉ = (d + N - 1) / N` distinct cache lines. -/
theorem card_touchedCacheLines_eq {M N d : ℕ} (hN : 0 < N) (hd : d ≤ M * N)
    (p1 : Equiv.Perm (Fin M)) (p2 : Equiv.Perm (Fin N)) :
    (touchedCacheLines p1 p2 d).card = (d + N - 1) / N := by
  classical
  set k := (d + N - 1) / N
  have hk_le_M : k ≤ M := by
    have h1 : d + N - 1 ≤ M * N + (N - 1) := by omega
    have h2 : (M * N + (N - 1)) / N = M := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.add_zero]
    exact (Nat.div_le_div_right h1).trans_eq h2
  have himg : touchedCacheLines p1 p2 d =
      ((Finset.univ : Finset (Fin M)).filter fun b => b.val < k).image fun b => (p1 b).val := by
    ext c
    simp only [touchedCacheLines, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [cacheFriendlyPerm_apply, cacheFriendlyProbe_div_eq]
      refine ⟨⟨i.val / N, div_lt_of_lt_mul_right i.isLt⟩, ?_, rfl⟩
      have h1 : N * (i.val / N) ≤ i.val := Nat.mul_div_le i.val N
      have h2 : (i.val / N + 1) * N ≤ d + N - 1 := by
        have hmul : (i.val / N + 1) * N = N * (i.val / N) + N := by ring
        omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hN).mpr h2)
    · rintro ⟨b, hb, rfl⟩
      have hle : (b.val + 1) * N ≤ d + N - 1 :=
        (Nat.le_div_iff_mul_le hN).mp hb
      have hmul_eq : (b.val + 1) * N = b.val * N + N := Nat.succ_mul b.val N
      have hmul_lt : b.val * N < d := by omega
      refine ⟨⟨b.val * N, lt_of_lt_of_le hmul_lt hd⟩, hmul_lt, ?_⟩
      rw [cacheFriendlyPerm_apply, cacheFriendlyProbe_div_eq]
      exact congrArg (fun x => (p1 x).val) (Fin.ext (Nat.mul_div_cancel b.val hN))
  rw [himg, Finset.card_image_of_injective _ (fun _ _ hab => p1.injective (Fin.ext hab)),
    Fin.card_filter_val_lt, min_eq_right hk_le_M]

/-- **Single-cache-line lookup guarantee (`main.tex:401`)**: whenever the probing distance satisfies
`1 ≤ d ≤ N` (e.g., `d ≤ 8` for `N = 8`), the hash table accesses exactly one cache line. -/
theorem card_touchedCacheLines_eq_one {M N d : ℕ} (hM : 1 ≤ M) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (p1 : Equiv.Perm (Fin M)) (p2 : Equiv.Perm (Fin N)) :
    (touchedCacheLines p1 p2 d).card = 1 := by
  have hN : 0 < N := by omega
  have hdMN : d ≤ M * N := le_trans hdN (Nat.le_mul_of_pos_left N hM)
  rw [card_touchedCacheLines_eq hN hdMN p1 p2]
  have hge : 1 ≤ (d + N - 1) / N := (Nat.le_div_iff_mul_le hN).mpr (by omega)
  have hlt : (d + N - 1) / N < 2 := Nat.div_lt_of_lt_mul (by omega)
  omega

/-- Linear-probing intra-line offset sequence `r ↦ (g + r) mod N` (`main.tex:393`). -/
def linearOffsetSeq (N : ℕ) (g r : Fin N) : Fin N :=
  ⟨(g.val + r.val) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt g.isLt)⟩

/-- Linear-probing intra-line permutation `Equiv.Perm (Fin N)` (`main.tex:393`). -/
def linearOffsetPerm (N : ℕ) (g : Fin N) : Equiv.Perm (Fin N) where
  toFun := linearOffsetSeq N g
  invFun r := ⟨(r.val + (N - g.val)) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt g.isLt)⟩
  left_inv r := by
    apply Fin.ext
    dsimp only [linearOffsetSeq]
    have hg := g.isLt
    have hr := r.isLt
    rw [Nat.mod_add_mod]
    have heq : g.val + r.val + (N - g.val) = r.val + N := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  right_inv r := by
    apply Fin.ext
    dsimp only [linearOffsetSeq]
    have hg := g.isLt
    have hr := r.isLt
    rw [Nat.add_mod_mod]
    have heq : g.val + (r.val + (N - g.val)) = r.val + N := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Concrete power-of-two GraphTango probe permutation family (`main.tex:393-395`):
odd-stride double hashing (`Cslib.DataStructure.Dictionary.DoubleHashing.oddStridePerm`) selects
among `M = 2 ^ a` cache lines, and linear probing scans the `N = 2 ^ b` slots inside each cache
line. -/
noncomputable def graphTangoPerm {U a b : ℕ}
    (h1Base : Fin U → Fin (2 ^ a)) (h1Stride : Fin U → Fin (2 ^ (a - 1)))
    (h2Base : Fin U → Fin (2 ^ b)) (u : Fin U) : Equiv.Perm (Fin (2 ^ a * 2 ^ b)) :=
  cacheFriendlyPerm (oddStridePerm h1Base h1Stride u) (linearOffsetPerm (2 ^ b) (h2Base u))

/-- Power-of-two shift/mask equivalence (`main.tex:395`): division and remainder by `2 ^ b` equal
logical right shift `>>> b` and bitmask `&&& (2 ^ b - 1)`. -/
theorem pow_two_div_mod_bitwise (i b : ℕ) :
    i / 2 ^ b = i >>> b ∧ i % 2 ^ b = i &&& (2 ^ b - 1) :=
  ⟨(Nat.shiftRight_eq_div_pow i b).symm, (Nat.and_two_pow_sub_one_eq_mod i b).symm⟩

/-! ### Section 2: Uniform-hashing expected probe distance bounds (`main.tex:401`) -/

/-- **Unsuccessful search expected probe distance (`main.tex:401` (i))**:
under uniform hashing with `n = O.card < m` occupied slots (load factor `α = n / m`), the expected
number of probes in an unsuccessful search is at most `1 / (1 - α) = m / (m - n)`, delegating
directly to `Cslib.DataStructure.Dictionary.UniformProbing.expect_unsuccessfulProbes_le`. -/
theorem unsuccessful_expected_probes_le {m : ℕ} {O : Finset (Fin m)} (hO : O.card < m) :
    (∑' σ : Equiv.Perm (Fin m),
      PMF.uniformOfFintype (Equiv.Perm (Fin m)) σ * (unsuccessfulProbes O σ : ℝ≥0∞)) ≤
      (m : ℝ≥0∞) / ((m - O.card : ℕ) : ℝ≥0∞) :=
  expect_unsuccessfulProbes_le hO

/-- **GraphTango half-load unsuccessful search bound (`main.tex:401` (i))**:
when capacity ratio `2` enforces load factor `α = O.card / m ≤ 0.5` (`2 * O.card ≤ m`), the
expected number of probes for an unsuccessful search (e.g., fresh edge insertion) is at most `2`. -/
theorem unsuccessful_expected_probes_half_load {m : ℕ} {O : Finset (Fin m)}
    (hm : 0 < m) (h2n : 2 * O.card ≤ m) :
    (∑' σ : Equiv.Perm (Fin m),
      PMF.uniformOfFintype (Equiv.Perm (Fin m)) σ * (unsuccessfulProbes O σ : ℝ≥0∞)) ≤ 2 :=
  expect_unsuccessfulProbes_le_two hm h2n

/-- **GraphTango half-load dictionary insertion bound (`main.tex:401` (i))**:
on any valid open-addressed dictionary history with `2 * n_max ≤ m`, querying or inserting any
absent key `u` makes at most `2` probes in expectation under uniform hashing. -/
theorem unsuccessful_expected_probes_table_half_load {U V n_max m : ℕ}
    (hm : 0 < m) (h2cap : 2 * n_max ≤ m) {ops : List (Dictionary.Op U)}
    (hvh : (Dictionary.spec U V n_max).ValidHistory (Dictionary.empty U) ops)
    {u : Fin U} (hu : ((Dictionary.spec U V n_max).run (Dictionary.empty U) ops).1 u = none) :
    (∑' π : Fin U → Equiv.Perm (Fin m),
      PMF.uniformOfFintype (Fin U → Equiv.Perm (Fin m)) π *
        (probeCount (runTable hm π ops) u (π u) : ℝ≥0∞)) ≤ 2 :=
  expect_probeCount_of_eq_none_le_two hm h2cap hvh hu

/-- Elementary harmonic-to-logarithm inequality: for `n < m`,
`∑_{i=0}^{n-1} 1 / (m - i) ≤ Real.log (m / (m - n))`. -/
theorem sum_inv_sub_le_log_div {m n : ℕ} (hnm : n < m) :
    (∑ i ∈ Finset.range n, (1 : ℝ) / ((m - i : ℕ) : ℝ)) ≤
      Real.log ((m : ℝ) / ((m - n : ℕ) : ℝ)) := by
  have hstep : ∀ i ∈ Finset.range n,
      (1 : ℝ) / ((m - i : ℕ) : ℝ) ≤
        Real.log ((m - i : ℕ) : ℝ) - Real.log ((m - (i + 1) : ℕ) : ℝ) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hpos1 : (0 : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - i by omega)
    have hpos2 : (0 : ℝ) < ((m - (i + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - (i + 1) by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
    rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)] at hlog
    have hcast : ((m - (i + 1) : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) - 1 := by
      have : m - i = m - (i + 1) + 1 := by omega
      have h' : ((m - i : ℕ) : ℝ) = ((m - (i + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hdiff : ((m - (i + 1) : ℕ) : ℝ) / ((m - i : ℕ) : ℝ) - 1 =
        -((1 : ℝ) / ((m - i : ℕ) : ℝ)) := by
      rw [hcast]
      field_simp [ne_of_gt hpos1]
      ring
    linarith
  have hsum_le := Finset.sum_le_sum hstep
  have hteles : (∑ i ∈ Finset.range n,
      (Real.log ((m - i : ℕ) : ℝ) - Real.log ((m - (i + 1) : ℕ) : ℝ))) =
      Real.log (m : ℝ) - Real.log ((m - n : ℕ) : ℝ) := by
    clear hstep hsum_le
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmn_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - n by omega)
  rw [hteles, ← Real.log_div (ne_of_gt hm_pos) (ne_of_gt hmn_pos)] at hsum_le
  exact hsum_le

/-- The theoretical average successful-search probe bound `(1 / α) * ln (1 / (1 - α))`
(`main.tex:401` (ii)). -/
noncomputable def successfulProbeBound (α : ℝ) : ℝ :=
  (1 / α) * Real.log (1 / (1 - α))

/-- **Harmonic-to-logarithmic bound (`main.tex:401` (ii))**: averaging the per-insertion expected
probe bounds `m / (m - i)` over `i = 0, ..., n - 1` yields at most
`successfulProbeBound (n / m) = (1 / α) * ln (1 / (1 - α))`. -/
theorem avg_per_key_bound_le_successfulProbeBound {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    ((1 : ℝ) / (n : ℝ)) * (∑ i ∈ Finset.range n, (m : ℝ) / ((m - i : ℕ) : ℝ)) ≤
      successfulProbeBound ((n : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : (∑ i ∈ Finset.range n, (m : ℝ) / ((m - i : ℕ) : ℝ)) =
      (m : ℝ) * (∑ i ∈ Finset.range n, (1 : ℝ) / ((m - i : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hle := mul_le_mul_of_nonneg_left (sum_inv_sub_le_log_div hnm)
    (show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity)
  have hlhs : ((1 : ℝ) / (n : ℝ)) * (∑ i ∈ Finset.range n, (m : ℝ) / ((m - i : ℕ) : ℝ)) =
      ((m : ℝ) / (n : ℝ)) * (∑ i ∈ Finset.range n, (1 : ℝ) / ((m - i : ℕ) : ℝ)) := by
    rw [hsum]; ring
  have harg : (m : ℝ) / ((m - n : ℕ) : ℝ) = 1 / (1 - (n : ℝ) / (m : ℝ)) := by
    have hsub : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub (le_of_lt hnm)
    have hnmR : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
    rw [hsub]
    field_simp [ne_of_gt hm_pos, show (m : ℝ) - (n : ℝ) ≠ 0 by linarith]
  have hcoeff : (m : ℝ) / (n : ℝ) = 1 / ((n : ℝ) / (m : ℝ)) := by
    field_simp [ne_of_gt hm_pos, ne_of_gt hn_pos]
  rw [hlhs]
  refine hle.trans_eq ?_
  dsimp only [successfulProbeBound]
  rw [harg, hcoeff]

/-- Exact value of `successfulProbeBound` at load factor `α = 0.5` (`main.tex:401` (ii)):
`(1 / 0.5) * ln (1 / (1 - 0.5)) = 2 * ln 2`. -/
theorem successfulProbeBound_half :
    successfulProbeBound (1 / 2 : ℝ) = 2 * Real.log 2 := by
  dsimp only [successfulProbeBound]
  norm_num

/-- **Numerical verification (`main.tex:401` (ii))**: at load factor `α = 0.5`,
`1.38 < successfulProbeBound (1 / 2) < 1.39` (matching the paper's `1.39`). -/
theorem successfulProbeBound_half_bounds :
    (1.38 : ℝ) < successfulProbeBound (1 / 2 : ℝ) ∧
      successfulProbeBound (1 / 2 : ℝ) < 1.39 := by
  rw [successfulProbeBound_half]
  have hgt := Real.log_two_gt_d9
  have hlt := Real.log_two_lt_d9
  constructor <;> linarith

/-- Monotonicity at half-load: for all `0 < α ≤ 1 / 2`,
`successfulProbeBound α ≤ successfulProbeBound (1 / 2)`. -/
theorem successfulProbeBound_le_half {α : ℝ} (h0 : 0 < α) (hhalf : α ≤ 1 / 2) :
    successfulProbeBound α ≤ successfulProbeBound (1 / 2 : ℝ) := by
  have h1 : 0 < 1 - α := by linarith
  have hconc : Real.log (1 - α) ≥ (1 - 2 * α) * Real.log 1 + (2 * α) * Real.log (1 / 2) := by
    have hconv := strictConcaveOn_log_Ioi.concaveOn
    have hmem1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have hmem2 : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have ha : (0 : ℝ) ≤ 1 - 2 * α := by linarith
    have hb : (0 : ℝ) ≤ 2 * α := by linarith
    have hab : (1 - 2 * α) + (2 * α) = 1 := by ring
    have hcomb := hconv.2 hmem1 hmem2 ha hb hab
    have harg : (1 - 2 * α) • (1 : ℝ) + (2 * α) • (1 / 2 : ℝ) = 1 - α := by
      simp only [smul_eq_mul]; ring
    rw [harg] at hcomb
    simpa only [smul_eq_mul] using hcomb
  rw [Real.log_one, mul_zero, zero_add, Real.log_div one_ne_zero two_ne_zero, Real.log_one,
    zero_sub] at hconc
  rw [successfulProbeBound_half]
  dsimp only [successfulProbeBound]
  rw [Real.log_div one_ne_zero (ne_of_gt h1), Real.log_one, zero_sub]
  have hneg : -Real.log (1 - α) ≤ 2 * α * Real.log 2 := by linarith
  have hmul : (1 / α) * (-Real.log (1 - α)) ≤ (1 / α) * (2 * α * Real.log 2) :=
    mul_le_mul_of_nonneg_left hneg (by positivity)
  have hrhs : (1 / α) * (2 * α * Real.log 2) = 2 * Real.log 2 := by
    field_simp [ne_of_gt h0]
  exact hmul.trans_eq hrhs

/-- **Uniform-key-averaged successful search expected probe bound (`main.tex:401` (ii))**:
inserting `n` distinct keys `ks 0, ..., ks (n - 1)` into an initially empty open-addressing table
of capacity `m > n` under uniform hashing (`PMF.uniformOfFintype (Fin U → Equiv.Perm (Fin m))`)
gives average expected successful-search probe distance at most
`successfulProbeBound (n / m) = (1 / α) * ln (1 / (1 - α))`. -/
theorem successful_expected_probes_le_log {U V m n : ℕ}
    (hn : 0 < n) (hnm : n < m)
    (ks : Fin n → Fin U) (hks : Function.Injective ks)
    (vs : Fin n → ℕ) (hvs : ∀ r : Fin n, vs r < V) :
    let ops : List (Dictionary.Op U) :=
      (List.finRange n).map fun r => Dictionary.Op.insert (ks r) (vs r)
    ((1 : ℝ) / (n : ℝ)) *
      (∑ r : Fin n,
        (∑' π : Fin U → Equiv.Perm (Fin m),
          PMF.uniformOfFintype (Fin U → Equiv.Perm (Fin m)) π *
            (probeCount (runTable (by omega : 0 < m) π ops) (ks r) (π (ks r)) : ℝ≥0∞)).toReal) ≤
      successfulProbeBound ((n : ℝ) / (m : ℝ)) := by
  intro ops
  have hm : 0 < m := by omega
  have hprefix : ∀ (j : ℕ) (hj : j ≤ n),
      let pref := ((List.finRange n).take j).map fun r => Dictionary.Op.insert (ks r) (vs r)
      (Dictionary.spec U V n).ValidHistory (Dictionary.empty U) pref ∧
      (∀ u : Fin U,
        (((Dictionary.spec U V n).run (Dictionary.empty U) pref).1 u).isSome ↔
          ∃ r : Fin n, r.val < j ∧ ks r = u) ∧
      (Dictionary.dom ((Dictionary.spec U V n).run (Dictionary.empty U) pref).1).card = j := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨trivial, fun u => ?_, by simp⟩
      simp [Dictionary.empty]
    | succ j ih =>
      obtain ⟨hvh_j, hmem_j, hcard_j⟩ := ih (by omega)
      have htake : (List.finRange n).take (j + 1) =
          (List.finRange n).take j ++ [⟨j, hj⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      have hmap : (((List.finRange n).take (j + 1)).map fun r =>
          Dictionary.Op.insert (ks r) (vs r)) =
          (((List.finRange n).take j).map fun r => Dictionary.Op.insert (ks r) (vs r)) ++
          [Dictionary.Op.insert (ks ⟨j, hj⟩) (vs ⟨j, hj⟩)] := by
        rw [htake, List.map_append]; rfl
      set pref_j := ((List.finRange n).take j).map fun r => Dictionary.Op.insert (ks r) (vs r)
      set s_j := ((Dictionary.spec U V n).run (Dictionary.empty U) pref_j).1
      have hnew_absent : s_j (ks ⟨j, hj⟩) = none := by
        rw [← Option.not_isSome_iff_eq_none, hmem_j]
        rintro ⟨r, hrlt, hreq⟩
        have hval : r.val = j := congrArg Fin.val (hks hreq)
        omega
      have hvalid_step : (Dictionary.spec U V n).valid s_j
          (Dictionary.Op.insert (ks ⟨j, hj⟩) (vs ⟨j, hj⟩)) :=
        ⟨Or.inl (by rw [hcard_j]; omega), hvs ⟨j, hj⟩⟩
      have hvh_succ : (Dictionary.spec U V n).ValidHistory (Dictionary.empty U)
          (pref_j ++ [Dictionary.Op.insert (ks ⟨j, hj⟩) (vs ⟨j, hj⟩)]) :=
        (StateTransitionSpec.validHistory_append _ _ _).mpr ⟨hvh_j, ⟨hvalid_step, trivial⟩⟩
      have hrun_succ : ((Dictionary.spec U V n).run (Dictionary.empty U)
          (pref_j ++ [Dictionary.Op.insert (ks ⟨j, hj⟩) (vs ⟨j, hj⟩)])).1 =
          Function.update s_j (ks ⟨j, hj⟩) (some (vs ⟨j, hj⟩)) := by
        rw [StateTransitionSpec.run_append]
        rfl
      refine ⟨hmap ▸ hvh_succ, ?_, ?_⟩
      · intro u
        rw [hmap, hrun_succ]
        by_cases hu : u = ks ⟨j, hj⟩
        · subst hu
          simp only [Function.update_self, Option.isSome_some, true_iff]
          exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
        · simp only [Function.update_of_ne hu, hmem_j]
          constructor
          · rintro ⟨r, hr, heq⟩
            exact ⟨r, Nat.lt_succ_of_lt hr, heq⟩
          · rintro ⟨r, hr, heq⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | hre
            · exact ⟨r, hlt, heq⟩
            · exact absurd (heq.symm.trans (congrArg ks (Fin.ext hre))) hu
      · rw [hmap, hrun_succ]
        have hdom_eq : Dictionary.dom (Function.update s_j (ks ⟨j, hj⟩) (some (vs ⟨j, hj⟩))) =
            insert (ks ⟨j, hj⟩) (Dictionary.dom s_j) := by
          ext u
          simp only [Dictionary.mem_dom_iff_isSome, Finset.mem_insert]
          by_cases hu : u = ks ⟨j, hj⟩
          · simp [hu]
          · simp [hu]
        have hnotmem_dom : ks ⟨j, hj⟩ ∉ Dictionary.dom s_j := by
          rw [Dictionary.mem_dom_iff_isSome, Option.not_isSome_iff_eq_none]
          exact hnew_absent
        rw [hdom_eq, Finset.card_insert_of_notMem hnotmem_dom, hcard_j]
  have hvh_all : (Dictionary.spec U V n).ValidHistory (Dictionary.empty U) ops := by
    have hfull := (hprefix n (le_refl n)).1
    simpa only [ops, List.take_of_length_le (by simp : (List.finRange n).length ≤ n)] using hfull
  have hterm_le : ∀ r : Fin n,
      (∑' π : Fin U → Equiv.Perm (Fin m),
        PMF.uniformOfFintype (Fin U → Equiv.Perm (Fin m)) π *
          (probeCount (runTable hm π ops) (ks r) (π (ks r)) : ℝ≥0∞)).toReal ≤
        (m : ℝ) / ((m - r.val : ℕ) : ℝ) := by
    intro r
    have hsplit : List.finRange n =
        (List.finRange n).take r.val ++ (r :: (List.finRange n).drop (r.val + 1)) := by
      have h1 := (List.take_append_drop r.val (List.finRange n)).symm
      have h2 : (List.finRange n).drop r.val = r :: (List.finRange n).drop (r.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp : r.val < (List.finRange n).length)]
        simp
      rw [← h2]
      exact h1
    have hops_split : ops =
        (((List.finRange n).take r.val).map fun q => Dictionary.Op.insert (ks q) (vs q)) ++
        (Dictionary.Op.insert (ks r) (vs r) ::
          (((List.finRange n).drop (r.val + 1)).map
            fun q => Dictionary.Op.insert (ks q) (vs q))) := by
      dsimp only [ops]
      conv_lhs => rw [hsplit]
      simp
    obtain ⟨_, hmem_r, hcard_r⟩ := hprefix r.val (le_of_lt r.isLt)
    set pref_r := ((List.finRange n).take r.val).map fun q => Dictionary.Op.insert (ks q) (vs q)
    have habsent_r : ((Dictionary.spec U V n).run (Dictionary.empty U) pref_r).1 (ks r) = none := by
      rw [← Option.not_isSome_iff_eq_none, hmem_r]
      rintro ⟨q, hqlt, hqeq⟩
      have := congrArg Fin.val (hks hqeq)
      omega
    have henn := expect_probeCount_of_mem_dom_le hm (le_of_lt hnm)
      (hops_split ▸ hvh_all) habsent_r (by rw [hcard_r]; omega)
    dsimp only at henn
    rw [← hops_split, hcard_r] at henn
    have hne_top : ((m : ℝ≥0∞) / ((m - r.val : ℕ) : ℝ≥0∞)) ≠ ⊤ := by
      refine ENNReal.div_ne_top (ENNReal.natCast_ne_top m) ?_
      exact_mod_cast (show m - r.val ≠ 0 by omega)
    have hreal := ENNReal.toReal_mono hne_top henn
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
    exact hreal
  have hsum_le : (∑ r : Fin n,
      (∑' π : Fin U → Equiv.Perm (Fin m),
        PMF.uniformOfFintype (Fin U → Equiv.Perm (Fin m)) π *
          (probeCount (runTable hm π ops) (ks r) (π (ks r)) : ℝ≥0∞)).toReal) ≤
      ∑ i ∈ Finset.range n, (m : ℝ) / ((m - i : ℕ) : ℝ) := by
    calc (∑ r : Fin n, _)
        ≤ ∑ r : Fin n, (m : ℝ) / ((m - r.val : ℕ) : ℝ) := Finset.sum_le_sum fun r _ => hterm_le r
      _ = ∑ i ∈ Finset.range n, (m : ℝ) / ((m - i : ℕ) : ℝ) :=
          Fin.sum_univ_eq_sum_range (fun i => (m : ℝ) / ((m - i : ℕ) : ℝ)) n
  have havg := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) by positivity)
  exact havg.trans (avg_per_key_bound_le_successfulProbeBound hn hnm)

/-- **GraphTango half-load successful search bound (`main.tex:401` (ii))**:
under GraphTango's `α ≤ 0.5` invariant (`2 * n ≤ m`, `0 < n`), the uniform-key-averaged expected
successful-search probe distance is strictly less than `1.39` (well below `N = 8` slots per cache
line). -/
theorem successful_expected_probes_half_load_lt {U V m n : ℕ}
    (hn : 0 < n) (h2n : 2 * n ≤ m)
    (ks : Fin n → Fin U) (hks : Function.Injective ks)
    (vs : Fin n → ℕ) (hvs : ∀ r : Fin n, vs r < V) :
    let ops : List (Dictionary.Op U) :=
      (List.finRange n).map fun r => Dictionary.Op.insert (ks r) (vs r)
    ((1 : ℝ) / (n : ℝ)) *
      (∑ r : Fin n,
        (∑' π : Fin U → Equiv.Perm (Fin m),
          PMF.uniformOfFintype (Fin U → Equiv.Perm (Fin m)) π *
            (probeCount (runTable (by omega : 0 < m) π ops) (ks r) (π (ks r)) : ℝ≥0∞)).toReal) <
      1.39 := by
  have hnm : n < m := by omega
  have h1 := successful_expected_probes_le_log hn hnm ks hks vs hvs
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hα_pos : (0 : ℝ) < (n : ℝ) / (m : ℝ) := by positivity
  have hα_half : (n : ℝ) / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos zero_lt_two]
    have : (2 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2n
    linarith
  exact lt_of_le_of_lt (h1.trans (successfulProbeBound_le_half hα_pos hα_half))
    successfulProbeBound_half_bounds.2

/-- Non-degenerate concrete witness on GraphTango's `N = 8` cache-line scheme (`M = 16` cache
lines, `128` slots, `2^4 * 2^3`) demonstrating single-cache-line lookup for `d = 8` probes and
half-load successful search bound `< 1.39`. -/
theorem paper_cache_friendly_probe_witness :
    let p1 : Equiv.Perm (Fin 16) := Equiv.refl _
    let p2 : Equiv.Perm (Fin 8) := linearOffsetPerm 8 ⟨3, by decide⟩
    (touchedCacheLines p1 p2 8).card = 1 ∧
    (touchedCacheLines p1 p2 9).card = 2 ∧
    (1.38 : ℝ) < successfulProbeBound (1 / 2 : ℝ) ∧
    successfulProbeBound (1 / 2 : ℝ) < 1.39 := by
  intro p1 p2
  refine ⟨card_touchedCacheLines_eq_one (by decide) (by decide) (by decide) p1 p2, ?_,
    successfulProbeBound_half_bounds.1, successfulProbeBound_half_bounds.2⟩
  rw [card_touchedCacheLines_eq (by decide) (by decide) p1 p2]

end Papers.arxiv_2212_11935
