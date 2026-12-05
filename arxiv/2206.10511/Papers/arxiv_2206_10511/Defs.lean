module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawoud Ahmadi Dastjerdi, Mahdi Aghaee,
   "Shift limits of a non-autonomous system", arXiv:2206.10511,
   https://arxiv.org/abs/2206.10511. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Definitions, Metric Space of Non-Autonomous Systems, and Shift-Orbit Closure

This module formalizes the foundational definitions and Section 2 of Dawoud Ahmadi Dastjerdi and
Mahdi Aghaee, *Shift limits of a non-autonomous system* (`arXiv:2206.10511`):

1. **Non-autonomous discrete systems (NDS) and word compositions**: finite-word compositions
   `wordMap`, prefix-block compositions `ndsBlock`, the shifted family `shiftedFamily`, the
   geometric series metric `ndsDist` on sequences of continuous self-maps `ℕ → C(X, X)` over a
   compact metric space `X`, and the skew-product system `(skewProductSet, skewProductMap)`.
2. **Shift-orbit closure (Proposition 2.1)**: `closure_shiftedContFamily_eq` proves that for a
   compact metric space `X` and compact discrete alphabet `A`, the topological closure of the
   shifted family $\mathbf{F}^+_t$ in `ℕ → C(X, X)` coincides with the continuous trajectories
   $\{f_{\sigma_1,\infty} : \sigma \in \overline{\mathcal{O}^+(t)}\}$.
3. **Generalized iterated function systems and symbolic dynamics**: `GeneralizedIFS`, forward
   orbits, trajectories, transitive points (`IsTransitivePt`), irreducible subshifts
   (`IsIrreducibleSubshift`), synchronizing words (`IsSynchronizingWord`), and sliding-block
   factors (`GeneralizedIFS.IsFactorOf`).
4. **Dynamical properties along an orbit**: periodic, weakly periodic, regularly periodic,
   orbitally periodic, and eventually weakly periodic points; specification
   (`HasSpecificationAlong`), strong specification (`HasStrongSpecificationAlong`), local weak
   specification (`HasLWSAlong`, together with `HasLiteralLWSAlong` recording the unshifted
   literal formula of Definition 3.2(3)), mixing (`IsMixingAlong`), exactness (`IsExactAlong`),
   Devaney chaos (`HasDevaneyChaosAlong`), pseudo-orbits (`IsPseudoOrbitAlong`), shadowing
   (`HasShadowingAlong`), and property loci `GeneralizedIFS.propertyLocus`.

## Main declarations

* `Papers.arxiv_2206_10511.wordMap`, `Papers.arxiv_2206_10511.ndsBlock`: finite-word and
  prefix-block compositions of a non-autonomous system.
* `Papers.arxiv_2206_10511.ndsDist`, `Papers.arxiv_2206_10511.ndsContTrajectory`,
  `Papers.arxiv_2206_10511.shiftedContFamily`,
  `Papers.arxiv_2206_10511.closure_shiftedContFamily_eq`: metric on non-autonomous trajectories
  and Proposition 2.1.
* `Papers.arxiv_2206_10511.skewProductSet`, `Papers.arxiv_2206_10511.skewProductMap`,
  `Papers.arxiv_2206_10511.isCompact_skewProductSet`,
  `Papers.arxiv_2206_10511.continuous_skewProductMap`: skew-product dynamical system on
  $\Sigma \times \mathbf{N}$.
* `Papers.arxiv_2206_10511.GeneralizedIFS`, `Papers.arxiv_2206_10511.IsTransitivePt`,
  `Papers.arxiv_2206_10511.IsIrreducibleSubshift`,
  `Papers.arxiv_2206_10511.IsSynchronizingWord`: generalized iterated function systems and
  symbolic dynamics predicates.
* `Papers.arxiv_2206_10511.IsPeriodicAlong`, `Papers.arxiv_2206_10511.IsWeaklyPeriodicAlong`,
  `Papers.arxiv_2206_10511.IsRegularlyPeriodicAlong`,
  `Papers.arxiv_2206_10511.IsOrbitallyPeriodicAlong`,
  `Papers.arxiv_2206_10511.HasSpecificationAlong`,
  `Papers.arxiv_2206_10511.HasStrongSpecificationAlong`, `Papers.arxiv_2206_10511.HasLWSAlong`,
  `Papers.arxiv_2206_10511.IsMixingAlong`, `Papers.arxiv_2206_10511.IsExactAlong`,
  `Papers.arxiv_2206_10511.HasShadowingAlong`: orbitwise dynamical properties.

## Source correspondence

* `main.tex` (`arXiv:2206.10511`, Section 2 & Section 3–4 defs):
  - `\eqref{eq NDS}`, `\eqref{eq F}`, `\eqref{eq bf S}`: `ndsBlock`, `shiftedFamily`,
    `ndsContTrajectory`, `shiftedContFamily`, `ndsDist`, `skewProductSet`, `skewProductMap`.
  - `\label{prop closure}` (Proposition 2.1): `closure_shiftedContFamily_eq`.
  - `\eqref{eq def of f_u}`, `\eqref{eq IFS}`: `wordMap`, `GeneralizedIFS`.
  - `\label{sec symbolic}`: `OccursInfinitelyOften`, `IsTransitivePt`, `IsIrreducibleSubshift`,
    `IsSynchronizingWord`, `IsSynchronizedSubshift`.
  - `\label{def peridic}`, `\label{defn Spi}`, `\label{defn local Spi}`,
    `\label{defn along an orbit}`, `\label{def orbitdefn}`, `\label{def factor}`:
    `IsPeriodicAlong`, `IsWeaklyPeriodicAlong`, `HasSpecificationAlong`,
    `HasStrongSpecificationAlong`, `HasLWSAlong`, `HasLiteralLWSAlong`, `IsMixingAlong`,
    `IsExactAlong`, `IsPseudoOrbitAlong`, `HasShadowingAlong`, `IsRegularlyPeriodicAlong`,
    `IsOrbitallyPeriodicAlong`, `GeneralizedIFS.IsFactorOf`.

## Source notes

* Definition 3.2(3) (`\label{defn local Spi}`): literally prints unshifted blocks
  $f_{\sigma_1\cdots\sigma_n}(x_k)$ and $f_{\sigma_1\cdots\sigma_{j-kn}}(x_{k+1})$ rather than the
  time-shifted blocks $f_{\sigma_{kn+1}\cdots\sigma_{(k+1)n}}(x_{k+1})$ and
  $f_{\sigma_{kn+1}\cdots\sigma_j}(x_{k+1})$. Both `HasLiteralLWSAlong` and the repaired
  `HasLWSAlong` are defined here; see `README.md#formalization-notes`.
* Definition 4.1(1) (`\label{def orbitdefn}`): literally quantifies over $i \ge 1$ rather than
  $i \ge 0$; `IsRegularlyPeriodicAlong` quantifies over all `i : ℕ` so that regular periodicity
  implies periodicity.
-/

@[expose] public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift Topology
open scoped Topology

namespace Papers.arxiv_2206_10511

/-! ### 1. Finite-word and prefix-block compositions -/

section Compositions

variable {X A : Type*}

/-- Composition of an indexed family `f : A → X → X` along a finite word `u = [u₀, …, u_{n-1}]`:
`wordMap f [u₀, …, u_{n-1}] = f u_{n-1} ∘ ⋯ ∘ f u₀`. -/
def wordMap (f : A → X → X) : List A → X → X
  | [] => id
  | a :: u => wordMap f u ∘ f a

/-- Definitional expansion of `wordMap` on the empty word. -/
@[simp, grind =]
theorem wordMap_nil (f : A → X → X) : wordMap f [] = id := rfl

/-- Definitional expansion of `wordMap` on a cons word. -/
@[simp, grind =]
theorem wordMap_cons (f : A → X → X) (a : A) (u : List A) :
    wordMap f (a :: u) = wordMap f u ∘ f a := rfl

/-- Evaluation of `wordMap` on a single-symbol word `[a]`. -/
@[simp, grind =]
theorem wordMap_singleton (f : A → X → X) (a : A) : wordMap f [a] = f a := rfl

/-- Concatenation of words composes their `wordMap` actions in dynamical order. -/
@[simp, grind =]
theorem wordMap_append (f : A → X → X) (u v : List A) (x : X) :
    wordMap f (u ++ v) x = wordMap f v (wordMap f u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Prefix-block composition `f_{t_0 ⋯ t_{n-1}} = f (t (n - 1)) ∘ ⋯ ∘ f (t 0)` along `t : ℕ → A`,
with `ndsBlock f t 0 = id`. -/
def ndsBlock (f : A → X → X) (t : ℕ → A) : ℕ → X → X
  | 0 => id
  | n + 1 => f (t n) ∘ ndsBlock f t n

/-- At time `0`, `ndsBlock f t 0` is the identity map. -/
@[simp, grind =]
theorem ndsBlock_zero (f : A → X → X) (t : ℕ → A) : ndsBlock f t 0 = id := rfl

/-- Recursive step of `ndsBlock` at `n + 1`. -/
@[simp, grind =]
theorem ndsBlock_succ (f : A → X → X) (t : ℕ → A) (n : ℕ) :
    ndsBlock f t (n + 1) = f (t n) ∘ ndsBlock f t n := rfl

/-- At time `1`, `ndsBlock f t 1` equals `f (t 0)`. -/
@[simp, grind =]
theorem ndsBlock_one (f : A → X → X) (t : ℕ → A) : ndsBlock f t 1 = f (t 0) := rfl

/-- `ndsBlock f t n` agrees with `wordMap f (prefixWord t n)`. -/
theorem ndsBlock_eq_wordMap_prefixWord (f : A → X → X) (t : ℕ → A) (n : ℕ) :
    ndsBlock f t n = wordMap f (prefixWord t n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    rw [ndsBlock_succ, comp_apply, ih, prefixWord_succ, wordMap_append, wordMap_singleton]

/-- Cocycle identity `ndsBlock f t (m + n) x = ndsBlock f (shift m t) n (ndsBlock f t m x)`. -/
theorem ndsBlock_add (f : A → X → X) (t : ℕ → A) (m n : ℕ) (x : X) :
    ndsBlock f t (m + n) x = ndsBlock f (shift m t) n (ndsBlock f t m x) := by
  rw [ndsBlock_eq_wordMap_prefixWord, ndsBlock_eq_wordMap_prefixWord,
    ndsBlock_eq_wordMap_prefixWord, prefixWord_add, wordMap_append]

/-- Continuity of `wordMap f u` when every `f a` is continuous. -/
@[fun_prop]
theorem continuous_wordMap [TopologicalSpace X] {f : A → X → X}
    (hf : ∀ a, Continuous (f a)) (u : List A) : Continuous (wordMap f u) := by
  induction u with
  | nil => exact continuous_id
  | cons a u ih => exact ih.comp (hf a)

/-- Continuity of `ndsBlock f t n` when every `f a` is continuous. -/
@[fun_prop]
theorem continuous_ndsBlock [TopologicalSpace X] {f : A → X → X}
    (hf : ∀ a, Continuous (f a)) (t : ℕ → A) (n : ℕ) : Continuous (ndsBlock f t n) := by
  rw [ndsBlock_eq_wordMap_prefixWord]
  exact continuous_wordMap hf _

/-- Surjectivity of `wordMap f u` when every `f a` is surjective. -/
theorem surjective_wordMap {f : A → X → X} (hf : ∀ a, Surjective (f a)) (u : List A) :
    Surjective (wordMap f u) := by
  induction u with
  | nil => exact surjective_id
  | cons a u ih => exact ih.comp (hf a)

/-- Surjectivity of `ndsBlock f t n` when every `f a` is surjective. -/
theorem surjective_ndsBlock {f : A → X → X} (hf : ∀ a, Surjective (f a)) (t : ℕ → A) (n : ℕ) :
    Surjective (ndsBlock f t n) := by
  rw [ndsBlock_eq_wordMap_prefixWord]
  exact surjective_wordMap hf _

/-- Injectivity of `wordMap f u` when every `f a` is injective. -/
theorem injective_wordMap {f : A → X → X} (hf : ∀ a, Injective (f a)) (u : List A) :
    Injective (wordMap f u) := by
  induction u with
  | nil => exact injective_id
  | cons a u ih => exact ih.comp (hf a)

/-- Injectivity of `ndsBlock f t n` when every `f a` is injective. -/
theorem injective_ndsBlock {f : A → X → X} (hf : ∀ a, Injective (f a)) (t : ℕ → A) (n : ℕ) :
    Injective (ndsBlock f t n) := by
  rw [ndsBlock_eq_wordMap_prefixWord]
  exact injective_wordMap hf _

/-- The sequence of positive-length finite compositions `n ↦ f_{t_0 ⋯ t_n}` defining an NDS. -/
def ndsTrajectory (f : A → X → X) (t : ℕ → A) : ℕ → X → X :=
  fun n ↦ ndsBlock f t (n + 1)

/-- The shifted family $\mathbf{F}^+_t = \{f_{\tau^i(t)} : i \in \mathbb{N}\}$ of a
non-autonomous system along `t`. -/
def shiftedFamily (f : A → X → X) (t : ℕ → A) : Set (ℕ → X → X) :=
  range fun i : ℕ ↦ ndsTrajectory f (shift i t)

end Compositions

/-! ### 2. Metric on non-autonomous systems and Proposition 2.1 -/

section NDSMetric

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Geometric series distance $\rho(g, g') = \sum_{n=0}^{\infty} \frac{D(g_n, g'_n)}{2^n}$ on
sequences `ℕ → C(X, X)` of continuous self-maps of a compact metric space `X`. -/
def ndsDist (g g' : ℕ → C(X, X)) : ℝ :=
  ∑' n : ℕ, dist (g n) (g' n) / (2 : ℝ) ^ n

/-- Summability of the weighted uniform distances `dist (g n) (g' n) / 2 ^ n`. -/
theorem summable_ndsDist (g g' : ℕ → C(X, X)) :
    Summable fun n : ℕ ↦ dist (g n) (g' n) / (2 : ℝ) ^ n := by
  have hgeom : Summable fun n : ℕ ↦ Metric.diam (univ : Set X) * ((1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  rw [div_eq_mul_inv, one_div, inv_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [ContinuousMap.dist_le Metric.diam_nonneg]
  intro x
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

/-- `ndsDist` is non-negative. -/
theorem ndsDist_nonneg (g g' : ℕ → C(X, X)) : 0 ≤ ndsDist g g' :=
  tsum_nonneg fun _ ↦ by positivity

/-- `ndsDist g g = 0`. -/
@[simp]
theorem ndsDist_self (g : ℕ → C(X, X)) : ndsDist g g = 0 := by
  simp [ndsDist]

/-- `ndsDist` is symmetric. -/
theorem ndsDist_comm (g g' : ℕ → C(X, X)) : ndsDist g g' = ndsDist g' g := by
  simp only [ndsDist, dist_comm]

/-- `ndsDist` satisfies the triangle inequality. -/
theorem ndsDist_triangle (g₁ g₂ g₃ : ℕ → C(X, X)) :
    ndsDist g₁ g₃ ≤ ndsDist g₁ g₂ + ndsDist g₂ g₃ := by
  unfold ndsDist
  rw [← (summable_ndsDist g₁ g₂).tsum_add (summable_ndsDist g₂ g₃)]
  refine (summable_ndsDist g₁ g₃).tsum_le_tsum (fun n ↦ ?_)
    ((summable_ndsDist g₁ g₂).add (summable_ndsDist g₂ g₃))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (by positivity)

/-- `ndsDist g g' = 0` implies `g = g'`. -/
theorem eq_of_ndsDist_eq_zero {g g' : ℕ → C(X, X)} (h : ndsDist g g' = 0) : g = g' := by
  funext n
  have hle : dist (g n) (g' n) / (2 : ℝ) ^ n ≤ ndsDist g g' :=
    (summable_ndsDist g g').le_tsum n fun _ _ ↦ by positivity
  have hterm : dist (g n) (g' n) / (2 : ℝ) ^ n = 0 :=
    le_antisymm (h ▸ hle) (by positivity)
  rw [div_eq_zero_iff] at hterm
  rcases hterm with hd | hpow
  · exact dist_eq_zero.mp hd
  · exact absurd hpow (pow_ne_zero n (by norm_num))

/-- Tail bound: if `g` and `g'` agree on the first `N` coordinates, then
`ndsDist g g' ≤ Metric.diam (univ : Set X) * 2 * ((1 / 2 : ℝ) ^ N)`. -/
theorem ndsDist_le_of_eq_lt {g g' : ℕ → C(X, X)} {N : ℕ}
    (h : ∀ n < N, g n = g' n) :
    ndsDist g g' ≤ Metric.diam (univ : Set X) * 2 * ((1 / 2 : ℝ) ^ N) := by
  unfold ndsDist
  have hgeom : Summable fun k : ℕ ↦ Metric.diam (univ : Set X) * ((1 / 2 : ℝ) ^ (k + N)) := by
    have : (fun k : ℕ ↦ Metric.diam (univ : Set X) * ((1 / 2 : ℝ) ^ (k + N))) =
        fun k : ℕ ↦ (Metric.diam (univ : Set X) * ((1 / 2 : ℝ) ^ N)) * ((1 / 2 : ℝ) ^ k) := by
      ext k; rw [pow_add]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsplit := (summable_ndsDist g g').sum_add_tsum_nat_add N
  rw [← hsplit]
  have hzero : ∑ i ∈ Finset.range N, dist (g i) (g' i) / (2 : ℝ) ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [h i (Finset.mem_range.mp hi), dist_self, zero_div]
  rw [hzero, zero_add]
  have hle : (∑' k : ℕ, dist (g (k + N)) (g' (k + N)) / (2 : ℝ) ^ (k + N)) ≤
      ∑' k : ℕ, Metric.diam (univ : Set X) * ((1 / 2 : ℝ) ^ (k + N)) := by
    refine ((summable_ndsDist g g').comp_injective (add_left_injective N)).tsum_le_tsum
      (fun k ↦ ?_) hgeom
    rw [div_eq_mul_inv, one_div, inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [ContinuousMap.dist_le Metric.diam_nonneg]
    intro x
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  refine hle.trans_eq ?_
  have hsum : (∑' k : ℕ, Metric.diam (univ : Set X) * ((1 / 2 : ℝ) ^ (k + N))) =
      (Metric.diam (univ : Set X) * ((1 / 2 : ℝ) ^ N)) * ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) := by
    rw [← tsum_mul_left]
    congr 1; ext k; rw [pow_add]; ring
  rw [hsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num; ring

/-- On a compact metric space `X`, a sequence `u : ℕ → ℕ → C(X, X)` converges to `g` in the
product topology if and only if `ndsDist (u k) g → 0`. -/
theorem tendsto_iff_ndsDist_tendsto_zero {u : ℕ → ℕ → C(X, X)} {g : ℕ → C(X, X)} :
    Tendsto u atTop (𝓝 g) ↔ Tendsto (fun k : ℕ ↦ ndsDist (u k) g) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds, Metric.tendsto_nhds]
  refine ⟨fun hpi ε hε ↦ ?_, fun hdist n ↦ ?_⟩
  · have hdiam_pos : 0 < Metric.diam (univ : Set X) + 1 := by
      linarith [Metric.diam_nonneg (s := (univ : Set X))]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
      (div_pos (half_pos hε) (mul_pos hdiam_pos two_pos)) (by norm_num : (1 / 2 : ℝ) < 1)
    have hcoord : ∀ n ∈ Finset.range N, ∀ᶠ k in atTop, dist (u k n) (g n) < ε / (2 * (N + 1)) :=
      fun n _ ↦ Metric.tendsto_nhds.mp (hpi n) (ε / (2 * (N + 1))) (by positivity)
    filter_upwards [(eventually_all_finset (Finset.range N)).mpr hcoord] with k hk
    unfold ndsDist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    have hsplit := (summable_ndsDist (u k) g).sum_add_tsum_nat_add N
    rw [← hsplit]
    have hhead : ∑ i ∈ Finset.range N, dist (u k i) (g i) / (2 : ℝ) ^ i < ε / 2 := by
      calc ∑ i ∈ Finset.range N, dist (u k i) (g i) / (2 : ℝ) ^ i
          ≤ ∑ i ∈ Finset.range N, dist (u k i) (g i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact div_le_self dist_nonneg (one_le_pow₀ (by norm_num))
        _ ≤ ∑ _i ∈ Finset.range N, ε / (2 * ((N : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun i hi ↦ (hk i hi).le
        _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
            nlinarith
    have htail_geom : Summable fun m : ℕ ↦
        (Metric.diam (univ : Set X) + 1) * ((1 / 2 : ℝ) ^ (m + N)) := by
      have : (fun m : ℕ ↦ (Metric.diam (univ : Set X) + 1) * ((1 / 2 : ℝ) ^ (m + N))) =
          fun m : ℕ ↦ ((Metric.diam (univ : Set X) + 1) * ((1 / 2 : ℝ) ^ N)) *
            ((1 / 2 : ℝ) ^ m) := by
        ext m; rw [pow_add]; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htail : (∑' m : ℕ, dist (u k (m + N)) (g (m + N)) / (2 : ℝ) ^ (m + N)) < ε / 2 := by
      have hle : (∑' m : ℕ, dist (u k (m + N)) (g (m + N)) / (2 : ℝ) ^ (m + N)) ≤
          ∑' m : ℕ, (Metric.diam (univ : Set X) + 1) * ((1 / 2 : ℝ) ^ (m + N)) := by
        refine ((summable_ndsDist (u k) g).comp_injective (add_left_injective N)).tsum_le_tsum
          (fun m ↦ ?_) htail_geom
        rw [div_eq_mul_inv, one_div, inv_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [ContinuousMap.dist_le (by positivity)]
        intro x
        exact (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hsum : (∑' m : ℕ, (Metric.diam (univ : Set X) + 1) * ((1 / 2 : ℝ) ^ (m + N))) =
          (Metric.diam (univ : Set X) + 1) * 2 * ((1 / 2 : ℝ) ^ N) := by
        have h1 : (∑' m : ℕ, (Metric.diam (univ : Set X) + 1) * ((1 / 2 : ℝ) ^ (m + N))) =
            ((Metric.diam (univ : Set X) + 1) * ((1 / 2 : ℝ) ^ N)) *
              ∑' m : ℕ, ((1 / 2 : ℝ) ^ m) := by
          rw [← tsum_mul_left]; congr 1; ext m; rw [pow_add]; ring
        rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num; ring
      have hlt : (Metric.diam (univ : Set X) + 1) * 2 * ((1 / 2 : ℝ) ^ N) < ε / 2 := by
        rw [mul_comm _ ((1 / 2 : ℝ) ^ N), ← lt_div_iff₀ (mul_pos hdiam_pos two_pos)]
        exact hN
      exact hle.trans_lt (hsum ▸ hlt)
    linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hdist (ε / (2 : ℝ) ^ n) (by positivity)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ndsDist_nonneg _ _)] at hk
    have hterm : dist (u k n) (g n) / (2 : ℝ) ^ n ≤ ndsDist (u k) g :=
      (summable_ndsDist (u k) g).le_tsum n fun _ _ ↦ by positivity
    exact (div_lt_div_iff_of_pos_right (by positivity)).mp (hterm.trans_lt hk)

end NDSMetric

section NDSCont

variable {X : Type*} [TopologicalSpace X]

/-- Continuous-map trajectory `n ↦ ⟨ndsBlock f t (n + 1), _⟩ : ℕ → C(X, X)` induced by a family of
continuous self-maps `f : A → X → X`. -/
def ndsContTrajectory {A : Type*} {f : A → X → X} (hf : ∀ a, Continuous (f a))
    (t : ℕ → A) : ℕ → C(X, X) :=
  fun n ↦ ⟨ndsBlock f t (n + 1), continuous_ndsBlock hf t (n + 1)⟩

/-- Shifted family $\mathbf{F}^+_t \subseteq \mathbb{N} \to C(X, X)$ of continuous-map trajectories
along shifts of `t`. -/
def shiftedContFamily {A : Type*} {f : A → X → X} (hf : ∀ a, Continuous (f a))
    (t : ℕ → A) : Set (ℕ → C(X, X)) :=
  range fun i : ℕ ↦ ndsContTrajectory hf (shift i t)

/-- Over a discrete alphabet `A`, `ndsContTrajectory hf` is continuous from `ℕ → A` to `ℕ → C(X, X)`
with the product topology, since the `n`-th coordinate depends only on `t 0, …, t n`. -/
theorem continuous_ndsContTrajectory {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {f : A → X → X} (hf : ∀ a, Continuous (f a)) :
    Continuous (ndsContTrajectory hf : (ℕ → A) → ℕ → C(X, X)) := by
  refine continuous_pi fun n ↦ ?_
  let res : (ℕ → A) → (Fin (n + 1) → A) := fun t i ↦ t i.1
  let eval : (Fin (n + 1) → A) → C(X, X) := fun w ↦
    ⟨wordMap f (List.ofFn w), continuous_wordMap hf _⟩
  have heq : (fun t : ℕ → A ↦ ndsContTrajectory hf t n) = eval ∘ res := by
    ext t x
    change ndsBlock f t (n + 1) x = wordMap f (List.ofFn fun i : Fin (n + 1) ↦ t i.1) x
    rw [ndsBlock_eq_wordMap_prefixWord, prefixWord_def]
  rw [heq]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i ↦ continuous_apply i.1)

/-- **Proposition 2.1 (`\label{prop closure}`)**: for a compact discrete alphabet `A`, the
topological closure of the shifted family $\mathbf{F}^+_t$ in `ℕ → C(X, X)` equals the image of
the orbit closure $\overline{\mathcal{O}^+(t)}$ under `ndsContTrajectory hf`. -/
theorem closure_shiftedContFamily_eq [T2Space X] {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [CompactSpace A] {f : A → X → X} (hf : ∀ a, Continuous (f a))
    (t : ℕ → A) :
    closure (shiftedContFamily hf t) =
      ndsContTrajectory hf '' closure (range fun i : ℕ ↦ shift i t) := by
  have hcont : Continuous (ndsContTrajectory hf : (ℕ → A) → ℕ → C(X, X)) :=
    continuous_ndsContTrajectory hf
  have hcompact : IsCompact (closure (range fun i : ℕ ↦ shift i t)) :=
    isClosed_closure.isCompact
  have himg_closed : IsClosed (ndsContTrajectory hf '' closure (range fun i : ℕ ↦ shift i t)) :=
    (hcompact.image hcont).isClosed
  have hrange : shiftedContFamily hf t =
      ndsContTrajectory hf '' range (fun i : ℕ ↦ shift i t) := by
    ext g
    simp [shiftedContFamily]
  rw [hrange]
  exact Subset.antisymm (closure_minimal (image_mono subset_closure) himg_closed)
    (image_closure_subset_closure_image hcont)

/-- The skew-product phase space $\mathbf{S} = \{(\sigma, f_{\sigma_1,\infty}) : \sigma \in \Sigma\}
\subseteq \Sigma \times (\mathbb{N} \to C(X, X))$ of `\eqref{eq bf S}`. -/
def skewProductSet {A : Type*} [TopologicalSpace A] {f : A → X → X}
    (hf : ∀ a, Continuous (f a)) (S : Subshift A ℕ) : Set ((ℕ → A) × (ℕ → C(X, X))) :=
  {p | p.1 ∈ S ∧ p.2 = ndsContTrajectory hf p.1}

/-- The skew-product map $\mathbf{F}(\sigma, g) = (\tau(\sigma), f_{\tau(\sigma)_1,\infty})$ of
`\eqref{eq bf S}`. -/
def skewProductMap {A : Type*} {f : A → X → X} (hf : ∀ a, Continuous (f a))
    (p : (ℕ → A) × (ℕ → C(X, X))) : (ℕ → A) × (ℕ → C(X, X)) :=
  (shift 1 p.1, ndsContTrajectory hf (shift 1 p.1))

/-- The skew-product map `skewProductMap hf` leaves `skewProductSet hf S` invariant. -/
theorem mapsTo_skewProductMap {A : Type*} [TopologicalSpace A] {f : A → X → X}
    (hf : ∀ a, Continuous (f a)) (S : Subshift A ℕ) :
    MapsTo (skewProductMap hf) (skewProductSet hf S) (skewProductSet hf S) := by
  rintro ⟨σ, g⟩ ⟨hσ, _⟩
  exact ⟨S.mapsTo 1 hσ, rfl⟩

/-- The skew-product space `skewProductSet hf S` is compact whenever `A` is compact discrete. -/
theorem isCompact_skewProductSet {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [CompactSpace A] {f : A → X → X} (hf : ∀ a, Continuous (f a)) (S : Subshift A ℕ) :
    IsCompact (skewProductSet hf S) := by
  have heq : skewProductSet hf S =
      (fun σ : ℕ → A ↦ (σ, ndsContTrajectory hf σ)) '' (S : Set (ℕ → A)) := by
    ext ⟨σ, g⟩
    simp only [skewProductSet, mem_ofPred_eq, mem_image, SetLike.mem_coe, Prod.mk.injEq]
    exact ⟨fun ⟨hσ, hg⟩ ↦ ⟨σ, hσ, rfl, hg.symm⟩, fun ⟨σ', hσ', h1, h2⟩ ↦ ⟨h1 ▸ hσ', h1 ▸ h2.symm⟩⟩
  rw [heq]
  exact S.isClosed.isCompact.image (continuous_id.prodMk (continuous_ndsContTrajectory hf))

/-- The skew-product map `skewProductMap hf` is continuous when `A` is discrete. -/
theorem continuous_skewProductMap {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {f : A → X → X} (hf : ∀ a, Continuous (f a)) :
    Continuous (skewProductMap hf) := by
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_shift 1).comp continuous_fst
  · exact (continuous_ndsContTrajectory hf).comp ((continuous_shift 1).comp continuous_fst)

end NDSCont

/-! ### 3. Generalized iterated function systems and symbolic dynamics -/

section GeneralizedIFSAndSymbolic

/-- A **generalized iterated function system** $\mathfrak{I} = (X, \mathcal{F}, \Sigma)$
(`\eqref{eq IFS}`), consisting of a space `X`, an indexed family of continuous self-maps
`maps : A → X → X`, and a one-sided subshift `subshift : Subshift A ℕ`. -/
structure GeneralizedIFS (X A : Type*) [TopologicalSpace X] [TopologicalSpace A] where
  /-- The generating family of self-maps on `X`. -/
  maps : A → X → X
  /-- Every generating self-map is continuous. -/
  continuous_maps : ∀ a : A, Continuous (maps a)
  /-- The driving one-sided subshift restricting allowed compositions. -/
  subshift : Subshift A ℕ

namespace GeneralizedIFS

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- A generalized IFS is **surjective** if every generating map `I.maps a` is surjective. -/
def IsSurjective (I : GeneralizedIFS X A) : Prop :=
  ∀ a : A, Surjective (I.maps a)

/-- A generalized IFS is **injective** if every generating map `I.maps a` is injective. -/
def IsInjective (I : GeneralizedIFS X A) : Prop :=
  ∀ a : A, Injective (I.maps a)

/-- The forward IFS orbit $\mathcal{O}^+_{\mathfrak{I}}(x) = \{f_u(x) : u \in \mathcal{L}(\Sigma)\}$
of a point `x : X`. -/
def forwardOrbit (I : GeneralizedIFS X A) (x : X) : Set X :=
  {y : X | ∃ u ∈ prefixLanguage (I.subshift : Set (ℕ → A)), wordMap I.maps u x = y}

/-- The trajectory `n ↦ f_{\sigma_0 \cdots \sigma_{n-1}}(x)` of `x : X` along `σ : ℕ → A`. -/
def trajectory (I : GeneralizedIFS X A) (σ : ℕ → A) (x : X) : ℕ → X :=
  fun n ↦ ndsBlock I.maps σ n x

/-- Sliding-block factor relation (`\label{def factor}`, Definition 4.5): `I'` is a factor of `I`
with anticipation `n : ℕ` via a continuous surjection `φ : X → Y` and a subshift factor map
`ψ : I.subshift → I'.subshift` induced by a block map `Ψ : List A → B` of window length `n + 1`
such that `φ (ndsBlock I.maps σ.1 (n + 1) x) = I'.maps ((ψ σ).1 0) (φ x)`. -/
def IsFactorOf {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (I' : GeneralizedIFS Y B) (I : GeneralizedIFS X A) (n : ℕ) : Prop :=
  ∃ (φ : X → Y) (ψ : I.subshift → I'.subshift) (Ψ : List A → B),
    Continuous φ ∧ Surjective φ ∧ I.subshift.IsFactorMap I'.subshift ψ ∧
    (∀ (σ : I.subshift) (i : ℕ), (ψ σ).1 i = Ψ (prefixWord (shift i σ.1) (n + 1))) ∧
    ∀ (σ : I.subshift) (x : X),
      φ (ndsBlock I.maps σ.1 (n + 1) x) = I'.maps ((ψ σ).1 0) (φ x)

end GeneralizedIFS

/-- A finite word `u : List A` **occurs infinitely often** in `σ : ℕ → A`. -/
def OccursInfinitelyOften {A : Type*} (u : List A) (σ : ℕ → A) : Prop :=
  ∀ M : ℕ, ∃ k ≥ M, prefixWord (shift k σ) u.length = u

/-- A point `t : ℕ → A` is **transitive** in a one-sided subshift `S : Subshift A ℕ` if `t ∈ S`
and every admissible word `u ∈ prefixLanguage (S : Set (ℕ → A))` occurs infinitely often in `t`. -/
def IsTransitivePt {A : Type*} [TopologicalSpace A] (S : Subshift A ℕ) (t : ℕ → A) : Prop :=
  t ∈ S ∧ ∀ u ∈ prefixLanguage (S : Set (ℕ → A)), OccursInfinitelyOften u t

/-- If `t` is transitive in `S` over a topological alphabet `A`, then the orbit closure
`closure (range fun i ↦ shift i t)` equals `(S : Set (ℕ → A))`. -/
theorem closure_range_shift_eq_of_isTransitivePt {A : Type*} [TopologicalSpace A]
    {S : Subshift A ℕ} {t : ℕ → A} (ht : IsTransitivePt S t) :
    closure (range fun i : ℕ ↦ shift i t) = (S : Set (ℕ → A)) := by
  refine Subset.antisymm (closure_minimal ?_ S.isClosed) fun σ hσ ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact S.mapsTo i ht.1
  · rw [mem_closure_iff]
    intro U hU hσU
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, u_set, hu_open, hsub⟩ := hU σ hσU
    let N : ℕ := I.sup id + 1
    have hadm : prefixWord σ N ∈ prefixLanguage (S : Set (ℕ → A)) :=
      ⟨σ, hσ, by simp⟩
    obtain ⟨k, _, hk⟩ := ht.2 (prefixWord σ N) hadm 0
    refine ⟨shift k t, ?_, ⟨k, rfl⟩⟩
    apply hsub
    intro i hi
    have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have heq : shift k t i = σ i := by
      have hget := (prefixWord_eq_iff.mp hk).2 i (by simpa [N] using hiN)
      simpa using hget
    rw [heq]
    exact (hu_open i hi).2

/-- A one-sided subshift `S : Subshift A ℕ` is **irreducible** if for every ordered pair of
admissible words `u, v ∈ prefixLanguage (S : Set (ℕ → A))`, there exists `w : List A` with
`u ++ w ++ v ∈ prefixLanguage (S : Set (ℕ → A))`. -/
def IsIrreducibleSubshift {A : Type*} [TopologicalSpace A] (S : Subshift A ℕ) : Prop :=
  ∀ u ∈ prefixLanguage (S : Set (ℕ → A)), ∀ v ∈ prefixLanguage (S : Set (ℕ → A)),
    ∃ w : List A, u ++ w ++ v ∈ prefixLanguage (S : Set (ℕ → A))

/-- A word `w : List A` is **synchronizing** for `S : Subshift A ℕ` if `w ∈ prefixLanguage S` and
`u ++ w, w ++ v ∈ prefixLanguage S` implies `u ++ w ++ v ∈ prefixLanguage S`. -/
def IsSynchronizingWord {A : Type*} [TopologicalSpace A] (S : Subshift A ℕ) (w : List A) : Prop :=
  w ∈ prefixLanguage (S : Set (ℕ → A)) ∧
    ∀ u v : List A,
      u ++ w ∈ prefixLanguage (S : Set (ℕ → A)) →
      w ++ v ∈ prefixLanguage (S : Set (ℕ → A)) →
      u ++ w ++ v ∈ prefixLanguage (S : Set (ℕ → A))

/-- A one-sided subshift `S : Subshift A ℕ` is **synchronized** if it is irreducible and admits a
synchronizing word. -/
def IsSynchronizedSubshift {A : Type*} [TopologicalSpace A] (S : Subshift A ℕ) : Prop :=
  IsIrreducibleSubshift S ∧ ∃ w : List A, IsSynchronizingWord S w

/-- The periodic sequence `u^∞ : ℕ → A` obtained by repeating a non-empty word `u : List A`. -/
def periodicSeq {A : Type*} (u : List A) (hu : 0 < u.length) : ℕ → A :=
  fun n ↦ u[n % u.length]'(Nat.mod_lt n hu)

/-- Evaluation of `periodicSeq u hu` at `n`. -/
@[simp, grind =]
theorem periodicSeq_apply {A : Type*} (u : List A) (hu : 0 < u.length) (n : ℕ) :
    periodicSeq u hu n = u[n % u.length]'(Nat.mod_lt n hu) := rfl

/-- Shifting `periodicSeq u hu` by a multiple of `u.length` leaves it unchanged. -/
theorem shift_mul_periodicSeq {A : Type*} (u : List A) (hu : 0 < u.length) (l : ℕ) :
    shift (l * u.length) (periodicSeq u hu) = periodicSeq u hu := by
  ext n
  simp [periodicSeq]

/-- The length-`u.length` prefix of `periodicSeq u hu` equals `u`. -/
@[simp]
theorem prefixWord_periodicSeq {A : Type*} (u : List A) (hu : 0 < u.length) :
    prefixWord (periodicSeq u hu) u.length = u := by
  refine prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩
  simp [periodicSeq, Nat.mod_eq_of_lt hi]

end GeneralizedIFSAndSymbolic

/-! ### 4. Dynamical properties along an orbit -/

section DynamicalProperties

variable {X A : Type*}

/-- **Definition 3.1(1) (`\label{def peridic}`)**: `x : X` is **periodic of period `p`**
(`0 < p`) along `σ : ℕ → A` if `ndsBlock f σ (l * p) x = x` for all `l ≥ 1`. -/
def IsPeriodicAlong (f : A → X → X) (σ : ℕ → A) (p : ℕ) (x : X) : Prop :=
  0 < p ∧ ∀ l : ℕ, 0 < l → ndsBlock f σ (l * p) x = x

/-- **Definition 3.1(2) (`\label{def peridic}`)**: `x : X` is **weakly periodic** along `σ : ℕ → A`
if there are infinitely many `i > 0` such that `ndsBlock f σ i x = x`. -/
def IsWeaklyPeriodicAlong (f : A → X → X) (σ : ℕ → A) (x : X) : Prop :=
  {i : ℕ | 0 < i ∧ ndsBlock f σ i x = x}.Infinite

/-- **Definition 4.1(1) (`\label{def orbitdefn}`)**: `x : X` is **regularly periodic** of period
`p` (`0 < p`) along `σ : ℕ → A` if `ndsBlock f σ i x = ndsBlock f σ (i + p) x` for all `i : ℕ`. -/
def IsRegularlyPeriodicAlong (f : A → X → X) (σ : ℕ → A) (p : ℕ) (x : X) : Prop :=
  0 < p ∧ ∀ i : ℕ, ndsBlock f σ i x = ndsBlock f σ (i + p) x

/-- **Definition 4.1(2) (`\label{def orbitdefn}`)**: `x : X` is **orbitally periodic** of period
`p` (`0 < p`) along `σ : ℕ → A` if `σ = periodicSeq u hu` for some word `u` of length `p` and
`x` is regularly periodic of period `p` along `σ`. -/
def IsOrbitallyPeriodicAlong (f : A → X → X) (σ : ℕ → A) (p : ℕ) (x : X) : Prop :=
  ∃ (u : List A) (hu : 0 < u.length),
    u.length = p ∧ σ = periodicSeq u hu ∧ IsRegularlyPeriodicAlong f σ p x

/-- Eventual weak periodicity (Section 4): `x : X` is **eventually weakly periodic** along
`σ : ℕ → A` if `ndsBlock f σ i x` is weakly periodic along `shift i σ` for some `i : ℕ`. -/
def IsEventuallyWeaklyPeriodicAlong (f : A → X → X) (σ : ℕ → A) (x : X) : Prop :=
  ∃ i : ℕ, IsWeaklyPeriodicAlong f (shift i σ) (ndsBlock f σ i x)

/-- **Definition 3.3(1) (`\label{defn along an orbit}`)**: `f` is **mixing** along `σ : ℕ → A` if
for all nonempty open sets `U, V ⊆ X`, there exists `N : ℕ` such that for all `n ≥ N`,
`(ndsBlock f σ n '' U) ∩ V` is nonempty. -/
def IsMixingAlong [TopologicalSpace X] (f : A → X → X) (σ : ℕ → A) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ N : ℕ, ∀ n ≥ N, ((ndsBlock f σ n '' U) ∩ V).Nonempty

/-- **Definition 3.3(2) (`\label{defn along an orbit}`)**: `f` is **exact** along `σ : ℕ → A` if
for every nonempty open set `U ⊆ X`, there exists `N : ℕ` such that for all `n ≥ N`,
`ndsBlock f σ n '' U = Set.univ`. -/
def IsExactAlong [TopologicalSpace X] (f : A → X → X) (σ : ℕ → A) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ N : ℕ, ∀ n ≥ N, ndsBlock f σ n '' U = univ

/-- Topological transitivity along `σ : ℕ → A`: for all nonempty open sets `U, V ⊆ X`, there
exists `n ≥ 1` such that `(ndsBlock f σ n '' U) ∩ V` is nonempty. -/
def IsTopologicallyTransitiveAlong [TopologicalSpace X] (f : A → X → X) (σ : ℕ → A) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, 0 < n ∧ ((ndsBlock f σ n '' U) ∩ V).Nonempty

/-- **Corollary 3.7**: Devaney chaos along `σ : ℕ → A`, consisting of dense periodic points along
`σ` and topological transitivity along `σ`. -/
def HasDevaneyChaosAlong [TopologicalSpace X] (f : A → X → X) (σ : ℕ → A) : Prop :=
  Dense {x : X | ∃ p : ℕ, IsPeriodicAlong f σ p x} ∧ IsTopologicallyTransitiveAlong f σ

section MetricProperties

variable [PseudoMetricSpace X]

/-- **Definition 3.2(1) (`\label{defn Spi}`)**: **specification property (SP)** along `σ : ℕ → A`.
Given `ε > 0`, there exists `N : ℕ` such that for any `s ≥ 2`, points `x_seq : Fin s → X`, and
indices `0 = j 0 ≤ k 0 < j 1 ≤ k 1 < ⋯ < j (s - 1) ≤ k (s - 1)` with `j (m + 1) - k m ≥ N`,
there exists `x : X` shadowing `x_seq m` on `[j m, k m]` within `ε`. -/
def HasSpecificationAlong (f : A → X → X) (σ : ℕ → A) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ (s : ℕ) (hs : 2 ≤ s) (x_seq : Fin s → X) (j k : Fin s → ℕ),
    j ⟨0, by omega⟩ = 0 →
    (∀ m : Fin s, j m ≤ k m) →
    (∀ (m : ℕ) (hm : m + 1 < s),
      k ⟨m, by omega⟩ < j ⟨m + 1, hm⟩ ∧ N ≤ j ⟨m + 1, hm⟩ - k ⟨m, by omega⟩) →
    ∃ x : X, dist x (x_seq ⟨0, by omega⟩) < ε ∧
      ∀ (m : Fin s) (i : ℕ), j m ≤ i → i ≤ k m →
        dist (ndsBlock f σ i x) (ndsBlock f σ i (x_seq m)) < ε

/-- **Definition 3.2(2) (`\label{defn Spi}`)**: **strong specification property (SSP)** along
`σ : ℕ → A`, strengthening `HasSpecificationAlong` by requiring the tracing point `x` to be
periodic along `σ`. -/
def HasStrongSpecificationAlong (f : A → X → X) (σ : ℕ → A) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ (s : ℕ) (hs : 2 ≤ s) (x_seq : Fin s → X) (j k : Fin s → ℕ),
    j ⟨0, by omega⟩ = 0 →
    (∀ m : Fin s, j m ≤ k m) →
    (∀ (m : ℕ) (hm : m + 1 < s),
      k ⟨m, by omega⟩ < j ⟨m + 1, hm⟩ ∧ N ≤ j ⟨m + 1, hm⟩ - k ⟨m, by omega⟩) →
    ∃ x : X, (∃ p : ℕ, IsPeriodicAlong f σ p x) ∧
      dist x (x_seq ⟨0, by omega⟩) < ε ∧
      ∀ (m : Fin s) (i : ℕ), j m ≤ i → i ≤ k m →
        dist (ndsBlock f σ i x) (ndsBlock f σ i (x_seq m)) < ε

/-- **Repaired Definition 3.2(3) (Vasisht–Das non-autonomous LWS)**: **local weak specification
property (LWS)** along `σ : ℕ → A` using the time-shifted block actions
`ndsBlock f (shift (k * n) σ)` on each block `[k * n, (k + 1) * n)`. -/
def HasLWSAlong (f : A → X → X) (σ : ℕ → A) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∃ δ > 0,
    ∀ (s : ℕ) (hs : 1 ≤ s) (x_seq : Fin s → X) (n : ℕ), N ≤ n →
      (∀ (k : ℕ) (hk : k + 1 < s),
        dist (ndsBlock f (shift (k * n) σ) n (x_seq ⟨k, by omega⟩)) (x_seq ⟨k + 1, hk⟩) < δ) →
      ∃ x : X, dist x (x_seq ⟨0, by omega⟩) < ε ∧
        ∀ (k : ℕ) (hk : k < s) (j : ℕ), k * n ≤ j → j < (k + 1) * n →
          dist (ndsBlock f σ j x)
            (ndsBlock f (shift (k * n) σ) (j - k * n) (x_seq ⟨k, hk⟩)) < ε

/-- **Literal Definition 3.2(3) (`\label{defn local Spi}`)**: the unshifted formula printed in
`main.tex`, kept explicitly to refute the equivalence between literal unshifted LWS and shadowing
(Vasisht–Das Theorem 4.1, cited before Corollary 3.11) in `ErrataCounterexamples.lean`. -/
def HasLiteralLWSAlong (f : A → X → X) (σ : ℕ → A) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∃ δ > 0,
    ∀ (s : ℕ) (hs : 1 ≤ s) (x_seq : Fin s → X) (n : ℕ), N ≤ n →
      (∀ (k : ℕ) (hk : k + 1 < s),
        dist (ndsBlock f σ n (x_seq ⟨k, by omega⟩)) (x_seq ⟨k + 1, hk⟩) < δ) →
      ∃ x : X, dist x (x_seq ⟨0, by omega⟩) < ε ∧
        ∀ (k : ℕ) (hk : k < s) (j : ℕ), k * n ≤ j → j < (k + 1) * n →
          dist (ndsBlock f σ j x) (ndsBlock f σ (j - k * n) (x_seq ⟨k, hk⟩)) < ε

/-- **Definition 3.8**: a sequence `x : ℕ → X` is a **`δ`-pseudo-orbit along `σ : ℕ → A`** if
`dist (f (σ i) (x i)) (x (i + 1)) < δ` for all `i : ℕ`. -/
def IsPseudoOrbitAlong (f : A → X → X) (σ : ℕ → A) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∀ i : ℕ, dist (f (σ i) (x i)) (x (i + 1)) < δ

/-- **Definition 3.8**: `f` has the **shadowing property along `σ : ℕ → A`** if for every `ε > 0`
there exists `δ > 0` such that every `δ`-pseudo-orbit along `σ` is `ε`-shadowed by a true orbit
`i ↦ ndsBlock f σ i y`. -/
def HasShadowingAlong (f : A → X → X) (σ : ℕ → A) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsPseudoOrbitAlong f σ δ x →
    ∃ y : X, ∀ i : ℕ, dist (ndsBlock f σ i y) (x i) < ε

/-- Global specification property for a generalized IFS (Definition 3.2): SP holds along all
`σ ∈ I.subshift`. -/
def GeneralizedIFS.HasSpecification [TopologicalSpace A] (I : GeneralizedIFS X A) : Prop :=
  ∀ σ ∈ I.subshift, HasSpecificationAlong I.maps σ

/-- Global strong specification property for a generalized IFS (Definition 3.2): SSP holds along
all `σ ∈ I.subshift`. -/
def GeneralizedIFS.HasStrongSpecification [TopologicalSpace A] (I : GeneralizedIFS X A) : Prop :=
  ∀ σ ∈ I.subshift, HasStrongSpecificationAlong I.maps σ

/-- Global local weak specification property for a generalized IFS (Definition 3.2): LWS holds
along all `σ ∈ I.subshift`. -/
def GeneralizedIFS.HasLWS [TopologicalSpace A] (I : GeneralizedIFS X A) : Prop :=
  ∀ σ ∈ I.subshift, HasLWSAlong I.maps σ

/-- Global shadowing property for a generalized IFS: shadowing holds along all `σ ∈ I.subshift`. -/
def GeneralizedIFS.HasShadowing [TopologicalSpace A] (I : GeneralizedIFS X A) : Prop :=
  ∀ σ ∈ I.subshift, HasShadowingAlong I.maps σ

/-- The four orbitwise properties $\Gamma = \{\mathrm{SP}, \mathrm{SSP}, \mathrm{LWS},
\mathrm{shadowing}\}$ of `\eqref{eq Gamma}`. -/
inductive IFSProperty : Type
  | specification
  | strongSpecification
  | localWeakSpecification
  | shadowing
  deriving DecidableEq, Repr

/-- Predicate testing whether `f` satisfies property `γ ∈ Γ` along `σ : ℕ → A`. -/
def HasIFSPropertyAlong (f : A → X → X) (σ : ℕ → A) : IFSProperty → Prop
  | .specification => HasSpecificationAlong f σ
  | .strongSpecification => HasStrongSpecificationAlong f σ
  | .localWeakSpecification => HasLWSAlong f σ
  | .shadowing => HasShadowingAlong f σ

/-- The locus $S_\gamma(\mathfrak{I}) = \{\sigma \in \Sigma : \mathfrak{I}\text{ has }\gamma
\text{ along }\sigma\}$ of Section 3 (`\label{prop all3}`). -/
def GeneralizedIFS.propertyLocus [TopologicalSpace A] (I : GeneralizedIFS X A)
    (γ : IFSProperty) : Set I.subshift :=
  {σ : I.subshift | HasIFSPropertyAlong I.maps σ.1 γ}

end MetricProperties

end DynamicalProperties

end Papers.arxiv_2206_10511
