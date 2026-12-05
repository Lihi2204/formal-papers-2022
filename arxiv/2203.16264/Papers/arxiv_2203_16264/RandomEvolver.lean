module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16264.RandomChunk
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Evolver Analysis at Speedup `c = 2`

This module formalizes Subsection 5.1 (`lem:const`, `thm:fin1`, and the intra-iteration remark at
`main.tex:347-348`) of Aditya Acharya and David M. Mount, *Optimally Tracking Labels on an Evolving
Tree* (`arXiv:2203.16264`).

## Main results

* `random_evolver_nonincreasing_steps`: Lemma `lem:const` (`main.tex:283-320`), showing that for
  `c = 2` and bounded degree `k`, at least an `ε`-fraction of evolver steps in iteration `j` do not
  increase `overallDist` with probability `≥ 1 - exp (-α * n)`.
* `random_evolver_steady_state_and_iterLen`: simultaneous high-probability steady-state bound on
  both `D_j ≤ C * n` and `Δt_j ≤ C_len * n` for `j > z n`.
* `random_evolver_steady_state_dist`: Theorem `thm:fin1` (`main.tex:326-343`), showing that for
  `c = 2` and bounded degree `k`, there exists `z : ℕ → ℕ` (`O(log n)`) such that for all `j > z n`,
  `D_j ≤ C * n` with probability `≥ 1 - exp (-α * n)`.
* `random_evolver_intra_iteration_dist`: Remark (`main.tex:347-348`), bounding `overallDist`
  throughout the entire `j`-th iteration for `j > z n`.
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph
open scoped NNReal

section ElementaryHelpers

/-- Elementary exponential-vs-polynomial decay bound: for any `C ≥ 0` and `α > 0`, there exists `N`
such that `C * n ^ 2 * exp (-α * n) ≤ 1` for all `n ≥ N`. -/
private theorem exists_nat_mul_sq_exp_le_one {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ 2 * Real.exp (-α * (n : ℝ)) ≤ 1 := by
  refine ⟨Nat.ceil (6 * C / α ^ 3) + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  have hαn : 0 ≤ α * (n : ℝ) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hαn 4
  have hterm : (α * (n : ℝ)) ^ 3 / 6 ≤ Real.exp (α * (n : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hfact3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfact3] at hsum
    have h0 : 0 ≤ 1 + α * (n : ℝ) + (α * (n : ℝ)) ^ 2 / 2 := by positivity
    linarith
  have hneg : Real.exp (-α * (n : ℝ)) = (Real.exp (α * (n : ℝ)))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hneg]
  have hexp_pos : 0 < Real.exp (α * (n : ℝ)) := Real.exp_pos _
  have hpoly_pos : 0 < (α * (n : ℝ)) ^ 3 / 6 := by positivity
  have hinv : (Real.exp (α * (n : ℝ)))⁻¹ ≤ 6 / (α * (n : ℝ)) ^ 3 := by
    rw [inv_le_iff_one_le_mul₀ hexp_pos]
    have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ 6 / (α * (n : ℝ)) ^ 3)
    have hcancel : 6 / (α * (n : ℝ)) ^ 3 * ((α * (n : ℝ)) ^ 3 / 6) = 1 := by
      field_simp [hα.ne', hn_pos.ne']
    linarith
  have hceil : 6 * C / α ^ 3 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (6 * C / α ^ 3) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    exact (Nat.le_ceil _).trans h1
  calc
    C * (n : ℝ) ^ 2 * (Real.exp (α * (n : ℝ)))⁻¹
        ≤ C * (n : ℝ) ^ 2 * (6 / (α * (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (6 * C / α ^ 3) / (n : ℝ) := by field_simp [hα.ne', hn_pos.ne']
    _ ≤ (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hceil hn_pos.le
    _ = 1 := div_self hn_pos.ne'

/-- Elementary lower bound on the Poisson `≥ 2` tail:
for `r ≥ 0`, `(r ^ 2 / 2) * exp (-r) ≤ 1 - exp (-r) - r * exp (-r)`. -/
private theorem sq_div_two_mul_exp_neg_le {r : ℝ} (hr : 0 ≤ r) :
    (r ^ 2 / 2) * Real.exp (-r) ≤ 1 - Real.exp (-r) - r * Real.exp (-r) := by
  have hsum := Real.sum_le_exp_of_nonneg hr 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-r)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

/-- Summing a nonnegative function over `K` disjoint chunks inside `[a, b)` is at most its sum
over `[a, b)`. -/
private theorem sum_Ico_chunks_le (f : ℕ → ℕ) {a b step K : ℕ} (hK : a + K * step ≤ b) :
    ∑ q ∈ Finset.range K, ∑ t ∈ Finset.Ico (a + q * step) (a + (q + 1) * step), f t ≤
      ∑ t ∈ Finset.Ico a b, f t := by
  have heq :
      ∑ q ∈ Finset.range K, ∑ t ∈ Finset.Ico (a + q * step) (a + (q + 1) * step), f t =
        ∑ t ∈ Finset.Ico a (a + K * step), f t := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih (by rw [Nat.succ_mul] at hK; omega)]
      exact Finset.sum_Ico_consecutive f (Nat.le_add_right a _) (by
        rw [Nat.succ_mul]; omega)
  rw [heq]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hK)

/-- If a finite tree has at least `2` vertices and max degree `≤ k`, then `1 ≤ k`. -/
private theorem one_le_degree_bound {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) {k : ℕ} (hdeg : ∀ v : V, T.degree v ≤ k) :
    1 ≤ k := by
  obtain ⟨⟨e, he⟩⟩ := nonempty_edgeSet_of_two_le_card hT hn
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : T.Adj u v := (mem_edgeSet (G := T)).mp he
    have hmem : v ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset T u v).mpr hadj
    have hpos : 0 < T.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, hmem⟩
    have := hdeg u
    omega

/-- Monotonicity of `toOuterMeasure` for `uniformOfFintype` on predicates. -/
theorem toOuterMeasure_uniformOfFintype_mono {α : Type*} [Fintype α] [Nonempty α]
    {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {x | P x}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {x | Q x}).toReal := by
  classical
  simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩)

/-- Binary union bound for `uniformOfFintype`. -/
theorem toOuterMeasure_uniformOfFintype_or_le {α : Type*} [Fintype α] [Nonempty α]
    (P Q : α → Prop) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {x | P x ∨ Q x}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {x | P x}).toReal +
        ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {x | Q x}).toReal := by
  classical
  simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun x : α ↦ P x ∨ Q x) ⊆
      (Finset.univ.filter fun x : α ↦ P x) ∪ (Finset.univ.filter fun x : α ↦ Q x) := by
    intro x hx
    rw [Finset.mem_union]
    rcases (Finset.mem_filter.mp hx).2 with hp | hq
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end ElementaryHelpers

section LemmaConst

/-- Universal positive constant `c₁(k)` for the expected fraction of good isolated double-swapped
edges in a chunk of size `m = ⌊n / (20 k)⌋` on a max-degree-`k` tree. -/
private noncomputable def chunkRateConst (k : ℕ) : ℝ :=
  1 / (6400 * (k : ℝ) ^ 2 * Real.exp 1 * ((2 * (k : ℝ) + 1) ^ 2))

private theorem chunkRateConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < chunkRateConst k := by
  unfold chunkRateConst
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

/-- Single-chunk tail bound inside iteration `j` at speedup `c = 2`:
for any chunk index `q < K_max = (2 * n ^ 2) / (2 * m)`, the probability that chunk `q` starting
at `iterTime j + q * (2 * m)` has at most `(chunkRateConst k / 2) * n` non-increasing evolver swaps
is at most `exp (-(chunkRateConst k / 8) * n) * exp 1 * √m`. -/
private theorem single_chunk_nonincreasing_tail {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] [Fintype L] {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj]
    [Fintype T.edgeSet] [Nonempty T.edgeSet] {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    (hcard : Fintype.card V = n) (hn40 : 40 * k ≤ n) (hdeg : ∀ v : V, T.degree v ≤ k)
    (enum : Fin n ≃ L) (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0)
    (e₀ : T.edgeSet) (j M q : ℕ) (hM : (j + 1) * n ^ 2 ≤ M)
    (hq : q < (2 * n ^ 2) / (2 * (n / (20 * k)))) :
    let m := n / (20 * k)
    let sw : (Fin M → T.edgeSet) → ℕ → T.edgeSet := fun f ↦ extendSwaps e₀ f
    let s : (Fin M → T.edgeSet) → ℕ := fun f ↦
      iterTime hT (AdversarialEvolver.ofSeq (sw f)) (le_refl 2) st₀ hinit j + q * (2 * m)
    ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
        {f | ((m - ∑ t ∈ Finset.Ico (s f) (s f + 2 * m),
            countIncreasingSwaps (AdversarialEvolver.ofSeq (sw f)) (evolverSteps 2 t)
              (evolverSteps 2 (t + 1) - evolverSteps 2 t)
              (algStep hT (trackingAlg T hn enum)
                (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f)) 2 st₀
                  t)) : ℕ) : ℝ) ≤
          (chunkRateConst k * (n : ℝ)) / 2}).toReal ≤
      Real.exp (-(chunkRateConst k * (n : ℝ)) / 8) * Real.exp 1 * Real.sqrt m := by
  classical
  intro m sw s
  have hm_ge2 : 2 ≤ m := by
    dsimp [m]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 20 * k)).mpr (by omega)
  have hm_pos : 1 ≤ m := by omega
  let τ : (Fin M → T.edgeSet) → ℕ := fun f ↦ s f / 2
  let Bad : (Fin M → T.edgeSet) → Prop := fun f ↦
    ((m - ∑ t ∈ Finset.Ico (s f) (s f + 2 * m),
      countIncreasingSwaps (AdversarialEvolver.ofSeq (sw f)) (evolverSteps 2 t)
        (evolverSteps 2 (t + 1) - evolverSteps 2 t)
        (algStep hT (trackingAlg T hn enum)
          (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f)) 2 st₀ t)) : ℕ) :
      ℝ) ≤ (chunkRateConst k * (n : ℝ)) / 2
  -- Deterministic upper bound `τ f + m ≤ M`.
  have hbound : ∀ f : Fin M → T.edgeSet, τ f + m ≤ M := by
    intro f
    have hit_le : iterTime hT (AdversarialEvolver.ofSeq (sw f)) (le_refl 2) st₀ hinit j ≤
        j * (2 * n ^ 2) := by
      have h1 := iterTime_le_mul hT (AdversarialEvolver.ofSeq (sw f)) (le_refl 2) st₀ hinit j
      rw [hcard] at h1
      have h2 : n * (2 * (n - 1) + 1) ≤ 2 * n ^ 2 := by
        have : 2 * (n - 1) + 1 ≤ 2 * n := by omega
        calc
          n * (2 * (n - 1) + 1) ≤ n * (2 * n) := Nat.mul_le_mul_left n this
          _ = 2 * n ^ 2 := by ring
      exact h1.trans (Nat.mul_le_mul_left j h2)
    have hq_le : (q + 1) * (2 * m) ≤ 2 * n ^ 2 := by
      have hq1 : q + 1 ≤ (2 * n ^ 2) / (2 * m) := Nat.succ_le_of_lt hq
      exact (Nat.mul_le_mul_right (2 * m) hq1).trans (Nat.div_mul_le_self _ _)
    have hs_le : s f + 2 * m ≤ (j + 1) * (2 * n ^ 2) := by
      dsimp only [s]
      have h1 : (j + 1) * (2 * n ^ 2) = j * (2 * n ^ 2) + 2 * n ^ 2 := by ring
      have h2 : q * (2 * m) + 2 * m = (q + 1) * (2 * m) := by ring
      omega
    have hdiv : (s f + 2 * m) / 2 ≤ (j + 1) * n ^ 2 := by
      have : (j + 1) * (2 * n ^ 2) = 2 * ((j + 1) * n ^ 2) := by ring
      omega
    dsimp only [τ]
    omega
  -- Stopping-time prefix property for `s` and `τ`.
  have hs_stop : ∀ f g : Fin M → T.edgeSet,
      (∀ i : Fin M, i.val < τ f → f i = g i) → s f = s g := by
    intro f g hpre
    have hτM := hbound f
    have hit_eq :
        iterTime hT (AdversarialEvolver.ofSeq (sw f)) (le_refl 2) st₀ hinit j =
          iterTime hT (AdversarialEvolver.ofSeq (sw g)) (le_refl 2) st₀ hinit j := by
      rw [iterTime_eq_phaseTime, iterTime_eq_phaseTime]
      refine phaseTime_ofSeq_eq_of_prefix hT (le_refl 2) st₀ hinit (fun r hr ↦ ?_)
      rw [evolverSteps_two, ← iterTime_eq_phaseTime] at hr
      have hrτ : r < τ f := by dsimp only [τ, s]; omega
      have hrM : r < M := by omega
      simp only [sw, extendSwaps_of_lt _ _ hrM]
      exact hpre ⟨r, hrM⟩ hrτ
    simp only [s, hit_eq]
  have hstop : ∀ f g : Fin M → T.edgeSet,
      (∀ i : Fin M, i.val < τ f → f i = g i) → τ f = τ g := fun f g hpre ↦ by
    dsimp only [τ]; rw [hs_stop f g hpre]
  -- Locality of `Bad` to swap coordinates `< τ f + m`.
  have hlocal : ∀ f g : Fin M → T.edgeSet,
      (∀ i : Fin M, i.val < τ f + m → f i = g i) → (Bad f ↔ Bad g) := by
    intro f g hpre
    have hτM := hbound f
    have hseq : s f = s g := hs_stop f g (fun i hi ↦ hpre i (by omega))
    have hrun : ∀ t ≤ s f + 2 * m,
        runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f)) 2 st₀ t =
          runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw g)) 2 st₀ t := by
      intro t ht
      refine runExec_ofSeq_eq_of_prefix hT _ (by norm_num) st₀ (fun r hr ↦ ?_)
      rw [evolverSteps_two] at hr
      have hr_lt : r < τ f + m := by dsimp only [τ]; omega
      have hrM : r < M := by omega
      simp only [sw, extendSwaps_of_lt _ _ hrM]
      exact hpre ⟨r, hrM⟩ hr_lt
    have hsum_eq :
        (∑ t ∈ Finset.Ico (s f) (s f + 2 * m),
          countIncreasingSwaps (AdversarialEvolver.ofSeq (sw f)) (evolverSteps 2 t)
            (evolverSteps 2 (t + 1) - evolverSteps 2 t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f)) 2 st₀ t))) =
        (∑ t ∈ Finset.Ico (s g) (s g + 2 * m),
          countIncreasingSwaps (AdversarialEvolver.ofSeq (sw g)) (evolverSteps 2 t)
            (evolverSteps 2 (t + 1) - evolverSteps 2 t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw g)) 2 st₀ t))) := by
      rw [← hseq]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_lt : t < s f + 2 * m := (Finset.mem_Ico.mp ht).2
      rw [hrun t (by omega)]
      have hcnt : ∀ (r₀ cnt : ℕ) (st : ExecState T (trackingAlg T hn enum)),
          r₀ + cnt ≤ τ f + m →
          countIncreasingSwaps (AdversarialEvolver.ofSeq (sw f)) r₀ cnt st =
            countIncreasingSwaps (AdversarialEvolver.ofSeq (sw g)) r₀ cnt st := by
        intro r₀ cnt
        induction cnt generalizing r₀ with
        | zero => intro st _; rw [countIncreasingSwaps_zero, countIncreasingSwaps_zero]
        | succ cnt ih =>
          intro st hrc
          have hr₀M : r₀ < M := by omega
          have hsw_eq : sw f r₀ = sw g r₀ := by
            simp only [sw, extendSwaps_of_lt _ _ hr₀M]
            exact hpre ⟨r₀, hr₀M⟩ (show (⟨r₀, hr₀M⟩ : Fin M).val < τ f + m by dsimp; omega)
          have hstep : evolverStep (AdversarialEvolver.ofSeq (sw f)) r₀ st =
              evolverStep (AdversarialEvolver.ofSeq (sw g)) r₀ st := by
            ext : 1
            · simp [evolverStep_trueLabeling, hsw_eq]
            · simp
            · simp
          rw [countIncreasingSwaps_succ, countIncreasingSwaps_succ, hstep,
            ih (r₀ + 1) _ (by omega)]
      refine hcnt _ _ _ ?_
      rw [evolverSteps_two, evolverSteps_two]
      have : (t + 1) / 2 ≤ (s f + 2 * m) / 2 := Nat.div_le_div_right (by omega)
      dsimp only [τ]; omega
    simp only [Bad, hsum_eq]
  -- Conditional probability bound given any prefix `f₀`.
  refine uniformOfFintype_stopping_chunk_bound τ Bad (by positivity) hbound hstop hlocal ?_
  intro f₀
  -- State at `s f₀` depends only on prefix `< τ f₀`, so it is constant across `chunk`.
  let st_s := runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f₀)) 2 st₀ (s f₀)
  let W : Finset L := algWindowLabels hn enum (trackingPhase st_s) (2 * m)
  let S : Finset V := W.image st_s.trueLabeling
  let E' : Finset T.edgeSet := Finset.univ.filter fun e : T.edgeSet ↦ ∀ v ∈ e.1, v ∉ S
  obtain ⟨I, hI_sub, hI_disj, hI_card⟩ := exists_disjoint_closed_edge_nhds hdeg E'
  -- Lower bound `|E'| ≥ n / 2` and hence `|I| ≥ n / (2 * (2 * k + 1) ^ 2)`.
  have hE_card : Fintype.card T.edgeSet + 1 = n := by
    rw [← hcard]; exact card_edgeSet_eq_pred hT
  have hS_le : S.card ≤ 2 * m :=
    Finset.card_image_le.trans (card_algWindowLabels_le hn enum (trackingPhase st_s) (2 * m))
  have hE'_ge : n ≤ 2 * E'.card := by
    have hav := card_edges_avoiding_vertices_ge hdeg S
    have hkm : k * S.card ≤ k * (2 * m) := Nat.mul_le_mul_left k hS_le
    have hkm2 : k * (2 * m) = 2 * (k * m) := by ring
    have h2mk : 2 * (k * m) * 10 ≤ n := by
      have hdiv : 20 * k * m ≤ n := Nat.mul_div_le n (20 * k)
      linarith
    change Fintype.card T.edgeSet ≤ E'.card + k * S.card at hav
    omega
  have hI_ge_R : (n : ℝ) / (2 * ((2 * (k : ℝ) + 1) ^ 2)) ≤ (I.card : ℝ) := by
    have h1 : n ≤ 2 * (I.card * (2 * k + 1) ^ 2) := by
      have := hI_card
      omega
    have h1R : (n : ℝ) ≤ 2 * ((I.card : ℝ) * ((2 * (k : ℝ) + 1) ^ 2)) := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Lower bound `p₀ ≥ 1 / (3200 * k^2 * exp 1)` and hence `p₀ * |I| ≥ chunkRateConst k * n`.
  let r : ℝ := (m : ℝ) / Fintype.card T.edgeSet
  let p₀ : ℝ := (1 - Real.exp (-r) - r * Real.exp (-r)) * Real.exp (-(2 * k : ℝ) * r)
  have hE_pos : (0 : ℝ) < (Fintype.card T.edgeSet : ℝ) := by
    have : 0 < Fintype.card T.edgeSet := by omega
    positivity
  have hm_ge_R : (n : ℝ) / (40 * (k : ℝ)) ≤ (m : ℝ) := by
    have hdiv : n < 20 * k * (m + 1) := by
      have h := Nat.lt_div_mul_add (a := n) (b := 20 * k) (by omega)
      dsimp only [m]
      linarith
    have hdivR : (n : ℝ) ≤ 20 * (k : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hdiv.le
    have hn40R : 40 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hm_le_R : (m : ℝ) ≤ (n : ℝ) / (20 * (k : ℝ)) := by
    have hdiv : 20 * k * m ≤ n := Nat.mul_div_le n (20 * k)
    have hdivR : 20 * (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hr_ge : 1 / (40 * (k : ℝ)) ≤ r := by
    have hEn : (Fintype.card T.edgeSet : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [r]
    calc
      1 / (40 * (k : ℝ)) = ((n : ℝ) / (40 * (k : ℝ))) / (n : ℝ) := by
        field_simp [hn_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]
      _ ≤ (m : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hm_ge_R hn_pos.le
      _ ≤ (m : ℝ) / (Fintype.card T.edgeSet : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) hE_pos hEn
  have hr_le : r ≤ 1 / (10 * (k : ℝ)) := by
    have hEn2 : (n : ℝ) / 2 ≤ (Fintype.card T.edgeSet : ℝ) := by
      have : n ≤ 2 * Fintype.card T.edgeSet := by omega
      have hR : (n : ℝ) ≤ 2 * (Fintype.card T.edgeSet : ℝ) := by exact_mod_cast this
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [r]
    calc
      (m : ℝ) / (Fintype.card T.edgeSet : ℝ)
          ≤ ((n : ℝ) / (20 * (k : ℝ))) / ((n : ℝ) / 2) :=
            div_le_div₀ (by positivity) hm_le_R (by positivity) hEn2
      _ = 1 / (10 * (k : ℝ)) := by
            field_simp [hn_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]
            ring
  have hr_nn : 0 ≤ r := by positivity
  have hp₀_ge : 1 / (3200 * (k : ℝ) ^ 2 * Real.exp 1) ≤ p₀ := by
    have h1 := sq_div_two_mul_exp_neg_le hr_nn
    have h2 : (r ^ 2 / 2) * Real.exp (-(2 * (k : ℝ) + 1) * r) ≤ p₀ := by
      have hexp_mul :
          (r ^ 2 / 2) * Real.exp (-r) * Real.exp (-(2 * (k : ℝ)) * r) =
            (r ^ 2 / 2) * Real.exp (-(2 * (k : ℝ) + 1) * r) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [← hexp_mul]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(2 * (k : ℝ) + 1) * r) := by
      refine Real.exp_le_exp.mpr ?_
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hmul : (2 * (k : ℝ) + 1) * r ≤ (2 * (k : ℝ) + 1) * (1 / (10 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      have hle1 : (2 * (k : ℝ) + 1) * (1 / (10 * (k : ℝ))) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      linarith
    have hsq_ge : 1 / (3200 * (k : ℝ) ^ 2) ≤ r ^ 2 / 2 := by
      have hpos40 : (0 : ℝ) ≤ 1 / (40 * (k : ℝ)) := by positivity
      have hsq : (1 / (40 * (k : ℝ))) ^ 2 ≤ r ^ 2 :=
        sq_le_sq' (by linarith) hr_ge
      calc
        1 / (3200 * (k : ℝ) ^ 2) = (1 / (40 * (k : ℝ))) ^ 2 / 2 := by
          field_simp [(show (k : ℝ) ≠ 0 by positivity)]; ring
        _ ≤ r ^ 2 / 2 := div_le_div_of_nonneg_right hsq (by norm_num)
    calc
      1 / (3200 * (k : ℝ) ^ 2 * Real.exp 1)
          = 1 / (3200 * (k : ℝ) ^ 2) * Real.exp (-1) := by
            rw [Real.exp_neg, one_div, one_div, mul_inv]
      _ ≤ (r ^ 2 / 2) * Real.exp (-(2 * (k : ℝ) + 1) * r) :=
            mul_le_mul hsq_ge hexp_ge (Real.exp_pos _).le (by positivity)
      _ ≤ p₀ := h2
  have hpI_ge : chunkRateConst k * (n : ℝ) ≤ p₀ * (I.card : ℝ) := by
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    calc
      chunkRateConst k * (n : ℝ)
          = (1 / (3200 * (k : ℝ) ^ 2 * Real.exp 1)) *
              ((n : ℝ) / (2 * ((2 * (k : ℝ) + 1) ^ 2))) := by
            unfold chunkRateConst
            field_simp [hkR.ne', (Real.exp_pos 1).ne']
            ring
      _ ≤ p₀ * (I.card : ℝ) := mul_le_mul hp₀_ge hI_ge_R (by positivity) (by
            exact le_trans (by positivity) hp₀_ge)
  -- Relate `Bad (spliceChunk (τ f₀) f₀ chunk)` to the good-edges event on `chunk`.
  have himp : ∀ chunk : Fin m → T.edgeSet,
      Bad (spliceChunk (τ f₀) f₀ chunk) →
      ((I.filter fun e ↦ 2 ≤ binLoads chunk e ∧
          ∀ e' ∈ incidentEdges T e, binLoads chunk e' = 0).card : ℝ) ≤
        (p₀ * (I.card : ℝ)) / 2 := by
    intro chunk hBad
    let f' := spliceChunk (τ f₀) f₀ chunk
    have hpre_eq : ∀ i : Fin M, i.val < τ f₀ → f₀ i = f' i := fun i hi ↦
      (spliceChunk_of_lt (τ f₀) f₀ chunk hi).symm
    have hs_eq : s f' = s f₀ := (hs_stop f₀ f' hpre_eq).symm
    have hst_eq :
        runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f')) 2 st₀ (s f') =
          st_s := by
      rw [hs_eq]
      refine (runExec_ofSeq_eq_of_prefix hT _ (by norm_num) st₀ (fun r hr ↦ ?_)).symm
      rw [evolverSteps_two] at hr
      have hrτ : r < τ f₀ := hr
      have hrM : r < M := by have := hbound f₀; omega
      simp only [sw, extendSwaps_of_lt _ _ hrM]
      exact hpre_eq ⟨r, hrM⟩ hrτ
    have hI_avoid : ∀ e ∈ I, ∀ v ∈ e.1,
        ((runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f')) 2 st₀
            (s f')).trueLabeling.symm v) ∉
          algWindowLabels hn enum
            (trackingPhase (runExec hT (trackingAlg T hn enum)
              (AdversarialEvolver.ofSeq (sw f')) 2 st₀ (s f'))) (2 * m) := by
      intro e he v hve hmem
      rw [hst_eq] at hmem
      have hvS : v ∈ S := Finset.mem_image.mpr ⟨st_s.trueLabeling.symm v, hmem, by simp⟩
      exact (Finset.mem_filter.mp (hI_sub he)).2 v hve hvS
    have hchunk_eq : (fun i : Fin m ↦ sw f' (s f' / 2 + i.val)) = chunk := by
      funext i
      have hτM := hbound f₀
      have hltM : s f' / 2 + i.val < M := by rw [hs_eq]; dsimp only [τ] at hτM; omega
      dsimp only [sw, f']
      rw [extendSwaps_of_lt _ _ hltM,
        spliceChunk_of_mem (τ f₀) f₀ chunk
          (show τ f₀ ≤ s f' / 2 + i.val by dsimp only [τ]; rw [hs_eq]; omega)
          (show s f' / 2 + i.val < τ f₀ + m by dsimp only [τ]; rw [hs_eq]; omega)]
      congr 1; apply Fin.ext; dsimp [τ]; rw [hs_eq]; omega
    have hdet := chunk_good_edges_le_nonincreasing hT (sw f') st₀ (s f') m I hI_avoid
    dsimp only at hdet
    rw [hchunk_eq] at hdet
    have hdetR :
        ((I.filter fun e ↦ 2 ≤ binLoads chunk e ∧
            ∀ e' ∈ incidentEdges T e, binLoads chunk e' = 0).card : ℝ) ≤
          ((m - ∑ t ∈ Finset.Ico (s f') (s f' + 2 * m),
            countIncreasingSwaps (AdversarialEvolver.ofSeq (sw f')) (evolverSteps 2 t)
              (evolverSteps 2 (t + 1) - evolverSteps 2 t)
              (algStep hT (trackingAlg T hn enum)
                (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f')) 2 st₀
                  t)) : ℕ) : ℝ) := by
      exact_mod_cast hdet
    have hBad' :
        ((m - ∑ t ∈ Finset.Ico (s f') (s f' + 2 * m),
          countIncreasingSwaps (AdversarialEvolver.ofSeq (sw f')) (evolverSteps 2 t)
            (evolverSteps 2 (t + 1) - evolverSteps 2 t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f')) 2 st₀
                t)) : ℕ) : ℝ) ≤ (chunkRateConst k * (n : ℝ)) / 2 := hBad
    linarith
  have htail := chunk_good_edges_tail hdeg I hI_disj hm_pos
  dsimp only at htail
  have hexp_le :
      Real.exp (-((1 - Real.exp (-r) - r * Real.exp (-r)) *
          Real.exp (-(2 * k : ℝ) * r) * (I.card : ℝ)) / 8) ≤
        Real.exp (-(chunkRateConst k * (n : ℝ)) / 8) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp only [p₀] at hpI_ge
    linarith
  calc
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → T.edgeSet)).toOuterMeasure
        {chunk | Bad (spliceChunk (τ f₀) f₀ chunk)}).toReal
        ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin m → T.edgeSet)).toOuterMeasure
            {chunk | ((I.filter fun e ↦ 2 ≤ binLoads chunk e ∧
              ∀ e' ∈ incidentEdges T e, binLoads chunk e' = 0).card : ℝ) ≤
              (p₀ * (I.card : ℝ)) / 2}).toReal :=
          toOuterMeasure_uniformOfFintype_mono himp
    _ ≤ Real.exp (-(p₀ * (I.card : ℝ)) / 8) * Real.exp 1 * Real.sqrt m := htail
    _ ≤ Real.exp (-(chunkRateConst k * (n : ℝ)) / 8) * Real.exp 1 * Real.sqrt m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos 1).le) (Real.sqrt_nonneg _)

/-- **Lemma `lem:const` (`main.tex:283-320`)**:
For speedup `c = 2` and any tree degree bound `k`, there exist constants `ε ∈ (0, 1)`, `α > 0`,
and `N₀ : ℕ` (depending only on `k`) such that for any finite tree `T` on `n ≥ N₀` vertices of
maximum degree `≤ k`, any initial state, any iteration `j`, and any finite swap horizon
`M ≥ (j + 1) * n ^ 2`, with probability at least `1 - exp (-α * n)` under a uniform random evolver,
at least `ε * Δt_j` evolver swaps in iteration `j` do not increase `overallDist`. -/
theorem random_evolver_nonincreasing_steps (k : ℕ) :
    ∃ (ε α : ℝ) (N₀ : ℕ), 0 < ε ∧ ε < 1 ∧ 0 < α ∧
      ∀ {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype L]
        {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj] [Fintype T.edgeSet]
        [Nonempty T.edgeSet] {n : ℕ} (hn : 0 < n),
        Fintype.card V = n → N₀ ≤ n → (∀ v : V, T.degree v ≤ k) →
        ∀ (enum : Fin n ≃ L) (st₀ : ExecState T (trackingAlg T hn enum))
          (hinit : trackingPhase st₀ = 0) (e₀ : T.edgeSet) (j M : ℕ),
          (j + 1) * n ^ 2 ≤ M →
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
              {f |
                let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
                ((iterSwaps hT E (le_refl 2) st₀ hinit j -
                  iterIncreasingSwaps hT E (le_refl 2) st₀ hinit j : ℕ) : ℝ) <
                  ε * (iterLen hT E (le_refl 2) st₀ hinit j : ℝ)}).toReal ≤
            Real.exp (-α * (n : ℝ)) := by
  let k₁ : ℕ := max k 1
  have hk₁ : 1 ≤ k₁ := le_max_right k 1
  have hc1_pos : 0 < chunkRateConst k₁ := chunkRateConst_pos hk₁
  let ε : ℝ := min (1 / 2) ((5 / 2) * (k₁ : ℝ) * chunkRateConst k₁)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let α : ℝ := chunkRateConst k₁ / 16
  have hα0 : 0 < α := by dsimp [α]; positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_mul_sq_exp_le_one
    (C := 40 * (k₁ : ℝ) * Real.exp 1) (α := α) (by positivity) hα0
  refine ⟨ε, α, max (40 * k₁) N₁, hε0, hε1, hα0, ?_⟩
  intro V L _ _ _ _ T hT _ _ _ n hn hcard hN hdeg enum st₀ hinit e₀ j M hM
  have hn40 : 40 * k₁ ≤ n := le_trans (le_max_left _ _) hN
  have hdeg₁ : ∀ v : V, T.degree v ≤ k₁ := fun v ↦ (hdeg v).trans (le_max_left k 1)
  let m : ℕ := n / (20 * k₁)
  have hm_ge2 : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < 20 * k₁)).mpr (by omega)
  let K_max : ℕ := (2 * n ^ 2) / (2 * m)
  let sw : (Fin M → T.edgeSet) → ℕ → T.edgeSet := fun f ↦ extendSwaps e₀ f
  let s : ℕ → (Fin M → T.edgeSet) → ℕ := fun q f ↦
    iterTime hT (AdversarialEvolver.ofSeq (sw f)) (le_refl 2) st₀ hinit j + q * (2 * m)
  let BadChunk : ℕ → (Fin M → T.edgeSet) → Prop := fun q f ↦
    ((m - ∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
      countIncreasingSwaps (AdversarialEvolver.ofSeq (sw f)) (evolverSteps 2 t)
        (evolverSteps 2 (t + 1) - evolverSteps 2 t)
        (algStep hT (trackingAlg T hn enum)
          (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq (sw f)) 2 st₀ t)) : ℕ) :
      ℝ) ≤ (chunkRateConst k₁ * (n : ℝ)) / 2
  -- Deterministic reduction: if every chunk `q < K_max` succeeds, non-increasing swaps ≥ ε Δt.
  have himp : ∀ f : Fin M → T.edgeSet,
      (let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (sw f);
        ((iterSwaps hT E (le_refl 2) st₀ hinit j -
          iterIncreasingSwaps hT E (le_refl 2) st₀ hinit j : ℕ) : ℝ) <
          ε * (iterLen hT E (le_refl 2) st₀ hinit j : ℝ)) →
      ∃ q ∈ Finset.range K_max, BadChunk q f := by
    intro f hlt
    by_contra hall
    push Not at hall
    let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (sw f)
    let Δt : ℕ := iterLen hT E (le_refl 2) st₀ hinit j
    let K : ℕ := Δt / (2 * m)
    have hΔt_ge : n ≤ Δt := card_le_iterLen hT E (le_refl 2) st₀ hinit j
    have h2m_le : 2 * m ≤ n / 10 := by
      have h1 : 20 * k₁ * m ≤ n := Nat.mul_div_le n (20 * k₁)
      have h2 : 20 * m ≤ 20 * k₁ * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hK_ge1 : 1 ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * m)).mpr (by omega)
    have hΔt_le_sq : Δt ≤ 2 * n ^ 2 := by
      have h1 := iterLen_le_mul_two_card hT E (le_refl 2) st₀ hinit j
      rw [hcard] at h1
      have h2 : 2 * (n - 1) + 1 ≤ 2 * n := by omega
      calc
        Δt ≤ n * (2 * (n - 1) + 1) := h1
        _ ≤ n * (2 * n) := Nat.mul_le_mul_left n h2
        _ = 2 * n ^ 2 := by ring
    have hK_le : K ≤ K_max := Nat.div_le_div_right hΔt_le_sq
    have hK_step : iterTime hT E (le_refl 2) st₀ hinit j + K * (2 * m) ≤
        iterTime hT E (le_refl 2) st₀ hinit (j + 1) := by
      have hadd := iterTime_add_iterLen hT E (le_refl 2) st₀ hinit j
      have hkm : K * (2 * m) ≤ Δt := Nat.div_mul_le_self Δt (2 * m)
      change iterTime hT E (le_refl 2) st₀ hinit j + K * (2 * m) ≤ _
      omega
    have hchunk_sum :
        (∑ q ∈ Finset.range K,
          (m - ∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
            countIncreasingSwaps E (evolverSteps 2 t) (evolverSteps 2 (t + 1) - evolverSteps 2 t)
              (algStep hT (trackingAlg T hn enum)
                (runExec hT (trackingAlg T hn enum) E 2 st₀ t)))) ≤
          iterSwaps hT E (le_refl 2) st₀ hinit j -
            iterIncreasingSwaps hT E (le_refl 2) st₀ hinit j := by
      rw [iterSwaps_sub_iterIncreasingSwaps_eq_sum]
      refine le_trans ?_ (sum_Ico_chunks_le (fun t ↦
        (evolverSteps 2 (t + 1) - evolverSteps 2 t) -
          countIncreasingSwaps E (evolverSteps 2 t) (evolverSteps 2 (t + 1) - evolverSteps 2 t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) E 2 st₀ t))) hK_step)
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hadd_eq :
          (∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
            ((evolverSteps 2 (t + 1) - evolverSteps 2 t) -
              countIncreasingSwaps E (evolverSteps 2 t) (evolverSteps 2 (t + 1) - evolverSteps 2 t)
                (algStep hT (trackingAlg T hn enum)
                  (runExec hT (trackingAlg T hn enum) E 2 st₀ t)))) +
          (∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
            countIncreasingSwaps E (evolverSteps 2 t) (evolverSteps 2 (t + 1) - evolverSteps 2 t)
              (algStep hT (trackingAlg T hn enum)
                (runExec hT (trackingAlg T hn enum) E 2 st₀ t))) = m := by
        rw [← Finset.sum_add_distrib]
        have hcongr :
            ∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
              ((evolverSteps 2 (t + 1) - evolverSteps 2 t -
                countIncreasingSwaps E (evolverSteps 2 t)
                  (evolverSteps 2 (t + 1) - evolverSteps 2 t)
                  (algStep hT (trackingAlg T hn enum)
                    (runExec hT (trackingAlg T hn enum) E 2 st₀ t))) +
                countIncreasingSwaps E (evolverSteps 2 t)
                  (evolverSteps 2 (t + 1) - evolverSteps 2 t)
                  (algStep hT (trackingAlg T hn enum)
                    (runExec hT (trackingAlg T hn enum) E 2 st₀ t))) =
            ∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
              (evolverSteps 2 (t + 1) - evolverSteps 2 t) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hle := countIncreasingSwaps_le E (evolverSteps 2 t)
            (evolverSteps 2 (t + 1) - evolverSteps 2 t)
            (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E 2 st₀ t))
          omega
        rw [hcongr]
        have htel :
            ∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
              (evolverSteps 2 (t + 1) - evolverSteps 2 t) =
            evolverSteps 2 (s q f + 2 * m) - evolverSteps 2 (s q f) := by
          clear hcongr
          induction (2 * m) with
          | zero => simp
          | succ d ihd =>
            rw [show s q f + (d + 1) = (s q f + d) + 1 by omega,
              Finset.sum_Ico_succ_top (by omega), ihd]
            have h1 := evolverSteps_mono (by norm_num : (0 : ℝ) ≤ 2) (Nat.le_add_right (s q f) d)
            have h2 := evolverSteps_mono (by norm_num : (0 : ℝ) ≤ 2)
              (show s q f + d ≤ s q f + d + 1 by omega)
            omega
        rw [htel, evolverSteps_two, evolverSteps_two]
        omega
      have hs_eq1 : iterTime hT E (le_refl 2) st₀ hinit j + q * (2 * m) = s q f := rfl
      have hs_eq2 : iterTime hT E (le_refl 2) st₀ hinit j + (q + 1) * (2 * m) = s q f + 2 * m := by
        dsimp only [s, E]
        have : (q + 1) * (2 * m) = q * (2 * m) + 2 * m := by ring
        omega
      rw [hs_eq1, hs_eq2]
      omega
    have hchunk_sum_R :
        (K : ℝ) * ((chunkRateConst k₁ * (n : ℝ)) / 2) ≤
          ((iterSwaps hT E (le_refl 2) st₀ hinit j -
            iterIncreasingSwaps hT E (le_refl 2) st₀ hinit j : ℕ) : ℝ) := by
      have h1 :
          ∑ _ ∈ Finset.range K, (chunkRateConst k₁ * (n : ℝ)) / 2 ≤
            ∑ q ∈ Finset.range K,
              ((m - ∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
                countIncreasingSwaps E (evolverSteps 2 t)
                  (evolverSteps 2 (t + 1) - evolverSteps 2 t)
                  (algStep hT (trackingAlg T hn enum)
                    (runExec hT (trackingAlg T hn enum) E 2 st₀ t)) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq' : q ∈ Finset.range K_max := Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hq) hK_le)
        exact le_of_lt (not_le.mp (hall q hq'))
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have h2 :
          (∑ q ∈ Finset.range K,
              ((m - ∑ t ∈ Finset.Ico (s q f) (s q f + 2 * m),
                countIncreasingSwaps E (evolverSteps 2 t)
                  (evolverSteps 2 (t + 1) - evolverSteps 2 t)
                  (algStep hT (trackingAlg T hn enum)
                    (runExec hT (trackingAlg T hn enum) E 2 st₀ t)) : ℕ) : ℝ)) ≤
            ((iterSwaps hT E (le_refl 2) st₀ hinit j -
              iterIncreasingSwaps hT E (le_refl 2) st₀ hinit j : ℕ) : ℝ) := by
        exact_mod_cast hchunk_sum
      exact h1.trans h2
    -- Relate `K * n` to `Δt`: `Δt < (K + 1) * (2 m) ≤ 2 K * (2 m)` and `2 m ≤ n / (10 k₁)`.
    have hΔt_le : (Δt : ℝ) ≤ 2 * (K : ℝ) * (2 * (m : ℝ)) := by
      have h1 : Δt < (K + 1) * (2 * m) := by
        have := Nat.lt_div_mul_add (a := Δt) (b := 2 * m) (by omega)
        dsimp only [K]
        linarith
      have h2 : K + 1 ≤ 2 * K := by omega
      have h3 : Δt ≤ (2 * K) * (2 * m) := (Nat.le_of_lt h1).trans (Nat.mul_le_mul_right _ h2)
      exact_mod_cast h3
    have h2m_n : 10 * (k₁ : ℝ) * (2 * (m : ℝ)) ≤ (n : ℝ) := by
      have h1 : 20 * k₁ * m ≤ n := Nat.mul_div_le n (20 * k₁)
      have h1R : 20 * (k₁ : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hfinal : ε * (Δt : ℝ) ≤ (K : ℝ) * ((chunkRateConst k₁ * (n : ℝ)) / 2) := by
      have hε_le : ε ≤ (5 / 2) * (k₁ : ℝ) * chunkRateConst k₁ := min_le_right _ _
      calc
        ε * (Δt : ℝ) ≤ ((5 / 2) * (k₁ : ℝ) * chunkRateConst k₁) * (2 * (K : ℝ) * (2 * (m : ℝ))) :=
          mul_le_mul hε_le hΔt_le (Nat.cast_nonneg _) (by positivity)
        _ = (K : ℝ) * ((chunkRateConst k₁ * (10 * (k₁ : ℝ) * (2 * (m : ℝ)))) / 2) := by ring
        _ ≤ (K : ℝ) * ((chunkRateConst k₁ * (n : ℝ)) / 2) := by
          gcongr
    linarith
  -- Union bound over `q ∈ Finset.range K_max`.
  have hunion := toOuterMeasure_uniformOfFintype_exists_le (Finset.range K_max) BadChunk
  have hterm (q : ℕ) (hq : q ∈ Finset.range K_max) :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
          {f | BadChunk q f}).toReal ≤
        Real.exp (-(chunkRateConst k₁ * (n : ℝ)) / 8) * Real.exp 1 * Real.sqrt m :=
    single_chunk_nonincreasing_tail hT hk₁ hn hcard hn40 hdeg₁ enum st₀ hinit e₀ j M q hM
      (Finset.mem_range.mp hq)
  have hKmax_le : (K_max : ℝ) ≤ 40 * (k₁ : ℝ) * (n : ℝ) := by
    have hm_ge : n ≤ 40 * k₁ * m := by
      have h1 : n < 20 * k₁ * (m + 1) := by
        have := Nat.lt_div_mul_add (a := n) (b := 20 * k₁) (by omega)
        dsimp only [m]
        linarith
      have h2 : 20 * k₁ * (m + 1) ≤ 40 * k₁ * m := by nlinarith [hm_ge2]
      omega
    have hK_mul : K_max * (2 * m) ≤ 2 * n ^ 2 := Nat.div_mul_le_self _ _
    have hK_mul2 : K_max * n ≤ 40 * k₁ * n ^ 2 := by
      calc
        K_max * n ≤ K_max * (40 * k₁ * m) := Nat.mul_le_mul_left K_max hm_ge
        _ = (20 * k₁) * (K_max * (2 * m)) := by ring
        _ ≤ (20 * k₁) * (2 * n ^ 2) := Nat.mul_le_mul_left _ hK_mul
        _ = 40 * k₁ * n ^ 2 := by ring
    have hK_nat : K_max ≤ 40 * k₁ * n := by
      have : K_max * n ≤ (40 * k₁ * n) * n := by linarith
      exact Nat.le_of_mul_le_mul_right this hn
    exact_mod_cast hK_nat
  have hsqrt_le : Real.sqrt m ≤ (n : ℝ) := by
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
      have : m ≤ n := Nat.div_le_self n (20 * k₁)
      exact_mod_cast this
    calc
      Real.sqrt m ≤ Real.sqrt ((n : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
  have hN1_app := hN₁ n (le_trans (le_max_right _ _) hN)
  have hexp_split :
      Real.exp (-(chunkRateConst k₁ * (n : ℝ)) / 8) =
        Real.exp (-α * (n : ℝ)) * Real.exp (-α * (n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1; dsimp [α]; ring
  calc
    ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
        {f |
          let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
          ((iterSwaps hT E (le_refl 2) st₀ hinit j -
            iterIncreasingSwaps hT E (le_refl 2) st₀ hinit j : ℕ) : ℝ) <
            ε * (iterLen hT E (le_refl 2) st₀ hinit j : ℝ)}).toReal
        ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
            {f | ∃ q ∈ Finset.range K_max, BadChunk q f}).toReal :=
          toOuterMeasure_uniformOfFintype_mono himp
    _ ≤ ∑ q ∈ Finset.range K_max,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
            {f | BadChunk q f}).toReal := hunion
    _ ≤ ∑ _ ∈ Finset.range K_max,
          (Real.exp (-(chunkRateConst k₁ * (n : ℝ)) / 8) * Real.exp 1 * Real.sqrt m) :=
          Finset.sum_le_sum fun q hq ↦ hterm q hq
    _ = (K_max : ℝ) * (Real.exp (-(chunkRateConst k₁ * (n : ℝ)) / 8) * Real.exp 1 *
          Real.sqrt m) := by simp
    _ ≤ (40 * (k₁ : ℝ) * (n : ℝ)) *
          (Real.exp (-(chunkRateConst k₁ * (n : ℝ)) / 8) * Real.exp 1 * (n : ℝ)) := by
          gcongr
    _ = (40 * (k₁ : ℝ) * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-α * (n : ℝ))) *
          Real.exp (-α * (n : ℝ)) := by
          rw [hexp_split]; ring
    _ ≤ 1 * Real.exp (-α * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hN1_app (Real.exp_pos _).le
    _ = Real.exp (-α * (n : ℝ)) := one_mul _

end LemmaConst

section TheoremFin1AndRemark

/-- One-step contraction at `c = 2` whenever iteration `s` has at least `ε * Δt_s` non-increasing
evolver swaps: gives BOTH `D_{s+1} ≤ (1 - ε) D_s + (1 - ε) n + (1 + ε)` AND
`2 * ε * Δt_s ≤ D_s + n + 1`. -/
private theorem contraction_step_of_nonincreasing {V L : Type*} [DecidableEq V] [DecidableEq L]
    [Fintype L] {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum))
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0)
    {ε : ℝ} (hε0 : 0 < ε) (s : ℕ)
    (hgood : ε * (iterLen hT E (le_refl 2) st₀ hinit s : ℝ) ≤
      ((iterSwaps hT E (le_refl 2) st₀ hinit s -
        iterIncreasingSwaps hT E (le_refl 2) st₀ hinit s : ℕ) : ℝ)) :
    (iterStartDist hT E (le_refl 2) st₀ hinit (s + 1) : ℝ) ≤
      (1 - ε) * (iterStartDist hT E (le_refl 2) st₀ hinit s : ℝ) +
        (1 - ε) * (n : ℝ) + (1 + ε) ∧
    2 * ε * (iterLen hT E (le_refl 2) st₀ hinit s : ℝ) ≤
      (iterStartDist hT E (le_refl 2) st₀ hinit s : ℝ) + (n : ℝ) + 1 := by
  have hstep := iterStartDist_succ_add_algMoves_le hT E (le_refl 2) st₀ hinit s
  have ht1 := iterLen_eq_add_algMoves hT E (le_refl 2) st₀ hinit s
  have ht2 := two_mul_iterLen_ge_at_two hT E st₀ hinit s
  have hinc_le := iterIncreasingSwaps_le_iterSwaps hT E (le_refl 2) st₀ hinit s
  have hsw_le : 2 * iterSwaps hT E (le_refl 2) st₀ hinit s ≤
      iterLen hT E (le_refl 2) st₀ hinit s + 1 := by
    rw [iterSwaps_eq_sub, evolverSteps_two, evolverSteps_two]
    have hadd := iterTime_add_iterLen hT E (le_refl 2) st₀ hinit s
    omega
  have hstepR : (iterStartDist hT E (le_refl 2) st₀ hinit (s + 1) : ℝ) +
      (iterAlgMoves hT E (le_refl 2) st₀ hinit s : ℝ) ≤
      (iterStartDist hT E (le_refl 2) st₀ hinit s : ℝ) +
        2 * (iterIncreasingSwaps hT E (le_refl 2) st₀ hinit s : ℝ) := by exact_mod_cast hstep
  have ht1R : (iterLen hT E (le_refl 2) st₀ hinit s : ℝ) =
      (n : ℝ) + (iterAlgMoves hT E (le_refl 2) st₀ hinit s : ℝ) := by exact_mod_cast ht1
  have ht2R : (iterStartDist hT E (le_refl 2) st₀ hinit s : ℝ) + (n : ℝ) ≤
      2 * (iterLen hT E (le_refl 2) st₀ hinit s : ℝ) + 1 := by exact_mod_cast ht2
  have hswR : 2 * (iterSwaps hT E (le_refl 2) st₀ hinit s : ℝ) ≤
      (iterLen hT E (le_refl 2) st₀ hinit s : ℝ) + 1 := by exact_mod_cast hsw_le
  have hsubR :
      ((iterSwaps hT E (le_refl 2) st₀ hinit s -
        iterIncreasingSwaps hT E (le_refl 2) st₀ hinit s : ℕ) : ℝ) =
      (iterSwaps hT E (le_refl 2) st₀ hinit s : ℝ) -
        (iterIncreasingSwaps hT E (le_refl 2) st₀ hinit s : ℝ) := Nat.cast_sub hinc_le
  rw [hsubR] at hgood
  have hD_next :
      (iterStartDist hT E (le_refl 2) st₀ hinit (s + 1) : ℝ) ≤
        (iterStartDist hT E (le_refl 2) st₀ hinit s : ℝ) + (n : ℝ) + 1 -
          2 * ε * (iterLen hT E (le_refl 2) st₀ hinit s : ℝ) := by linarith
  have hD_nn : (0 : ℝ) ≤ (iterStartDist hT E (le_refl 2) st₀ hinit (s + 1) : ℝ) :=
    Nat.cast_nonneg _
  constructor
  · nlinarith
  · linarith

/-- Explicit logarithmic burn-in threshold `z(n) = ⌈log n / (-log (1 - ε))⌉ + 1` achieving
`(1 - ε) ^ z(n) * n ≤ 1`. -/
private noncomputable def burnInSteps (ε : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (Real.log (n : ℝ) / (-Real.log (1 - ε))) + 1

private theorem pow_burnInSteps_mul_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    (1 - ε) ^ burnInSteps ε n * (n : ℝ) ≤ 1 := by
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1m_lt1 : 1 - ε < 1 := by linarith
  have hneglog_pos : 0 < -Real.log (1 - ε) := by
    have := Real.log_neg h1m_pos h1m_lt1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hz_ge : Real.log (n : ℝ) / (-Real.log (1 - ε)) ≤ (burnInSteps ε n : ℝ) := by
    unfold burnInSteps
    push_cast
    linarith [Nat.le_ceil (Real.log (n : ℝ) / (-Real.log (1 - ε)))]
  have hmul : Real.log (n : ℝ) ≤ (burnInSteps ε n : ℝ) * (-Real.log (1 - ε)) :=
    (div_le_iff₀ hneglog_pos).mp hz_ge
  have hlog : Real.log ((1 - ε) ^ burnInSteps ε n * (n : ℝ)) ≤ 0 := by
    rw [Real.log_mul (pow_pos h1m_pos _).ne' hn_pos.ne', Real.log_pow]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (mul_pos (pow_pos h1m_pos _) hn_pos), Real.exp_zero] at hexp
  exact hexp

private theorem burnInSteps_le_linear {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    (burnInSteps ε n : ℝ) ≤ (1 / (-Real.log (1 - ε)) + 2) * ((n : ℝ) + 1) := by
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1m_lt1 : 1 - ε < 1 := by linarith
  have hneglog_pos : 0 < -Real.log (1 - ε) := by
    have := Real.log_neg h1m_pos h1m_lt1
    linarith
  unfold burnInSteps
  push_cast
  have hceil : (Nat.ceil (Real.log (n : ℝ) / (-Real.log (1 - ε))) : ℝ) ≤
      max 0 (Real.log (n : ℝ) / (-Real.log (1 - ε))) + 1 := by
    rcases le_or_gt 0 (Real.log (n : ℝ) / (-Real.log (1 - ε))) with h0 | h0
    · rw [max_eq_right h0]
      exact (Nat.ceil_lt_add_one h0).le
    · rw [max_eq_left h0.le, Nat.ceil_eq_zero.mpr h0.le]
      norm_num
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))
      linarith
  have hmax : max 0 (Real.log (n : ℝ) / (-Real.log (1 - ε))) ≤
      (1 / (-Real.log (1 - ε))) * (n : ℝ) := by
    refine max_le (by positivity) ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hlog_le hneglog_pos.le
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n,
    show (0 : ℝ) < 1 / (-Real.log (1 - ε)) by positivity]

/-- Simultaneous high-probability steady-state distance and iteration-length bound at `c = 2`:
for `j > z n` and `M ≥ (j + 1) * n ^ 2`, both `D_j ≤ C * n` and `Δt_j ≤ C_len * n` hold
simultaneously with probability `≥ 1 - exp (-α * n)`. -/
theorem random_evolver_steady_state_and_iterLen (k : ℕ) :
    ∃ (C C_len α : ℝ) (N₀ : ℕ) (z : ℕ → ℕ),
      0 < C ∧ 0 < C_len ∧ 0 < α ∧
      ∀ {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype L]
        {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj] [Fintype T.edgeSet]
        [Nonempty T.edgeSet] {n : ℕ} (hn : 0 < n),
        Fintype.card V = n → N₀ ≤ n → (∀ v : V, T.degree v ≤ k) →
        ∀ (enum : Fin n ≃ L) (st₀ : ExecState T (trackingAlg T hn enum))
          (hinit : trackingPhase st₀ = 0) (e₀ : T.edgeSet) (j M : ℕ),
          z n < j → (j + 1) * n ^ 2 ≤ M →
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
              {f |
                let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
                C * (n : ℝ) < (iterStartDist hT E (le_refl 2) st₀ hinit j : ℝ) ∨
                C_len * (n : ℝ) < (iterLen hT E (le_refl 2) st₀ hinit j : ℝ)}).toReal ≤
            Real.exp (-α * (n : ℝ)) := by
  obtain ⟨ε, α₀, N_const, hε0, hε1, hα₀, hconst⟩ := random_evolver_nonincreasing_steps k
  let C : ℝ := 1 + 3 / ε
  let C_len : ℝ := (C + 2) / (2 * ε)
  let α : ℝ := α₀ / 2
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hClen0 : 0 < C_len := by dsimp [C_len]; positivity
  have hα0 : 0 < α := by dsimp [α]; positivity
  let Cz : ℝ := 1 / (-Real.log (1 - ε)) + 2
  have h1m_pos : 0 < 1 - ε := by linarith
  have hneglog_pos : 0 < -Real.log (1 - ε) := by
    have := Real.log_neg h1m_pos (by linarith)
    linarith
  have hCz0 : 0 < Cz := by dsimp [Cz]; positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_mul_sq_exp_le_one (C := 3 * Cz + 1) (α := α) (by positivity) hα0
  refine ⟨C, C_len, α, max (max N_const N₁) 1, burnInSteps ε, hC0, hClen0, hα0, ?_⟩
  intro V L _ _ _ _ T hT _ _ _ n hn hcard hN hdeg enum st₀ hinit e₀ j M hj hM
  have hNconst : N_const ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1_le : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hN
  let z := burnInSteps ε n
  let s₀ : ℕ := j - z
  let BadIter : ℕ → (Fin M → T.edgeSet) → Prop := fun s f ↦
    let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
    ((iterSwaps hT E (le_refl 2) st₀ hinit s -
      iterIncreasingSwaps hT E (le_refl 2) st₀ hinit s : ℕ) : ℝ) <
      ε * (iterLen hT E (le_refl 2) st₀ hinit s : ℝ)
  -- If `BadIter s f` fails for all `s ∈ [s₀, j + 1)`, then BOTH `D_j ≤ C n` and `Δt_j ≤ C_len n`.
  have himp : ∀ f : Fin M → T.edgeSet,
      (let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f);
        C * (n : ℝ) < (iterStartDist hT E (le_refl 2) st₀ hinit j : ℝ) ∨
        C_len * (n : ℝ) < (iterLen hT E (le_refl 2) st₀ hinit j : ℝ)) →
      ∃ s ∈ Finset.Ico s₀ (j + 1), BadIter s f := by
    intro f hbad
    by_contra hall
    push Not at hall
    let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
    -- Apply contraction along `[s₀, j)` (length `z`).
    have hrec_loc : ∀ d < z,
        (iterStartDist hT E (le_refl 2) st₀ hinit (s₀ + d + 1) : ℝ) ≤
          (1 - ε) * (iterStartDist hT E (le_refl 2) st₀ hinit (s₀ + d) : ℝ) +
            ((1 - ε) * (n : ℝ) + (1 + ε)) := by
      intro d hd
      have hmem : s₀ + d ∈ Finset.Ico s₀ (j + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hst := (contraction_step_of_nonincreasing hT E st₀ hinit hε0 (s₀ + d)
        (not_lt.mp (hall _ hmem))).1
      linarith
    have hiter_loc : ∀ d ≤ z,
        (iterStartDist hT E (le_refl 2) st₀ hinit (s₀ + d) : ℝ) ≤
          (1 - ε) ^ d * (iterStartDist hT E (le_refl 2) st₀ hinit s₀ : ℝ) +
            ((1 - ε) * (n : ℝ) + (1 + ε)) / ε := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [add_zero, pow_zero, one_mul]
        have : (0 : ℝ) ≤ ((1 - ε) * (n : ℝ) + (1 + ε)) / ε := by positivity
        linarith
      | succ d ih =>
        intro hd
        have h1 := hrec_loc d (by omega)
        have h2 := ih (by omega)
        have h3 : (1 - ε) * (iterStartDist hT E (le_refl 2) st₀ hinit (s₀ + d) : ℝ) ≤
            (1 - ε) * ((1 - ε) ^ d * (iterStartDist hT E (le_refl 2) st₀ hinit s₀ : ℝ) +
              ((1 - ε) * (n : ℝ) + (1 + ε)) / ε) :=
          mul_le_mul_of_nonneg_left h2 h1m_pos.le
        have halg :
            (1 - ε) * ((1 - ε) ^ d * (iterStartDist hT E (le_refl 2) st₀ hinit s₀ : ℝ) +
                ((1 - ε) * (n : ℝ) + (1 + ε)) / ε) + ((1 - ε) * (n : ℝ) + (1 + ε)) =
              (1 - ε) ^ (d + 1) * (iterStartDist hT E (le_refl 2) st₀ hinit s₀ : ℝ) +
                ((1 - ε) * (n : ℝ) + (1 + ε)) / ε := by
          rw [pow_succ']
          field_simp [hε0.ne']
          ring
        rw [show s₀ + (d + 1) = s₀ + d + 1 by omega]
        linarith
    have hDj := hiter_loc z le_rfl
    rw [show s₀ + z = j by omega] at hDj
    have hDs0_sq : (iterStartDist hT E (le_refl 2) st₀ hinit s₀ : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [iterStartDist_eq_overallDist]
      have h := overallDist_le_sq hT.connected
        (runExec hT (trackingAlg T hn enum) E 2 st₀
          (iterTime hT E (le_refl 2) st₀ hinit s₀)).trueLabeling
        (runExec hT (trackingAlg T hn enum) E 2 st₀
          (iterTime hT E (le_refl 2) st₀ hinit s₀)).hypLabeling
      rw [hcard] at h
      exact_mod_cast h
    have hpow := pow_burnInSteps_mul_le_one hε0 hε1 hn1
    have hterm1 : (1 - ε) ^ z * (iterStartDist hT E (le_refl 2) st₀ hinit s₀ : ℝ) ≤ (n : ℝ) := by
      calc
        (1 - ε) ^ z * (iterStartDist hT E (le_refl 2) st₀ hinit s₀ : ℝ)
            ≤ (1 - ε) ^ z * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hDs0_sq (pow_nonneg h1m_pos.le z)
        _ = ((1 - ε) ^ z * (n : ℝ)) * (n : ℝ) := by ring
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg n)
        _ = (n : ℝ) := one_mul _
    have hterm2 : ((1 - ε) * (n : ℝ) + (1 + ε)) / ε ≤ (3 / ε) * (n : ℝ) := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε0]
      nlinarith
    have hDj_le : (iterStartDist hT E (le_refl 2) st₀ hinit j : ℝ) ≤ C * (n : ℝ) := by
      dsimp only [C]; nlinarith
    -- Now use `s = j` to bound `iterLen j`.
    have hj_mem : j ∈ Finset.Ico s₀ (j + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hlen_step := (contraction_step_of_nonincreasing hT E st₀ hinit hε0 j
      (not_lt.mp (hall j hj_mem))).2
    have hlen_le : (iterLen hT E (le_refl 2) st₀ hinit j : ℝ) ≤ C_len * (n : ℝ) := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h2ε : 0 < 2 * ε := by positivity
      have : 2 * ε * (iterLen hT E (le_refl 2) st₀ hinit j : ℝ) ≤ (C + 2) * (n : ℝ) := by linarith
      dsimp only [C_len]
      rw [div_mul_eq_mul_div, le_div_iff₀ h2ε]
      linarith
    rcases hbad with h1 | h2
    · exact not_lt_of_ge hDj_le h1
    · exact not_lt_of_ge hlen_le h2
  -- Union bound over `s ∈ Finset.Ico s₀ (j + 1)` (cardinality `z + 1`).
  have hunion := toOuterMeasure_uniformOfFintype_exists_le (Finset.Ico s₀ (j + 1)) BadIter
  have hterm (s : ℕ) (hs : s ∈ Finset.Ico s₀ (j + 1)) :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
          {f | BadIter s f}).toReal ≤ Real.exp (-α₀ * (n : ℝ)) := by
    have hs_le : s ≤ j := by have := (Finset.mem_Ico.mp hs).2; omega
    have hMs : (s + 1) * n ^ 2 ≤ M :=
      (Nat.mul_le_mul_right (n ^ 2) (Nat.succ_le_succ hs_le)).trans hM
    exact hconst hT hn hcard hNconst hdeg enum st₀ hinit e₀ s M hMs
  have hcard_Ico : (Finset.Ico s₀ (j + 1)).card = z + 1 := by
    rw [Nat.card_Ico]; omega
  have hz_le : ((z + 1 : ℕ) : ℝ) ≤ (3 * Cz + 1) * (n : ℝ) ^ 2 := by
    have hlin : (z : ℝ) ≤ Cz * ((n : ℝ) + 1) := burnInSteps_le_linear hε0 hε1 n
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1_le_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    push_cast
    nlinarith [hlin, hCz0, hn_le_sq, h1_le_sq]
  have hN1_app := hN₁ n hN1_le
  have hexp_split : Real.exp (-α₀ * (n : ℝ)) =
      Real.exp (-α * (n : ℝ)) * Real.exp (-α * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; dsimp [α]; ring
  calc
    ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
        {f |
          let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
          C * (n : ℝ) < (iterStartDist hT E (le_refl 2) st₀ hinit j : ℝ) ∨
          C_len * (n : ℝ) < (iterLen hT E (le_refl 2) st₀ hinit j : ℝ)}).toReal
        ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
            {f | ∃ s ∈ Finset.Ico s₀ (j + 1), BadIter s f}).toReal :=
          toOuterMeasure_uniformOfFintype_mono himp
    _ ≤ ∑ s ∈ Finset.Ico s₀ (j + 1),
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
            {f | BadIter s f}).toReal := hunion
    _ ≤ ∑ _ ∈ Finset.Ico s₀ (j + 1), Real.exp (-α₀ * (n : ℝ)) :=
          Finset.sum_le_sum fun s hs ↦ hterm s hs
    _ = ((z + 1 : ℕ) : ℝ) * Real.exp (-α₀ * (n : ℝ)) := by
          simp [hcard_Ico]
    _ ≤ ((3 * Cz + 1) * (n : ℝ) ^ 2) * Real.exp (-α₀ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hz_le (Real.exp_pos _).le
    _ = ((3 * Cz + 1) * (n : ℝ) ^ 2 * Real.exp (-α * (n : ℝ))) * Real.exp (-α * (n : ℝ)) := by
          rw [hexp_split]; ring
    _ ≤ 1 * Real.exp (-α * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hN1_app (Real.exp_pos _).le
    _ = Real.exp (-α * (n : ℝ)) := one_mul _

/-- **Theorem `thm:fin1` (`main.tex:326-343`)**:
For speedup `c = 2` and any tree degree bound `k`, there exist constants `C > 0`, `α > 0`, `N₀`,
and `z : ℕ → ℕ` such that for any finite tree `T` on `n ≥ N₀` vertices of maximum degree `≤ k`,
any initial state, any `j > z n`, and any finite swap horizon `M ≥ (j + 1) * n ^ 2`, Algorithm 1
achieves `D_j ≤ C * n` with probability at least `1 - exp (-α * n)`. -/
theorem random_evolver_steady_state_dist (k : ℕ) :
    ∃ (C α : ℝ) (N₀ : ℕ) (z : ℕ → ℕ),
      0 < C ∧ 0 < α ∧
      ∀ {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype L]
        {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj] [Fintype T.edgeSet]
        [Nonempty T.edgeSet] {n : ℕ} (hn : 0 < n),
        Fintype.card V = n → N₀ ≤ n → (∀ v : V, T.degree v ≤ k) →
        ∀ (enum : Fin n ≃ L) (st₀ : ExecState T (trackingAlg T hn enum))
          (hinit : trackingPhase st₀ = 0) (e₀ : T.edgeSet) (j M : ℕ),
          z n < j → (j + 1) * n ^ 2 ≤ M →
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
              {f |
                let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
                C * (n : ℝ) < (iterStartDist hT E (le_refl 2) st₀ hinit j : ℝ)}).toReal ≤
            Real.exp (-α * (n : ℝ)) := by
  obtain ⟨C, C_len, α, N₀, z, hC0, _, hα0, hmain⟩ := random_evolver_steady_state_and_iterLen k
  refine ⟨C, α, N₀, z, hC0, hα0, ?_⟩
  intro V L _ _ _ _ T hT _ _ _ n hn hcard hN hdeg enum st₀ hinit e₀ j M hj hM
  exact (toOuterMeasure_uniformOfFintype_mono fun _ h ↦ Or.inl h).trans
    (hmain hT hn hcard hN hdeg enum st₀ hinit e₀ j M hj hM)

/-- **Intra-iteration Remark (`main.tex:347-348`)**:
For `c = 2`, degree bound `k`, and `j > z n`, `overallDist` remains `≤ C' * n` at every tick `t`
throughout iteration `j` (`iterTime j ≤ t ≤ iterTime (j + 1)`) with probability
`≥ 1 - exp (-α * n)`. -/
theorem random_evolver_intra_iteration_dist (k : ℕ) :
    ∃ (C' α : ℝ) (N₀ : ℕ) (z : ℕ → ℕ),
      0 < C' ∧ 0 < α ∧
      ∀ {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype L]
        {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj] [Fintype T.edgeSet]
        [Nonempty T.edgeSet] {n : ℕ} (hn : 0 < n),
        Fintype.card V = n → N₀ ≤ n → (∀ v : V, T.degree v ≤ k) →
        ∀ (enum : Fin n ≃ L) (st₀ : ExecState T (trackingAlg T hn enum))
          (hinit : trackingPhase st₀ = 0) (e₀ : T.edgeSet) (j M : ℕ),
          z n < j → (j + 1) * n ^ 2 ≤ M →
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
              {f |
                let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
                ∃ t, iterTime hT E (le_refl 2) st₀ hinit j ≤ t ∧
                  t ≤ iterTime hT E (le_refl 2) st₀ hinit (j + 1) ∧
                  C' * (n : ℝ) <
                    (overallDist T
                      (runExec hT (trackingAlg T hn enum) E 2 st₀ t).trueLabeling
                      (runExec hT (trackingAlg T hn enum) E 2 st₀ t).hypLabeling : ℝ)}).toReal ≤
            Real.exp (-α * (n : ℝ)) := by
  obtain ⟨C, C_len, α, N₀, z, hC0, hClen0, hα0, hmain⟩ := random_evolver_steady_state_and_iterLen k
  refine ⟨C + 2 * C_len + 1, α, max N₀ 1, z, by positivity, hα0, ?_⟩
  intro V L _ _ _ _ T hT _ _ _ n hn hcard hN hdeg enum st₀ hinit e₀ j M hj hM
  have hN0 : N₀ ≤ n := le_trans (le_max_left _ _) hN
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  refine (toOuterMeasure_uniformOfFintype_mono ?_).trans
    (hmain hT hn hcard hN0 hdeg enum st₀ hinit e₀ j M hj hM)
  intro f ⟨t, ht1, ht2, hgt⟩
  by_contra hgood
  dsimp only at hgood
  push Not at hgood
  rcases hgood with ⟨hD, hlen⟩
  let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
  change iterTime hT E (le_refl 2) st₀ hinit j ≤ t at ht1
  change t ≤ iterTime hT E (le_refl 2) st₀ hinit (j + 1) at ht2
  have hsub := (overallDist_runExec_sub_le hT (trackingAlg T hn enum) E (by norm_num : (0 : ℝ) < 2)
    st₀ ht1).1
  have hadd := iterTime_add_iterLen hT E (le_refl 2) st₀ hinit j
  have hdt : t - iterTime hT E (le_refl 2) st₀ hinit j ≤ iterLen hT E (le_refl 2) st₀ hinit j := by
    omega
  have hsw : 2 * (evolverSteps 2 t - evolverSteps 2 (iterTime hT E (le_refl 2) st₀ hinit j)) ≤
      iterLen hT E (le_refl 2) st₀ hinit j + 1 := by
    rw [evolverSteps_two, evolverSteps_two]; omega
  have hbound_nat :
      overallDist T (runExec hT (trackingAlg T hn enum) E 2 st₀ t).trueLabeling
          (runExec hT (trackingAlg T hn enum) E 2 st₀ t).hypLabeling ≤
        iterStartDist hT E (le_refl 2) st₀ hinit j +
          2 * iterLen hT E (le_refl 2) st₀ hinit j + 1 := by
    rw [iterStartDist_eq_overallDist]; omega
  have hboundR :
      (overallDist T (runExec hT (trackingAlg T hn enum) E 2 st₀ t).trueLabeling
          (runExec hT (trackingAlg T hn enum) E 2 st₀ t).hypLabeling : ℝ) ≤
        (iterStartDist hT E (le_refl 2) st₀ hinit j : ℝ) +
          2 * (iterLen hT E (le_refl 2) st₀ hinit j : ℝ) + 1 := by exact_mod_cast hbound_nat
  linarith

end TheoremFin1AndRemark

end Papers.arxiv_2203_16264

end
