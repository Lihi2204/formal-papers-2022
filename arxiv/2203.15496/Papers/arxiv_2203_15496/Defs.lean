module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.CountMin.Basic
public import CslibFrontier.DataStructure.CountMin.Probability
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Hypergraph.Cut
public import TauCeti.Combinatorics.Hypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Density
import Mathlib.Data.List.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Count-Min with Conservative Updates (`arXiv:2203.15496`)

This module formalizes the foundational objects and basic deterministic properties of
Éric Fusy and Gregory Kucherov, *Phase transition in count approximation by Count-Min sketch
with conservative updates* (`arXiv:2203.15496`, Sections 2–3 and Lemma 8):

- **Count-Min sketch guarantee (Theorem 1)**: Cormode–Muthukrishnan's
  additive-error bound derived from `CslibFrontier.DataStructure.CountMin.Probability`.
- **Single-array Count-Min and Conservative Update (Section 2)**: `cmArrayRun`, `cuArrayRun`,
  and the basic comparison `a(p) ≤ a_CU(p) ≤ a_CM(p)`.
- **CU-process on (marked) multi-hypergraphs (Sections 3 and 4.3)**: `cuStepMarked`,
  `cuRunMarked`, `cuCounter`, `cuEdgeCounter`, `occCount`, `relError`, `avgRelError`,
  using `PaperLib`'s `MultiHypergraph V E` carrier and `ℕ∞` counters for marked vertices.
- **No-isolated-maximum observation (Lemma 1)**: at every step `t`,
  every non-isolated vertex `v` is incident to an edge `e` with `c_e(t) = c_v(t)`, together
  with the graph (`k = 2`) corollary that vertex counters have no strict local maximum.
- **Monotonicity of CU-process (Lemma 8)**: pointwise monotonicity in
  initial values and subhypergraph counter upper bound `c'_v ≥ c_v`.
- **Finite uniform probability spaces**: `finsetProb`, `UniformSeq`, `balancedSeqs`,
  `erHypergraphs`, and the regular Count-Min `N`-balanced counter formula.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset

/-! ### Section 2: Count-Min sketch (Theorem 1) and array-level conservative update -/

section CountMin

variable {X Seed : Type*} [DecidableEq X] [Fintype Seed] [Nonempty Seed]

/-- **Theorem 1 (`\label{countmin}`, Cormode–Muthukrishnan 2005)**:
For `ε > 0`, `δ > 0`, and a Count-Min sketch with `k ≥ ln(1/δ)` independent two-universal hash
rows (`k ≥ 1`) of width `w ≥ e / ε` (total size `n = k * w`), the additive overestimate on any
fixed key `p` in stream `s` of total size `N = mass s` satisfies `a_CM(p) - a(p) ≤ ε * N` with
probability at least `1 - δ`. -/
theorem countMin_cormode_muthukrishnan
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {k w : ℕ} [NeZero k] (hk : Real.log (1 / δ) ≤ (k : ℝ))
    (hw : Real.exp 1 / ε ≤ (w : ℝ))
    (hash : Seed → X → Fin w)
    (hh : Cslib.Probability.IsTwoUniversal (Cslib.Probability.PMF.uniformOfFintype Seed) hash)
    (s : List (X × ℕ)) (p : X) :
    1 - δ ≤ (Finset.dens {seeds : Fin k → Seed |
      ((Cslib.DataStructure.CountMin.estimate (fun r ↦ hash (seeds r))
        (Cslib.DataStructure.CountMin.run (fun r ↦ hash (seeds r)) s) p : ℝ) -
        (Cslib.DataStructure.CountMin.frequency s p : ℝ)) ≤
        ε * (Cslib.DataStructure.CountMin.mass s : ℝ)} : ℝ) := by
  classical
  have hwpos : 0 < (w : ℝ) := lt_of_lt_of_le (div_pos (Real.exp_pos 1) hε) hw
  have : NeZero w := ⟨by exact_mod_cast hwpos.ne'⟩
  have hbad := Cslib.DataStructure.CountMin.dens_estimate_error_le (d := k) hash hh s p hε
  have hwe : Real.exp 1 ≤ (w : ℝ) * ε := (div_le_iff₀ hε).mp hw
  have hinv_le : ((w : ℝ) * ε)⁻¹ ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos 1) hwe
  have hpow_le : ((w : ℝ) * ε)⁻¹ ^ k ≤ δ := by
    calc ((w : ℝ) * ε)⁻¹ ^ k
        ≤ (Real.exp (-1)) ^ k :=
          pow_le_pow_left₀ (by positivity) hinv_le k
      _ = Real.exp (-(k : ℝ)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ Real.exp (-Real.log (1 / δ)) :=
          Real.exp_le_exp.mpr (neg_le_neg hk)
      _ = δ := by
          rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  let good : Finset (Fin k → Seed) := {seeds : Fin k → Seed |
    ((Cslib.DataStructure.CountMin.estimate (fun r ↦ hash (seeds r))
      (Cslib.DataStructure.CountMin.run (fun r ↦ hash (seeds r)) s) p : ℝ) -
      (Cslib.DataStructure.CountMin.frequency s p : ℝ)) ≤
      ε * (Cslib.DataStructure.CountMin.mass s : ℝ)}
  let bad : Finset (Fin k → Seed) := {seeds : Fin k → Seed |
    (Cslib.DataStructure.CountMin.frequency s p : ℝ) +
      ε * (Cslib.DataStructure.CountMin.mass s : ℝ) <
      (Cslib.DataStructure.CountMin.estimate (fun r ↦ hash (seeds r))
        (Cslib.DataStructure.CountMin.run (fun r ↦ hash (seeds r)) s) p : ℝ)}
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro seeds hg hb
    simp only [good, bad, mem_filter, mem_univ, true_and] at hg hb
    linarith
  have hunion : good ∪ bad = Finset.univ := by
    ext seeds
    simp only [good, bad, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases hle :
        (Cslib.DataStructure.CountMin.estimate (fun r ↦ hash (seeds r))
          (Cslib.DataStructure.CountMin.run (fun r ↦ hash (seeds r)) s) p : ℝ) -
        (Cslib.DataStructure.CountMin.frequency s p : ℝ) ≤
        ε * (Cslib.DataStructure.CountMin.mass s : ℝ)
    · exact Or.inl hle
    · exact Or.inr (by linarith)
  have hcard : good.card + bad.card = Fintype.card (Fin k → Seed) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin k → Seed) := by
    exact_mod_cast Fintype.card_pos
  have hsum : (Finset.dens good : ℝ) + (Finset.dens bad : ℝ) = 1 := by
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    rw [← add_div, ← Nat.cast_add, hcard, div_self hcard_pos.ne']
  have hbad_le : (Finset.dens bad : ℝ) ≤ δ := hbad.trans hpow_le
  linarith

/-! #### Single-array (Spectral Bloom filter) Count-Min and Conservative Update -/

variable {K : Type*} {k n : ℕ}

/-- The set of array positions hashed to by key `p` under `h : Fin k → K → Fin n`. -/
def hashImage (h : Fin k → K → Fin n) (p : K) : Finset (Fin n) :=
  Finset.univ.image (fun i ↦ h i p)

/-- Regular single-array Count-Min step: increment every counter in `hashImage h p` by `1`. -/
def cmArrayStep (h : Fin k → K → Fin n) (A : Fin n → ℕ) (p : K) : Fin n → ℕ :=
  fun pos ↦ if pos ∈ hashImage h p then A pos + 1 else A pos

/-- Run single-array Count-Min on a stream of keys starting from zero counters. -/
def cmArrayRun (h : Fin k → K → Fin n) (s : List K) : Fin n → ℕ :=
  s.foldl (cmArrayStep h) (fun _ ↦ 0)

/-- Minimum counter over the hash positions of key `p` (for `k ≥ 1`). -/
def arrayEstimate [NeZero k] (h : Fin k → K → Fin n) (A : Fin n → ℕ) (p : K) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A (h i p))

/-- Conservative update step on a single counter array: increment `A pos` by `1` iff
`pos ∈ hashImage h p` and `A pos` attains the minimum over `hashImage h p`. -/
def cuArrayStep [NeZero k] (h : Fin k → K → Fin n) (A : Fin n → ℕ) (p : K) : Fin n → ℕ :=
  fun pos ↦
    if pos ∈ hashImage h p ∧ A pos = arrayEstimate h A p then A pos + 1 else A pos

/-- Run conservative update on a single counter array starting from zero counters. -/
def cuArrayRun [NeZero k] (h : Fin k → K → Fin n) (s : List K) : Fin n → ℕ :=
  s.foldl (cuArrayStep h) (fun _ ↦ 0)

/-- Every counter under conservative update is bounded above by the corresponding regular
Count-Min counter (Section 2, L175–176). -/
theorem cuArrayRun_le_cmArrayRun [NeZero k] (h : Fin k → K → Fin n) (s : List K) (pos : Fin n) :
    cuArrayRun h s pos ≤ cmArrayRun h s pos := by
  have hgen : ∀ (A B : Fin n → ℕ), (∀ x, A x ≤ B x) →
      ∀ x, s.foldl (cuArrayStep h) A x ≤ s.foldl (cmArrayStep h) B x := by
    induction s with
    | nil => intro A B hAB x; exact hAB x
    | cons p s ih =>
      intro A B hAB x
      simp only [List.foldl_cons]
      refine ih _ _ (fun y ↦ ?_) x
      dsimp only [cuArrayStep, cmArrayStep]
      split_ifs with h1 h2 h3
      · exact Nat.add_le_add_right (hAB y) 1
      · exact absurd h1.1 h2
      · exact (hAB y).trans (Nat.le_succ _)
      · exact hAB y
  exact hgen _ _ (fun _ ↦ le_rfl) pos

/-- The conservative update estimate never exceeds the regular Count-Min estimate. -/
theorem cuArrayEstimate_le_cmArrayEstimate [NeZero k] (h : Fin k → K → Fin n) (s : List K)
    (p : K) :
    arrayEstimate h (cuArrayRun h s) p ≤ arrayEstimate h (cmArrayRun h s) p := by
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  exact (Finset.inf'_le (fun j ↦ cuArrayRun h s (h j p)) (Finset.mem_univ i)).trans
    (cuArrayRun_le_cmArrayRun h s (h i p))

/-- The conservative update estimate never underestimates the true occurrence count of key `p`
(Section 2, L175). -/
theorem count_le_cuArrayEstimate [DecidableEq K] [NeZero k] (h : Fin k → K → Fin n)
    (s : List K) (p : K) :
    s.count p ≤ arrayEstimate h (cuArrayRun h s) p := by
  have hgen : ∀ (A : Fin n → ℕ),
      arrayEstimate h A p + s.count p ≤ arrayEstimate h (s.foldl (cuArrayStep h) A) p := by
    induction s with
    | nil => intro A; simp
    | cons q s ih =>
      intro A
      simp only [List.foldl_cons, List.count_cons]
      have hstep : arrayEstimate h A p + (if q == p then 1 else 0) ≤
          arrayEstimate h (cuArrayStep h A q) p := by
        by_cases hqp : q = p
        · subst hqp
          simp only [beq_self_eq_true, ↓reduceIte]
          refine Finset.le_inf' _ _ fun i _ ↦ ?_
          dsimp only [cuArrayStep]
          have hmem : h i q ∈ hashImage h q :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hle : arrayEstimate h A q ≤ A (h i q) :=
            Finset.inf'_le (fun j ↦ A (h j q)) (Finset.mem_univ i)
          by_cases heq : A (h i q) = arrayEstimate h A q
          · simp [hmem, heq]
          · simp only [hmem, heq, and_false, ↓reduceIte]
            omega
        · simp only [beq_iff_eq.not.mpr hqp, Bool.false_eq_true, ↓reduceIte, add_zero]
          refine Finset.le_inf' _ _ fun i _ ↦ ?_
          dsimp only [cuArrayStep]
          have hle : arrayEstimate h A p ≤ A (h i p) :=
            Finset.inf'_le (fun j ↦ A (h j p)) (Finset.mem_univ i)
          split_ifs <;> omega
      calc arrayEstimate h A p + (s.count p + if q == p then 1 else 0)
          = (arrayEstimate h A p + if q == p then 1 else 0) + s.count p := by omega
        _ ≤ arrayEstimate h (cuArrayStep h A q) p + s.count p :=
            Nat.add_le_add_right hstep _
        _ ≤ arrayEstimate h (s.foldl (cuArrayStep h) (cuArrayStep h A q)) p := ih _
  simpa [cuArrayRun, arrayEstimate] using hgen (fun _ ↦ 0)

end CountMin

/-! ### Section 3 & 4.3: CU-process on (marked) multi-hypergraphs -/

section CUProcess

variable {V E : Type*}

private lemma enat_add_one_le_of_lt {a b : ℕ∞} (h : a < b) : a + 1 ≤ b := by
  cases a with
  | top => exact absurd h not_top_lt
  | coe n =>
    cases b with
    | top => exact le_top
    | coe m =>
      have hnm : n < m := Nat.cast_lt.mp h
      exact_mod_cast Nat.succ_le_of_lt hnm

/-- Minimum counter value (in `ℕ∞`) among the vertices incident to edge `e` in `H`. -/
noncomputable def edgeMinMarked (H : MultiHypergraph V E) (f : V → ℕ∞) (e : E) : ℕ∞ :=
  (H.inc e).inf f

/-- One step of the CU-process on `H` with `ℕ∞`-valued vertex counters (marked vertices hold
`⊤`, unmarked vertices hold finite `ℕ` counters). -/
noncomputable def cuStepMarked (H : MultiHypergraph V E) (f : V → ℕ∞) (e : E) : V → ℕ∞ :=
  fun v ↦ @ite ℕ∞ (v ∈ H.inc e ∧ f v = edgeMinMarked H f e) (Classical.dec _) (f v + 1) (f v)

/-- Running the marked CU-process on `H` from initial assignment `f₀ : V → ℕ∞` over an edge
sequence `seq : List E`. -/
noncomputable def cuRunMarked (H : MultiHypergraph V E) (f₀ : V → ℕ∞) (seq : List E) : V → ℕ∞ :=
  seq.foldl (cuStepMarked H) f₀

/-- Initial counter assignment for a marked hypergraph: `⊤` on `marked`, `0` elsewhere. -/
noncomputable def initMarked (marked : Finset V) : V → ℕ∞ :=
  fun v ↦ @ite ℕ∞ (v ∈ marked) (Classical.dec _) ⊤ 0

/-- State of the marked CU-process after `t` steps of `seq`. -/
noncomputable def cuMarkedState (H : MultiHypergraph V E) (marked : Finset V)
    (seq : List E) (t : ℕ) : V → ℕ∞ :=
  cuRunMarked H (initMarked marked) (seq.take t)

/-- Natural-number counter value of vertex `v` after `t` steps of the marked CU-process. -/
noncomputable def cuMarkedCounter (H : MultiHypergraph V E) (marked : Finset V)
    (seq : List E) (t : ℕ) (v : V) : ℕ :=
  (cuMarkedState H marked seq t v).toNat

/-- Counter `c_v(t)` of vertex `v` after `t` steps of the ordinary (unmarked) CU-process. -/
noncomputable def cuCounter (H : MultiHypergraph V E) (seq : List E) (t : ℕ) (v : V) : ℕ :=
  cuMarkedCounter H ∅ seq t v

/-- Edge counter `c_e(t) = min_{v ∈ e} c_v(t)` after `t` steps of the ordinary CU-process. -/
noncomputable def cuEdgeCounter (H : MultiHypergraph V E) (seq : List E) (t : ℕ) (e : E) : ℕ :=
  (edgeMinMarked H (cuMarkedState H ∅ seq t) e).toNat

/-- Number of occurrences `o_e(t)` of edge `e` in the first `t` steps of `seq`. -/
noncomputable def occCount (seq : List E) (t : ℕ) (e : E) : ℕ :=
  @List.count E (@instBEqOfDecidableEq E (Classical.decEq E)) e (seq.take t)

/-- Relative error `R_e(t) = (c_e(t) - o_e(t)) / o_e(t)` of edge `e` at time `t`. -/
noncomputable def relError (H : MultiHypergraph V E) (seq : List E) (t : ℕ) (e : E) : ℝ :=
  ((cuEdgeCounter H seq t e : ℝ) - (occCount seq t e : ℝ)) / (occCount seq t e : ℝ)

/-- Average relative error `err(H) = (1 / |E|) ∑_{e ∈ E} R_e(t)` over edges of `H`. -/
noncomputable def avgRelError (H : MultiHypergraph V E) (seq : List E) (t : ℕ) : ℝ :=
  (1 / (H.edges.card : ℝ)) * ∑ e ∈ H.edges, relError H seq t e

/-- Filter a sequence of edges to those belonging to a subset `E'`. -/
noncomputable def filterSeq (E' : Finset E) (seq : List E) : List E :=
  seq.filter fun e ↦ @decide (e ∈ E') (Classical.dec _)

@[simp]
theorem filterSeq_nil (E' : Finset E) : filterSeq E' [] = [] := by
  rfl

theorem filterSeq_cons_of_mem {E' : Finset E} {e : E} (he : e ∈ E') (s : List E) :
    filterSeq E' (e :: s) = e :: filterSeq E' s := by
  dsimp only [filterSeq]
  rw [List.filter_cons]
  have hdec : @decide (e ∈ E') (Classical.dec _) = true := by
    rw [@decide_eq_true_iff _ (Classical.dec _)]
    exact he
  rw [hdec]
  rfl

theorem filterSeq_cons_of_notMem {E' : Finset E} {e : E} (he : e ∉ E') (s : List E) :
    filterSeq E' (e :: s) = filterSeq E' s := by
  dsimp only [filterSeq]
  rw [List.filter_cons]
  have hdec : @decide (e ∈ E') (Classical.dec _) = false := by
    rw [@decide_eq_false_iff_not _ (Classical.dec _)]
    exact he
  rw [hdec]
  rfl

theorem mem_filterSeq_iff {E' : Finset E} {seq : List E} {e : E} :
    e ∈ filterSeq E' seq ↔ e ∈ seq ∧ e ∈ E' := by
  dsimp only [filterSeq]
  rw [List.mem_filter, @decide_eq_true_iff _ (Classical.dec _)]

/-- Evaluation of `filterSeq` using any `[DecidableEq E]`. -/
theorem filterSeq_eq_filter [DecidableEq E] (E' : Finset E) (seq : List E) :
    filterSeq E' seq = seq.filter (fun e ↦ decide (e ∈ E')) := by
  dsimp only [filterSeq]
  congr 1
  funext e
  by_cases h : e ∈ E'
  · rw [decide_eq_true h, (@decide_eq_true_iff _ (Classical.dec _)).mpr h]
  · rw [decide_eq_false h, (@decide_eq_false_iff_not _ (Classical.dec _)).mpr h]

/-- Unfolding lemma for `relError`. -/
theorem relError_eq_div (H : MultiHypergraph V E) (seq : List E) (t : ℕ) (e : E) :
    relError H seq t e =
      ((cuEdgeCounter H seq t e : ℝ) - (occCount seq t e : ℝ)) / (occCount seq t e : ℝ) := by
  rfl

/-- Unfolding lemma for `avgRelError`. -/
theorem avgRelError_eq_sum (H : MultiHypergraph V E) (seq : List E) (t : ℕ) :
    avgRelError H seq t = (1 / (H.edges.card : ℝ)) * ∑ e ∈ H.edges, relError H seq t e := by
  rfl

/-- Evaluation of `initMarked` on a marked vertex. -/
theorem initMarked_of_mem {marked : Finset V} {v : V} (hv : v ∈ marked) :
    initMarked marked v = ⊤ := by
  dsimp only [initMarked]
  split_ifs
  rfl

/-- Evaluation of `initMarked` on an unmarked vertex. -/
theorem initMarked_of_notMem {marked : Finset V} {v : V} (hv : v ∉ marked) :
    initMarked marked v = 0 := by
  dsimp only [initMarked]
  split_ifs
  rfl

/-- Evaluation of `cuStepMarked` when vertex `v` is incremented. -/
theorem cuStepMarked_of_min (H : MultiHypergraph V E) (f : V → ℕ∞) {e : E} {v : V}
    (hv : v ∈ H.inc e) (hmin : f v = edgeMinMarked H f e) :
    cuStepMarked H f e v = f v + 1 := by
  dsimp only [cuStepMarked]
  split_ifs with h
  · rfl
  · exact absurd ⟨hv, hmin⟩ h

/-- Evaluation of `cuStepMarked` when vertex `v` is not incremented. -/
theorem cuStepMarked_of_not_min (H : MultiHypergraph V E) (f : V → ℕ∞) {e : E} {v : V}
    (hnot : ¬ (v ∈ H.inc e ∧ f v = edgeMinMarked H f e)) :
    cuStepMarked H f e v = f v := by
  dsimp only [cuStepMarked]
  split_ifs
  rfl

/-- `edgeMinMarked H f e ≤ f v` whenever `v ∈ H.inc e`. -/
theorem edgeMinMarked_le {H : MultiHypergraph V E} {f : V → ℕ∞} {e : E} {v : V}
    (hv : v ∈ H.inc e) : edgeMinMarked H f e ≤ f v :=
  Finset.inf_le hv

/-- Characterization of lower bounds on `edgeMinMarked`. -/
theorem le_edgeMinMarked_iff {H : MultiHypergraph V E} {f : V → ℕ∞} {e : E} {x : ℕ∞} :
    x ≤ edgeMinMarked H f e ↔ ∀ v ∈ H.inc e, x ≤ f v :=
  Finset.le_inf_iff

/-- `cuCounter` is the unmarked specialization of `cuMarkedCounter`. -/
theorem cuCounter_eq_cuMarkedCounter_empty (H : MultiHypergraph V E) (seq : List E) (t : ℕ)
    (v : V) : cuCounter H seq t v = cuMarkedCounter H ∅ seq t v := by
  rfl

/-- `edgeMinMarked` is monotone in the counter assignment `f`. -/
theorem edgeMinMarked_mono {H : MultiHypergraph V E} {f g : V → ℕ∞} (hfg : ∀ v, f v ≤ g v)
    (e : E) : edgeMinMarked H f e ≤ edgeMinMarked H g e :=
  Finset.inf_mono_fun fun v _ ↦ hfg v

/-- `cuStepMarked` never decreases any vertex counter. -/
theorem le_cuStepMarked (H : MultiHypergraph V E) (f : V → ℕ∞) (e : E) (v : V) :
    f v ≤ cuStepMarked H f e v := by
  dsimp only [cuStepMarked]
  split_ifs
  · exact le_self_add
  · exact le_rfl

/-- `cuStepMarked` increases any vertex counter by at most `1`. -/
theorem cuStepMarked_le_add_one (H : MultiHypergraph V E) (f : V → ℕ∞) (e : E) (v : V) :
    cuStepMarked H f e v ≤ f v + 1 := by
  dsimp only [cuStepMarked]
  split_ifs
  · exact le_rfl
  · exact le_self_add

/-- Vertices not incident to `e` are unchanged by `cuStepMarked H f e`. -/
theorem cuStepMarked_of_notMem (H : MultiHypergraph V E) (f : V → ℕ∞) {e : E} {v : V}
    (hv : v ∉ H.inc e) : cuStepMarked H f e v = f v :=
  cuStepMarked_of_not_min H f fun h ↦ hv h.1

/-- Marked vertices (`f v = ⊤`) remain `⊤` after `cuStepMarked`. -/
theorem cuStepMarked_top (H : MultiHypergraph V E) (f : V → ℕ∞) (e : E) {v : V}
    (hv : f v = ⊤) : cuStepMarked H f e v = ⊤ := by
  dsimp only [cuStepMarked]
  split_ifs
  · simp [hv]
  · exact hv

/-- Finite counters (`f v ≠ ⊤`) remain finite after `cuStepMarked`. -/
theorem cuStepMarked_ne_top (H : MultiHypergraph V E) (f : V → ℕ∞) (e : E) {v : V}
    (hv : f v ≠ ⊤) : cuStepMarked H f e v ≠ ⊤ := by
  dsimp only [cuStepMarked]
  split_ifs
  · simp [hv]
  · exact hv

/-- After updating edge `e`, its minimum counter increases by `1`. -/
theorem edgeMinMarked_cuStepMarked_self (H : MultiHypergraph V E) (f : V → ℕ∞) (e : E) :
    edgeMinMarked H (cuStepMarked H f e) e = edgeMinMarked H f e + 1 := by
  by_cases hne : (H.inc e).Nonempty
  · apply le_antisymm
    · obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf (H.inc e) hne f
      have hmin' : f v = edgeMinMarked H f e := hmin.symm
      have hstep : cuStepMarked H f e v = edgeMinMarked H f e + 1 := by
        rw [cuStepMarked_of_min H f hv hmin', hmin']
      exact (edgeMinMarked_le hv).trans hstep.le
    · refine Finset.le_inf fun v hv ↦ ?_
      by_cases heq : f v = edgeMinMarked H f e
      · rw [cuStepMarked_of_min H f hv heq, heq]
      · rw [cuStepMarked_of_not_min H f fun h ↦ heq h.2]
        have hlt : edgeMinMarked H f e < f v :=
          lt_of_le_of_ne (edgeMinMarked_le hv) (Ne.symm heq)
        exact enat_add_one_le_of_lt hlt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [edgeMinMarked, hne]

/-- **Single-step monotonicity** of the CU-process on `ℕ∞`-valued counters. -/
theorem cuStepMarked_mono (H : MultiHypergraph V E) {f g : V → ℕ∞} (hfg : ∀ v, f v ≤ g v)
    (e : E) (v : V) : cuStepMarked H f e v ≤ cuStepMarked H g e v := by
  dsimp only [cuStepMarked]
  split_ifs with hf hg
  · exact add_le_add (hfg v) le_rfl
  · have hmin : edgeMinMarked H f e ≤ edgeMinMarked H g e := edgeMinMarked_mono hfg e
    have hlt : edgeMinMarked H g e < g v := by
      have hle : edgeMinMarked H g e ≤ g v := edgeMinMarked_le hf.1
      have hne : g v ≠ edgeMinMarked H g e := fun h ↦ hg ⟨hf.1, h⟩
      exact lt_of_le_of_ne hle (Ne.symm hne)
    calc f v + 1 = edgeMinMarked H f e + 1 := by rw [hf.2]
      _ ≤ edgeMinMarked H g e + 1 := add_le_add hmin le_rfl
      _ ≤ g v := enat_add_one_le_of_lt hlt
  · exact (hfg v).trans le_self_add
  · exact hfg v

/-- `cuRunMarked` is empty-sequence identity. -/
@[simp]
theorem cuRunMarked_nil (H : MultiHypergraph V E) (f₀ : V → ℕ∞) :
    cuRunMarked H f₀ [] = f₀ := by
  rfl

/-- `cuRunMarked` distributes over list append. -/
theorem cuRunMarked_append (H : MultiHypergraph V E) (f₀ : V → ℕ∞) (s₁ s₂ : List E) :
    cuRunMarked H f₀ (s₁ ++ s₂) = cuRunMarked H (cuRunMarked H f₀ s₁) s₂ :=
  List.foldl_append

/-- Single-step append law for `cuRunMarked`. -/
theorem cuRunMarked_concat (H : MultiHypergraph V E) (f₀ : V → ℕ∞) (s : List E) (e : E) :
    cuRunMarked H f₀ (s ++ [e]) = cuStepMarked H (cuRunMarked H f₀ s) e := by
  simp [cuRunMarked, List.foldl_append]

/-- **Full monotonicity of `cuRunMarked`** in initial assignments (proof of Lemma 8, L684). -/
theorem cuRunMarked_mono (H : MultiHypergraph V E) {f₀ g₀ : V → ℕ∞} (hfg : ∀ v, f₀ v ≤ g₀ v)
    (seq : List E) (v : V) : cuRunMarked H f₀ seq v ≤ cuRunMarked H g₀ seq v := by
  induction seq generalizing f₀ g₀ with
  | nil => exact hfg v
  | cons e s ih =>
    simp only [cuRunMarked, List.foldl_cons]
    exact ih (fun u ↦ cuStepMarked_mono H hfg e u)

/-- Counters never decrease along a run. -/
theorem le_cuRunMarked (H : MultiHypergraph V E) (f₀ : V → ℕ∞) (seq : List E) (v : V) :
    f₀ v ≤ cuRunMarked H f₀ seq v := by
  induction seq generalizing f₀ with
  | nil => exact le_rfl
  | cons e s ih =>
    simp only [cuRunMarked, List.foldl_cons]
    exact (le_cuStepMarked H f₀ e v).trans (ih _)

/-- Marked vertices stay `⊤` throughout `cuRunMarked`. -/
theorem cuRunMarked_eq_top (H : MultiHypergraph V E) (f₀ : V → ℕ∞) (seq : List E) {v : V}
    (hv : f₀ v = ⊤) : cuRunMarked H f₀ seq v = ⊤ := by
  induction seq generalizing f₀ with
  | nil => exact hv
  | cons e s ih =>
    simp only [cuRunMarked, List.foldl_cons]
    exact ih _ (cuStepMarked_top H f₀ e hv)

/-- Unmarked vertices stay finite (`≠ ⊤`) throughout `cuRunMarked`. -/
theorem cuRunMarked_ne_top (H : MultiHypergraph V E) (f₀ : V → ℕ∞) (seq : List E) {v : V}
    (hv : f₀ v ≠ ⊤) : cuRunMarked H f₀ seq v ≠ ⊤ := by
  induction seq generalizing f₀ with
  | nil => exact hv
  | cons e s ih =>
    simp only [cuRunMarked, List.foldl_cons]
    exact ih _ (cuStepMarked_ne_top H f₀ e hv)

/-- Unmarked vertices never hit `⊤` in `cuMarkedState`. -/
theorem cuMarkedState_ne_top (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    (t : ℕ) {v : V} (hv : v ∉ marked) : cuMarkedState H marked seq t v ≠ ⊤ := by
  refine cuRunMarked_ne_top H (initMarked marked) (seq.take t) ?_
  rw [initMarked_of_notMem hv]
  exact ENat.zero_ne_top

/-- Marked vertices stay `⊤` in `cuMarkedState`. -/
theorem cuMarkedState_eq_top (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    (t : ℕ) {v : V} (hv : v ∈ marked) : cuMarkedState H marked seq t v = ⊤ := by
  refine cuRunMarked_eq_top H (initMarked marked) (seq.take t) ?_
  exact initMarked_of_mem hv

/-- Casting `cuMarkedCounter` back to `ℕ∞` recovers `cuMarkedState` on unmarked vertices. -/
theorem coe_cuMarkedCounter (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    (t : ℕ) {v : V} (hv : v ∉ marked) :
    (cuMarkedCounter H marked seq t v : ℕ∞) = cuMarkedState H marked seq t v :=
  ENat.natCast_toNat (cuMarkedState_ne_top H marked seq t hv)

/-- Casting `cuCounter` back to `ℕ∞` always recovers `cuMarkedState H ∅`. -/
theorem coe_cuCounter (H : MultiHypergraph V E) (seq : List E) (t : ℕ) (v : V) :
    (cuCounter H seq t v : ℕ∞) = cuMarkedState H ∅ seq t v :=
  coe_cuMarkedCounter H ∅ seq t (Finset.notMem_empty v)

/-- At `t = 0`, every unmarked counter is `0`. -/
@[simp]
theorem cuMarkedCounter_zero (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    {v : V} (hv : v ∉ marked) : cuMarkedCounter H marked seq 0 v = 0 := by
  dsimp only [cuMarkedCounter, cuMarkedState]
  rw [List.take_zero, cuRunMarked_nil, initMarked_of_notMem hv]
  rfl

/-- At `t = 0`, every ordinary counter is `0`. -/
@[simp]
theorem cuCounter_zero (H : MultiHypergraph V E) (seq : List E) (v : V) :
    cuCounter H seq 0 v = 0 :=
  cuMarkedCounter_zero H ∅ seq (Finset.notMem_empty v)

/-- Monotonicity of `cuMarkedState` in time `t`. -/
theorem cuMarkedState_mono (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (v : V) :
    cuMarkedState H marked seq t₁ v ≤ cuMarkedState H marked seq t₂ v := by
  have htake : seq.take t₂ = seq.take t₁ ++ (seq.drop t₁).take (t₂ - t₁) := by
    have h1 : seq.take t₂ = (seq.take t₂).take t₁ ++ (seq.take t₂).drop t₁ :=
      (List.take_append_drop t₁ _).symm
    rw [h1, List.take_take, Nat.min_eq_left ht, List.drop_take]
  rw [cuMarkedState, cuMarkedState, htake, cuRunMarked_append]
  exact le_cuRunMarked H _ _ v

/-- Monotonicity of `cuMarkedCounter` in time `t` for unmarked vertices. -/
theorem cuMarkedCounter_mono (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {v : V} (hv : v ∉ marked) :
    cuMarkedCounter H marked seq t₁ v ≤ cuMarkedCounter H marked seq t₂ v := by
  rw [← Nat.cast_le (α := ℕ∞), coe_cuMarkedCounter H marked seq t₁ hv,
    coe_cuMarkedCounter H marked seq t₂ hv]
  exact cuMarkedState_mono H marked seq ht v

/-- Monotonicity of `cuCounter` in time `t`. -/
theorem cuCounter_mono (H : MultiHypergraph V E) (seq : List E) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (v : V) : cuCounter H seq t₁ v ≤ cuCounter H seq t₂ v :=
  cuMarkedCounter_mono H ∅ seq ht (Finset.notMem_empty v)

/-- Step relation for `cuMarkedState` at `t + 1` when `t < seq.length`. -/
theorem cuMarkedState_succ (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    {t : ℕ} (ht : t < seq.length) :
    cuMarkedState H marked seq (t + 1) =
      cuStepMarked H (cuMarkedState H marked seq t) seq[t] := by
  rw [cuMarkedState, cuMarkedState, List.take_succ_eq_append_getElem ht, cuRunMarked_concat]

/-- `occCount` equals `List.count` for any `[DecidableEq E]`. -/
theorem occCount_eq_count [DecidableEq E] (seq : List E) (t : ℕ) (e : E) :
    occCount seq t e = (seq.take t).count e := by
  dsimp only [occCount]
  congr 1
  exact congrArg (@instBEqOfDecidableEq E) (Subsingleton.elim _ _)

/-- Step relation for `occCount` when `seq[t] = e`. -/
theorem occCount_succ_of_eq (seq : List E) {t : ℕ} (ht : t < seq.length) {e : E}
    (he : seq[t] = e) : occCount seq (t + 1) e = occCount seq t e + 1 := by
  classical
  rw [occCount_eq_count, occCount_eq_count, List.take_succ_eq_append_getElem ht,
    List.count_append, List.count_singleton]
  simp [he]

/-- Step relation for `occCount` when `seq[t] ≠ e`. -/
theorem occCount_succ_of_ne (seq : List E) {t : ℕ} (ht : t < seq.length) {e : E}
    (he : seq[t] ≠ e) : occCount seq (t + 1) e = occCount seq t e := by
  classical
  rw [occCount_eq_count, occCount_eq_count, List.take_succ_eq_append_getElem ht,
    List.count_append, List.count_singleton]
  simp [he]

/-- `occCount` at `t = 0` is `0`. -/
@[simp]
theorem occCount_zero (seq : List E) (e : E) : occCount seq 0 e = 0 := by
  dsimp only [occCount]
  rw [List.take_zero]
  rfl

/-- `occCount` is constant once `t ≥ seq.length`. -/
theorem occCount_succ_of_le (seq : List E) {t : ℕ} (ht : seq.length ≤ t) (e : E) :
    occCount seq (t + 1) e = occCount seq t e := by
  have heq : seq.take (t + 1) = seq.take t := by
    rw [List.take_of_length_le (by omega), List.take_of_length_le ht]
  simp [occCount, heq]

/-- `cuMarkedCounter` is constant once `t ≥ seq.length`. -/
theorem cuMarkedCounter_succ_of_le (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    {t : ℕ} (ht : seq.length ≤ t) (v : V) :
    cuMarkedCounter H marked seq (t + 1) v = cuMarkedCounter H marked seq t v := by
  have heq : seq.take (t + 1) = seq.take t := by
    rw [List.take_of_length_le (by omega), List.take_of_length_le ht]
  simp [cuMarkedCounter, cuMarkedState, heq]

/-- If an unmarked vertex counter strictly increases from step `t` to `t + 1`, then
`t < seq.length`, `v` is incident to `seq[t]`, and `c_v(t)` achieves the minimum over
`H.inc seq[t]`. -/
theorem cuMarkedCounter_lt_succ_imp (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    {t : ℕ} {v : V} (hv : v ∉ marked)
    (hlt : cuMarkedCounter H marked seq t v < cuMarkedCounter H marked seq (t + 1) v) :
    ∃ ht : t < seq.length, v ∈ H.inc seq[t] ∧
      ∀ u ∈ H.inc seq[t], u ∉ marked →
        cuMarkedCounter H marked seq t v ≤ cuMarkedCounter H marked seq t u := by
  have ht : t < seq.length := by
    by_contra hnot
    rw [cuMarkedCounter_succ_of_le H marked seq (Nat.le_of_not_lt hnot) v] at hlt
    exact Nat.lt_irrefl _ hlt
  refine ⟨ht, ?_⟩
  by_contra hnot
  have hnot_min : ¬ (v ∈ H.inc seq[t] ∧
      cuMarkedState H marked seq t v = edgeMinMarked H (cuMarkedState H marked seq t) seq[t]) := by
    rintro ⟨hv_inc, hmin⟩
    apply hnot
    refine ⟨hv_inc, fun u hu hu_unm ↦ ?_⟩
    rw [← Nat.cast_le (α := ℕ∞), coe_cuMarkedCounter H marked seq t hv,
      coe_cuMarkedCounter H marked seq t hu_unm, hmin]
    exact edgeMinMarked_le hu
  have hst : cuMarkedState H marked seq (t + 1) v = cuMarkedState H marked seq t v := by
    rw [cuMarkedState_succ H marked seq ht, cuStepMarked_of_not_min H _ hnot_min]
  have hct : cuMarkedCounter H marked seq (t + 1) v = cuMarkedCounter H marked seq t v := by
    simp [cuMarkedCounter, hst]
  omega

/-- Each step increases `cuMarkedCounter` on an unmarked vertex by at most `1`. -/
theorem cuMarkedCounter_succ_le (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    (t : ℕ) {v : V} (hv : v ∉ marked) :
    cuMarkedCounter H marked seq (t + 1) v ≤ cuMarkedCounter H marked seq t v + 1 := by
  by_cases ht : t < seq.length
  · rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one,
      coe_cuMarkedCounter H marked seq (t + 1) hv, coe_cuMarkedCounter H marked seq t hv,
      cuMarkedState_succ H marked seq ht]
    exact cuStepMarked_le_add_one H _ _ v
  · have heq : seq.take (t + 1) = seq.take t := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have : cuMarkedCounter H marked seq (t + 1) v = cuMarkedCounter H marked seq t v := by
      simp [cuMarkedCounter, cuMarkedState, heq]
    omega

/-- Edge counter is bounded below by the number of occurrences of that edge:
`(occCount seq t e : ℕ∞) ≤ edgeMinMarked H (cuMarkedState H marked seq t) e` for every edge `e`. -/
theorem occCount_le_edgeMinMarked (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    (t : ℕ) (e : E) :
    (occCount seq t e : ℕ∞) ≤ edgeMinMarked H (cuMarkedState H marked seq t) e := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t < seq.length
    · rw [cuMarkedState_succ H marked seq ht]
      by_cases he : seq[t] = e
      · rw [occCount_succ_of_eq seq ht he, he, edgeMinMarked_cuStepMarked_self,
          Nat.cast_add, Nat.cast_one]
        exact add_le_add ih le_rfl
      · rw [occCount_succ_of_ne seq ht he]
        exact ih.trans (edgeMinMarked_mono (le_cuStepMarked H _ _) e)
    · have heq : seq.take (t + 1) = seq.take t := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have h1 : occCount seq (t + 1) e = occCount seq t e := by simp [occCount, heq]
      have h2 : cuMarkedState H marked seq (t + 1) = cuMarkedState H marked seq t := by
        simp [cuMarkedState, heq]
      rw [h1, h2]
      exact ih

/-- Every unmarked vertex incident to edge `e` has counter at least `occCount seq t e`. -/
theorem occCount_le_cuMarkedCounter (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    (t : ℕ) {e : E} {v : V} (hv_inc : v ∈ H.inc e) (hv_unm : v ∉ marked) :
    occCount seq t e ≤ cuMarkedCounter H marked seq t v := by
  rw [← Nat.cast_le (α := ℕ∞), coe_cuMarkedCounter H marked seq t hv_unm]
  exact (occCount_le_edgeMinMarked H marked seq t e).trans (edgeMinMarked_le hv_inc)

/-- For an ordinary (unmarked) hypergraph and nonempty edge `e`, `edgeMinMarked ≠ ⊤`. -/
theorem edgeMinMarked_ne_top_unmarked (H : MultiHypergraph V E) (seq : List E) (t : ℕ) {e : E}
    (hne : (H.inc e).Nonempty) :
    edgeMinMarked H (cuMarkedState H ∅ seq t) e ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hne
  intro htop
  have hle := edgeMinMarked_le (f := cuMarkedState H ∅ seq t) hv
  rw [htop, top_le_iff] at hle
  exact cuMarkedState_ne_top H ∅ seq t (Finset.notMem_empty v) hle

/-- Casting `cuEdgeCounter` back to `ℕ∞` recovers `edgeMinMarked` for nonempty edges. -/
theorem coe_cuEdgeCounter (H : MultiHypergraph V E) (seq : List E) (t : ℕ) {e : E}
    (hne : (H.inc e).Nonempty) :
    (cuEdgeCounter H seq t e : ℕ∞) = edgeMinMarked H (cuMarkedState H ∅ seq t) e :=
  ENat.natCast_toNat (edgeMinMarked_ne_top_unmarked H seq t hne)

/-- `cuEdgeCounter H seq t e` equals the minimum of `cuCounter H seq t v` over `v ∈ H.inc e`. -/
theorem cuEdgeCounter_eq_inf' (H : MultiHypergraph V E) (seq : List E) (t : ℕ) {e : E}
    (hne : (H.inc e).Nonempty) :
    cuEdgeCounter H seq t e = (H.inc e).inf' hne (cuCounter H seq t) := by
  apply le_antisymm
  · refine Finset.le_inf' hne _ fun v hv ↦ ?_
    rw [← Nat.cast_le (α := ℕ∞), coe_cuEdgeCounter H seq t hne, coe_cuCounter H seq t v]
    exact edgeMinMarked_le hv
  · obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf (H.inc e) hne (cuMarkedState H ∅ seq t)
    have hcv : cuCounter H seq t v = cuEdgeCounter H seq t e := by
      rw [← Nat.cast_inj (R := ℕ∞), coe_cuCounter, coe_cuEdgeCounter H seq t hne]
      exact hmin.symm
    rw [← hcv]
    exact Finset.inf'_le (cuCounter H seq t) hv

/-- In an ordinary hypergraph, `occCount seq t e ≤ cuEdgeCounter H seq t e` for nonempty edges. -/
theorem occCount_le_cuEdgeCounter (H : MultiHypergraph V E) (seq : List E) (t : ℕ) {e : E}
    (hne : (H.inc e).Nonempty) :
    occCount seq t e ≤ cuEdgeCounter H seq t e := by
  rw [← Nat.cast_le (α := ℕ∞), coe_cuEdgeCounter H seq t hne]
  exact occCount_le_edgeMinMarked H ∅ seq t e

/-- `cuEdgeCounter H seq t e ≤ cuCounter H seq t v` whenever `v ∈ H.inc e`. -/
theorem cuEdgeCounter_le_cuCounter (H : MultiHypergraph V E) (seq : List E) (t : ℕ)
    {e : E} {v : V} (hv : v ∈ H.inc e) :
    cuEdgeCounter H seq t e ≤ cuCounter H seq t v := by
  rw [cuEdgeCounter_eq_inf' H seq t ⟨v, hv⟩]
  exact Finset.inf'_le (cuCounter H seq t) hv

/-- The relative error `relError H seq t e` is always nonnegative for nonempty edges. -/
theorem relError_nonneg (H : MultiHypergraph V E) (seq : List E) (t : ℕ) {e : E}
    (hne : (H.inc e).Nonempty) : 0 ≤ relError H seq t e := by
  dsimp only [relError]
  have hle : (occCount seq t e : ℝ) ≤ (cuEdgeCounter H seq t e : ℝ) := by
    exact_mod_cast occCount_le_cuEdgeCounter H seq t hne
  exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg _)

/-- For a leaf (unmarked vertex `v` incident only to a single edge `e`), the counter equals the
occurrence count `c_v(t) = o_e(t)` (used in Sections 4.1.1 and 4.3). -/
theorem cuMarkedCounter_eq_occCount_of_unique_edge (H : MultiHypergraph V E) (marked : Finset V)
    (seq : List E) (t : ℕ) {v : V} {e : E}
    (hseq : ∀ e' ∈ seq, e' ∈ H.edges)
    (hv_unm : v ∉ marked) (hv_inc : v ∈ H.inc e)
    (huniq : ∀ e' ∈ H.edges, v ∈ H.inc e' → e' = e) :
    cuMarkedCounter H marked seq t v = occCount seq t e := by
  apply le_antisymm
  · induction t with
    | zero => simp [hv_unm]
    | succ t ih =>
      by_cases ht : t < seq.length
      · by_cases he : seq[t] = e
        · rw [occCount_succ_of_eq seq ht he]
          exact (cuMarkedCounter_succ_le H marked seq t hv_unm).trans (Nat.add_le_add_right ih 1)
        · rw [occCount_succ_of_ne seq ht he]
          have hmem : seq[t] ∈ H.edges := hseq _ (List.getElem_mem ht)
          have hnot : v ∉ H.inc seq[t] := fun hv' ↦ he (huniq _ hmem hv')
          have hst : cuMarkedState H marked seq (t + 1) v = cuMarkedState H marked seq t v := by
            rw [cuMarkedState_succ H marked seq ht, cuStepMarked_of_notMem H _ hnot]
          have hct : cuMarkedCounter H marked seq (t + 1) v =
              cuMarkedCounter H marked seq t v := by
            simp [cuMarkedCounter, hst]
          rw [hct]
          exact ih
      · have heq : seq.take (t + 1) = seq.take t := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        have h1 : cuMarkedCounter H marked seq (t + 1) v = cuMarkedCounter H marked seq t v := by
          simp [cuMarkedCounter, cuMarkedState, heq]
        have h2 : occCount seq (t + 1) e = occCount seq t e := by simp [occCount, heq]
        rw [h1, h2]
        exact ih
  · exact occCount_le_cuMarkedCounter H marked seq t hv_inc hv_unm

/-! ### Lemma 1 -/

/-- **Lemma 1 (`\label{lem:observation}`, `main.tex:240–245`)**:
In any CU-process on a hypergraph `H` (with all sequence entries drawn from `H.edges`), at every
step `t` and for every non-isolated vertex `v` (incident to at least one edge of `H`), there
exists an edge `e ∈ H.edges` incident to `v` such that `c_e(t) = c_v(t)`. -/
theorem exists_inc_edge_counter_eq (H : MultiHypergraph V E) (seq : List E)
    (hseq : ∀ e ∈ seq, e ∈ H.edges) (t : ℕ) {v : V} (hni : ∃ e ∈ H.edges, v ∈ H.inc e) :
    ∃ e ∈ H.edges, v ∈ H.inc e ∧ cuEdgeCounter H seq t e = cuCounter H seq t v := by
  induction t with
  | zero =>
    obtain ⟨e, he, hv⟩ := hni
    refine ⟨e, he, hv, ?_⟩
    rw [cuEdgeCounter_eq_inf' H seq 0 ⟨v, hv⟩, cuCounter_zero]
    apply le_antisymm
    · exact (Finset.inf'_le (cuCounter H seq 0) hv).trans (by simp)
    · exact Nat.zero_le _
  | succ t ih =>
    by_cases ht : t < seq.length
    · have he₀ : seq[t] ∈ H.edges := hseq seq[t] (List.getElem_mem ht)
      by_cases hinc : v ∈ H.inc seq[t] ∧
          cuMarkedState H ∅ seq t v = edgeMinMarked H (cuMarkedState H ∅ seq t) seq[t]
      · refine ⟨seq[t], he₀, hinc.1, ?_⟩
        rw [← Nat.cast_inj (R := ℕ∞), coe_cuEdgeCounter H seq (t + 1) ⟨v, hinc.1⟩,
          coe_cuCounter H seq (t + 1) v, cuMarkedState_succ H ∅ seq ht,
          edgeMinMarked_cuStepMarked_self, cuStepMarked_of_min H _ hinc.1 hinc.2, hinc.2]
      · obtain ⟨e, he, hv, heq⟩ := ih
        refine ⟨e, he, hv, ?_⟩
        have hv_same : cuCounter H seq (t + 1) v = cuCounter H seq t v := by
          rw [← Nat.cast_inj (R := ℕ∞), coe_cuCounter, coe_cuCounter,
            cuMarkedState_succ H ∅ seq ht, cuStepMarked_of_not_min H _ hinc]
        apply le_antisymm
        · exact cuEdgeCounter_le_cuCounter H seq (t + 1) hv
        · rw [hv_same, ← heq, ← Nat.cast_le (α := ℕ∞),
            coe_cuEdgeCounter H seq t ⟨v, hv⟩, coe_cuEdgeCounter H seq (t + 1) ⟨v, hv⟩]
          exact edgeMinMarked_mono (cuMarkedState_mono H ∅ seq (Nat.le_succ t)) e
    · have heq : seq.take (t + 1) = seq.take t := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      obtain ⟨e, he, hv, hce⟩ := ih
      refine ⟨e, he, hv, ?_⟩
      simp only [cuEdgeCounter, cuCounter, cuMarkedCounter, cuMarkedState, heq]
      exact hce

/-- Graph (`k = 2`) corollary of Lemma 1 (`main.tex:246–247`): vertex counters cannot have a
strict local maximum; at every step `t`, every non-isolated vertex `v` of a simple graph `G` has
a neighbor `u` with `c_u(t) ≥ c_v(t)`. -/
theorem graph_no_strict_local_max [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seq : List (Sym2 V))
    (hseq : ∀ e ∈ seq, e ∈ G.toMultiHypergraph.edges) (t : ℕ) {v : V}
    (hni : ∃ u, G.Adj v u) :
    ∃ u, G.Adj v u ∧
      cuCounter G.toMultiHypergraph seq t v ≤ cuCounter G.toMultiHypergraph seq t u := by
  classical
  have hniH : ∃ e ∈ G.toMultiHypergraph.edges, v ∈ G.toMultiHypergraph.inc e := by
    obtain ⟨u, huv⟩ := hni
    have he_mem : s(v, u) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    refine ⟨s(v, u), he_mem, ?_⟩
    rw [SimpleGraph.toMultiHypergraph_inc_of_mem G he_mem]
    simp
  obtain ⟨e, he, hv_inc, heq⟩ := exists_inc_edge_counter_eq G.toMultiHypergraph seq hseq t hniH
  have he_mem : e ∈ G.edgeFinset := by
    rwa [SimpleGraph.toMultiHypergraph_edges] at he
  rcases e with ⟨a, b⟩
  have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he_mem
  have hinc_eq : G.toMultiHypergraph.inc s(a, b) = {a, b} := by
    rw [SimpleGraph.toMultiHypergraph_inc_of_mem G he_mem]
    ext x
    simp [Sym2.mem_iff]
  rw [hinc_eq] at hv_inc
  have hv_ab : v = a ∨ v = b := by simpa using hv_inc
  rcases hv_ab with rfl | rfl
  · refine ⟨b, hab, ?_⟩
    rw [← heq]
    exact cuEdgeCounter_le_cuCounter G.toMultiHypergraph seq t (by rw [hinc_eq]; simp)
  · refine ⟨a, hab.symm, ?_⟩
    rw [← heq]
    exact cuEdgeCounter_le_cuCounter G.toMultiHypergraph seq t (by rw [hinc_eq]; simp)

/-! ### Lemma 8: Monotonicity on subhypergraphs -/

/-- **Lemma 8 (`\label{lem:monoton}`, `main.tex:674–688`)**, generalized cleanly to any subset
`W₀ ⊆ W` of vertices whose incident edges in `H` all lie in `E'`:
let `H'` be a subhypergraph on edge set `E' ⊆ H.edges` with the same incidences on `E'` and
marked vertices `V(H') \ W₀`. Running the CU-process on `H'` over the filtered subsequence
`filterSeq H'.edges seq` yields counters `c'_v ≥ c_v` for every `v ∈ W₀`. -/
theorem cu_monotone_subhypergraph [DecidableEq V] (H H' : MultiHypergraph V E)
    (hinc : ∀ e ∈ H'.edges, H'.inc e = H.inc e)
    (W₀ : Finset V)
    (hW₀ : ∀ v ∈ W₀, ∀ e ∈ H.edges, v ∈ H.inc e → e ∈ H'.edges)
    (seq : List E) (hseq : ∀ e ∈ seq, e ∈ H.edges) :
    ∀ v ∈ W₀,
      cuCounter H seq seq.length v ≤
        cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges seq)
          (filterSeq H'.edges seq).length v := by
  classical
  set seq' := filterSeq H'.edges seq
  let f : V → ℕ∞ := fun v ↦ if v ∈ W₀ then 0 else ⊤
  have hagree : ∀ (s : List E), (∀ e ∈ s, e ∈ H.edges) →
      ∀ (g₁ g₂ : V → ℕ∞),
        (∀ v ∈ W₀, g₁ v = g₂ v) →
        (∀ v, v ∉ W₀ → g₁ v = ⊤) →
        (∀ v, v ∉ W₀ → g₂ v = ⊤) →
        ∀ v ∈ W₀,
          cuRunMarked H g₁ s v = cuRunMarked H' g₂ (filterSeq H'.edges s) v := by
    intro s
    induction s with
    | nil =>
      intro _ g₁ g₂ hEq _ _ v hv
      simp [filterSeq, hEq v hv]
    | cons e s ih =>
      intro hs g₁ g₂ hEq htop₁ htop₂ v hv
      have heH : e ∈ H.edges := hs e List.mem_cons_self
      have hs' : ∀ e' ∈ s, e' ∈ H.edges := fun e' he' ↦ hs e' (List.mem_cons_of_mem _ he')
      by_cases he' : e ∈ H'.edges
      · rw [filterSeq_cons_of_mem he']
        simp only [cuRunMarked, List.foldl_cons]
        have hinc_e : H'.inc e = H.inc e := hinc e he'
        have hmin_eq : edgeMinMarked H g₁ e = edgeMinMarked H' g₂ e := by
          dsimp only [edgeMinMarked]
          rw [hinc_e]
          refine Finset.inf_congr rfl fun u _ ↦ ?_
          by_cases hu : u ∈ W₀
          · exact hEq u hu
          · rw [htop₁ u hu, htop₂ u hu]
        refine ih hs' _ _ (fun u hu ↦ ?_) (fun u hu ↦ cuStepMarked_top H g₁ e (htop₁ u hu))
          (fun u hu ↦ cuStepMarked_top H' g₂ e (htop₂ u hu)) v hv
        dsimp only [cuStepMarked]
        rw [hinc_e, hmin_eq, hEq u hu]
      · rw [filterSeq_cons_of_notMem he']
        simp only [cuRunMarked, List.foldl_cons]
        have hstep_eq : ∀ u ∈ W₀, cuStepMarked H g₁ e u = g₁ u := fun u hu ↦
          cuStepMarked_of_notMem H g₁ fun hinc_u ↦ he' (hW₀ u hu e heH hinc_u)
        exact ih hs' _ _ (fun u hu ↦ (hstep_eq u hu).trans (hEq u hu))
          (fun u hu ↦ cuStepMarked_top H g₁ e (htop₁ u hu)) htop₂ v hv
  have hagree_mark : ∀ (s : List E), (∀ e ∈ s, e ∈ H'.edges) →
      ∀ (g₁ g₂ : V → ℕ∞),
        (∀ v ∈ W₀, g₁ v = g₂ v) →
        (∀ v ∈ H'.verts, v ∉ W₀ → g₁ v = ⊤ ∧ g₂ v = ⊤) →
        ∀ v ∈ W₀, cuRunMarked H' g₁ s v = cuRunMarked H' g₂ s v := by
    intro s
    induction s with
    | nil =>
      intro _ g₁ g₂ hEq _ v hv
      exact hEq v hv
    | cons e s ih =>
      intro hs g₁ g₂ hEq htop v hv
      have he' : e ∈ H'.edges := hs e List.mem_cons_self
      have hs' : ∀ e' ∈ s, e' ∈ H'.edges := fun e' he' ↦ hs e' (List.mem_cons_of_mem _ he')
      simp only [cuRunMarked, List.foldl_cons]
      have hmin_eq : edgeMinMarked H' g₁ e = edgeMinMarked H' g₂ e := by
        refine Finset.inf_congr rfl fun u hu ↦ ?_
        by_cases huW : u ∈ W₀
        · exact hEq u huW
        · have huV : u ∈ H'.verts := H'.inc_subset_verts he' hu
          rw [(htop u huV huW).1, (htop u huV huW).2]
      refine ih hs' _ _ (fun u hu ↦ ?_) (fun u huV huW ↦ ?_) v hv
      · dsimp only [cuStepMarked]
        rw [hmin_eq, hEq u hu]
      · exact ⟨cuStepMarked_top H' g₁ e (htop u huV huW).1,
               cuStepMarked_top H' g₂ e (htop u huV huW).2⟩
  intro v hv
  have hv_unm : v ∉ H'.verts \ W₀ := by simp [hv]
  rw [← Nat.cast_le (α := ℕ∞), coe_cuCounter H seq seq.length v,
    coe_cuMarkedCounter H' (H'.verts \ W₀) seq' seq'.length hv_unm]
  simp only [cuMarkedState, List.take_length]
  have hle : cuRunMarked H (initMarked ∅) seq v ≤ cuRunMarked H f seq v := by
    refine cuRunMarked_mono H (fun u ↦ ?_) seq v
    rw [initMarked_of_notMem (Finset.notMem_empty u)]
    exact zero_le
  have h1 : cuRunMarked H f seq v = cuRunMarked H' f seq' v :=
    hagree seq hseq f f (fun _ _ ↦ rfl) (fun u hu ↦ by simp [f, hu])
      (fun u hu ↦ by simp [f, hu]) v hv
  have hseq' : ∀ e ∈ seq', e ∈ H'.edges := fun e he ↦ (mem_filterSeq_iff.mp he).2
  have h2 : cuRunMarked H' f seq' v =
      cuRunMarked H' (initMarked (H'.verts \ W₀)) seq' v := by
    refine hagree_mark seq' hseq' f (initMarked (H'.verts \ W₀)) (fun u hu ↦ ?_)
      (fun u huV huW ↦ ?_) v hv
    · rw [initMarked_of_notMem (fun h ↦ (Finset.mem_sdiff.mp h).2 hu)]
      simp [f, hu]
    · rw [initMarked_of_mem (Finset.mem_sdiff.mpr ⟨huV, huW⟩)]
      simp [f, huW]
  exact hle.trans (h1.trans h2).le

end CUProcess

/-! ### Finite uniform probability spaces and input models -/

section FiniteProb

variable {V E : Type*}

/-- Uniform probability of predicate `P` over a finite set `S`: `|S.filter P| / |S|`. -/
noncomputable def finsetProb {α : Type*} (S : Finset α) (P : α → Prop) : ℝ :=
  ((@Finset.filter α P (Classical.decPred P) S).card : ℝ) / (S.card : ℝ)

/-- Evaluate `finsetProb S P` with any `[DecidablePred P]` instance. -/
theorem finsetProb_eq_div {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    finsetProb S P = ((S.filter P).card : ℝ) / (S.card : ℝ) := by
  dsimp only [finsetProb]
  congr 3
  exact Finset.filter_congr_decidable S P _

/-- `0 ≤ finsetProb S P`. -/
theorem finsetProb_nonneg {α : Type*} (S : Finset α) (P : α → Prop) :
    0 ≤ finsetProb S P := by
  dsimp only [finsetProb]
  positivity

/-- `finsetProb S P ≤ 1`. -/
theorem finsetProb_le_one {α : Type*} (S : Finset α) (P : α → Prop) :
    finsetProb S P ≤ 1 := by
  classical
  rw [finsetProb_eq_div]
  by_cases hS : S.card = 0
  · simp [hS]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hS)]
    exact_mod_cast Finset.card_filter_le S P

/-- Monotonicity of `finsetProb` in the event predicate. -/
theorem finsetProb_mono {α : Type*} (S : Finset α) {P Q : α → Prop}
    (h : ∀ x ∈ S, P x → Q x) : finsetProb S P ≤ finsetProb S Q := by
  classical
  rw [finsetProb_eq_div, finsetProb_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h x hx.1 hx.2⟩

/-- Equivalence invariance of `finsetProb` on a predicate. -/
theorem finsetProb_congr {α : Type*} (S : Finset α) {P Q : α → Prop}
    (h : ∀ x ∈ S, P x ↔ Q x) : finsetProb S P = finsetProb S Q :=
  le_antisymm (finsetProb_mono S fun x hx hp ↦ (h x hx).mp hp)
    (finsetProb_mono S fun x hx hq ↦ (h x hx).mpr hq)

/-- Complement law for `finsetProb` on a nonempty finset. -/
theorem finsetProb_not {α : Type*} {S : Finset α} (hS : S.Nonempty) (P : α → Prop) :
    finsetProb S (fun x ↦ ¬ P x) = 1 - finsetProb S P := by
  classical
  rw [finsetProb_eq_div, finsetProb_eq_div]
  have hcard : (S.filter P).card + (S.filter (fun x ↦ ¬ P x)).card = S.card :=
    Finset.card_filter_add_card_filter_not P
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hreal : ((S.filter P).card : ℝ) + ((S.filter (fun x ↦ ¬ P x)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hcard
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, hreal, div_self hpos.ne']

/-- Union bound for two events under `finsetProb`. -/
theorem finsetProb_or_le {α : Type*} (S : Finset α) (P Q : α → Prop) :
    finsetProb S (fun x ↦ P x ∨ Q x) ≤ finsetProb S P + finsetProb S Q := by
  classical
  rw [finsetProb_eq_div, finsetProb_eq_div, finsetProb_eq_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : S.filter (fun x ↦ P x ∨ Q x) ⊆ S.filter P ∪ S.filter Q := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hx.2 with hp | hq
    · exact Or.inl ⟨hx.1, hp⟩
    · exact Or.inr ⟨hx.1, hq⟩
  have hnat : (S.filter (fun x ↦ P x ∨ Q x)).card ≤ (S.filter P).card + (S.filter Q).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hnat

/-- Finite union bound over a `Finset ι` under `finsetProb`. -/
theorem finsetProb_exists_le {α ι : Type*} (S : Finset α) (I : Finset ι)
    (P : ι → α → Prop) :
    finsetProb S (fun x ↦ ∃ i ∈ I, P i x) ≤ ∑ i ∈ I, finsetProb S (P i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, finsetProb_eq_div]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : finsetProb S (fun x ↦ ∃ i ∈ insert a s, P i x) =
        finsetProb S (fun x ↦ P a x ∨ ∃ i ∈ s, P i x) := by
      refine finsetProb_congr S fun x _ ↦ ?_
      simp [Finset.mem_insert]
    rw [h1]
    exact (finsetProb_or_le S _ _).trans (add_le_add le_rfl ih)

/-- Conditioning upper bound: if `T ⊆ S` is nonempty, then
`finsetProb T P ≤ finsetProb S P / finsetProb S (· ∈ T)`. -/
theorem finsetProb_subset_le_div {α : Type*} {S T : Finset α} (hTS : T ⊆ S) (hT : T.Nonempty)
    (P : α → Prop) :
    finsetProb T P ≤ finsetProb S P / finsetProb S (· ∈ T) := by
  classical
  have hS : S.Nonempty := hT.mono hTS
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  rw [finsetProb_eq_div T P, finsetProb_eq_div S P, finsetProb_eq_div S (· ∈ T)]
  have hfilterT : S.filter (· ∈ T) = T := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTS h, h⟩⟩
  rw [hfilterT, div_div_div_cancel_right₀ hSpos.ne']
  refine div_le_div_of_nonneg_right ?_ hTpos.le
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter P hTS)

/-- Markov's inequality for nonnegative real functions on a finite set. -/
theorem finsetProb_markov {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    finsetProb S (fun x ↦ t ≤ f x) ≤ (∑ x ∈ S, f x) / (t * (S.card : ℝ)) := by
  classical
  rw [finsetProb_eq_div]
  by_cases hS : S.card = 0
  · simp [hS]
  · have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS
    set A := S.filter (fun x ↦ t ≤ f x)
    have hsum : t * (A.card : ℝ) ≤ ∑ x ∈ S, f x := by
      calc t * (A.card : ℝ)
          = ∑ _x ∈ A, t := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ A, f x :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ S, f x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
              fun x hx _ ↦ hf x hx
    rw [div_le_div_iff₀ hSpos (mul_pos ht hSpos)]
    have hmul : (A.card : ℝ) * (t * (S.card : ℝ)) = (t * (A.card : ℝ)) * (S.card : ℝ) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hsum hSpos.le

/-- Uniform expectation of a real function over a finite set `S`. -/
noncomputable def finsetExpect {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / (S.card : ℝ)

/-- Unfolding lemma for `finsetExpect`. -/
theorem finsetExpect_eq_div {α : Type*} (S : Finset α) (f : α → ℝ) :
    finsetExpect S f = (∑ x ∈ S, f x) / (S.card : ℝ) := by
  rfl

/-- **$N$-uniform sample space** for a finite edge set `E_set` of cardinality `m`:
all functions `Fin (N * E_set.card) → E_set`. -/
abbrev UniformSeq (E_set : Finset E) (N : ℕ) := Fin (N * E_set.card) → E_set

/-- Convert a finite-domain sequence `s : Fin L → E_set` into a `List E`. -/
def seqToList {L : ℕ} {E_set : Finset E} (s : Fin L → E_set) : List E :=
  (List.ofFn s).map Subtype.val

@[simp]
theorem length_seqToList {L : ℕ} {E_set : Finset E} (s : Fin L → E_set) :
    (seqToList s).length = L := by
  simp [seqToList]

/-- `seqToList s` expressed as mapping over `List.finRange L`. -/
theorem seqToList_eq_map_finRange {L : ℕ} {E_set : Finset E} (s : Fin L → E_set) :
    seqToList s = (List.finRange L).map (fun i ↦ (s i).1) := by
  simp [seqToList, List.ofFn_eq_map]

/-- Indexing into `seqToList s`. -/
theorem seqToList_getElem {L : ℕ} {E_set : Finset E} (s : Fin L → E_set) {i : ℕ}
    (hi : i < (seqToList s).length) :
    (seqToList s)[i] = (s ⟨i, by rwa [length_seqToList] at hi⟩).1 := by
  simp [seqToList]

/-- Every entry of `seqToList s` lies in `E_set`. -/
theorem mem_of_mem_seqToList {L : ℕ} {E_set : Finset E} (s : Fin L → E_set) {e : E}
    (he : e ∈ seqToList s) : e ∈ E_set := by
  simp only [seqToList, List.mem_map] at he
  rcases he with ⟨x, _, rfl⟩
  exact x.2

/-- The subset of `UniformSeq E_set N` where every edge in `E_set` occurs exactly `N` times
(the **$N$-balanced model**). -/
noncomputable def balancedSeqs (E_set : Finset E) (N : ℕ) : Finset (UniformSeq E_set N) :=
  @Finset.filter (UniformSeq E_set N)
    (fun s ↦ ∀ e : E_set, (@Finset.filter (Fin (N * E_set.card)) (fun i ↦ s i = e)
      (Classical.decPred _) Finset.univ).card = N)
    (Classical.decPred _) Finset.univ

/-- Membership characterization of `balancedSeqs` for any `[DecidableEq E]`. -/
theorem mem_balancedSeqs_iff [DecidableEq E] {E_set : Finset E} {N : ℕ}
    {s : UniformSeq E_set N} :
    s ∈ balancedSeqs E_set N ↔
      ∀ e : E_set, (Finset.univ.filter fun i ↦ s i = e).card = N := by
  dsimp only [balancedSeqs]
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]
  constructor <;> intro h e
  · convert h e using 2
    ext i
    simp
  · convert h e using 2
    ext i
    simp

/-- Exact relation between `occCount (seqToList s) t e` and counting coordinates `< t` in `s`. -/
theorem occCount_seqToList_eq_card_filter [DecidableEq E] {L : ℕ} {E_set : Finset E}
    (s : Fin L → E_set) {t : ℕ} (ht : t ≤ L) {e : E} (he : e ∈ E_set) :
    occCount (seqToList s) t e =
      (Finset.univ.filter fun i : Fin L ↦ i.1 < t ∧ s i = ⟨e, he⟩).card := by
  induction t with
  | zero =>
    simp [occCount_zero]
  | succ t ih =>
    have hlt : t < (seqToList s).length := by simp; omega
    have hltL : t < L := by omega
    have hget : (seqToList s)[t] = (s ⟨t, hltL⟩).1 := by simp [seqToList]
    have heq_iff : (seqToList s)[t] = e ↔ s ⟨t, hltL⟩ = ⟨e, he⟩ := by
      rw [hget]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    have hsplit :
        (Finset.univ.filter fun i : Fin L ↦ i.1 < t + 1 ∧ s i = ⟨e, he⟩) =
        (Finset.univ.filter fun i : Fin L ↦ i.1 < t ∧ s i = ⟨e, he⟩) ∪
          if s ⟨t, hltL⟩ = ⟨e, he⟩ then {⟨t, hltL⟩} else ∅ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hs : s ⟨t, hltL⟩ = ⟨e, he⟩
      · simp only [hs, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hsi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h2
          · exact Or.inl ⟨h1, hsi⟩
          · exact Or.inr (Fin.ext (show i.1 = (⟨t, hltL⟩ : Fin L).1 from h2))
        · rintro (⟨h1, hsi⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt h1, hsi⟩
          · exact ⟨Nat.lt_succ_self t, hs⟩
      · simp only [hs, ↓reduceIte, Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hi, hsi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h2
          · exact ⟨h1, hsi⟩
          · have hi_eq : i = ⟨t, hltL⟩ := Fin.ext (show i.1 = (⟨t, hltL⟩ : Fin L).1 from h2)
            exact absurd (hi_eq ▸ hsi) hs
        · rintro ⟨h1, hsi⟩
          exact ⟨Nat.lt_succ_of_lt h1, hsi⟩
    rw [hsplit]
    by_cases hs : s ⟨t, hltL⟩ = ⟨e, he⟩
    · have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin L ↦ i.1 < t ∧ s i = ⟨e, he⟩) {⟨t, hltL⟩} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        intro h
        exact Nat.lt_irrefl t h.2.1
      rw [occCount_succ_of_eq (seqToList s) hlt (heq_iff.mpr hs), ih (Nat.le_of_succ_le ht),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs)), Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton]
    · rw [occCount_succ_of_ne (seqToList s) hlt (fun h ↦ hs (heq_iff.mp h)),
        ih (Nat.le_of_succ_le ht), ite_eq_right_iff.mpr (fun h ↦ False.elim (hs h)),
        Finset.union_empty]

/-- In an `N`-balanced sequence, `occCount (seqToList s) (N * E_set.card) e = N` for every
`e ∈ E_set`. -/
theorem occCount_of_mem_balancedSeqs {E_set : Finset E} {N : ℕ} {s : UniformSeq E_set N}
    (hs : s ∈ balancedSeqs E_set N) {e : E} (he : e ∈ E_set) :
    occCount (seqToList s) (N * E_set.card) e = N := by
  classical
  rw [occCount_seqToList_eq_card_filter s le_rfl he]
  have hcongr :
      (Finset.univ.filter fun i : Fin (N * E_set.card) ↦
        i.1 < N * E_set.card ∧ s i = ⟨e, he⟩) =
      (Finset.univ.filter fun i : Fin (N * E_set.card) ↦ s i = ⟨e, he⟩) := by
    ext i
    simp
  rw [hcongr]
  exact (mem_balancedSeqs_iff.mp hs) ⟨e, he⟩

/-- Probability of an event on `List E` under the **$N$-uniform model** on `H`. -/
noncomputable def uniformModelProb (H : MultiHypergraph V E) (N : ℕ) (P : List E → Prop) : ℝ :=
  finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦ P (seqToList s))

/-- Probability of an event on `List E` under the **$N$-balanced model** on `H`. -/
noncomputable def balancedModelProb (H : MultiHypergraph V E) (N : ℕ) (P : List E → Prop) : ℝ :=
  finsetProb (balancedSeqs H.edges N) (fun s ↦ P (seqToList s))

/-- Characterization of `uniformModelProb` in terms of `finsetProb`. -/
theorem uniformModelProb_eq_finsetProb (H : MultiHypergraph V E) (N : ℕ) (P : List E → Prop) :
    uniformModelProb H N P =
      finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦ P (seqToList s)) := by
  rfl

/-- Characterization of `balancedModelProb` in terms of `finsetProb`. -/
theorem balancedModelProb_eq_finsetProb (H : MultiHypergraph V E) (N : ℕ) (P : List E → Prop) :
    balancedModelProb H N P =
      finsetProb (balancedSeqs H.edges N) (fun s ↦ P (seqToList s)) := by
  rfl

/-- `0 ≤ uniformModelProb H N P`. -/
theorem uniformModelProb_nonneg (H : MultiHypergraph V E) (N : ℕ) (P : List E → Prop) :
    0 ≤ uniformModelProb H N P :=
  finsetProb_nonneg _ _

/-- `0 ≤ balancedModelProb H N P`. -/
theorem balancedModelProb_nonneg (H : MultiHypergraph V E) (N : ℕ) (P : List E → Prop) :
    0 ≤ balancedModelProb H N P :=
  finsetProb_nonneg _ _

/-- Monotonicity of `uniformModelProb` in the event predicate. -/
theorem uniformModelProb_mono (H : MultiHypergraph V E) (N : ℕ) {P Q : List E → Prop}
    (h : ∀ seq : List E, seq.length = N * H.edges.card → (∀ e ∈ seq, e ∈ H.edges) →
      P seq → Q seq) :
    uniformModelProb H N P ≤ uniformModelProb H N Q :=
  finsetProb_mono _ fun s _ hp ↦
    h (seqToList s) (length_seqToList s) (fun _ he ↦ mem_of_mem_seqToList s he) hp

/-- Union bound for `uniformModelProb`. -/
theorem uniformModelProb_or_le (H : MultiHypergraph V E) (N : ℕ) (P Q : List E → Prop) :
    uniformModelProb H N (fun seq ↦ P seq ∨ Q seq) ≤
      uniformModelProb H N P + uniformModelProb H N Q :=
  finsetProb_or_le _ _ _

/-- Finite union bound for `uniformModelProb`. -/
theorem uniformModelProb_exists_le {ι : Type*} (H : MultiHypergraph V E) (N : ℕ)
    (I : Finset ι) (P : ι → List E → Prop) :
    uniformModelProb H N (fun seq ↦ ∃ i ∈ I, P i seq) ≤
      ∑ i ∈ I, uniformModelProb H N (P i) :=
  finsetProb_exists_le _ I (fun i s ↦ P i (seqToList s))

/-- Monotonicity of `balancedModelProb` in the event predicate. -/
theorem balancedModelProb_mono (H : MultiHypergraph V E) (N : ℕ) {P Q : List E → Prop}
    (h : ∀ s ∈ balancedSeqs H.edges N, P (seqToList s) → Q (seqToList s)) :
    balancedModelProb H N P ≤ balancedModelProb H N Q :=
  finsetProb_mono _ h

/-- Union bound for `balancedModelProb`. -/
theorem balancedModelProb_or_le (H : MultiHypergraph V E) (N : ℕ) (P Q : List E → Prop) :
    balancedModelProb H N (fun seq ↦ P seq ∨ Q seq) ≤
      balancedModelProb H N P + balancedModelProb H N Q :=
  finsetProb_or_le _ _ _

/-- Convert a `TauCeti.UniformHypergraph k (Fin n)` to a `MultiHypergraph (Fin n) (Finset (Fin n))`
whose vertex set is the full `Finset.univ : Finset (Fin n)` (retaining isolated vertices). -/
noncomputable def uniformHypergraphToMulti {k n : ℕ}
    (H : TauCeti.UniformHypergraph k (Fin n)) : MultiHypergraph (Fin n) (Finset (Fin n)) where
  verts := Finset.univ
  edges := H.edges
  inc e := @ite (Finset (Fin n)) (e ∈ H.edges) (Classical.dec _) e ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ he := by
    split_ifs
    rfl

@[simp]
theorem uniformHypergraphToMulti_verts {k n : ℕ} (H : TauCeti.UniformHypergraph k (Fin n)) :
    (uniformHypergraphToMulti H).verts = Finset.univ := by
  rfl

@[simp]
theorem uniformHypergraphToMulti_edges {k n : ℕ} (H : TauCeti.UniformHypergraph k (Fin n)) :
    (uniformHypergraphToMulti H).edges = H.edges := by
  rfl

theorem uniformHypergraphToMulti_inc_of_mem {k n : ℕ} (H : TauCeti.UniformHypergraph k (Fin n))
    {e : Finset (Fin n)} (he : e ∈ H.edges) :
    (uniformHypergraphToMulti H).inc e = e := by
  dsimp only [uniformHypergraphToMulti]
  split_ifs
  rfl

/-- The finite set `ℋ^k_{n, m}` of all `k`-uniform hypergraphs on `Fin n` with `m` edges. -/
noncomputable def erHypergraphs (k n m : ℕ) : Finset (TauCeti.UniformHypergraph k (Fin n)) :=
  @Finset.image _ (TauCeti.UniformHypergraph k (Fin n)) (Classical.decEq _)
    (fun ⟨E_set, hE⟩ ↦
      ⟨E_set, fun _e he ↦
        (Finset.mem_powersetCard.mp ((Finset.mem_powersetCard.mp hE).1 he)).2⟩)
    (((Finset.univ : Finset (Fin n)).powersetCard k).powersetCard m).attach

/-- Membership characterization of `erHypergraphs k n m`. -/
theorem mem_erHypergraphs_iff {k n m : ℕ} {H : TauCeti.UniformHypergraph k (Fin n)} :
    H ∈ erHypergraphs k n m ↔ H.edges.card = m := by
  dsimp only [erHypergraphs]
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  constructor
  · rintro ⟨⟨E_set, hE⟩, _, rfl⟩
    exact (Finset.mem_powersetCard.mp hE).2
  · intro hcard
    have hE : H.edges ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).powersetCard m := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun e he ↦ ?_, hcard⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, H.edge_card e he⟩
    exact ⟨⟨H.edges, hE⟩, Finset.mem_attach _ _, rfl⟩

/-- Exact cardinality of `ℋ^k_{n, m}`: `((n.choose k).choose m)`. -/
theorem card_erHypergraphs (k n m : ℕ) :
    (erHypergraphs k n m).card = (n.choose k).choose m := by
  dsimp only [erHypergraphs]
  have hinj : Function.Injective (fun x :
      {E_set // E_set ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).powersetCard m} ↦
        (⟨x.1, fun _e he ↦
          (Finset.mem_powersetCard.mp ((Finset.mem_powersetCard.mp x.2).1 he)).2⟩ :
          TauCeti.UniformHypergraph k (Fin n))) :=
    fun a b hab ↦ Subtype.ext (congrArg TauCeti.UniformHypergraph.edges hab)
  have hcard := @Finset.card_image_of_injective _ _ _ (Classical.decEq _)
    (((Finset.univ : Finset (Fin n)).powersetCard k).powersetCard m).attach hinj
  rw [hcard, Finset.card_attach, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Regular Count-Min counter on a hypergraph: each draw of edge `e` increments all `v ∈ e`. -/
noncomputable def cmHypergraphCounter (H : MultiHypergraph V E) (seq : List E) (t : ℕ)
    (v : V) : ℕ :=
  ((seq.take t).filter fun e ↦ @decide (v ∈ H.inc e) (Classical.dec _)).length

/-- Section 4.1 remark (`main.tex:275–276`): in the `N`-balanced model with regular Count-Min,
the final counter of vertex `v` is `N * deg(v)`. -/
theorem cm_balanced_counter_eq_mul_deg (H : MultiHypergraph V E) {N : ℕ}
    {s : UniformSeq H.edges N} (hs : s ∈ balancedSeqs H.edges N) (v : V) :
    cmHypergraphCounter H (seqToList s) (N * H.edges.card) v = N * H.degree v := by
  classical
  dsimp only [cmHypergraphCounter]
  rw [List.take_of_length_le (by simp)]
  have hsum : ∀ (L : List E), (∀ e ∈ L, e ∈ H.edges) →
      (L.filter fun e ↦ @decide (v ∈ H.inc e) (Classical.dec _)).length =
        ∑ e ∈ H.incEdges v, L.count e := by
    intro L
    induction L with
    | nil =>
      intro _
      simp
    | cons e L ih =>
      intro hL
      have he : e ∈ H.edges := hL e List.mem_cons_self
      have hL' : ∀ e' ∈ L, e' ∈ H.edges := fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')
      rw [List.filter_cons]
      have hcons : ∀ x ∈ H.incEdges v,
          (e :: L).count x = L.count x + if e = x then 1 else 0 := fun x _ ↦ by
        simp [List.count_cons, beq_iff_eq]
      rw [Finset.sum_congr rfl hcons, Finset.sum_add_distrib, ← ih hL']
      by_cases hv : v ∈ H.inc e
      · have he_inc : e ∈ H.incEdges v := MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩
        have hdec : @decide (v ∈ H.inc e) (Classical.dec _) = true := by
          rw [@decide_eq_true_iff _ (Classical.dec _)]; exact hv
        rw [hdec]
        have hsum_eq : (∑ x ∈ H.incEdges v, if e = x then 1 else 0) = 1 := by simp [he_inc]
        rw [hsum_eq]
        simp
      · have he_inc : e ∉ H.incEdges v := fun h ↦
          hv (MultiHypergraph.mem_incEdges_iff.mp h).2
        have hdec : @decide (v ∈ H.inc e) (Classical.dec _) = false := by
          rw [@decide_eq_false_iff_not _ (Classical.dec _)]; exact hv
        rw [hdec]
        have hsum_eq : (∑ x ∈ H.incEdges v, if e = x then 1 else 0) = 0 := by simp [he_inc]
        rw [hsum_eq]
        simp
  rw [hsum (seqToList s) (fun _ h ↦ mem_of_mem_seqToList s h)]
  have hconst : ∀ e ∈ H.incEdges v, (seqToList s).count e = N := fun e he ↦ by
    have heE : e ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.mp he).1
    have hocc := occCount_of_mem_balancedSeqs hs heE
    rw [occCount_eq_count, List.take_of_length_le (by simp)] at hocc
    exact hocc
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

end FiniteProb

end Papers.arxiv_2203_15496
