module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurea Bílá, Jonas Hansen, Peter Müller,
   Alexander J. Summers, "Compositional Reasoning for Side-effectful Iterators and Iterator
   Adapters", arXiv:2210.09857, https://arxiv.org/abs/2210.09857. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09857.Adapters
public import Papers.arxiv_2210_09857.Iterators

import Mathlib.Data.List.Basic

/-!
# End-to-End Client Verifications and Non-Vacuity Witnesses

This module formalizes and verifies the side-effectful client programs and iterator chains from:

* Aurea Bílá, Jonas Hansen, Peter Müller, Alexander J. Summers,
  *Compositional Reasoning for Side-effectful Iterators and Iterator Adapters*, `arXiv:2210.09857`
  (`main.tex`, Sections 1, 5.2, and 5.3).

## Main definitions

* `sumDoubleClosure`: side-effectful closure `|arg| { sum += arg; arg * 2 }` (`main.tex:638-639`).
* `sumIncClosure`, `doubleClosure`: closures for the two-adapter `Map(Map(Counter(2), cl_1), cl_2)`
  chain (`main.tex:678-682`).
* `SumVecClosureState`, `sumVecClosure`, `sumVec`: precondition-bearing summation closure and
  unbounded `for`-loop client `sum_vec` (`main.tex:715-736`).
* `runningSumClosure`, `prefixSums`, `motivatingPipeline`: Section 1 motivating iterator chain
  `vec.iter().map(|x| { sum += x; sum }).filter(|x| x < 10).collect()` (`main.tex:125-135`).

## Main results

* `sec52_map_side_effect_client`: Section 5.2 client (`main.tex:636-644`) yielding `some 0`,
  `some 2`, and final `sum = 1`.
* `chained_map_literal_body_counterexample` and `sec53_chained_map_client`: formalization-note
  counterexample for `arg * 2` on `main.tex:679` vs. `#[ensures(result == arg + 1)]` on
  `main.tex:678`, plus compositional verification of the repaired chain (`main.tex:676-685`).
* `sec53_sum_vec_correct`: unbounded `sum_vec` correctness (`∀ vec : List ℤ, sumVec vec = vec.sum`)
  proved compositionally via `map_next_preserves_with_pre` and
  `mapTraceLeadsto_implies_prev_and_histInv` (`main.tex:715-738`).
* `sec1_motivating_chain_general` and `sec1_motivating_chain_example`: general and `[6, 2, 9]`
  verifications of the Section 1 motivating chain (`[6, 8, 17]`, filtered `[6, 8]`, `sum = 17`;
  `main.tex:125-147`).
* `methodology_joint_nonvacuity` and `global_wellFormed_joint_nonvacuity`: unconditional
  non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2210_09857

/-! ### Section 5.2 Single-`Map` Side-Effectful Closure Client (`main.tex:636-644`) -/

/-- Side-effectful closure `|arg| { sum += arg; arg * 2 }` (`main.tex:638-639`) capturing mutable
state `sum : ℤ`. -/
@[expose]
public def sumDoubleClosure : ClosureSpec ℤ ℤ ℤ :=
  ClosureSpec.ofTotal
    (fun sum arg => (sum + arg, arg * 2))
    (fun sum arg sum' res => sum' = sum + arg ∧ res = arg * 2)
    (fun _ _ => True)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ => trivial)

/-- Section 5.2 client verification (`main.tex:636-644`): `Map::new(Counter::new(2), cl)` is a
verified iterator (`map_validIter`) whose first two calls yield `some 0` and `some 2` and leave
the captured variable `sum = 1`. -/
public theorem sec52_map_side_effect_client :
    let impl := mapImpl counterImpl sumDoubleClosure
    let spec := mapSpec counterImpl counterSpec sumDoubleClosure
    let m₀ := MapState.new (CounterState.new 2) (0 : ℤ)
    let p := impl.stepN 2 m₀
    spec.ValidIter impl ∧
    spec.leadsto m₀ p.1 ∧
    p.2 = [some 0, some 2] ∧
    p.1.closure = 1 := by
  intro impl spec m₀ p
  have hv : spec.ValidIter impl :=
    map_validIter counter_validIter counter_stationary (fun _ _ => trivial)
  have hm₀ : spec.Valid m₀ := map_new_valid (counter_new_valid 2 (by omega)) rfl
  have hlead : spec.leadsto m₀ p.1 := (soundness_valid_stepN hv hm₀ 2).2.1
  exact ⟨hv, hlead, rfl, rfl⟩

/-! ### Section 5.3 Chained `Map(Map(Counter(2), cl_1), cl_2)` (`main.tex:676-685`) -/

/-- Repaired first closure `cl_1` (`main.tex:678-679`) matching its `#[ensures(sum == old(sum) +
arg && result == arg + 1)]` contract: `|arg| { sum += arg; arg + 1 }`. -/
@[expose]
public def sumIncClosure : ClosureSpec ℤ ℤ ℤ :=
  ClosureSpec.ofTotal
    (fun sum arg => (sum + arg, arg + 1))
    (fun sum arg sum' res => sum' = sum + arg ∧ res = arg + 1)
    (fun _ _ => True)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ => trivial)

/-- Second stateless closure `cl_2 = |arg| arg * 2` (`main.tex:681`). -/
@[expose]
public def doubleClosure : ClosureSpec PUnit ℤ ℤ :=
  ClosureSpec.ofTotal
    (fun _ arg => (PUnit.unit, arg * 2))
    (fun _ arg _ res => res = arg * 2)
    (fun _ _ => True)
    (fun _ _ => rfl)
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ => trivial)

/-- Formalization-note counterexample (`main.tex:678-683`): the literal closure body
`|arg| { sum += arg; arg * 2 }` printed on line 679 violates the `#[ensures(sum == old(sum) + arg
&& result == arg + 1)]` postcondition on line 678 at `arg = 0`, and causes
`map_iter_2.next()` on `Counter::new(2)` to yield `some 0 ≠ some 2` (refuting line 683). -/
public theorem chained_map_literal_body_counterexample :
    let cl₁_literal := sumDoubleClosure
    let map₁ := mapImpl counterImpl cl₁_literal
    let map₂ := mapImpl map₁ doubleClosure
    let m₀ := MapState.new (MapState.new (CounterState.new 2) (0 : ℤ)) PUnit.unit
    (cl₁_literal.call 0 0).2 ≠ (0 : ℤ) + 1 ∧
    (map₂.next m₀).2 = some 0 ∧
    (map₂.next m₀).2 ≠ some 2 := by
  refine ⟨by decide, rfl, by decide⟩

/-- Section 5.3 chained-adapter client verification (`main.tex:676-685`, repaired with `arg + 1`
matching line 678's contract): composing `map_validIter` twice via `map_stationary` verifies the
two-adapter chain `Map(Map(Counter(2), cl_1), cl_2)` modularly, proving the first call yields
`some 2` with `sum = 0` and the second call yields `some 4` with `sum = 1`. -/
public theorem sec53_chained_map_client :
    let impl₁ := mapImpl counterImpl sumIncClosure
    let spec₁ := mapSpec counterImpl counterSpec sumIncClosure
    let impl₂ := mapImpl impl₁ doubleClosure
    let spec₂ := mapSpec impl₁ spec₁ doubleClosure
    let m₀ := MapState.new (MapState.new (CounterState.new 2) (0 : ℤ)) PUnit.unit
    let p₁ := impl₂.next m₀
    let p₂ := impl₂.next p₁.1
    spec₂.ValidIter impl₂ ∧
    spec₂.leadsto m₀ p₁.1 ∧
    p₁.2 = some 2 ∧ p₁.1.prevIter.closure = 0 ∧
    p₂.2 = some 4 ∧ p₂.1.prevIter.closure = 1 := by
  intro impl₁ spec₁ impl₂ spec₂ m₀ p₁ p₂
  have hv₁ : spec₁.ValidIter impl₁ :=
    map_validIter counter_validIter counter_stationary (fun _ _ => trivial)
  have hstat₁ := map_stationary (cl := sumIncClosure) counter_validIter counter_stationary
  have hv₂ : spec₂.ValidIter impl₂ := map_validIter hv₁ hstat₁ (fun _ _ => trivial)
  have hm₁ : spec₁.Valid (MapState.new (CounterState.new 2) (0 : ℤ)) :=
    map_new_valid (counter_new_valid 2 (by omega)) rfl
  have hm₀ : spec₂.Valid m₀ := map_new_valid hm₁ rfl
  have hlead₁ : spec₂.leadsto m₀ p₁.1 := hv₂.next_leadsto m₀ hm₀
  exact ⟨hv₂, hlead₁, rfl, rfl, rfl, rfl⟩

/-! ### Section 5.3 Unbounded `sum_vec` Client (`main.tex:715-738`) -/

/-- Captured closure state `(pos, sum)` for `sum_vec` (`main.tex:719-720`). -/
@[ext]
public structure SumVecClosureState where
  /-- Ghost index `pos` into `vec_vals`. -/
  pos : ℕ
  /-- Running sum `sum`. -/
  sum : ℤ

/-- State invariant `0 ≤ pos ≤ vec.length ∧ sum = (vec.take pos).sum` (`main.tex:725-726`). -/
public def sumVecInv (vec : List ℤ) (f : SumVecClosureState) : Prop :=
  f.pos ≤ vec.length ∧ f.sum = (vec.take f.pos).sum

/-- Characterisation of `sumVecInv`. -/
public theorem sumVecInv_iff (vec : List ℤ) (f : SumVecClosureState) :
    sumVecInv vec f ↔ f.pos ≤ vec.length ∧ f.sum = (vec.take f.pos).sum :=
  Iff.rfl

/-- Summation closure `cl` from `sum_vec` (`main.tex:723-727`) with non-trivial precondition
`pos < vec.length ∧ x = vec[pos]`, postcondition `pos' = pos + 1 ∧ ret = sum'`, and history
invariant preserving `sumVecInv`. -/
@[expose]
public def sumVecClosure (vec : List ℤ) : ClosureSpec SumVecClosureState ℤ ℤ where
  call f x := (⟨f.pos + 1, f.sum + x⟩, f.sum + x)
  pre f x := ∃ h : f.pos < vec.length, x = vec[f.pos]
  post f _ f' ret :=
    f'.pos = f.pos + 1 ∧ ret = f'.sum ∧ (sumVecInv vec f → sumVecInv vec f')
  histInv f f' := f.pos ≤ f'.pos ∧ (sumVecInv vec f → sumVecInv vec f')
  call_sound := fun f x hpre => by
    rcases hpre with ⟨hlt, hx⟩
    refine ⟨rfl, rfl, fun hinv => ?_⟩
    rw [sumVecInv_iff] at hinv ⊢
    dsimp only
    refine ⟨by omega, ?_⟩
    rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, hinv.2, hx]
  histInv_refl := fun _ => ⟨le_refl _, id⟩
  histInv_trans := fun h₁₂ h₂₃ => ⟨le_trans h₁₂.1 h₂₃.1, fun h => h₂₃.2 (h₁₂.2 h)⟩
  histInv_of_post := fun _ hpost => ⟨by omega, hpost.2.2⟩

/-- Execution of `sum_vec(vec)` (`main.tex:716-735`): builds `vec.into_iter().map(cl)`, drains
all `vec.length` elements in the `for` loop, and returns the final accumulated `sum`. -/
@[expose]
public def sumVec (vec : List ℤ) : ℤ :=
  let m₀ := MapState.new (VecIterState.new vec) (⟨0, 0⟩ : SumVecClosureState)
  ((mapImpl (vecIterImpl ℤ) (sumVecClosure vec)).stepN vec.length m₀).1.closure.sum

/-- Section 5.3 unbounded-loop verification of `sum_vec` (`main.tex:715-738`):
for every list `vec : List ℤ`, draining `vec.into_iter().map(cl)` maintains `Map.leadsto`
(which entails `sumVecClosure.histInv` via `mapTraceLeadsto_implies_prev_and_histInv`) and the
loop invariant `pos = map.prev_iter.pos`, yielding `sumVec vec = vec.sum`. -/
public theorem sec53_sum_vec_correct (vec : List ℤ) :
    let impl := mapImpl (vecIterImpl ℤ) (sumVecClosure vec)
    let spec := mapSpec (vecIterImpl ℤ) (vecIterSpec ℤ) (sumVecClosure vec)
    let m₀ := MapState.new (VecIterState.new vec) (⟨0, 0⟩ : SumVecClosureState)
    let m_fin := (impl.stepN vec.length m₀).1
    spec.leadsto m₀ m_fin ∧
    (vecIterSpec ℤ).completed m_fin.prevIter ∧
    (sumVecClosure vec).histInv m₀.closure m_fin.closure ∧
    sumVec vec = vec.sum := by
  intro impl spec m₀ m_fin
  have hm₀ : spec.Valid m₀ := map_new_valid (vecIter_new_valid vec) rfl
  -- Loop invariant maintained across `k ≤ vec.length` calls to `Map.next`:
  -- `spec.leadsto m₀ m_k`, `m_k.prevIter.data = vec`, `m_k.prevIter.pos = k`,
  -- and `m_k.closure.pos = m_k.prevIter.pos` (exact `main.tex:731`).
  have hloop : ∀ k : ℕ, k ≤ vec.length →
      let m_k := (impl.stepN k m₀).1
      spec.Valid m_k ∧ spec.leadsto m₀ m_k ∧
      m_k.prevIter.data = vec ∧ m_k.prevIter.pos = k ∧
      m_k.closure.pos = m_k.prevIter.pos := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hm₀, (spec.valid_iff m₀).mp hm₀, rfl, rfl, rfl⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hvk, hleadk, hdatak, hposk, hsync⟩
      set mk := (impl.stepN k m₀).1 with hmk_def
      have hsplit := impl.stepN_add k 1 m₀
      have hstep1 : (impl.stepN (k + 1) m₀).1 = (impl.next mk).1 := by
        have h := congrArg Prod.fst hsplit
        simpa [IterImpl.stepN_succ, IterImpl.stepN_zero, ← hmk_def] using h
      have hlt_k : mk.prevIter.pos < mk.prevIter.data.length := by
        rw [hdatak, hposk]
        omega
      have hpre : ∀ v, ((vecIterImpl ℤ).next mk.prevIter).2 = some v →
          (sumVecClosure vec).pre mk.closure v := by
        intro v hv_eq
        have hv_val : v = mk.prevIter.data[mk.prevIter.pos]'hlt_k := by
          have : some (mk.prevIter.data[mk.prevIter.pos]'hlt_k) = some v := by
            simpa [vecIterImpl_next, hlt_k] using hv_eq
          exact (Option.some.inj this).symm
        refine ⟨by omega, ?_⟩
        rw [hv_val]
        simp only [hdatak, hsync]
      have hstep := map_next_preserves_with_pre (vecIter_validIter ℤ) (vecIter_stationary ℤ)
        hvk hpre
      have hlead_next : spec.leadsto mk (impl.next mk).1 := hstep.2
      have hlead_0next : spec.leadsto m₀ (impl.next mk).1 :=
        ⟨vecIter_leadsto_trans hleadk.1 hlead_next.1, mapTraceLeadsto_trans hleadk.2 hlead_next.2⟩
      have hv_next : spec.Valid (impl.next mk).1 := by
        rw [spec.valid_iff]
        exact ⟨((vecIterSpec ℤ).valid_iff _).mp
            ((vecIter_validIter ℤ).leadsto_valid_right hlead_next.1),
          mapTraceLeadsto_valid_right hlead_next.2⟩
      have hnext_prev : (impl.next mk).1.prevIter = ((vecIterImpl ℤ).next mk.prevIter).1 := by
        simp [impl, mapImpl_next, vecIterImpl_next, hlt_k]
      have hnext_cl : (impl.next mk).1.closure.pos = mk.closure.pos + 1 := by
        simp [impl, mapImpl_next, vecIterImpl_next, hlt_k, sumVecClosure]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep1]; exact hv_next
      · rw [hstep1]; exact hlead_0next
      · rw [hstep1, hnext_prev]
        simp only [vecIterImpl_next, hlt_k, ↓reduceDIte]
        exact hdatak
      · rw [hstep1, hnext_prev]
        simp only [vecIterImpl_next, hlt_k, ↓reduceDIte]
        rw [hposk]
      · rw [hstep1, hnext_cl, hnext_prev]
        simp only [vecIterImpl_next, hlt_k, ↓reduceDIte]
        rw [hsync]
  rcases hloop vec.length (le_refl _) with ⟨_, hlead_fin, hdata_fin, hpos_fin, hsync_fin⟩
  change spec.leadsto m₀ m_fin at hlead_fin
  change m_fin.prevIter.data = vec at hdata_fin
  change m_fin.prevIter.pos = vec.length at hpos_fin
  change m_fin.closure.pos = m_fin.prevIter.pos at hsync_fin
  have hcomp_fin : (vecIterSpec ℤ).completed m_fin.prevIter := by
    simp [hdata_fin, hpos_fin]
  have hhist : (sumVecClosure vec).histInv m₀.closure m_fin.closure :=
    (mapTraceLeadsto_implies_prev_and_histInv (vecIter_validIter ℤ) (vecIter_new_valid vec) rfl
      hlead_fin.2).2
  have hinv₀ : sumVecInv vec m₀.closure := by
    rw [sumVecInv_iff]
    exact ⟨Nat.zero_le _, rfl⟩
  have hinv_fin : sumVecInv vec m_fin.closure := hhist.2 hinv₀
  rw [sumVecInv_iff] at hinv_fin
  have hsum_eq : sumVec vec = vec.sum := by
    change m_fin.closure.sum = vec.sum
    rw [hinv_fin.2, hsync_fin, hpos_fin, List.take_length]
  exact ⟨hlead_fin, hcomp_fin, hhist, hsum_eq⟩

/-! ### Section 1 Motivating Iterator Chain (`main.tex:125-135, 142-147`) -/

/-- Running prefix sums of an integer list starting from accumulator `acc`:
`prefixSumsAux 0 [6, 2, 9] = [6, 8, 17]`. -/
@[expose]
public def prefixSumsAux : ℤ → List ℤ → List ℤ
  | _, [] => []
  | acc, x :: xs => (acc + x) :: prefixSumsAux (acc + x) xs

/-- Prefix sums starting from `0` (`main.tex:142`). -/
@[expose]
public def prefixSums (xs : List ℤ) : List ℤ :=
  prefixSumsAux 0 xs

private theorem prefixSumsAux_append (acc : ℤ) (xs ys : List ℤ) :
    prefixSumsAux acc (xs ++ ys) = prefixSumsAux acc xs ++ prefixSumsAux (acc + xs.sum) ys := by
  induction xs generalizing acc with
  | nil => simp [prefixSumsAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixSumsAux, List.sum_cons, ih, add_assoc]

/-- Running-sum closure `|x| { sum += x; sum }` from Section 1 (`main.tex:129`). -/
@[expose]
public def runningSumClosure : ClosureSpec ℤ ℤ ℤ :=
  ClosureSpec.ofTotal
    (fun sum x => (sum + x, sum + x))
    (fun sum x sum' res => sum' = sum + x ∧ res = sum + x)
    (fun _ _ => True)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ => trivial)

/-- Filter predicate `|x| x < 10` from Section 1 (`main.tex:130`). -/
@[expose]
public def ltTenPred : ℤ → Bool :=
  fun x => decide (x < 10)

/-- The `Map` stage `vec.into_iter().map(|x| { sum += x; sum })` of the Section 1 chain. -/
@[expose]
public def sec1MapImpl :
    IterImpl (MapState (VecIterState ℤ) ℤ ℤ) ℤ :=
  mapImpl (vecIterImpl ℤ) runningSumClosure

/-- Specification of the `Map` stage of the Section 1 chain. -/
@[expose]
public def sec1MapSpec :
    IteratorSpec (MapState (VecIterState ℤ) ℤ ℤ) ℤ :=
  mapSpec (vecIterImpl ℤ) (vecIterSpec ℤ) runningSumClosure

/-- Compositional verification of the `Map` stage of the Section 1 chain. -/
public theorem sec1Map_validIter : sec1MapSpec.ValidIter sec1MapImpl :=
  map_validIter (vecIter_validIter ℤ) (vecIter_stationary ℤ) (fun _ _ => trivial)

/-- Termination measure for the `Map` stage of the Section 1 chain. -/
@[expose]
public def sec1MapTerminationMeasure :
    sec1MapImpl.HasTerminationMeasure sec1MapSpec.completed sec1MapSpec.Valid :=
  mapTerminationMeasure (vecIter_validIter ℤ) (vecIterTerminationMeasure ℤ)

/-- The full Section 1 iterator chain `vec.into_iter().map(|x| { sum += x; sum }).filter(|x| x <
10)` (`main.tex:126-131`). -/
@[expose]
public def sec1ChainImpl :
    IterImpl (FilterState (MapState (VecIterState ℤ) ℤ ℤ) Unit ℤ) ℤ :=
  filterImpl sec1MapImpl sec1MapSpec sec1MapTerminationMeasure (purePredClosure ltTenPred)

/-- Specification of the full Section 1 iterator chain. -/
@[expose]
public def sec1ChainSpec :
    IteratorSpec (FilterState (MapState (VecIterState ℤ) ℤ ℤ) Unit ℤ) ℤ :=
  filterSpec sec1MapImpl sec1MapSpec sec1MapTerminationMeasure (purePredClosure ltTenPred)

/-- Compositional verification of the full Section 1 iterator chain (`VecIntoIter` → `Map` →
`Filter`). -/
public theorem sec1Chain_validIter : sec1ChainSpec.ValidIter sec1ChainImpl :=
  filter_validIter sec1Map_validIter sec1MapTerminationMeasure (purePredClosure ltTenPred)
    (fun _ _ => trivial)

/-- Auxiliary lemma: from `sec1MapSpec.leadsto m₀ m`, the `Map` stage maintains `m.closure =
m.prevIter.produced.sum` and `m.produced = prefixSums m.prevIter.produced`. -/
private theorem sec1Map_produced_and_sum_of_trace {vec : List ℤ}
    {m : MapState (VecIterState ℤ) ℤ ℤ}
    (hlead : sec1MapSpec.leadsto (MapState.new (VecIterState.new vec) (0 : ℤ)) m) :
    m.closure = m.prevIter.produced.sum ∧ m.produced = prefixSums m.prevIter.produced := by
  rcases (mapTraceLeadsto_iff _ _ _ _ _).mp hlead.2 with
    ⟨hlenProd, hlenSt, hpref, hlast, htrace⟩
  simp only [vecIterSpec_produced] at hlenProd
  have hne : m.st ≠ [] := by intro h; rw [h] at hlenSt; simp at hlenSt
  have hst0 : (m.st[0]'(by omega)).1 = 0 := by
    rcases hpref with ⟨t, ht⟩
    have h0 : m.st[0]'(by omega) = (0, VecIterState.new vec) := by
      simp [← ht]
    exact congrArg Prod.fst h0
  suffices hind : ∀ k : ℕ, (hk : k ≤ m.produced.length) →
      (m.st[k]'(by omega)).1 = (m.prevIter.produced.take k).sum ∧
      m.produced.take k = prefixSums (m.prevIter.produced.take k) by
    rcases hind m.produced.length (le_refl _) with ⟨hsum, hpref_eq⟩
    have hlast_idx : m.st[m.produced.length]'(by omega) = (m.closure, m.prevIter) := by
      have hget : m.st[m.produced.length]'(by omega) = m.st.getLast hne := by
        rw [← List.getElem_length_sub_one_eq_getLast (by omega : m.st.length - 1 < m.st.length)]
        congr 1
        omega
      exact hget.trans hlast
    rw [hlast_idx] at hsum
    have htake_prev : m.prevIter.produced.take m.produced.length = m.prevIter.produced := by
      rw [hlenProd, List.take_length]
    rw [htake_prev] at hsum hpref_eq
    rw [List.take_length] at hpref_eq
    exact ⟨hsum, hpref_eq⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hst0, rfl⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hsum_k, hpref_k⟩
    rcases (iterCallDesc_iff _ _ _).mp (htrace k (by omega)) with
      ⟨_, _, _, _, _, _, _, hcl⟩
    rcases (callDesc_iff _ _ _).mp hcl with
      ⟨f_pre, arg, f_post, cl_res, ⟨hf_pre, harg⟩, hrel, hf_post, hcl_res⟩
    have hpost : f_post = f_pre + arg ∧ cl_res = f_pre + arg :=
      runningSumClosure.callRel_post hrel
    have hst_succ : (m.st[k + 1]'(by omega)).1 =
        (m.st[k]'(by omega)).1 + m.prevIter.produced[k]'(by omega) := by
      rw [hf_post, hpost.1, ← hf_pre, harg]
      rfl
    have hprod_k : m.produced[k]'(by omega) =
        (m.st[k]'(by omega)).1 + m.prevIter.produced[k]'(by omega) := by
      rw [← hcl_res, hpost.2, ← hf_pre, harg]
      rfl
    have htake_prev : m.prevIter.produced.take (k + 1) =
        m.prevIter.produced.take k ++ [m.prevIter.produced[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have htake_prod : m.produced.take (k + 1) =
        m.produced.take k ++ [m.produced[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    refine ⟨?_, ?_⟩
    · rw [hst_succ, htake_prev, List.sum_append, List.sum_singleton, hsum_k]
    · rw [htake_prod, hpref_k, hprod_k, hsum_k, htake_prev]
      simp only [prefixSums, prefixSumsAux_append, zero_add, prefixSumsAux]

/-- Initial state for the Section 1 iterator pipeline on `vec`. -/
@[expose]
public def sec1ChainInit (vec : List ℤ) :
    FilterState (MapState (VecIterState ℤ) ℤ ℤ) Unit ℤ :=
  FilterState.new (MapState.new (VecIterState.new vec) (0 : ℤ)) ()

/-- General Section 1 motivating-chain verification (`main.tex:125-135, 142-147`):
for ANY list `vec : List ℤ`, draining the `VecIntoIter → Map(|x| { sum += x; sum }) →
Filter(|x| x < 10)` pipeline (`vec.length + 1` steps, covering the `filter` completion call)
yields:
1. `Map`'s produced sequence equals `prefixSums vec`,
2. `Filter`'s collected sequence equals `(prefixSums vec).filter (fun x => decide (x < 10))`,
3. the final captured `sum` equals `vec.sum`. -/
public theorem sec1_motivating_chain_general (vec : List ℤ) :
    sec1ChainSpec.completed (sec1ChainImpl.stepN (vec.length + 1) (sec1ChainInit vec)).1 ∧
    (sec1ChainImpl.stepN (vec.length + 1) (sec1ChainInit vec)).1.prevIter.produced =
      prefixSums vec ∧
    (sec1ChainImpl.stepN (vec.length + 1) (sec1ChainInit vec)).1.produced =
      (prefixSums vec).filter ltTenPred ∧
    (sec1ChainImpl.stepN (vec.length + 1) (sec1ChainInit vec)).1.prevIter.closure = vec.sum := by
  let m₀ : MapState (VecIterState ℤ) ℤ ℤ := MapState.new (VecIterState.new vec) (0 : ℤ)
  let f₀ := sec1ChainInit vec
  let f_fin := (sec1ChainImpl.stepN (vec.length + 1) f₀).1
  have hm₀ : sec1MapSpec.Valid m₀ := map_new_valid (vecIter_new_valid vec) rfl
  have hf₀ : sec1ChainSpec.Valid f₀ := filter_new_valid hm₀
  have hmeas : (filterTerminationMeasure sec1Map_validIter sec1MapTerminationMeasure
      (purePredClosure ltTenPred)).measure f₀ = vec.length :=
    Nat.sub_zero vec.length
  have hcomp_n : sec1ChainSpec.completed (sec1ChainImpl.stepN vec.length f₀).1 := by
    have h := stepN_reaches_completed sec1Chain_validIter
      (filterTerminationMeasure sec1Map_validIter sec1MapTerminationMeasure
        (purePredClosure ltTenPred)) hf₀
    rw [hmeas] at h
    exact h
  have hvalid_n : sec1ChainSpec.Valid (sec1ChainImpl.stepN vec.length f₀).1 :=
    (soundness_valid_stepN sec1Chain_validIter hf₀ vec.length).1
  have hsplit := sec1ChainImpl.stepN_add vec.length 1 f₀
  have hf_fin_eq : f_fin = (sec1ChainImpl.next (sec1ChainImpl.stepN vec.length f₀).1).1 := by
    have h := congrArg Prod.fst hsplit
    have h1 : (sec1ChainImpl.stepN 1 (sec1ChainImpl.stepN vec.length f₀).1).1 =
        (sec1ChainImpl.next (sec1ChainImpl.stepN vec.length f₀).1).1 := by
      simp [IterImpl.stepN_succ, IterImpl.stepN_zero]
    exact h.trans h1
  have hob_last := sec1Chain_validIter.next_obligations _ hvalid_n
  have hcomp_fin : sec1ChainSpec.completed f_fin := by
    rw [hf_fin_eq]
    exact (sec1ChainSpec.obligationQ5_iff _ _).mp hob_last.q5 hcomp_n
  have hnone_last : (sec1ChainImpl.next (sec1ChainImpl.stepN vec.length f₀).1).2 = none :=
    hob_last.result_none_of_completed hcomp_n
  have hprev_comp : sec1MapSpec.completed f_fin.prevIter := by
    have hq1 := (sec1ChainSpec.obligationQ1_iff _ _ _).mp hob_last.q1
    rw [hf_fin_eq]
    exact hq1.2.2 hnone_last
  have hlead_fin : sec1ChainSpec.leadsto f₀ f_fin :=
    (soundness_valid_stepN sec1Chain_validIter hf₀ (vec.length + 1)).2.1
  have hmap_lead : sec1MapSpec.leadsto m₀ f_fin.prevIter := hlead_fin.1
  have hvec_lead : (vecIterSpec ℤ).leadsto (VecIterState.new vec) f_fin.prevIter.prevIter :=
    hmap_lead.1
  have hvec_valid : (vecIterSpec ℤ).Valid f_fin.prevIter.prevIter :=
    (vecIter_validIter ℤ).leadsto_valid_right hvec_lead
  have hvec_data : f_fin.prevIter.prevIter.data = vec := hvec_lead.1.symm
  have hvec_pos_le : f_fin.prevIter.prevIter.pos ≤ vec.length := by
    have h := ((vecIterSpec ℤ).valid_iff _).mp hvec_valid |>.2.2.1
    simpa [hvec_data] using h
  have hvec_pos_ge : vec.length ≤ f_fin.prevIter.prevIter.pos := by
    have h : f_fin.prevIter.prevIter.data.length ≤ f_fin.prevIter.prevIter.pos := hprev_comp
    simpa [hvec_data] using h
  have hvec_pos : f_fin.prevIter.prevIter.pos = vec.length := by omega
  have hvec_prod : f_fin.prevIter.prevIter.produced = vec := by
    have h := ((vecIterSpec ℤ).valid_iff _).mp hvec_valid |>.2.2.2
    rw [h, hvec_data, hvec_pos, List.take_length]
  have hmap_props := sec1Map_produced_and_sum_of_trace hmap_lead
  have hmap_sum : f_fin.prevIter.closure = vec.sum := by
    simpa [hvec_prod] using hmap_props.1
  have hmap_prod : f_fin.prevIter.produced = prefixSums vec := by
    simpa [hvec_prod] using hmap_props.2
  have hfilt_prod : f_fin.produced = (prefixSums vec).filter ltTenPred := by
    have h := filter_pure_stepN_produced sec1Map_validIter sec1MapTerminationMeasure ltTenPred
      hm₀ rfl (vec.length + 1)
    change f_fin.produced = f_fin.prevIter.produced.filter ltTenPred at h
    rw [h, hmap_prod]
  exact ⟨hcomp_fin, hmap_prod, hfilt_prod, hmap_sum⟩

/-- Concrete Section 1 motivating example (`main.tex:142, 147`): on `some_vector = [6, 2, 9]`,
`map` produces prefix sums `[6, 8, 17]`, `filter (< 10)` collects `[6, 8]`, and final `sum = 17`. -/
public theorem sec1_motivating_chain_example :
    sec1ChainSpec.completed (sec1ChainImpl.stepN 4 (sec1ChainInit [6, 2, 9])).1 ∧
    (sec1ChainImpl.stepN 4 (sec1ChainInit [6, 2, 9])).1.prevIter.produced = [6, 8, 17] ∧
    (sec1ChainImpl.stepN 4 (sec1ChainInit [6, 2, 9])).1.produced = [6, 8] ∧
    (sec1ChainImpl.stepN 4 (sec1ChainInit [6, 2, 9])).1.prevIter.closure = 17 := by
  have hlen : ([6, 2, 9] : List ℤ).length + 1 = 4 := rfl
  have hgen := sec1_motivating_chain_general [6, 2, 9]
  rw [hlen] at hgen
  rcases hgen with ⟨hcomp, hmap, hfilt, hsum⟩
  have hm : prefixSums [6, 2, 9] = [6, 8, 17] := by decide
  have hf : (prefixSums [6, 2, 9]).filter ltTenPred = [6, 8] := by decide
  have hs : ([6, 2, 9] : List ℤ).sum = 17 := by decide
  exact ⟨hcomp, hmap.trans hm, hfilt.trans hf, hsum.trans hs⟩

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for the valid-state methodology, compositional adapters, termination
measure, and type-dependent contract refinement on the nontrivial 3-element chain `[6, 2, 9]`. -/
public theorem methodology_joint_nonvacuity :
    sec1ChainSpec.ValidIter sec1ChainImpl ∧
    sec1ChainSpec.Valid (sec1ChainInit [6, 2, 9]) ∧
    (MethodContract.mk sec1ChainSpec.Valid (fun _ _ _ => True)).Refines
      (MethodContract.iteratorSpecContract sec1ChainSpec) ∧
    (MethodContract.iteratorSpecContract sec1ChainSpec).Satisfies sec1ChainImpl.next ∧
    sec1ChainImpl.toLTS.MTr (sec1ChainInit [6, 2, 9])
      (sec1ChainImpl.stepN 4 (sec1ChainInit [6, 2, 9])).2
      (sec1ChainImpl.stepN 4 (sec1ChainInit [6, 2, 9])).1 ∧
    (sec1ChainImpl.stepN 4 (sec1ChainInit [6, 2, 9])).1.produced = [6, 8] ∧
    (sec1ChainImpl.stepN 4 (sec1ChainInit [6, 2, 9])).1.prevIter.closure = 17 := by
  have hm₀ : sec1MapSpec.Valid (MapState.new (VecIterState.new [6, 2, 9]) (0 : ℤ)) :=
    map_new_valid (vecIter_new_valid [6, 2, 9]) rfl
  have hf₀ : sec1ChainSpec.Valid (sec1ChainInit [6, 2, 9]) := filter_new_valid hm₀
  rcases sec1_motivating_chain_example with ⟨_, _, hfilt, hsum⟩
  exact ⟨sec1Chain_validIter, hf₀, iteratorSpecContract_refines_validBase sec1ChainSpec,
    validIter_satisfies_iteratorSpecContract sec1Chain_validIter,
    sec1ChainImpl.stepN_mtr 4 (sec1ChainInit [6, 2, 9]), hfilt, hsum⟩

/-- Joint non-vacuity witness for the global `LeadsToWellFormed` soundness theorem and global
type-dependent contract refinement (`MethodContract.trivial.Refines globalIteratorSpecContract`)
on `Counter` with `counterPartialSpec` (`main.tex:306-312`) over `[0, 1, 2]`. -/
public theorem global_wellFormed_joint_nonvacuity :
    counterPartialSpec.LeadsToWellFormed ∧
    (∀ s, counterPartialSpec.SatisfiesObligations s (counterImpl.next s).1
      (counterImpl.next s).2) ∧
    (MethodContract.trivial (S := CounterState) (R := Option ℤ)).Refines
      (MethodContract.globalIteratorSpecContract counterPartialSpec) ∧
    counterImpl.toLTS.MTr (CounterState.new 2) [some 0, some 1, some 2, none]
      (counterImpl.stepN 4 (CounterState.new 2)).1 ∧
    counterPartialSpec.leadsto (CounterState.new 2)
      (counterImpl.stepN 4 (CounterState.new 2)).1 := by
  have hnext : ∀ s, counterPartialSpec.SatisfiesObligations s
      (counterImpl.next s).1 (counterImpl.next s).2 := by
    intro s
    by_cases hle : s.pos ≤ s.endBound
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [counterPartialSpec.obligationQ1_iff]
        simp [hle]
      · rw [counterPartialSpec.obligationQ2_iff]
        simp [hle]
      · rw [counterPartialSpec.obligationQ3_iff]
        intro hc
        exact absurd hle hc
      · rw [counterPartialSpec.obligationQ4_iff]
        intro _
        exact ⟨s.pos, by simp [hle], by simp [hle]⟩
      · rw [counterPartialSpec.obligationQ5_iff]
        intro hc
        exact absurd hle hc
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [counterPartialSpec.obligationQ1_iff]
        simp [hle]
      · rw [counterPartialSpec.obligationQ2_iff]
        simp [hle]
      · rw [counterPartialSpec.obligationQ3_iff]
        intro _
        simp [hle]
      · rw [counterPartialSpec.obligationQ4_iff]
        intro hnc
        exact absurd hle hnc
      · rw [counterPartialSpec.obligationQ5_iff]
        intro _
        simp [hle]
  have hmtr : counterImpl.toLTS.MTr (CounterState.new 2) [some 0, some 1, some 2, none]
      (counterImpl.stepN 4 (CounterState.new 2)).1 := by
    have h := counterImpl.stepN_mtr 4 (CounterState.new 2)
    have hrs : (counterImpl.stepN 4 (CounterState.new 2)).2 = [some 0, some 1, some 2, none] := rfl
    simpa [hrs] using h
  refine ⟨counterPartialSpec_wellFormed, hnext,
    globalIteratorSpecContract_refines_trivial counterPartialSpec, hmtr, ?_⟩
  exact (soundness_global_mtr counterImpl counterPartialSpec
    counterPartialSpec_wellFormed hnext hmtr).2.1

end Papers.arxiv_2210_09857
