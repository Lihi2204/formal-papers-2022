module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01436.QueryModel

import Mathlib.Computability.Primrec.List

/-!
# Tame Metric Query Algorithms and Figure 2 Point-Renaming Simulator `Sim` (Lemmas 19–21)

Complete `sorry`-free formalization under standard Lean axioms of tameness (`OracleAlg.IsTame`) and
the Subsection 3.1 Figure 2 online point-renaming simulator `Sim`
(, `median_lower_bound_few_queries.tex:1359-1424`),
including Lemmas 19, 20, and 21 (both for individual decision trees and uniformly computable
`MetricQueryAlg` algorithm families) and a concrete non-vacuous `MetricQueryAlg` inhabitant.

## Main definitions

* `Papers.arxiv_2201_01436.OracleAlg.IsTame`: `q`-tameness predicate requiring all queried point
  indices and the output point index to lie in `{0, …, 2 * q}`.
* `Papers.arxiv_2201_01436.simOracleAlg`, `Papers.arxiv_2201_01436.MetricQueryAlg.sim`:
  Figure 2 online point-renaming simulator `Sim`.
* `Papers.arxiv_2201_01436.firstPairMetricQueryAlg`: concrete 1-query nonadaptive tame
  `MetricQueryAlg`.

## Main results

* `Papers.arxiv_2201_01436.injOn_simRename`: Lemma 19.
* `Papers.arxiv_2201_01436.simRename_val_lt_of_mem_queryList`,
  `Papers.arxiv_2201_01436.simRename_run_val_lt`: Lemma 20.
* `Papers.arxiv_2201_01436.simulation_preserves_approx_and_tame`,
  `Papers.arxiv_2201_01436.MetricQueryAlg.sim_preserves_approx`: Lemma 21.
-/

public section

namespace Papers.arxiv_2201_01436

/-- A metric query algorithm `T` on `Fin n` is `q`-tame if on every metric `m`, all queried point
indices and the output index lie in `{0, …, 2 * q}` (the 0-indexed counterpart of `[2q + 1]`,
`median_lower_bound_few_queries.tex:1359-1361`). -/
def OracleAlg.IsTame {n : ℕ} (q : ℕ) (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) : Prop :=
  ∀ m : MetricSpace (Fin n),
    (∀ p ∈ T.metricQueryList m, p.1.val < 2 * q + 1 ∧ p.2.val < 2 * q + 1) ∧
    (T.evalMetric m).val < 2 * q + 1

/-- Append `x` to `seen` if `x ∉ seen`, leaving `seen` unchanged otherwise. -/
def insertSeen {α : Type*} [DecidableEq α] (seen : List α) (x : α) : List α :=
  if x ∈ seen then seen else seen ++ [x]

@[simp]
theorem mem_insertSeen_self {α : Type*} [DecidableEq α] (seen : List α) (x : α) :
    x ∈ insertSeen seen x := by
  dsimp only [insertSeen]
  split_ifs with hx
  · exact hx
  · exact List.mem_append_right seen (List.mem_singleton.mpr rfl)

theorem mem_insertSeen_of_mem {α : Type*} [DecidableEq α] {seen : List α} {y : α}
    (hy : y ∈ seen) (x : α) : y ∈ insertSeen seen x := by
  dsimp only [insertSeen]
  split_ifs
  · exact hy
  · exact List.mem_append_left [x] hy

theorem prefix_insertSeen {α : Type*} [DecidableEq α] (seen : List α) (x : α) :
    seen <+: insertSeen seen x := by
  dsimp only [insertSeen]
  split_ifs
  · exact List.prefix_rfl
  · exact List.prefix_append seen [x]

theorem nodup_insertSeen {α : Type*} [DecidableEq α] {seen : List α} (h : seen.Nodup) (x : α) :
    (insertSeen seen x).Nodup := by
  dsimp only [insertSeen]
  split_ifs with hx
  · exact h
  · exact List.nodup_append.mpr ⟨h, List.nodup_singleton x,
      fun _ hy₁ _ hz₂ hyz ↦ hx (by subst hyz; exact List.mem_singleton.mp hz₂ ▸ hy₁)⟩

theorem length_insertSeen_le {α : Type*} [DecidableEq α] (seen : List α) (x : α) :
    (insertSeen seen x).length ≤ seen.length + 1 := by
  dsimp only [insertSeen]
  split_ifs <;> simp

private lemma idxOf_lt_and_length_le_of_nodup {n : ℕ} {seen : List (Fin n)} (h : seen.Nodup)
    {x : Fin n} (hx : x ∈ seen) : seen.idxOf x < seen.length ∧ seen.length ≤ n :=
  ⟨List.idxOf_lt_length_of_mem hx, by
    calc seen.length = seen.toFinset.card := (List.toFinset_card_of_nodup h).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n⟩

private def seenIdxOrSelf {n : ℕ} (seen : List (Fin n)) (x : Fin n) : Fin n :=
  if h : seen.idxOf x < n then ⟨seen.idxOf x, h⟩ else x

/-- Permutation of `Fin n` extending the order-of-first-appearance numbering on `seen`. -/
def extendSeenPerm {n : ℕ} (seen : List (Fin n)) (hnd : seen.Nodup) : Equiv.Perm (Fin n) :=
  let full := seen ++ (List.finRange n).filter fun x ↦ !decide (x ∈ seen)
  have hfull_nd : full.Nodup := List.nodup_append.mpr ⟨hnd, (List.nodup_finRange n).filter _,
    fun _ hx₁ _ hx₂ hxy ↦ by
      subst hxy
      have hf := (List.mem_filter.mp hx₂).2
      simp [hx₁] at hf⟩
  have hfull_mem : ∀ x : Fin n, x ∈ full := fun x ↦ by
    by_cases hx : x ∈ seen
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right seen (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hx]⟩)
  have hfull_len : full.length = n := le_antisymm
    (by calc full.length = full.toFinset.card := (List.toFinset_card_of_nodup hfull_nd).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n)
    (by calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ ≤ full.toFinset.card := Finset.card_le_card fun x _ ↦ List.mem_toFinset.mpr (hfull_mem x)
      _ = full.length := List.toFinset_card_of_nodup hfull_nd)
  { toFun := fun x ↦ ⟨full.idxOf x, (List.idxOf_lt_length_of_mem (hfull_mem x)).trans_eq hfull_len⟩
    invFun := fun i ↦ full[i.val]'(i.isLt.trans_eq hfull_len.symm)
    left_inv := fun _ ↦ List.getElem_idxOf _
    right_inv := fun i ↦ Fin.ext (hfull_nd.idxOf_getElem i.val _) }

private lemma extendSeenPerm_val_of_mem {n : ℕ} {seen : List (Fin n)} (hnd : seen.Nodup)
    {x : Fin n} (hx : x ∈ seen) : (extendSeenPerm seen hnd x).val = seen.idxOf x :=
  List.idxOf_append_of_mem hx

private lemma seenIdxOrSelf_eq_extendSeenPerm {n : ℕ} {seen L : List (Fin n)} (hL : L.Nodup)
    (hpref : seen <+: L) {x : Fin n} (hx : x ∈ seen) :
    seenIdxOrSelf seen x = extendSeenPerm L hL x := by
  obtain ⟨t, rfl⟩ := hpref
  obtain ⟨h₁, h₂⟩ := idxOf_lt_and_length_le_of_nodup (List.nodup_append.mp hL).1 hx
  have hlt : seen.idxOf x < n := h₁.trans_le h₂
  exact Fin.ext (by
    simp only [seenIdxOrSelf, hlt, ↓reduceDIte,
      extendSeenPerm_val_of_mem hL (List.mem_append_left t hx), List.idxOf_append_of_mem hx])

/-- State-carrying point-renaming simulator starting from already-encountered list `seen`. -/
def OracleAlg.simWithSeen {n : ℕ} :
    OracleAlg (Fin n × Fin n) ℝ (Fin n) → List (Fin n) → OracleAlg (Fin n × Fin n) ℝ (Fin n)
  | .pure z, seen => .pure (seenIdxOrSelf (insertSeen seen z) z)
  | .step c k, seen => .step c (k.simWithSeen seen)
  | .query (a, b) k, seen =>
    let s₂ := insertSeen (insertSeen seen a) b
    .query (seenIdxOrSelf s₂ a, seenIdxOrSelf s₂ b) fun r ↦ (k r).simWithSeen s₂

/-- **Figure 2 simulator `Sim`** (,
`median_lower_bound_few_queries.tex:1368-1396`), renaming queried and returned points sequentially
as they are first encountered. -/
def simOracleAlg {n : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) :
    OracleAlg (Fin n × Fin n) ℝ (Fin n) :=
  T.simWithSeen []

/-- State-carrying accumulator of distinct points encountered along `T`'s execution on `f`. -/
def OracleAlg.simSeenWith {n : ℕ} :
    OracleAlg (Fin n × Fin n) ℝ (Fin n) → List (Fin n) → (Fin n × Fin n → ℝ) → List (Fin n)
  | .pure z, seen, _ => insertSeen seen z
  | .step _ k, seen, f => k.simSeenWith seen f
  | .query (a, b) k, seen, f => (k (f (a, b))).simSeenWith (insertSeen (insertSeen seen a) b) f

/-- Duplicate-free list of distinct points `{a₁, b₁, …, aₖ, bₖ, z*}` encountered by `T` on `f`. -/
def simSeenList {n : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) (f : Fin n × Fin n → ℝ) :
    List (Fin n) :=
  T.simSeenWith [] f

private lemma simSeenWith_props {n : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n))
    (seen : List (Fin n)) (f : Fin n × Fin n → ℝ) :
    seen <+: T.simSeenWith seen f ∧ (seen.Nodup → (T.simSeenWith seen f).Nodup) ∧
      T.run f ∈ T.simSeenWith seen f ∧
      (∀ p ∈ T.queryList f, p.1 ∈ T.simSeenWith seen f ∧ p.2 ∈ T.simSeenWith seen f) ∧
      (T.simSeenWith seen f).length ≤ seen.length + 2 * T.queries f + 1 := by
  induction T generalizing seen with
  | pure z =>
    dsimp only [OracleAlg.simSeenWith]
    rw [OracleAlg.run_pure, OracleAlg.queryList_pure, OracleAlg.queries_pure]
    have hl := length_insertSeen_le seen z
    exact ⟨prefix_insertSeen seen z, fun h ↦ nodup_insertSeen h z, mem_insertSeen_self seen z,
      fun _ hp ↦ (List.not_mem_nil hp).elim, by omega⟩
  | step _ _ ih => exact ih seen
  | query q _ ih =>
    rcases q with ⟨a, b⟩
    dsimp only [OracleAlg.simSeenWith]
    rw [OracleAlg.run_query, OracleAlg.queryList_query, OracleAlg.queries_query]
    obtain ⟨hp, hnd, hrun, hql, hlen⟩ := ih (f (a, b)) (insertSeen (insertSeen seen a) b)
    have h₁ := length_insertSeen_le seen a
    have h₂ := length_insertSeen_le (insertSeen seen a) b
    refine ⟨(prefix_insertSeen seen a).trans ((prefix_insertSeen _ b).trans hp),
      fun h ↦ hnd (nodup_insertSeen (nodup_insertSeen h a) b), hrun, fun p hp' ↦ ?_, by omega⟩
    rcases List.mem_cons.mp hp' with rfl | hp''
    · exact ⟨hp.subset (mem_insertSeen_of_mem (mem_insertSeen_self seen a) b),
        hp.subset (mem_insertSeen_self _ b)⟩
    · exact hql p hp''

/-- The list `simSeenList T f` of encountered points contains no duplicates. -/
theorem simSeenList_nodup {n : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n))
    (f : Fin n × Fin n → ℝ) : (simSeenList T f).Nodup :=
  (simSeenWith_props T [] f).2.1 List.nodup_nil

/-- Permutation of `Fin n` extending `Sim`'s sequential renaming `π` on `simSeenList T f`. -/
def simPerm {n : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) (f : Fin n × Fin n → ℝ) :
    Equiv.Perm (Fin n) :=
  extendSeenPerm (simSeenList T f) (simSeenList_nodup T f)

/-- Point-renaming map `π : Fin n → Fin n` constructed by `Sim` when `T` executes on `f`. -/
def simRename {n : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) (f : Fin n × Fin n → ℝ) :
    Fin n → Fin n :=
  ⇑(simPerm T f)

/-- **Lemma 19** (, `median_lower_bound_few_queries.tex:1398-1402`):
when `Sim` terminates, `π` is injective on all encountered points `{a₁, b₁, …, aₖ, bₖ, z*}`. -/
theorem injOn_simRename {n : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n))
    (f : Fin n × Fin n → ℝ) : Set.InjOn (simRename T f) {x : Fin n | x ∈ simSeenList T f} :=
  (simPerm T f).injective.injOn

/-- If `T.queries f ≤ q`, at most `2 * q + 1` distinct points appear in `simSeenList T f`. -/
theorem length_simSeenList_le {n q : ℕ} {T : OracleAlg (Fin n × Fin n) ℝ (Fin n)}
    {f : Fin n × Fin n → ℝ} (hq : T.queries f ≤ q) : (simSeenList T f).length ≤ 2 * q + 1 := by
  have h := (simSeenWith_props T [] f).2.2.2.2
  simp only [List.length_nil, Nat.zero_add] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq) 1)

/-- **Lemma 20 (queried points)** (,
`median_lower_bound_few_queries.tex:1407-1410`): if `T.queries f ≤ q`, every queried pair
`(aᵢ, bᵢ)` has `π(aᵢ) < 2 * q + 1` and `π(bᵢ) < 2 * q + 1`. -/
theorem simRename_val_lt_of_mem_queryList {n q : ℕ} {T : OracleAlg (Fin n × Fin n) ℝ (Fin n)}
    {f : Fin n × Fin n → ℝ} (hq : T.queries f ≤ q) {p : Fin n × Fin n} (hp : p ∈ T.queryList f) :
    (simRename T f p.1).val < 2 * q + 1 ∧ (simRename T f p.2).val < 2 * q + 1 := by
  obtain ⟨hp₁, hp₂⟩ := (simSeenWith_props T [] f).2.2.2.1 p hp
  have hlen := length_simSeenList_le hq
  exact ⟨(extendSeenPerm_val_of_mem _ hp₁).trans_lt
      ((List.idxOf_lt_length_of_mem hp₁).trans_le hlen),
    (extendSeenPerm_val_of_mem _ hp₂).trans_lt
      ((List.idxOf_lt_length_of_mem hp₂).trans_le hlen)⟩

/-- **Lemma 20 (output point)** (,
`median_lower_bound_few_queries.tex:1407-1410`): if `T.queries f ≤ q`, the renamed output satisfies
`π(z*) < 2 * q + 1`. -/
theorem simRename_run_val_lt {n q : ℕ} {T : OracleAlg (Fin n × Fin n) ℝ (Fin n)}
    {f : Fin n × Fin n → ℝ} (hq : T.queries f ≤ q) : (simRename T f (T.run f)).val < 2 * q + 1 :=
  have hmem := (simSeenWith_props T [] f).2.2.1
  (extendSeenPerm_val_of_mem _ hmem).trans_lt
    ((List.idxOf_lt_length_of_mem hmem).trans_le (length_simSeenList_le hq))

private lemma simWithSeen_exists_perm {n : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n))
    (seen : List (Fin n)) (hnd : seen.Nodup) (f : Fin n × Fin n → ℝ) :
    ∃ (L : List (Fin n)) (hL : L.Nodup), seen <+: L ∧
      let σ := extendSeenPerm L hL
      let fσ : Fin n × Fin n → ℝ := fun p ↦ f (σ p.1, σ p.2)
      L = T.simSeenWith seen fσ ∧ (T.simWithSeen seen).run f = σ (T.run fσ) ∧
        (T.simWithSeen seen).queryList f = (T.queryList fσ).map (Prod.map σ σ) ∧
        (T.simWithSeen seen).queries f = T.queries fσ ∧
        (T.simWithSeen seen).steps f = T.steps fσ := by
  induction T generalizing seen with
  | pure z =>
    refine ⟨insertSeen seen z, nodup_insertSeen hnd z, prefix_insertSeen seen z, ?_⟩
    simp [OracleAlg.simSeenWith, OracleAlg.simWithSeen,
      seenIdxOrSelf_eq_extendSeenPerm (nodup_insertSeen hnd z) List.prefix_rfl
        (mem_insertSeen_self seen z)]
  | step _ _ ih =>
    obtain ⟨L, hL, hp, hseen, hr, hql, hq, hs⟩ := ih seen hnd
    exact ⟨L, hL, hp, hseen, hr, hql, hq, congrArg _ hs⟩
  | query q k ih =>
    rcases q with ⟨a, b⟩
    let s₂ := insertSeen (insertSeen seen a) b
    obtain ⟨L, hL, hs₂, hseen, hr, hql, hqr, hst⟩ :=
      ih (f (seenIdxOrSelf s₂ a, seenIdxOrSelf s₂ b)) s₂
        (nodup_insertSeen (nodup_insertSeen hnd a) b)
    refine ⟨L, hL, (prefix_insertSeen seen a).trans ((prefix_insertSeen _ b).trans hs₂), ?_⟩
    dsimp only [OracleAlg.simSeenWith, OracleAlg.simWithSeen]
    have ha := seenIdxOrSelf_eq_extendSeenPerm hL hs₂
      (mem_insertSeen_of_mem (mem_insertSeen_self seen a) b)
    have hb := seenIdxOrSelf_eq_extendSeenPerm hL hs₂ (mem_insertSeen_self (insertSeen seen a) b)
    simp only [OracleAlg.run_query, OracleAlg.queryList_query, OracleAlg.queries_query,
      OracleAlg.steps_query]
    rw [ha, hb] at hseen hr hql hqr hst ⊢
    exact ⟨hseen, hr, by rw [List.map_cons, Prod.map_apply, hql],
      congrArg (1 + ·) hqr, congrArg (1 + ·) hst⟩

/-- Isometric permutation simulation theorem: executing `simOracleAlg T` on any metric `m` equals
executing `T` on the isometric pullback metric `MetricSpace.induced σ σ.injective m` for
`σ = simPerm T`. -/
theorem exists_perm_simOracleAlg {n : ℕ}
    (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) (m : MetricSpace (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      let m' := MetricSpace.induced σ σ.injective m
      (simOracleAlg T).evalMetric m = σ (T.evalMetric m') ∧
      (simOracleAlg T).metricQueries m = T.metricQueries m' ∧
      (simOracleAlg T).metricSteps m = T.metricSteps m' ∧
      (simOracleAlg T).metricQueryList m = (T.metricQueryList m').map (Prod.map σ σ) ∧
      σ = simPerm T (distOracle (Fin n) m') := by
  obtain ⟨L, hL, -, hseen, hr, hql, hqr, hst⟩ :=
    simWithSeen_exists_perm T [] List.nodup_nil (distOracle (Fin n) m)
  have hcongr : ∀ {l₁ l₂ : List (Fin n)} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup),
      l₁ = l₂ → extendSeenPerm l₁ h₁ = extendSeenPerm l₂ h₂ := by
    rintro _ _ _ _ rfl
    rfl
  exact ⟨extendSeenPerm L hL, hr, hqr, hst, hql, hcongr hL _ hseen⟩

/-- Pointwise tameness on a single metric `m`: whenever `T` makes at most `q` queries on every
isometric permutation of `m`, `simOracleAlg T` on `m` makes at most `q` queries, keeps all queried
indices and its output below `2 * q + 1`, and preserves `β`-approximation. -/
theorem simOracleAlg_tame_on_metric {n q : ℕ} (T : OracleAlg (Fin n × Fin n) ℝ (Fin n))
    (m : MetricSpace (Fin n))
    (hq : ∀ σ : Equiv.Perm (Fin n), T.metricQueries (MetricSpace.induced σ σ.injective m) ≤ q) :
    (simOracleAlg T).metricQueries m ≤ q ∧
      (∀ p ∈ (simOracleAlg T).metricQueryList m, p.1.val < 2 * q + 1 ∧ p.2.val < 2 * q + 1) ∧
      ((simOracleAlg T).evalMetric m).val < 2 * q + 1 := by
  obtain ⟨σ, heval, hqeq, -, hqlist, hσ⟩ := exists_perm_simOracleAlg T m
  set m' := MetricSpace.induced σ σ.injective m
  have hqm' : T.queries (distOracle (Fin n) m') ≤ q := hq σ
  have hren : ∀ x : Fin n, σ x = simRename T (distOracle (Fin n) m') x :=
    fun x ↦ congrFun (congrArg DFunLike.coe hσ) x
  refine ⟨hqeq.trans_le hqm', fun p' hp' ↦ ?_, by rw [heval, hren]; exact simRename_run_val_lt hqm'⟩
  rw [hqlist, List.mem_map] at hp'
  obtain ⟨p, hp, rfl⟩ := hp'
  rw [Prod.map_apply, hren p.1, hren p.2]
  exact simRename_val_lt_of_mem_queryList hqm' hp

/-- If `T` makes at most `q` queries on every metric on `Fin n`, then `simOracleAlg T` is
`q`-tame. -/
theorem isTame_simOracleAlg {n q : ℕ} {T : OracleAlg (Fin n × Fin n) ℝ (Fin n)}
    (hq : ∀ m : MetricSpace (Fin n), T.metricQueries m ≤ q) : (simOracleAlg T).IsTame q :=
  fun m ↦ (simOracleAlg_tame_on_metric T m fun _ ↦ hq _).2

/-- If `T` is `β`-approximate on every metric on `Fin n`, then so is `simOracleAlg T`. -/
theorem isApproxOneMedian_simOracleAlg {n : ℕ} {T : OracleAlg (Fin n × Fin n) ℝ (Fin n)} {β : ℝ}
    (happrox : ∀ m : MetricSpace (Fin n), @IsApproxOneMedian (Fin n) m _ β (T.evalMetric m))
    (m : MetricSpace (Fin n)) :
    @IsApproxOneMedian (Fin n) m _ β ((simOracleAlg T).evalMetric m) := by
  obtain ⟨σ, heval, -, -, -, -⟩ := exists_perm_simOracleAlg T m
  rw [heval]
  exact (isApproxOneMedian_induced_equiv σ m).mp (happrox _)

/-- **Lemma 21** (,
`median_lower_bound_few_queries.tex:1418-1424`): if `alg` is a `q(n)`-query `h(n)`-approximation
algorithm family for metric $1$-median, then `fun n ↦ simOracleAlg (alg n)` is a `q(n)`-tame,
`q(n)`-query, `h(n)`-approximation algorithm family for metric $1$-median. -/
theorem simulation_preserves_approx_and_tame
    {alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (Fin n)} {q : ℕ+ → ℕ} {h : ℕ+ → ℝ}
    (hq : HasQueryBoundFamily alg q) (happrox : IsApproxAlgFamily alg h) :
    (∀ n : ℕ+, (simOracleAlg (alg n)).IsTame (q n)) ∧
      HasQueryBoundFamily (fun n ↦ simOracleAlg (alg n)) q ∧
      IsApproxAlgFamily (fun n ↦ simOracleAlg (alg n)) h :=
  ⟨fun n ↦ isTame_simOracleAlg (hq n),
    fun n m ↦ (simOracleAlg_tame_on_metric (alg n) m fun _ ↦ hq n _).1,
    fun n m ↦ isApproxOneMedian_simOracleAlg (happrox n) m⟩

private def simSeenRec (stepT : List ℚ → ℕ ⊕ (ℕ × ℕ)) (hist : List ℚ) (init : List ℕ) :
    ℕ → List ℕ
  | 0 => init
  | k + 1 =>
    let s := simSeenRec stepT hist init k
    match stepT (hist.take k) with
    | .inl _ => s
    | .inr (a, b) => insertSeen (insertSeen s a) b

private lemma simSeenRec_succ (stepT : List ℚ → ℕ ⊕ (ℕ × ℕ)) (hist : List ℚ) (init : List ℕ)
    (k : ℕ) : simSeenRec stepT hist init (k + 1) = match stepT (hist.take k) with
      | .inl _ => simSeenRec stepT hist init k
      | .inr (a, b) => insertSeen (insertSeen (simSeenRec stepT hist init k) a) b := rfl

private def clampIdx (n : ℕ) (s : List ℕ) (x : ℕ) : ℕ :=
  if s.idxOf x < n then s.idxOf x else x

private def simOutOfSeen (n : ℕ) (s : List ℕ) : ℕ ⊕ (ℕ × ℕ) → ℕ ⊕ (ℕ × ℕ)
  | .inl z => .inl (clampIdx n (insertSeen s z) z)
  | .inr (a, b) =>
    let s₂ := insertSeen (insertSeen s a) b
    .inr (clampIdx n s₂ a, clampIdx n s₂ b)

private lemma map_val_insertSeen {n : ℕ} (seen : List (Fin n)) (x : Fin n) :
    (insertSeen seen x).map Fin.val = insertSeen (seen.map Fin.val) x.val := by
  have hmem : x ∈ seen ↔ x.val ∈ seen.map Fin.val := ⟨List.mem_map_of_mem, fun h ↦ by
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h
    exact Fin.ext hyx ▸ hy⟩
  dsimp only [insertSeen]
  by_cases hx : x ∈ seen
  · simp [hx, hmem.mp hx]
  · simp [hx, mt hmem.mpr hx]

private lemma val_seenIdxOrSelf {n : ℕ} (seen : List (Fin n)) (x : Fin n) :
    (seenIdxOrSelf seen x).val = clampIdx n (seen.map Fin.val) x.val := by
  have hidx : (seen.map Fin.val).idxOf x.val = seen.idxOf x := by
    induction seen with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.idxOf_cons]
      by_cases h : a = x
      · subst h
        simp
      · simp [beq_false_of_ne h, beq_false_of_ne fun hv : a.val = x.val ↦ h (Fin.ext hv), ih]
  simp only [seenIdxOrSelf, clampIdx, hidx]
  split_ifs <;> rfl

private lemma simOutOfSeen_simSeenRec_eq {n : ℕ}
    (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) (seen : List (Fin n)) (hist : List ℚ) :
    simOutOfSeen n (simSeenRec T.stepAtRatHistory hist (seen.map Fin.val) hist.length)
      (T.stepAtRatHistory hist) = (T.simWithSeen seen).stepAtRatHistory hist := by
  induction T generalizing seen hist with
  | pure z =>
    have hconst : ∀ m, simSeenRec
        (OracleAlg.pure z : OracleAlg (Fin n × Fin n) ℝ (Fin n)).stepAtRatHistory hist
        (seen.map Fin.val) m = seen.map Fin.val := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => simp [simSeenRec_succ, ih]
    simp [hconst, simOutOfSeen, OracleAlg.simWithSeen, val_seenIdxOrSelf, map_val_insertSeen]
  | step c k ih =>
    rw [show (OracleAlg.step c k).stepAtRatHistory = k.stepAtRatHistory from
      funext (OracleAlg.stepAtRatHistory_step c k)]
    exact ih seen hist
  | query q k ih =>
    rcases q with ⟨a, b⟩
    cases hist with
    | nil =>
      simp [simSeenRec, simOutOfSeen, OracleAlg.simWithSeen, val_seenIdxOrSelf, map_val_insertSeen]
    | cons r rest =>
      have hshift : ∀ m, simSeenRec (OracleAlg.query (a, b) k).stepAtRatHistory (r :: rest)
          (seen.map Fin.val) (m + 1) = simSeenRec (k (r : ℝ)).stepAtRatHistory rest
            ((insertSeen (insertSeen seen a) b).map Fin.val) m := fun m ↦ by
        induction m with
        | zero => simp [simSeenRec, ← map_val_insertSeen]
        | succ m ihm =>
          rw [simSeenRec_succ, ihm, simSeenRec_succ]
          rfl
      rw [List.length_cons, hshift, OracleAlg.stepAtRatHistory_query_cons,
        ih (r : ℝ) (insertSeen (insertSeen seen a) b) rest]
      rfl

private lemma primrec_insertSeen_nat : Primrec₂ (insertSeen (α := ℕ)) := by
  have hmem : PrimrecPred fun p : List ℕ × ℕ ↦ p.2 ∈ p.1 :=
    (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.snd Primrec.fst)
      (Primrec.list_length.comp Primrec.fst)).of_eq fun ⟨_, _⟩ ↦ List.idxOf_lt_length_iff
  exact (Primrec.ite hmem Primrec.fst Primrec.list_concat).to₂

private lemma primrec_list_take_rat : Primrec₂ (List.take : ℕ → List ℚ → List ℚ) := by
  have h : Primrec fun p : ℕ × List ℚ ↦ p.2.take p.1 :=
    (Primrec.listFilterMap (Primrec.list_range.comp Primrec.fst)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq
      fun ⟨n, l⟩ ↦ by
        dsimp only
        induction n generalizing l with
        | zero => simp
        | succ n ih =>
          cases l with
          | nil => simp
          | cons a rest =>
            rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
            simpa [Function.comp_def] using ih rest
  exact h.to₂

private lemma primrec_simOutOfSeen :
    Primrec fun p : (ℕ × List ℕ) × (ℕ ⊕ (ℕ × ℕ)) ↦ simOutOfSeen p.1.1 p.1.2 p.2 := by
  open Primrec in
  have hclamp : Primrec fun t : (ℕ × List ℕ) × ℕ ↦ clampIdx t.1.1 t.1.2 t.2 :=
    Primrec.ite (nat_lt.comp (list_idxOf.comp snd (snd.comp fst)) (fst.comp fst))
      (list_idxOf.comp snd (snd.comp fst)) snd
  have hn : Primrec (fun w : ((ℕ × List ℕ) × (ℕ ⊕ (ℕ × ℕ))) × (ℕ × ℕ) ↦ w.1.1.1) :=
    fst.comp (fst.comp fst)
  have hs0 : Primrec (fun w : ((ℕ × List ℕ) × (ℕ ⊕ (ℕ × ℕ))) × (ℕ × ℕ) ↦ w.1.1.2) :=
    snd.comp (fst.comp fst)
  have hs₂ := primrec_insertSeen_nat.comp
    (primrec_insertSeen_nat.comp hs0 (fst.comp snd)) (snd.comp snd)
  exact (sumCasesOn snd
    (sumInl.comp (hclamp.comp (((fst.comp (fst.comp fst)).pair
      (primrec_insertSeen_nat.comp (snd.comp (fst.comp fst)) snd)).pair snd))).to₂
    (sumInr.comp ((hclamp.comp ((hn.pair hs₂).pair (fst.comp snd))).pair
      (hclamp.comp ((hn.pair hs₂).pair (snd.comp snd))))).to₂).of_eq
    fun ⟨_, res⟩ ↦ by cases res <;> rfl

/-- Uniform computable Figure 2 simulator `A.sim : MetricQueryAlg` for any `A : MetricQueryAlg`. -/
def MetricQueryAlg.sim (A : MetricQueryAlg) : MetricQueryAlg where
  tree n := simOracleAlg (A.tree n)
  computableStepper := by
    open _root_.Computable in
    have htake := primrec_list_take_rat.to_comp.comp
      (fst.comp (snd (α := ℕ+ × List ℚ) (β := ℕ × List ℕ))) (snd.comp fst)
    have hstep := (sumCasesOn (A.computableStepper.comp ((fst.comp fst).pair htake))
      (snd.comp (snd.comp fst)).to₂
      (primrec_insertSeen_nat.to_comp.comp
        (primrec_insertSeen_nat.to_comp.comp (snd.comp (snd.comp fst)) (fst.comp snd))
        (snd.comp snd)).to₂).to₂
    have hseen : _root_.Computable fun p : ℕ+ × List ℚ ↦
        simSeenRec (fun l ↦ ratHistoryStepper A.tree (p.1, l)) p.2 [] p.2.length := by
      refine (nat_rec (Primrec.list_length.to_comp.comp snd) (const ([] : List ℕ)) hstep).of_eq
        fun ⟨n, hist⟩ ↦ ?_
      induction hist.length with
      | zero => rfl
      | succ k ih =>
        dsimp only [simSeenRec] at ih ⊢
        rw [ih]
        cases ratHistoryStepper A.tree (n, hist.take k) <;> rfl
    exact (primrec_simOutOfSeen.to_comp.comp
      (((computable_pnat_val.comp fst).pair hseen).pair A.computableStepper)).of_eq
        fun ⟨n, hist⟩ ↦ simOutOfSeen_simSeenRec_eq (A.tree n) [] hist

@[simp]
theorem MetricQueryAlg.sim_tree (A : MetricQueryAlg) (n : ℕ+) :
    A.sim.tree n = simOracleAlg (A.tree n) := by
  rfl

/-- Uniform computable form of **Lemma 21**: for any
`A : MetricQueryAlg` with query bound `q` and approximation ratio `h`, `A.sim` is `q`-tame, makes
at most `q` queries, and is `h`-approximate. -/
theorem MetricQueryAlg.sim_preserves_approx (A : MetricQueryAlg) {q : ℕ+ → ℕ} {h : ℕ+ → ℝ}
    (hq : HasQueryBoundFamily A.tree q) (happrox : IsApproxAlgFamily A.tree h) :
    (∀ n : ℕ+, (A.sim.tree n).IsTame (q n)) ∧
      HasQueryBoundFamily A.sim.tree q ∧
      IsApproxAlgFamily A.sim.tree h :=
  simulation_preserves_approx_and_tame hq happrox

/-! ### Concrete non-vacuous `MetricQueryAlg` inhabitant -/

private def firstPairSnd (n : ℕ+) : Fin n :=
  ⟨min 1 (n - 1), by have := n.pos; omega⟩

/-- Concrete nontrivial 1-query nonadaptive tame `MetricQueryAlg`: on `n ≥ 2` queries `d(0, 1)` and
outputs `0` if `d(0, 1) ≤ 1` and `1` otherwise. -/
noncomputable def firstPairMetricQueryAlg : MetricQueryAlg where
  tree n := OracleAlg.ofNonadaptiveTimed [(⟨0, n.pos⟩, firstPairSnd n)] fun as ↦ by
    classical
    exact ⟨if as.headD 0 ≤ 1 then ⟨0, n.pos⟩ else firstPairSnd n, 1⟩
  computableStepper := by
    open _root_.Computable in
    have hsnd : _root_.Computable fun p : ℕ+ × List ℚ ↦ min 1 ((p.1 : ℕ) - 1) :=
      (Primrec.nat_min.comp (Primrec.const 1)
        (Primrec.pred.comp (primrec_pnat_val.comp Primrec.fst))).to_comp
    have hrle : _root_.Computable fun q : (ℕ+ × List ℚ) × ℚ ↦ decide (q.2 ≤ 1) :=
      (computablePred_rat_le.decide.comp
        (snd.pair (computable_rat_ofNat.comp (const 1)))).of_eq fun _ ↦ by simp
    have hsome : _root_.Computable₂ fun (p : ℕ+ × List ℚ) (r : ℚ) ↦
        (bif decide (r ≤ 1) then Sum.inl 0 else Sum.inl (min 1 ((p.1 : ℕ) - 1)) : ℕ ⊕ (ℕ × ℕ)) :=
      (_root_.Computable.cond hrle (const (Sum.inl 0))
        (Primrec.sumInl.to_comp.comp (hsnd.comp fst))).to₂
    refine (option_casesOn (Primrec.list_head?.to_comp.comp snd)
      (Primrec.sumInr.to_comp.comp ((const 0).pair hsnd)) hsome).of_eq fun ⟨n, hist⟩ ↦ ?_
    cases hist with
    | nil => rfl
    | cons r _ =>
      simp only [List.head?_cons, ratHistoryStepper_apply, OracleAlg.ofNonadaptiveTimed_cons,
        OracleAlg.stepAtRatHistory_query_cons, OracleAlg.ofNonadaptiveTimed_nil,
        OracleAlg.stepAtRatHistory_step, OracleAlg.stepAtRatHistory_pure, List.headD_cons,
        firstPairSnd]
      have hcast : ((r : ℝ) ≤ 1) ↔ r ≤ 1 := by exact_mod_cast Iff.rfl
      by_cases hr : r ≤ 1 <;> simp [hr, hcast]

/-- Canonical `Inhabited` instance for `MetricQueryAlg`. -/
noncomputable instance instInhabitedMetricQueryAlg : Inhabited MetricQueryAlg :=
  ⟨firstPairMetricQueryAlg⟩

/-- `firstPairMetricQueryAlg` issues at most `1` query on every metric space on `Fin n`. -/
theorem firstPairMetricQueryAlg_metricQueries_le_one (n : ℕ+) (m : MetricSpace (Fin n)) :
    (firstPairMetricQueryAlg.tree n).metricQueries m ≤ 1 := by
  change (firstPairMetricQueryAlg.tree n).queries (distOracle (Fin n) m) ≤ 1
  simp [firstPairMetricQueryAlg]

/-- `firstPairMetricQueryAlg` is nonadaptive and `1`-tame on every input size `n : ℕ+`. -/
theorem firstPairMetricQueryAlg_nonadaptive_and_tame (n : ℕ+) :
    (firstPairMetricQueryAlg.tree n).IsNonadaptive ∧
      (firstPairMetricQueryAlg.tree n).IsTame 1 := by
  refine ⟨OracleAlg.isNonadaptive_ofNonadaptiveTimed _ _, fun m ↦ ?_⟩
  have hlt : min 1 ((n : ℕ) - 1) < 2 * 1 + 1 := by omega
  change (∀ p ∈ (firstPairMetricQueryAlg.tree n).queryList (distOracle (Fin n) m),
      p.1.val < 2 * 1 + 1 ∧ p.2.val < 2 * 1 + 1) ∧
    ((firstPairMetricQueryAlg.tree n).run (distOracle (Fin n) m)).val < 2 * 1 + 1
  simp only [firstPairMetricQueryAlg, OracleAlg.queryList_ofNonadaptiveTimed, List.mem_singleton,
    forall_eq, firstPairSnd, OracleAlg.run_ofNonadaptiveTimed, List.map_cons, List.map_nil,
    List.headD_cons]
  split_ifs <;> simp [hlt]

end Papers.arxiv_2201_01436
