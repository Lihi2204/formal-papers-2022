module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Mishchenko, Francis Bach,
   Mathieu Even, Blake Woodworth, "Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays",
   arXiv:2206.07638, https://arxiv.org/abs/2206.07638. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delay Schedules, Future Stepsizes, and Delay-Product Identities

Delay schedules for `M`-worker Asynchronous SGD (`extWorker`, `prevIter`, `nextIter`,
`workerDelay`, `iterDelay`, `truncDelay`, `hatStepSize`), exact conservation of worker delays across
iterations, and the delay-product summation identity (`sum_worker_delay_product_eq`, Lemma 10) under
standard Lean axioms.

## Main declarations

- **Delay schedules & future stepsizes**: `Papers.arxiv_2206_07638.extWorker`,
  `Papers.arxiv_2206_07638.prevIter`, `Papers.arxiv_2206_07638.nextIter`,
  `Papers.arxiv_2206_07638.workerDelay`, `Papers.arxiv_2206_07638.iterDelay`,
  `Papers.arxiv_2206_07638.truncDelay`, `Papers.arxiv_2206_07638.hatStepSize`.
- **Delay conservation invariants**:
  `Papers.arxiv_2206_07638.sum_workerDelay_succ_add_iterDelay`,
  `Papers.arxiv_2206_07638.sum_iterDelay_add_workerDelay_eq`,
  `Papers.arxiv_2206_07638.sum_iterDelay_add_workerDelay_le`,
  `Papers.arxiv_2206_07638.sum_iterDelay_le`.
- **Delay-product summation identity (Lemma 10)**:
  `Papers.arxiv_2206_07638.sum_worker_delay_product_eq`.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 1.5 (, `asy_sgd.tex` ):
  `prevIter`, `nextIter`, `workerDelay`, `iterDelay`.
- Section 2 (, `\eqref{eq:def-xhat}`): `hatStepSize`.
- Appendix B.2 (Lemma 10 ): `sum_worker_delay_product_eq`.
- Appendix D: `extWorker`, `truncDelay`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 6 in `SmoothStronglyConvex`).
-/

public section

open Finset BigOperators

namespace Papers.arxiv_2206_07638

/-! ### 1. Horizon-extended worker schedule, `prev`, and `next` -/

/-- Horizon-extended worker schedule for a `K`-update run (`M ≥ 1`): agrees with `worker k` on the
algorithm's active updates `k ≤ K`, and flushes all `M` workers round-robin at post-horizon indices
`k > K` (`⟨(k - K - 1) % M, ...⟩`), ensuring `next(k, m)` is total and finite for every `m` without
affecting any iterate `x_0, ..., x_K`. -/
def extWorker {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) : Fin M :=
  if k ≤ K then worker k else ⟨(k - K - 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩

/-- Defining formula for `extWorker`. -/
theorem extWorker_def {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) :
    extWorker worker K k =
      if k ≤ K then worker k else ⟨(k - K - 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩ := by
  unfold extWorker; rfl

/-- On `{0, ..., K}`, `extWorker worker K` agrees with `worker`. -/
@[simp]
theorem extWorker_of_le {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k : ℕ} (hk : k ≤ K) :
    extWorker worker K k = worker k := by
  rw [extWorker_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Every worker appears infinitely often in `extWorker worker K`. -/
theorem exists_ge_extWorker_eq {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) (m : Fin M) :
    ∃ j, k ≤ j ∧ extWorker worker K j = m := by
  have hM : 0 < M := NeZero.pos M
  let q := max k (K + 1)
  let a := q - K - 1
  let r := (m.val + M - a % M) % M
  refine ⟨q + r, le_trans (le_max_left _ _) (Nat.le_add_right _ _), ?_⟩
  have hgt : ¬ q + r ≤ K := by omega
  rw [extWorker_def, ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
  ext
  have hsub : q + r - K - 1 = a + r := by omega
  rw [hsub]
  have hlt : a % M < M := Nat.mod_lt _ hM
  have hsum : a % M + (m.val + M - a % M) = m.val + M := by omega
  calc (a + r) % M
      = (a % M + r) % M := (Nat.mod_add_mod a M r).symm
    _ = (a % M + (m.val + M - a % M) % M) % M := rfl
    _ = (a % M + (m.val + M - a % M)) % M := Nat.add_mod_mod _ _ _
    _ = (m.val + M) % M := by rw [hsum]
    _ = m.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]

/-- Index `prev(k, m) = max { 1 ≤ j < k : worker j = m }` of the most recent 1-based iteration
strictly before `k` at which worker `m` delivered a gradient, defaulting to `0` (initial dispatch)
if worker `m` has not delivered in `{1, ..., k - 1}`. -/
def prevIter {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) (m : Fin M) : ℕ :=
  ((Finset.Ico 1 k).filter (fun j ↦ worker j = m)).sup id

/-- Defining formula for `prevIter`. -/
theorem prevIter_def {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) (m : Fin M) :
    prevIter worker k m = ((Finset.Ico 1 k).filter (fun j ↦ worker j = m)).sup id := by
  unfold prevIter; rfl

/-- At `k = 0`, `prevIter worker 0 m = 0`. -/
@[simp]
theorem prevIter_zero {M : ℕ} (worker : ℕ → Fin M) (m : Fin M) :
    prevIter worker 0 m = 0 := by
  simp [prevIter_def]

/-- At `k = 1`, all workers are still computing their initial dispatch
(`prevIter worker 1 m = 0`). -/
@[simp]
theorem prevIter_one {M : ℕ} (worker : ℕ → Fin M) (m : Fin M) :
    prevIter worker 1 m = 0 := by
  simp [prevIter_def]

/-- On `{0, ..., K + 1}`, `prevIter` of `extWorker worker K` agrees with `prevIter worker`. -/
theorem prevIter_extWorker_eq {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k : ℕ}
    (hk : k ≤ K + 1) (m : Fin M) :
    prevIter (extWorker worker K) k m = prevIter worker k m := by
  rw [prevIter_def, prevIter_def]
  congr 1
  refine Finset.filter_congr fun j hj ↦ ?_
  have hjK : j ≤ K := by
    have := (Finset.mem_Ico.mp hj).2
    omega
  rw [extWorker_of_le worker hjK]

/-- For `k ≥ 1`, `prevIter worker k m < k`. -/
theorem prevIter_lt {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} (hk : 1 ≤ k) (m : Fin M) :
    prevIter worker k m < k := by
  rw [prevIter_def, Finset.sup_lt_iff hk]
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
  exact hj.1.2

/-- Upper bound `prevIter worker k m ≤ k` for every `k`. -/
theorem prevIter_le {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) (m : Fin M) :
    prevIter worker k m ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (prevIter_lt worker hk m).le

private lemma finset_Ico_one_succ {k : ℕ} (hk : 1 ≤ k) :
    Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
  ext j
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

/-- One-step recurrence for `prevIter`: after step `k ≥ 1`, worker `worker k` updates its last
delivery index to `k`, while every other worker's `prevIter` is unchanged. -/
theorem prevIter_succ {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} (hk : 1 ≤ k) (m : Fin M) :
    prevIter worker (k + 1) m = if worker k = m then k else prevIter worker k m := by
  have hprev := prevIter_lt worker hk m
  rw [prevIter_def, prevIter_def, finset_Ico_one_succ hk, Finset.filter_insert]
  split_ifs with hkm
  · rw [Finset.sup_insert]
    rw [prevIter_def] at hprev
    exact sup_eq_left.mpr hprev.le
  · rfl

/-- Immediately after iteration `k ≥ 1`, `prev(k + 1, worker k) = k`. -/
@[simp]
theorem prevIter_succ_self {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} (hk : 1 ≤ k) :
    prevIter worker (k + 1) (worker k) = k := by
  simp [prevIter_succ worker hk]

/-- For `m ≠ worker k` (`k ≥ 1`), `prev(k + 1, m) = prev(k, m)`. -/
theorem prevIter_succ_of_ne {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} (hk : 1 ≤ k) {m : Fin M}
    (hm : worker k ≠ m) :
    prevIter worker (k + 1) m = prevIter worker k m := by
  simp [prevIter_succ worker hk, hm]

/-- `prev(k, m) = 0` iff worker `m` has not delivered in `{1, ..., k - 1}`. -/
theorem prevIter_eq_zero_iff {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) (m : Fin M) :
    prevIter worker k m = 0 ↔ ∀ j, 1 ≤ j → j < k → worker j ≠ m := by
  rw [prevIter_def, ← Nat.le_zero, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_Ico, id_eq]
  constructor
  · intro h j hj1 hjk hjm
    have := h j ⟨⟨hj1, hjk⟩, hjm⟩
    omega
  · intro h j ⟨⟨hj1, hjk⟩, hjm⟩
    exact absurd hjm (h j hj1 hjk)

/-- Whenever `prev(k, m) > 0`, the worker at iteration `prev(k, m)` is `m`. -/
theorem worker_prevIter_of_pos {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} {m : Fin M}
    (hp : 0 < prevIter worker k m) :
    worker (prevIter worker k m) = m := by
  classical
  set S := (Finset.Ico 1 k).filter (fun j ↦ worker j = m)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : prevIter worker k m = 0 := by simp [prevIter_def, S, hne]
    omega
  obtain ⟨j, hjS, hjsup⟩ := S.exists_mem_eq_sup hS id
  have hjeq : j = prevIter worker k m := by simpa [prevIter_def, S] using hjsup.symm
  rw [← hjeq]
  exact (Finset.mem_filter.mp hjS).2

/-- Characterization of `prev(k, m) = j` for `j ≥ 1`. -/
theorem prevIter_eq_iff_of_pos {M : ℕ} (worker : ℕ → Fin M) {k j : ℕ} {m : Fin M} (hj : 1 ≤ j) :
    prevIter worker k m = j ↔ j < k ∧ worker j = m ∧ ∀ i, j < i → i < k → worker i ≠ m := by
  constructor
  · rintro rfl
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0; simp at hj
    have hlt : prevIter worker k m < k := prevIter_lt worker hk1 m
    refine ⟨hlt, worker_prevIter_of_pos worker (by omega), fun i hi hik him ↦ ?_⟩
    have hi_le : i ≤ prevIter worker k m := by
      rw [prevIter_def]
      exact Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hik⟩, him⟩)
    omega
  · rintro ⟨hjk, hwm, hnone⟩
    apply le_antisymm
    · rw [prevIter_def, Finset.sup_le_iff]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      change i ≤ j
      by_contra hgt
      exact hnone i (by omega) hi.1.2 hi.2
    · rw [prevIter_def]
      exact Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, hjk⟩, hwm⟩)

/-- Distinct workers have distinct positive `prevIter` timestamps, since only one worker updates
per iteration. -/
theorem prevIter_injective_of_pos {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} {m₁ m₂ : Fin M}
    (hp₁ : 0 < prevIter worker k m₁) (heq : prevIter worker k m₁ = prevIter worker k m₂) :
    m₁ = m₂ := by
  have hp₂ : 0 < prevIter worker k m₂ := heq ▸ hp₁
  have hw₁ := worker_prevIter_of_pos worker hp₁
  have hw₂ := worker_prevIter_of_pos worker hp₂
  rw [heq] at hw₁
  exact hw₁.symm.trans hw₂

/-- Index `next(k, m) = min { j ≥ k : extWorker worker K j = m }` of the first iteration at or
after `k` at which worker `m` delivers a gradient (using the post-horizon flush for gradients still
in flight after step `K`). -/
def nextIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) (m : Fin M) : ℕ :=
  Nat.find (exists_ge_extWorker_eq worker K k m)

/-- Defining formula for `nextIter`. -/
theorem nextIter_def {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) (m : Fin M) :
    nextIter worker K k m = Nat.find (exists_ge_extWorker_eq worker K k m) := by
  unfold nextIter; rfl

/-- `next(k, m) ≥ k`. -/
theorem le_nextIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) (m : Fin M) :
    k ≤ nextIter worker K k m := by
  rw [nextIter_def]
  exact (Nat.find_spec (exists_ge_extWorker_eq worker K k m)).1

/-- At `next(k, m)`, `extWorker worker K` equals `m`. -/
theorem extWorker_nextIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) (m : Fin M) :
    extWorker worker K (nextIter worker K k m) = m := by
  rw [nextIter_def]
  exact (Nat.find_spec (exists_ge_extWorker_eq worker K k m)).2

/-- No index in `[k, next(k, m))` has `extWorker` equal to `m`. -/
theorem extWorker_ne_of_lt_nextIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k i : ℕ}
    {m : Fin M} (hki : k ≤ i) (hi : i < nextIter worker K k m) :
    extWorker worker K i ≠ m := by
  intro him
  have hle : nextIter worker K k m ≤ i := by
    rw [nextIter_def]
    exact Nat.find_min' (exists_ge_extWorker_eq worker K k m) ⟨hki, him⟩
  omega

/-- No active iteration `i ∈ [k, next(k, m))` with `i ≤ K` has `worker i = m`. -/
theorem worker_ne_of_lt_nextIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k i : ℕ}
    {m : Fin M} (hki : k ≤ i) (hiK : i ≤ K) (hi : i < nextIter worker K k m) :
    worker i ≠ m := by
  rw [← extWorker_of_le worker hiK]
  exact extWorker_ne_of_lt_nextIter worker hki hi

/-- Whenever `next(k, m) ≤ K`, `worker (next(k, m)) = m`. -/
theorem worker_nextIter_of_le {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k : ℕ} {m : Fin M}
    (hle : nextIter worker K k m ≤ K) :
    worker (nextIter worker K k m) = m := by
  rw [← extWorker_of_le worker hle]
  exact extWorker_nextIter worker K k m

/-- `next(k, extWorker worker K k) = k`. -/
@[simp]
theorem nextIter_self_extWorker {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) :
    nextIter worker K k (extWorker worker K k) = k := by
  classical
  refine le_antisymm ?_ (le_nextIter worker K k _)
  rw [nextIter_def]
  exact Nat.find_min' (exists_ge_extWorker_eq worker K k (extWorker worker K k)) ⟨le_rfl, rfl⟩

/-- On active iterations `k ≤ K`, `next(k, worker k) = k`. -/
@[simp]
theorem nextIter_self {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k : ℕ} (hk : k ≤ K) :
    nextIter worker K k (worker k) = k := by
  have := nextIter_self_extWorker worker K k
  rwa [extWorker_of_le worker hk] at this

/-- When `extWorker worker K k ≠ m`, `next(k, m) > k`. -/
theorem nextIter_gt_of_extWorker_ne {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) {m : Fin M}
    (hm : extWorker worker K k ≠ m) :
    k < nextIter worker K k m := by
  have hle := le_nextIter worker K k m
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    have hspec := extWorker_nextIter worker K k m
    rw [← heq] at hspec
    exact hm hspec
  · exact hlt

/-- One-step invariance `next(k, m) = next(k + 1, m)` when `extWorker worker K k ≠ m`. -/
theorem nextIter_eq_succ_of_extWorker_ne {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ)
    {m : Fin M} (hm : extWorker worker K k ≠ m) :
    nextIter worker K k m = nextIter worker K (k + 1) m := by
  classical
  have hgt := nextIter_gt_of_extWorker_ne worker K k hm
  have hge1 := le_nextIter worker K (k + 1) m
  have hw0 := extWorker_nextIter worker K k m
  have hw1 := extWorker_nextIter worker K (k + 1) m
  apply le_antisymm
  · rw [nextIter_def]
    exact Nat.find_min' (exists_ge_extWorker_eq worker K k m) ⟨by omega, hw1⟩
  · rw [nextIter_def]
    exact Nat.find_min' (exists_ge_extWorker_eq worker K (k + 1) m) ⟨by omega, hw0⟩

/-- On active steps `k ≤ K` with `worker k ≠ m`, `next(k, m) = next(k + 1, m)`. -/
theorem nextIter_eq_succ_of_ne {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k : ℕ} (hk : k ≤ K)
    {m : Fin M} (hm : worker k ≠ m) :
    nextIter worker K k m = nextIter worker K (k + 1) m := by
  apply nextIter_eq_succ_of_extWorker_ne
  rwa [extWorker_of_le worker hk]

/-- Distinct workers have distinct `nextIter` delivery steps. -/
theorem nextIter_injective {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) {m₁ m₂ : Fin M}
    (heq : nextIter worker K k m₁ = nextIter worker K k m₂) :
    m₁ = m₂ := by
  have h₁ := extWorker_nextIter worker K k m₁
  have h₂ := extWorker_nextIter worker K k m₂
  rw [heq] at h₁
  exact h₁.symm.trans h₂

/-- If `prev(k, m) = 0` for `1 ≤ k ≤ K + 1`, then `next(k, m) = next(1, m)` and `k ≤ next(1, m)`. -/
theorem nextIter_eq_nextIter_one_of_prevIter_eq_zero {M : ℕ} [NeZero M] (worker : ℕ → Fin M)
    {K k : ℕ} {m : Fin M} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) (hp : prevIter worker k m = 0) :
    nextIter worker K k m = nextIter worker K 1 m ∧ k ≤ nextIter worker K 1 m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction t with
  | zero => exact ⟨rfl, le_nextIter worker K 1 m⟩
  | succ t ih =>
    have hnone := (prevIter_eq_zero_iff worker (1 + (t + 1)) m).mp hp
    have htK : 1 + t ≤ K := by omega
    have hp' : prevIter worker (1 + t) m = 0 :=
      (prevIter_eq_zero_iff worker (1 + t) m).mpr fun j hj1 hjt ↦ hnone j hj1 (by omega)
    obtain ⟨heq, _⟩ := ih (by omega) (by omega) hp'
    have hne : worker (1 + t) ≠ m := hnone (1 + t) (by omega) (by omega)
    have hstep := nextIter_eq_succ_of_ne worker htK hne
    have hgt : 1 + t < nextIter worker K (1 + t) m :=
      nextIter_gt_of_extWorker_ne worker K (1 + t) (by rwa [extWorker_of_le worker htK])
    rw [show 1 + (t + 1) = (1 + t) + 1 by omega]
    exact ⟨hstep.symm.trans heq, by omega⟩

/-- If `prev(k, m) = j ≥ 1` for `k ≤ K + 1`, then `next(k, m) = next(j + 1, worker j)` and
`j + 1 ≤ k ≤ next(j + 1, worker j)`. -/
theorem nextIter_eq_of_prevIter_eq {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k j : ℕ} {m : Fin M}
    (hj1 : 1 ≤ j) (hkK : k ≤ K + 1) (hp : prevIter worker k m = j) :
    nextIter worker K k m = nextIter worker K (j + 1) (worker j) ∧
      j + 1 ≤ k ∧ k ≤ nextIter worker K (j + 1) (worker j) := by
  obtain ⟨hjk, hwm, hnone⟩ := (prevIter_eq_iff_of_pos worker hj1).mp hp
  subst hwm
  have hjk1 : j + 1 ≤ k := by omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk1
  induction t with
  | zero => exact ⟨rfl, le_rfl, le_nextIter worker K (j + 1) (worker j)⟩
  | succ t ih =>
    have htK : j + 1 + t ≤ K := by omega
    have hp' : prevIter worker (j + 1 + t) (worker j) = j :=
      (prevIter_eq_iff_of_pos worker hj1).mpr
        ⟨by omega, rfl, fun i hij hit ↦ hnone i hij (by omega)⟩
    obtain ⟨heq, _, _⟩ := ih (by omega) (by omega) hp'
      (fun i hij hit ↦ hnone i hij (by omega)) (by omega)
    have hne : worker (j + 1 + t) ≠ worker j := hnone (j + 1 + t) (by omega) (by omega)
    have hstep := nextIter_eq_succ_of_ne worker htK hne
    have hgt : j + 1 + t < nextIter worker K (j + 1 + t) (worker j) :=
      nextIter_gt_of_extWorker_ne worker K (j + 1 + t) (by rwa [extWorker_of_le worker htK])
    rw [show j + 1 + (t + 1) = (j + 1 + t) + 1 by omega]
    exact ⟨hstep.symm.trans heq, by omega, by omega⟩

/-- At `n = next(1, m)`, under `extWorker worker K`, `prev(n, m) = 0`. -/
theorem prevIter_extWorker_nextIter_one {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ)
    (m : Fin M) :
    prevIter (extWorker worker K) (nextIter worker K 1 m) m = 0 := by
  rw [prevIter_eq_zero_iff]
  intro j hj1 hjn
  exact extWorker_ne_of_lt_nextIter worker hj1 hjn

/-- At `n = next(j + 1, worker j)` with `1 ≤ j ≤ K`, under `extWorker worker K`,
`prev(n, worker j) = j`. -/
theorem prevIter_extWorker_nextIter_succ {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K j : ℕ}
    (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    prevIter (extWorker worker K) (nextIter worker K (j + 1) (worker j)) (worker j) = j := by
  rw [prevIter_eq_iff_of_pos (extWorker worker K) hj1]
  refine ⟨?_, extWorker_of_le worker hjK, fun i hij hin ↦ ?_⟩
  · have := le_nextIter worker K (j + 1) (worker j); omega
  · exact extWorker_ne_of_lt_nextIter worker (by omega) hin

/-- Conversely, for `k ≤ min(next(1, m), K + 1)`, `prev(k, m) = 0`. -/
theorem prevIter_eq_zero_of_le_nextIter_one {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k : ℕ}
    {m : Fin M} (hkK : k ≤ K + 1) (hk : k ≤ nextIter worker K 1 m) :
    prevIter worker k m = 0 := by
  rw [prevIter_eq_zero_iff]
  intro j hj1 hjk
  exact worker_ne_of_lt_nextIter (K := K) worker hj1 (by omega) (by omega)

/-- Conversely, for `j + 1 ≤ k ≤ min(next(j + 1, worker j), K + 1)` with `1 ≤ j`,
`prev(k, worker j) = j`. -/
theorem prevIter_eq_of_le_nextIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j + 1 ≤ k) (hkK : k ≤ K + 1)
    (hk : k ≤ nextIter worker K (j + 1) (worker j)) :
    prevIter worker k (worker j) = j := by
  rw [prevIter_eq_iff_of_pos worker hj1]
  refine ⟨by omega, rfl, fun i hij hik ↦ ?_⟩
  have hji : j + 1 ≤ i := by omega
  have hiK : i ≤ K := by omega
  have hin : i < nextIter worker K (j + 1) (worker j) := by omega
  exact worker_ne_of_lt_nextIter worker hji hiK hin

/-! ### 2. Delays, horizon-truncated delays, future stepsizes, and Lemma 10 -/

/-- Current delay `τ(k, m) = k - prev(k, m)` of worker `m`'s in-flight gradient at iteration `k`. -/
def workerDelay {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) (m : Fin M) : ℕ :=
  k - prevIter worker k m

/-- Defining formula for `workerDelay`. -/
theorem workerDelay_def {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) (m : Fin M) :
    workerDelay worker k m = k - prevIter worker k m := by
  unfold workerDelay; rfl

/-- At `k = 1`, every worker's delay is `1`. -/
@[simp]
theorem workerDelay_one {M : ℕ} (worker : ℕ → Fin M) (m : Fin M) :
    workerDelay worker 1 m = 1 := by
  simp [workerDelay_def]

/-- For `k ≥ 1`, `workerDelay worker k m ≥ 1`. -/
theorem workerDelay_pos {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} (hk : 1 ≤ k) (m : Fin M) :
    1 ≤ workerDelay worker k m := by
  have := prevIter_lt worker hk m
  rw [workerDelay_def]; omega

/-- Upper bound `workerDelay worker k m ≤ k`. -/
theorem workerDelay_le {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) (m : Fin M) :
    workerDelay worker k m ≤ k := Nat.sub_le _ _

/-- Delay `τ(k) = τ(k, m_k) = k - prev(k, m_k)` of the gradient applied at iteration `k`. -/
def iterDelay {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) : ℕ :=
  workerDelay worker k (worker k)

/-- Defining formula for `iterDelay`. -/
theorem iterDelay_def {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) :
    iterDelay worker k = workerDelay worker k (worker k) := by
  unfold iterDelay; rfl

/-- For `k ≥ 1`, `iterDelay worker k ≥ 1`. -/
theorem iterDelay_pos {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ iterDelay worker k := workerDelay_pos worker hk (worker k)

/-- Upper bound `iterDelay worker k ≤ k`. -/
theorem iterDelay_le {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) :
    iterDelay worker k ≤ k := workerDelay_le worker k (worker k)

/-- One-step recurrence for `workerDelay`: for `k ≥ 1`, `τ(k + 1, m_k) = 1`, while for `m ≠ m_k`,
`τ(k + 1, m) = τ(k, m) + 1`. -/
theorem workerDelay_succ {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} (hk : 1 ≤ k) (m : Fin M) :
    workerDelay worker (k + 1) m = if worker k = m then 1 else workerDelay worker k m + 1 := by
  rw [workerDelay_def, prevIter_succ worker hk]
  split_ifs with hkm
  · omega
  · have := prevIter_lt worker hk m
    rw [workerDelay_def]; omega

/-- Exact conservation of total worker delay across one step (`k ≥ 1`):
`∑_m τ(k + 1, m) + τ(k) = ∑_m τ(k, m) + M`. -/
theorem sum_workerDelay_succ_add_iterDelay {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} (hk : 1 ≤ k) :
    (∑ m : Fin M, workerDelay worker (k + 1) m) + iterDelay worker k =
      (∑ m : Fin M, workerDelay worker k m) + M := by
  have h1 : ∑ m : Fin M, workerDelay worker (k + 1) m =
      1 + ∑ m ∈ Finset.univ.erase (worker k), (workerDelay worker k m + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (worker k))]
    congr 1
    · simp [workerDelay_succ worker hk]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : worker k ≠ m := (Finset.ne_of_mem_erase hm).symm
      simp [workerDelay_succ worker hk, hne]
  have h2 : ∑ m : Fin M, workerDelay worker k m =
      iterDelay worker k + ∑ m ∈ Finset.univ.erase (worker k), workerDelay worker k m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (worker k)), iterDelay_def]
  have hcard : (Finset.univ.erase (worker k)).card + 1 = M := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have : 1 ≤ Fintype.card (Fin M) := Fintype.card_pos_iff.mpr ⟨worker k⟩
    rw [Fintype.card_fin] at this
    omega
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, h2]
  omega

/-- Exact delay conservation at horizon `K ≥ 1` (used in Lemmas 4, 6, 8):
`(∑_{k=1}^{K-1} τ(k)) + (∑_{m=1}^M τ(K, m)) = K * M`. -/
theorem sum_iterDelay_add_workerDelay_eq {M : ℕ} (worker : ℕ → Fin M) {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Ico 1 K, iterDelay worker k) + (∑ m : Fin M, workerDelay worker K m) = K * M := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction t with
  | zero =>
    simp [workerDelay_one]
  | succ t ih =>
    have ht1 : 1 ≤ 1 + t := by omega
    rw [show 1 + (t + 1) = (1 + t) + 1 by omega, Finset.sum_Ico_succ_top ht1]
    have hstep := sum_workerDelay_succ_add_iterDelay worker ht1
    have hih := ih ht1
    have hmul : ((1 + t) + 1) * M = (1 + t) * M + M := Nat.succ_mul (1 + t) M
    omega

/-- Upper-bound form of `sum_iterDelay_add_workerDelay_eq`. -/
theorem sum_iterDelay_add_workerDelay_le {M : ℕ} (worker : ℕ → Fin M) {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Ico 1 K, iterDelay worker k) + (∑ m : Fin M, workerDelay worker K m) ≤ K * M :=
  (sum_iterDelay_add_workerDelay_eq worker hK).le

private lemma finset_Ico_succ_right_eq_Icc (a b : ℕ) :
    Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

/-- Sum of realized delays `∑_{k=1}^J τ(k) ≤ J * M` for every `J`. -/
theorem sum_iterDelay_le {M : ℕ} (worker : ℕ → Fin M) (J : ℕ) :
    ∑ k ∈ Finset.Icc 1 J, iterDelay worker k ≤ J * M := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have heq := sum_iterDelay_add_workerDelay_eq worker (Nat.le_add_left 1 J)
    rw [finset_Ico_succ_right_eq_Icc] at heq
    have hge : M ≤ ∑ m : Fin M, workerDelay worker (J + 1) m := by
      calc M = ∑ _m : Fin M, 1 := by simp
        _ ≤ ∑ m : Fin M, workerDelay worker (J + 1) m :=
          Finset.sum_le_sum fun m _ ↦ workerDelay_pos worker (by omega) m
    have hmul : (J + 1) * M = J * M + M := Nat.succ_mul J M
    omega

/-- Horizon-capped delay `τ_K(k) = max {1, min {k, K} - prev_ext(k, m_k)}` from Appendix D
(, line 727), evaluated on `extWorker worker K`. -/
def truncDelay {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) : ℕ :=
  max 1 (min k K - prevIter (extWorker worker K) k (extWorker worker K k))

/-- Defining formula for `truncDelay`. -/
theorem truncDelay_def {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) :
    truncDelay worker K k =
      max 1 (min k K - prevIter (extWorker worker K) k (extWorker worker K k)) := by
  unfold truncDelay; rfl

/-- `truncDelay worker K k ≥ 1` for every `k`. -/
theorem truncDelay_pos {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K k : ℕ) :
    1 ≤ truncDelay worker K k := by
  rw [truncDelay_def]; exact le_max_left _ _

/-- On `{1, ..., K}`, `truncDelay worker K k` equals the actual iteration delay `iterDelay worker k`
(which depends only on `k` and `τ(k)`, with zero lookahead). -/
@[simp]
theorem truncDelay_eq_iterDelay {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    truncDelay worker K k = iterDelay worker k := by
  rw [truncDelay_def, min_eq_left hkK, extWorker_of_le worker hkK,
    prevIter_extWorker_eq worker (by omega), ← workerDelay_def, ← iterDelay_def]
  exact max_eq_right (iterDelay_pos worker hk1)

/-- At `n = next(1, m)` (`K ≥ 1`), `truncDelay worker K n = min n K`. -/
theorem truncDelay_nextIter_one {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ} (hK : 1 ≤ K)
    (m : Fin M) :
    truncDelay worker K (nextIter worker K 1 m) = min (nextIter worker K 1 m) K := by
  set n := nextIter worker K 1 m
  have hn1 : 1 ≤ n := le_nextIter worker K 1 m
  rw [truncDelay_def, extWorker_nextIter worker K 1 m, prevIter_extWorker_nextIter_one,
    Nat.sub_zero]
  exact max_eq_right (by omega)

/-- At `n = next(k + 1, worker k)` (`1 ≤ k ≤ K`), `truncDelay worker K n = max 1 (min n K - k)`. -/
theorem truncDelay_nextIter_succ {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    truncDelay worker K (nextIter worker K (k + 1) (worker k)) =
      max 1 (min (nextIter worker K (k + 1) (worker k)) K - k) := by
  rw [truncDelay_def, extWorker_nextIter worker K (k + 1) (worker k),
    prevIter_extWorker_nextIter_succ worker hk1 hkK]

/-- At the final step `k = K ≥ 1`, `next(K + 1, worker K) > K`, so its horizon-capped delay is
`1`. -/
@[simp]
theorem truncDelay_nextIter_succ_self {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ}
    (hK : 1 ≤ K) :
    truncDelay worker K (nextIter worker K (K + 1) (worker K)) = 1 := by
  rw [truncDelay_nextIter_succ worker hK le_rfl]
  have hge : K + 1 ≤ nextIter worker K (K + 1) (worker K) :=
    le_nextIter worker K (K + 1) (worker K)
  rw [min_eq_right (by omega), Nat.sub_self]
  decide

/-- At `n = next(K, m)` when `prev(K, m) > 0` (`K ≥ 1`) and `n > K`,
`truncDelay worker K n = workerDelay worker K m`. -/
theorem truncDelay_nextIter_horizon_of_gt {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ}
    (hK : 1 ≤ K) {m : Fin M} (hp : 0 < prevIter worker K m) (hgt : K < nextIter worker K K m) :
    truncDelay worker K (nextIter worker K K m) = workerDelay worker K m := by
  set j := prevIter worker K m
  have hj1 : 1 ≤ j := hp
  have hjlt : j < K := prevIter_lt worker hK m
  have hwj : worker j = m := worker_prevIter_of_pos worker hp
  obtain ⟨hnext, _, _⟩ := nextIter_eq_of_prevIter_eq (K := K) worker hj1 (by omega) rfl
  rw [hnext, truncDelay_nextIter_succ worker hj1 hjlt.le, ← hnext,
    min_eq_right hgt.le, workerDelay_def]
  exact max_eq_right (by omega)

/-- At `n = next(K, m)` for every `m` with `prev(K, m) > 0` (`K ≥ 1`),
`truncDelay worker K n = workerDelay worker K m`. -/
theorem truncDelay_nextIter_horizon {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ}
    (hK : 1 ≤ K) {m : Fin M} (hp : 0 < prevIter worker K m) :
    truncDelay worker K (nextIter worker K K m) = workerDelay worker K m := by
  have hge : K ≤ nextIter worker K K m := le_nextIter worker K K m
  rcases hge.eq_or_lt with heq | hgt
  · have hwm : worker K = m := by
      have := worker_nextIter_of_le worker (heq.symm.le)
      rwa [← heq] at this
    rw [← heq, truncDelay_eq_iterDelay worker hK le_rfl, iterDelay_def, hwm]
  · exact truncDelay_nextIter_horizon_of_gt worker hK hp hgt

/-- Future stepsize `γ̂_k = γ_{next(k + 1, m_k)}` from `\eqref{eq:def-xhat}` and
`\eqref{eq:def-xhat-heterogeneous}`, eventually used when the gradient computed at `x_k` returns. -/
noncomputable def hatStepSize {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ)
    (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  γ (nextIter worker K (k + 1) (worker k))

/-- Defining formula for `hatStepSize`. -/
theorem hatStepSize_def {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ) (γ : ℕ → ℝ) (k : ℕ) :
    hatStepSize worker K γ k = γ (nextIter worker K (k + 1) (worker k)) := by
  unfold hatStepSize; rfl

/-- Partitioning `{1, ..., K} × {m ≠ m_k}` by `j = prev(k, m) ∈ {0, ..., K - 1}`:
- `j = 0` corresponds to `(k, m)` with `1 ≤ k ≤ min(next(1, m) - 1, K)`,
- `1 ≤ j ≤ K - 1` corresponds to `m = worker j` and `j + 1 ≤ k ≤ min(next(j + 1, worker j) - 1, K)`.
This proves **Lemma 10** for arbitrary real sequences `a, b, c`. -/
theorem sum_worker_delay_product_eq {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ)
    (a b c : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 K,
        ∑ m ∈ Finset.univ.erase (worker k),
          a k * b (prevIter worker k m) * c (nextIter worker K k m)) =
      b 0 * (∑ m : Fin M,
          c (nextIter worker K 1 m) *
            ∑ j ∈ Finset.Icc 1 (min (nextIter worker K 1 m - 1) K), a j) +
        ∑ k ∈ Finset.Ico 1 K,
          b k * c (nextIter worker K (k + 1) (worker k)) *
            ∑ j ∈ Finset.Icc (k + 1)
              (min (nextIter worker K (k + 1) (worker k) - 1) K), a j := by
  classical
  set S : Finset (ℕ × Fin M) :=
    ((Finset.Icc 1 K) ×ˢ (Finset.univ : Finset (Fin M))).filter (fun p ↦ p.2 ≠ worker p.1)
  have hmemS : ∀ p : ℕ × Fin M, p ∈ S ↔ 1 ≤ p.1 ∧ p.1 ≤ K ∧ p.2 ≠ worker p.1 := by
    intro ⟨k, m⟩
    simp [S, Finset.mem_Icc, and_assoc]
  have hlhs :
      (∑ k ∈ Finset.Icc 1 K,
          ∑ m ∈ Finset.univ.erase (worker k),
            a k * b (prevIter worker k m) * c (nextIter worker K k m)) =
        ∑ p ∈ S, a p.1 * b (prevIter worker p.1 p.2) * c (nextIter worker K p.1 p.2) := by
    dsimp only [S]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp [Finset.mem_erase]
  rw [hlhs]
  have hpart : ∀ p ∈ S, prevIter worker p.1 p.2 ∈ Finset.range K := by
    intro p hp
    obtain ⟨hk1, hkK, _⟩ := (hmemS p).mp hp
    rw [Finset.mem_range]
    exact lt_of_lt_of_le (prevIter_lt worker hk1 p.2) hkK
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp
  have hrange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  congr 1
  · set F0 : Finset (ℕ × Fin M) :=
      ((Finset.Icc 1 K) ×ˢ (Finset.univ : Finset (Fin M))).filter
        (fun p ↦ p.1 ≤ nextIter worker K 1 p.2 - 1)
    have hF0_eq : S.filter (fun p ↦ prevIter worker p.1 p.2 = 0) = F0 := by
      ext ⟨k, m⟩
      simp only [Finset.mem_filter, hmemS, F0, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨hk1, hkK, hne⟩, hp0⟩
        refine ⟨⟨hk1, hkK⟩, ?_⟩
        obtain ⟨hnext, _⟩ :=
          nextIter_eq_nextIter_one_of_prevIter_eq_zero (K := K) worker hk1 (by omega) hp0
        have hlt : k < nextIter worker K k m :=
          nextIter_gt_of_extWorker_ne worker K k
            (by rw [extWorker_of_le worker hkK]; exact hne.symm)
        omega
      · rintro ⟨⟨hk1, hkK⟩, hkn⟩
        have hn1 : 1 ≤ nextIter worker K 1 m := le_nextIter worker K 1 m
        have hlt : k < nextIter worker K 1 m := by omega
        refine ⟨⟨hk1, hkK, (worker_ne_of_lt_nextIter worker hk1 hkK hlt).symm⟩,
          prevIter_eq_zero_of_le_nextIter_one (K := K) worker (by omega) hlt.le⟩
    rw [hF0_eq]
    dsimp only [F0]
    rw [Finset.sum_filter, Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 K).filter (fun k ↦ k ≤ nextIter worker K 1 m - 1) =
        Finset.Icc 1 (min (nextIter worker K 1 m - 1) K) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; tauto
    rw [hfilt, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hkK : k ≤ K := (le_min_iff.mp hk.2).2
    have hkn : k ≤ nextIter worker K 1 m - 1 := (le_min_iff.mp hk.2).1
    have hn1 : 1 ≤ nextIter worker K 1 m := le_nextIter worker K 1 m
    have hp0 : prevIter worker k m = 0 :=
      prevIter_eq_zero_of_le_nextIter_one (K := K) worker (by omega) (by omega)
    obtain ⟨hnext, _⟩ :=
      nextIter_eq_nextIter_one_of_prevIter_eq_zero (K := K) worker hk1 (by omega) hp0
    rw [hp0, hnext]
    ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have _hjK : j < K := (Finset.mem_Ico.mp hj).2
    set Ij : Finset ℕ := Finset.Icc (j + 1) (min (nextIter worker K (j + 1) (worker j) - 1) K)
    set Fj : Finset (ℕ × Fin M) := Ij ×ˢ {worker j}
    have hFj_eq : S.filter (fun p ↦ prevIter worker p.1 p.2 = j) = Fj := by
      ext ⟨k, m⟩
      simp only [Finset.mem_filter, hmemS, Fj, Ij, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hk1, hkK, hne⟩, hpj⟩
        have hwm : worker j = m := by
          rw [← hpj]; exact worker_prevIter_of_pos worker (by omega)
        subst hwm
        obtain ⟨hnext, hjk, _⟩ :=
          nextIter_eq_of_prevIter_eq (K := K) worker hj1 (by omega) hpj
        have hlt : k < nextIter worker K k (worker j) :=
          nextIter_gt_of_extWorker_ne worker K k
            (by rw [extWorker_of_le worker hkK]; exact hne.symm)
        exact ⟨⟨hjk, le_min (by omega) hkK⟩, rfl⟩
      · rintro ⟨⟨hjk, hkmin⟩, rfl⟩
        have hkK : k ≤ K := (le_min_iff.mp hkmin).2
        have hkn : k ≤ nextIter worker K (j + 1) (worker j) - 1 := (le_min_iff.mp hkmin).1
        have hn1 : j + 1 ≤ nextIter worker K (j + 1) (worker j) :=
          le_nextIter worker K (j + 1) (worker j)
        have hlt : k < nextIter worker K (j + 1) (worker j) := by omega
        refine ⟨⟨by omega, hkK, (worker_ne_of_lt_nextIter worker hjk hkK hlt).symm⟩,
          prevIter_eq_of_le_nextIter (K := K) worker hj1 hjk (by omega) hlt.le⟩
    rw [hFj_eq]
    dsimp only [Fj]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_singleton]
    dsimp only [Ij] at hk
    rw [Finset.mem_Icc] at hk
    have hjk : j + 1 ≤ k := hk.1
    have hkK : k ≤ K := (le_min_iff.mp hk.2).2
    have hkn : k ≤ nextIter worker K (j + 1) (worker j) - 1 := (le_min_iff.mp hk.2).1
    have hn1 : j + 1 ≤ nextIter worker K (j + 1) (worker j) :=
      le_nextIter worker K (j + 1) (worker j)
    have hpj : prevIter worker k (worker j) = j :=
      prevIter_eq_of_le_nextIter (K := K) worker hj1 hjk (by omega) (by omega)
    obtain ⟨hnext, _, _⟩ :=
      nextIter_eq_of_prevIter_eq (K := K) worker hj1 (by omega) hpj
    rw [hpj, hnext]
    ring

end Papers.arxiv_2206_07638
