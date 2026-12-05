module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Pieter Jacob Storm, "On the
   class of matrices with rows that weakly decrease cyclicly from the diagonal",
   arXiv:2212.01788 (v1), https://arxiv.org/abs/2212.01788, DOI:
   https://doi.org/10.1016/j.laa.2023.05.013. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01788.ExistenceAndUniqueness

/-!
# Direct Proof of Determinant Positivity via Pre-Gap Reachability

This module formalizes the Appendix (direct proof associated with )
from Wouter Kager and Pieter Jacob Storm, *On the class of matrices with rows that weakly decrease
cyclicly from the diagonal* (`LinAlg2.tex`, arXiv:2212.01788v1):

1. **Pre-gap sets and iterative reachability (`G_r`, `G_{r,t}`, `G_{r,∞}`)**:
   `Papers.arxiv_2212_01788.preGapSet`, `Papers.arxiv_2212_01788.preGapStep`, and
   `Papers.arxiv_2212_01788.preGapReach` defined via `finRotate n`, together with `_def` and
   `@[simp, grind =]` membership APIs and `[NeZero n]` modular arithmetic specializations.
2. **Directed walk and reachability characterizations**:
   `Papers.arxiv_2212_01788.mem_preGapStep_iff_exists_arrowWalk` identifying
   `k ∈ preGapStep A r t` with length-`t` `ArrowWalk`s from `r` to `k + 1` in
   `cyclicGapDigraph A`, and `Papers.arxiv_2212_01788.mem_preGapReach_iff_reflTransGen`
   identifying `k ∈ preGapReach A r` with directed reachability from `r` to `k + 1`.
3. **Pre-gap connectivity ( / `(C5)`)**:
   `Papers.arxiv_2212_01788.PreGapConnected` and its equivalence
   `Papers.arxiv_2212_01788.unique_isSink_iff_preGapConnected` with having a unique closed (sink)
   SCC of `cyclicGapDigraph A` when `n ≠ 0` (holding for any matrix over `[LT R]`).
4. **Direct determinant positivity**:
   `Papers.arxiv_2212_01788.det_pos_of_mulVec_one_pos_of_preGapConnected`, proving `0 < A.det`
   directly from `(C1)`, strictly positive row sums (`A *ᵥ 1 > 0`), and `(C5)` via Motzkin's Abel
   summation-by-parts induction along `G_{r,t}` (`A *ᵥ z = 0 → z = 0`) and continuity of
   `det ((1 - t) • A + t • 1)` on `[0, 1]`, together with the unconditional `Fin 3` witness
   `Papers.arxiv_2212_01788.exists_preGapConnected_mulVec_one_pos_witness`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_01788`:

- `preGapSet`, `preGapSet_def`, `mem_preGapSet_iff`, `mem_preGapSet_iff_adj`,
  `mem_preGapSet_iff_add_one`, `mem_preGapSet_iff_adj_add_one`.
- `preGapStep`, `preGapStep_zero`, `preGapStep_succ`, `preGapStep_def`,
  `mem_preGapStep_zero_iff`, `mem_preGapStep_succ_iff`, `mem_preGapStep_zero_iff_sub_one`,
  `mem_preGapStep_succ_iff_add_one`.
- `preGapReach`, `preGapReach_def`, `mem_preGapReach_iff`.
- `mem_preGapStep_iff_exists_arrowWalk_finRotate`, `mem_preGapStep_iff_exists_arrowWalk`,
  `mem_preGapReach_iff_reflTransGen_finRotate`, `mem_preGapReach_iff_reflTransGen`.
- `PreGapConnected`, `preGapConnected_def`, `preGapConnected_iff`,
  `preGapConnected_iff_forall_exists_reflTransGen`, `unique_isSink_iff_preGapConnected`.
- `det_pos_of_mulVec_one_pos_of_preGapConnected`, `exists_preGapConnected_mulVec_one_pos_witness`.

## Source correspondence

- `LinAlg2.tex` (Appendix, lines 1113--1283):
  - Lines 1125--1146: `Papers.arxiv_2212_01788.preGapSet`,
    `Papers.arxiv_2212_01788.preGapStep`, `Papers.arxiv_2212_01788.preGapReach`,
    `Papers.arxiv_2212_01788.mem_preGapStep_iff_exists_arrowWalk`,
    `Papers.arxiv_2212_01788.mem_preGapReach_iff_reflTransGen`.
  - Lines 1148--1161 &  (`(C5)`):
    `Papers.arxiv_2212_01788.PreGapConnected`,
    `Papers.arxiv_2212_01788.unique_isSink_iff_preGapConnected`.
  - , ,
    (lines 1164--1283):
    `Papers.arxiv_2212_01788.det_pos_of_mulVec_one_pos_of_preGapConnected`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_01788

open Matrix
open TauCeti

/-! ### 1. Pre-gap sets, iterative reachability, and walk characterizations -/

section PreGapReachability

/-- The pre-gap set $G_r$ of row `r`: indices `k : Fin n` such that `A r (finRotate n k) < A r k`.
-/
def preGapSet {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    Set (Fin n) :=
  {k : Fin n | A r (finRotate n k) < A r k}

/-- Definitional expansion of `preGapSet`. -/
theorem preGapSet_def {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    preGapSet A r = {k : Fin n | A r (finRotate n k) < A r k} := rfl

/-- Membership characterization for `preGapSet`. -/
@[simp, grind =]
theorem mem_preGapSet_iff {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R)
    (r k : Fin n) : k ∈ preGapSet A r ↔ A r (finRotate n k) < A r k := Iff.rfl

/-- Membership in `preGapSet A r` coincides with adjacency `r → finRotate n k` in
`cyclicGapDigraph A`. -/
theorem mem_preGapSet_iff_adj {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R)
    (r k : Fin n) : k ∈ preGapSet A r ↔ (cyclicGapDigraph A).Adj r (finRotate n k) := by
  rw [mem_preGapSet_iff, cyclicGapDigraph_adj, Equiv.symm_apply_apply]

/-- When `n ≠ 0`, `k ∈ preGapSet A r` holds iff `A r (k + 1) < A r k`. -/
theorem mem_preGapSet_iff_add_one {n : ℕ} [NeZero n] {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) :
    k ∈ preGapSet A r ↔ A r (k + 1) < A r k := by
  rw [mem_preGapSet_iff, finRotate_apply]

/-- When `n ≠ 0`, `k ∈ preGapSet A r` holds iff `(cyclicGapDigraph A).Adj r (k + 1)`. -/
theorem mem_preGapSet_iff_adj_add_one {n : ℕ} [NeZero n] {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) :
    k ∈ preGapSet A r ↔ (cyclicGapDigraph A).Adj r (k + 1) := by
  rw [mem_preGapSet_iff_adj, finRotate_apply]

/-- The `t`-step pre-gap set $G_{r,t}$ starting from `{(finRotate n).symm r}` and iterating
`⋃ s ∈ preGapStep A r t, preGapSet A (finRotate n s)`. -/
def preGapStep {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    ℕ → Set (Fin n)
  | 0 => {(finRotate n).symm r}
  | t + 1 => ⋃ s ∈ preGapStep A r t, preGapSet A (finRotate n s)

/-- Base-case expansion of `preGapStep` at `0`. -/
theorem preGapStep_zero {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    preGapStep A r 0 = {(finRotate n).symm r} := rfl

/-- Inductive-step expansion of `preGapStep` at `t + 1`. -/
theorem preGapStep_succ {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) (r : Fin n)
    (t : ℕ) :
    preGapStep A r (t + 1) = ⋃ s ∈ preGapStep A r t, preGapSet A (finRotate n s) := rfl

/-- Definitional expansion of `preGapStep`. -/
theorem preGapStep_def {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    preGapStep A r 0 = {(finRotate n).symm r} ∧
      ∀ t : ℕ, preGapStep A r (t + 1) = ⋃ s ∈ preGapStep A r t, preGapSet A (finRotate n s) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Membership characterization for `preGapStep A r 0`. -/
@[simp, grind =]
theorem mem_preGapStep_zero_iff {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R)
    (r k : Fin n) : k ∈ preGapStep A r 0 ↔ k = (finRotate n).symm r := Iff.rfl

/-- Membership characterization for `preGapStep A r (t + 1)`. -/
@[simp, grind =]
theorem mem_preGapStep_succ_iff {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R)
    (r : Fin n) (t : ℕ) (k : Fin n) :
    k ∈ preGapStep A r (t + 1) ↔ ∃ s ∈ preGapStep A r t, k ∈ preGapSet A (finRotate n s) := by
  simp only [preGapStep_succ, Set.mem_iUnion, exists_prop]

/-- When `n ≠ 0`, `k ∈ preGapStep A r 0` holds iff `k = r - 1`. -/
theorem mem_preGapStep_zero_iff_sub_one {n : ℕ} [NeZero n] {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) : k ∈ preGapStep A r 0 ↔ k = r - 1 := by
  rw [mem_preGapStep_zero_iff, finRotate_symm_apply]

/-- When `n ≠ 0`, `k ∈ preGapStep A r (t + 1)` holds iff there exists `s ∈ preGapStep A r t` with
`k ∈ preGapSet A (s + 1)`. -/
theorem mem_preGapStep_succ_iff_add_one {n : ℕ} [NeZero n] {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n) (t : ℕ) (k : Fin n) :
    k ∈ preGapStep A r (t + 1) ↔ ∃ s ∈ preGapStep A r t, k ∈ preGapSet A (s + 1) := by
  simp only [mem_preGapStep_succ_iff, finRotate_apply]

/-- The union $G_{r,\infty} = \bigcup_{t=0}^\infty G_{r,t}$ of all pre-gap steps from `r`. -/
def preGapReach {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    Set (Fin n) :=
  ⋃ t : ℕ, preGapStep A r t

/-- Definitional expansion of `preGapReach`. -/
theorem preGapReach_def {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    preGapReach A r = ⋃ t : ℕ, preGapStep A r t := rfl

/-- Membership characterization for `preGapReach`. -/
@[simp, grind =]
theorem mem_preGapReach_iff {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R)
    (r k : Fin n) : k ∈ preGapReach A r ↔ ∃ t : ℕ, k ∈ preGapStep A r t :=
  Set.mem_iUnion

/-- Indices in `preGapStep A r t` are precisely those `k` such that `cyclicGapDigraph A` admits a
directed walk of length `t` from `r` to `finRotate n k`. -/
theorem mem_preGapStep_iff_exists_arrowWalk_finRotate {n : ℕ} {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    ∀ (t : ℕ) (k : Fin n),
      k ∈ preGapStep A r t ↔
        ∃ p : ArrowWalk (cyclicGapDigraph A).AdjHom r (finRotate n k), p.length = t
  | 0, k => by
    rw [mem_preGapStep_zero_iff, Equiv.eq_symm_apply]
    constructor
    · intro h
      rw [← h]
      exact ⟨ArrowWalk.nil _, rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => cases hp
  | t + 1, k => by
    rw [mem_preGapStep_succ_iff]
    constructor
    · rintro ⟨s, hs, hks⟩
      obtain ⟨p, hp⟩ := (mem_preGapStep_iff_exists_arrowWalk_finRotate A r t s).mp hs
      have hadj : (cyclicGapDigraph A).Adj (finRotate n s) (finRotate n k) :=
        (mem_preGapSet_iff_adj A (finRotate n s) k).mp hks
      exact ⟨p.cons ⟨hadj⟩, by simp [hp]⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => cases hp
      | cons q e =>
        rename_i v
        let s : Fin n := (finRotate n).symm v
        have hsv : finRotate n s = v := (finRotate n).apply_symm_apply v
        have hq_len : ArrowWalk.length q = t := Nat.succ.inj hp
        have hs : s ∈ preGapStep A r t := by
          rw [mem_preGapStep_iff_exists_arrowWalk_finRotate, hsv]
          exact ⟨q, hq_len⟩
        have hks : k ∈ preGapSet A (finRotate n s) := by
          rw [mem_preGapSet_iff_adj, hsv]
          exact e.down
        exact ⟨s, hs, hks⟩

/-- When `n ≠ 0`, `k ∈ preGapStep A r t` holds iff `cyclicGapDigraph A` has a directed walk of
length `t` from `r` to `k + 1`. -/
theorem mem_preGapStep_iff_exists_arrowWalk {n : ℕ} [NeZero n] {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n) (t : ℕ) (k : Fin n) :
    k ∈ preGapStep A r t ↔
      ∃ p : ArrowWalk (cyclicGapDigraph A).AdjHom r (k + 1), p.length = t := by
  have hrot : finRotate n k = k + 1 := finRotate_apply k
  rw [← hrot]
  exact mem_preGapStep_iff_exists_arrowWalk_finRotate A r t k

/-- Indices in `preGapReach A r` are precisely those `k` such that `finRotate n k` is reachable
from `r` in `cyclicGapDigraph A`. -/
theorem mem_preGapReach_iff_reflTransGen_finRotate {n : ℕ} {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) :
    k ∈ preGapReach A r ↔
      Relation.ReflTransGen (cyclicGapDigraph A).Adj r (finRotate n k) := by
  rw [mem_preGapReach_iff]
  simp_rw [mem_preGapStep_iff_exists_arrowWalk_finRotate]
  constructor
  · rintro ⟨_, p, _⟩
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
  · intro h
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
    exact ⟨p.length, p, rfl⟩

/-- When `n ≠ 0`, `k ∈ preGapReach A r` holds iff `k + 1` is reachable from `r` in
`cyclicGapDigraph A`. -/
theorem mem_preGapReach_iff_reflTransGen {n : ℕ} [NeZero n] {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) :
    k ∈ preGapReach A r ↔ Relation.ReflTransGen (cyclicGapDigraph A).Adj r (k + 1) := by
  have hrot : finRotate n k = k + 1 := finRotate_apply k
  rw [← hrot]
  exact mem_preGapReach_iff_reflTransGen_finRotate A r k

end PreGapReachability

/-! ### 2. Condition `(C5)` (`PreGapConnected`) and unique closed SCC characterization -/

section PreGapConnectedSection

/-- **Pre-gap connectivity condition (`(C5)`)**: for all `r, s : Fin n`, the reachable pre-gap
sets `preGapReach A r` and `preGapReach A s` intersect nonemptily. -/
def PreGapConnected {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ r s : Fin n, (preGapReach A r ∩ preGapReach A s).Nonempty

/-- Definitional expansion of `PreGapConnected`. -/
theorem preGapConnected_def {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) :
    PreGapConnected A ↔ ∀ r s : Fin n, (preGapReach A r ∩ preGapReach A s).Nonempty := Iff.rfl

/-- Characterization of `PreGapConnected`. -/
@[grind =]
theorem preGapConnected_iff {n : ℕ} {R : Type*} [LT R] {A : Matrix (Fin n) (Fin n) R} :
    PreGapConnected A ↔ ∀ r s : Fin n, (preGapReach A r ∩ preGapReach A s).Nonempty := Iff.rfl

/-- `PreGapConnected A` holds iff any two vertices `r, s : Fin n` have a common reachable vertex in
`cyclicGapDigraph A`. -/
theorem preGapConnected_iff_forall_exists_reflTransGen {n : ℕ} {R : Type*} [LT R]
    {A : Matrix (Fin n) (Fin n) R} :
    PreGapConnected A ↔
      ∀ r s : Fin n, ∃ v : Fin n,
        Relation.ReflTransGen (cyclicGapDigraph A).Adj r v ∧
          Relation.ReflTransGen (cyclicGapDigraph A).Adj s v := by
  rw [preGapConnected_iff]
  constructor
  · intro h r s
    obtain ⟨k, hkr, hks⟩ := h r s
    exact ⟨finRotate n k,
      (mem_preGapReach_iff_reflTransGen_finRotate A r k).mp hkr,
      (mem_preGapReach_iff_reflTransGen_finRotate A s k).mp hks⟩
  · intro h r s
    obtain ⟨v, hrv, hsv⟩ := h r s
    let k : Fin n := (finRotate n).symm v
    have hkv : finRotate n k = v := (finRotate n).apply_symm_apply v
    exact ⟨k,
      (mem_preGapReach_iff_reflTransGen_finRotate A r k).mpr (hkv ▸ hrv),
      (mem_preGapReach_iff_reflTransGen_finRotate A s k).mpr (hkv ▸ hsv)⟩

/-- When `n ≠ 0`, `cyclicGapDigraph A` has a unique closed (sink) SCC if and only if
`PreGapConnected A` holds. (Holds for any matrix over `[LT R]`, without requiring `(C1)`.) -/
theorem unique_isSink_iff_preGapConnected {n : ℕ} [NeZero n] {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) :
    (∃! C : (cyclicGapDigraph A).SCC, C.IsSink) ↔ PreGapConnected A := by
  rw [preGapConnected_iff_forall_exists_reflTransGen]
  constructor
  · rintro ⟨C₀, hC₀_sink, hC₀_uniq⟩ r s
    obtain ⟨S₁, hS₁_sink, hrS₁⟩ :=
      (cyclicGapDigraph A).exists_isSink_le ((cyclicGapDigraph A).toSCC r)
    obtain ⟨S₂, hS₂_sink, hsS₂⟩ :=
      (cyclicGapDigraph A).exists_isSink_le ((cyclicGapDigraph A).toSCC s)
    have hS₁ : S₁ = C₀ := hC₀_uniq S₁ hS₁_sink
    have hS₂ : S₂ = C₀ := hC₀_uniq S₂ hS₂_sink
    obtain ⟨v, hv⟩ := C₀.carrier_nonempty
    have hv_scc : (cyclicGapDigraph A).toSCC v = C₀ := hv
    exact ⟨v,
      Digraph.toSCC_le_iff.mp (hv_scc ▸ hS₁ ▸ hrS₁),
      Digraph.toSCC_le_iff.mp (hv_scc ▸ hS₂ ▸ hsS₂)⟩
  · intro hconn
    obtain ⟨C₀, hC₀_sink, _⟩ :=
      (cyclicGapDigraph A).exists_isSink_le ((cyclicGapDigraph A).toSCC 0)
    refine ⟨C₀, hC₀_sink, fun C hC_sink ↦ ?_⟩
    obtain ⟨r, hr⟩ := C.carrier_nonempty
    obtain ⟨s, hs⟩ := C₀.carrier_nonempty
    obtain ⟨v, hrv, hsv⟩ := hconn r s
    have hvC : v ∈ C.carrier := hC_sink.mem_carrier_of_reflTransGen hr hrv
    have hvC₀ : v ∈ C₀.carrier := hC₀_sink.mem_carrier_of_reflTransGen hs hsv
    have h1 : (cyclicGapDigraph A).toSCC v = C := hvC
    have h2 : (cyclicGapDigraph A).toSCC v = C₀ := hvC₀
    exact h1.symm.trans h2

end PreGapConnectedSection

/-! ### 3. Direct proof of determinant positivity -/

section DirectDeterminantProof

open Fin.NatCast

private lemma sum_Iic_add_one_sub {n : ℕ} [NeZero n] (y : Fin n → ℝ)
    (hy : ∑ i : Fin n, y i = 0) (x : Fin n) :
    (∑ j ∈ Finset.Iic (x + 1), y j) - ∑ j ∈ Finset.Iic x, y j = y (x + 1) := by
  by_cases hlt : x.val + 1 < n
  · have hn1 : 1 < n := by omega
    have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hn1]
    have hx_val_add : (x + 1).val = x.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
    have h_ins : Finset.Iic (x + 1) = insert (x + 1) (Finset.Iic x) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, hx_val_add, Fin.ext_iff]
      omega
    have h_not : x + 1 ∉ Finset.Iic x := by
      simp only [Finset.mem_Iic, Fin.le_def, hx_val_add]
      omega
    rw [h_ins, Finset.sum_insert h_not, add_sub_cancel_right]
  · have hx_val : x.val + 1 = n := by have := x.isLt; omega
    have hx_add : x + 1 = 0 := by
      rcases Nat.eq_or_lt_of_le (NeZero.pos n) with hn1 | hn1
      · have : Subsingleton (Fin n) :=
          ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
        exact Subsingleton.elim (x + 1) 0
      · apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, hx_val, Nat.mod_self, Fin.val_zero]
    have h_univ : Finset.Iic x = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
      have hj := j.isLt
      omega
    have h_zero : Finset.Iic (0 : Fin n) = {0} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.val_zero, Fin.ext_iff]
      omega
    rw [h_univ, hy, sub_zero, hx_add, h_zero, Finset.sum_singleton]

private lemma sum_Icc_add_eq_sub_Iic {n : ℕ} [NeZero n] (y : Fin n → ℝ)
    (hy : ∑ i : Fin n, y i = 0) (r : Fin n) :
    ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, y (r + (i : Fin n)) =
        (∑ j ∈ Finset.Iic (r + (m : Fin n)), y j) - ∑ j ∈ Finset.Iic r, y j
  | 0 => by simp
  | m + 1 => by
    have ih := sum_Icc_add_eq_sub_Iic y hy r m
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h_step := sum_Iic_add_one_sub y hy (r + (m : Fin n))
    have h_cast : r + ((m + 1 : ℕ) : Fin n) = (r + (m : Fin n)) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [h_cast]
    linarith

private lemma sub_add_one_nonneg_of_isCyclicRowDecreasing {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A) (r : Fin n)
    {m : ℕ} (hm : m ∈ Finset.Ico 1 n) :
    0 ≤ A (r + 1) (r + (m : Fin n)) - A (r + 1) (r + (m : Fin n) + 1) := by
  rw [Finset.mem_Ico] at hm
  rw [sub_nonneg]
  refine hA (r + 1) (r + (m : Fin n)) (r + (m : Fin n) + 1) ?_
  have hm_decomp : r + (m : Fin n) = (r + 1) + ((m - 1 : ℕ) : Fin n) := by
    have h_nat : m = 1 + (m - 1) := by omega
    conv_lhs => rw [h_nat, Nat.cast_add, Nat.cast_one, ← add_assoc]
  have hm1_decomp : r + (m : Fin n) + 1 = (r + 1) + (m : Fin n) := add_right_comm r (m : Fin n) 1
  conv_lhs => rw [hm_decomp]
  conv_rhs => rw [hm1_decomp]
  rw [cyclicStepDist_add_right, cyclicStepDist_add_right,
    Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hm.2]
  omega

private lemma add_cyclicStepDist_eq {n : ℕ} [NeZero n] (k i : Fin n) :
    k + ((cyclicStepDist k i : ℕ) : Fin n) = i := by
  have hcast : ((cyclicStepDist k i : ℕ) : Fin n) = i - k := by
    apply Fin.ext
    rw [Fin.val_natCast, cyclicStepDist_def, Nat.mod_eq_of_lt (i - k).isLt]
  rw [hcast, add_sub_cancel]

private lemma prefSum_eq_of_mem_preGapStep {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i)
    {z : Fin n → ℝ} (hz : A *ᵥ z = 0) (r : Fin n)
    (hr_max : ∀ x : Fin n, ∑ j ∈ Finset.Iic x, z j ≤ ∑ j ∈ Finset.Iic r, z j) :
    ∀ (t : ℕ) (ℓ : Fin n), ℓ ∈ preGapStep A (r + 1) t →
      ∑ j ∈ Finset.Iic ℓ, z j = ∑ j ∈ Finset.Iic r, z j
  | 0, ℓ, hℓ => by
    rw [mem_preGapStep_zero_iff_sub_one, add_sub_cancel_right] at hℓ
    rw [hℓ]
  | t + 1, ℓ, hℓ => by
    rw [mem_preGapStep_succ_iff_add_one] at hℓ
    obtain ⟨s, hs, hℓs⟩ := hℓ
    have hs_eq : ∑ j ∈ Finset.Iic s, z j = ∑ j ∈ Finset.Iic r, z j :=
      prefSum_eq_of_mem_preGapStep hA hAe hz r hr_max t s hs
    by_cases hls : ℓ = s
    · rw [hls, hs_eq]
    · have hz_sum : ∑ i : Fin n, z i = 0 :=
        sum_eq_zero_of_mulVec_eq_zero_of_mulVec_one_pos hA hAe hz
      have h_abel := mulVec_add_one_eq_sum_diff A s z
      have h_zero : (A *ᵥ z) (s + 1) = 0 := congrFun hz (s + 1)
      rw [h_zero, hz_sum, mul_zero, add_zero] at h_abel
      have h_sum_zero :
          ∑ m ∈ Finset.Ico 1 n,
              (A (s + 1) (s + (m : Fin n)) - A (s + 1) (s + (m : Fin n) + 1)) *
                ((∑ j ∈ Finset.Iic (s + (m : Fin n)), z j) - ∑ j ∈ Finset.Iic s, z j) = 0 := by
        rw [← h_abel.symm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sum_Icc_add_eq_sub_Iic z hz_sum s m]
      have h_term_nonpos :
          ∀ m ∈ Finset.Ico 1 n,
            (A (s + 1) (s + (m : Fin n)) - A (s + 1) (s + (m : Fin n) + 1)) *
              ((∑ j ∈ Finset.Iic (s + (m : Fin n)), z j) - ∑ j ∈ Finset.Iic s, z j) ≤ 0 := by
        intro m hm
        refine mul_nonpos_of_nonneg_of_nonpos (sub_add_one_nonneg_of_isCyclicRowDecreasing hA s hm)
          (sub_nonpos.mpr ?_)
        rw [hs_eq]
        exact hr_max (s + (m : Fin n))
      let u : ℕ := cyclicStepDist s ℓ
      have hu_pos : 0 < u :=
        Nat.pos_of_ne_zero fun h0 ↦ hls ((cyclicStepDist_eq_zero_iff s ℓ).mp h0).symm
      have hu_mem : u ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hu_pos, cyclicStepDist_lt s ℓ⟩
      have h_all := (Finset.sum_eq_zero_iff_of_nonpos h_term_nonpos).mp h_sum_zero u hu_mem
      have hsu : s + (u : Fin n) = ℓ := add_cyclicStepDist_eq s ℓ
      rw [hsu] at h_all
      have h_gap : 0 < A (s + 1) ℓ - A (s + 1) (ℓ + 1) :=
        sub_pos.mpr ((mem_preGapSet_iff_add_one A (s + 1) ℓ).mp hℓs)
      have h_diff_zero :
          (∑ j ∈ Finset.Iic ℓ, z j) - ∑ j ∈ Finset.Iic s, z j = 0 :=
        (mul_eq_zero.mp h_all).resolve_left h_gap.ne'
      exact (sub_eq_zero.mp h_diff_zero).trans hs_eq

private lemma eq_zero_of_mulVec_eq_zero_of_preGapConnected {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) (hC5 : PreGapConnected A)
    {z : Fin n → ℝ} (hz : A *ᵥ z = 0) : z = 0 := by
  let pref : Fin n → ℝ := fun x ↦ ∑ j ∈ Finset.Iic x, z j
  obtain ⟨r, -, hr_max⟩ := Finset.exists_max_image Finset.univ pref Finset.univ_nonempty
  obtain ⟨s, -, hs_min⟩ := Finset.exists_min_image Finset.univ pref Finset.univ_nonempty
  obtain ⟨k, hkr, hks⟩ := hC5 (r + 1) (s + 1)
  obtain ⟨t₁, ht₁⟩ := (mem_preGapReach_iff A (r + 1) k).mp hkr
  obtain ⟨t₂, ht₂⟩ := (mem_preGapReach_iff A (s + 1) k).mp hks
  have hk_r : pref k = pref r :=
    prefSum_eq_of_mem_preGapStep hA hAe hz r (fun x ↦ hr_max x (Finset.mem_univ x)) t₁ k ht₁
  have hnz : A *ᵥ (-z) = 0 := by rw [mulVec_neg, hz, neg_zero]
  have hs_max : ∀ x : Fin n, ∑ j ∈ Finset.Iic x, (-z) j ≤ ∑ j ∈ Finset.Iic s, (-z) j := by
    intro x
    simpa only [Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff] using
      hs_min x (Finset.mem_univ x)
  have hk_s_neg : ∑ j ∈ Finset.Iic k, (-z) j = ∑ j ∈ Finset.Iic s, (-z) j :=
    prefSum_eq_of_mem_preGapStep hA hAe hnz s hs_max t₂ k ht₂
  have hk_s : pref k = pref s := by
    simpa only [Pi.neg_apply, Finset.sum_neg_distrib, neg_inj] using hk_s_neg
  have hrs : pref r = pref s := hk_r.symm.trans hk_s
  have hconst : ∀ x : Fin n, pref x = pref r := fun x ↦
    le_antisymm (hr_max x (Finset.mem_univ x)) (hrs ▸ hs_min x (Finset.mem_univ x))
  have hz_sum : ∑ i : Fin n, z i = 0 :=
    sum_eq_zero_of_mulVec_eq_zero_of_mulVec_one_pos hA hAe hz
  have h_neg_one : pref (-1 : Fin n) = 0 := by
    have h_univ : Finset.Iic (-1 : Fin n) = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      rw [← Fin.neg_last, neg_neg]
      exact Fin.le_last j
    dsimp only [pref]
    rw [h_univ, hz_sum]
  have h_pref_zero : ∀ x : Fin n, pref x = 0 :=
    fun x ↦ (hconst x).trans ((hconst (-1)).symm.trans h_neg_one)
  ext x
  have hstep := sum_Iic_add_one_sub z hz_sum (x - 1)
  rw [sub_add_cancel] at hstep
  change pref x - pref (x - 1) = z x at hstep
  rw [h_pref_zero x, h_pref_zero (x - 1), sub_zero] at hstep
  exact hstep.symm

private lemma det_ne_zero_of_mulVec_one_pos_of_preGapConnected {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) (hC5 : PreGapConnected A) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨z, hzne, hz⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  exact hzne (eq_zero_of_mulVec_eq_zero_of_preGapConnected hA hAe hC5 hz)

private lemma preGapConnected_convex_one {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    PreGapConnected ((1 - t) • A + t • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [preGapConnected_iff_forall_exists_reflTransGen]
  let M : Matrix (Fin n) (Fin n) ℝ := (1 - t) • A + t • 1
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hsub : Subsingleton (Fin n) :=
      ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    intro r s
    exact ⟨r, .refl, Subsingleton.elim s r ▸ .refl⟩
  · have hM_graph :
        cyclicGapDigraph M =
          cyclicGapDigraph A ⊔ cyclicGapDigraph (1 : Matrix (Fin n) (Fin n) ℝ) :=
      cyclicGapDigraph_convex_combo hA isCyclicRowDecreasing_one ht0 ht1
    have hstep : ∀ u : Fin n, (cyclicGapDigraph M).Adj u (u + 1) := fun u ↦ by
      rw [hM_graph, Digraph.sup_adj]
      exact Or.inr ((cyclicGapDigraph_one_adj hn2 u (u + 1)).mpr rfl)
    have hreach_add : ∀ (u : Fin n) (d : ℕ),
        Relation.ReflTransGen (cyclicGapDigraph M).Adj u (u + (d : Fin n)) := by
      intro u d
      induction d with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ d ih =>
        have h_cast : u + ((d + 1 : ℕ) : Fin n) = (u + (d : Fin n)) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, add_assoc]
        rw [h_cast]
        exact ih.tail (hstep (u + (d : Fin n)))
    have hreach_zero : ∀ u : Fin n, Relation.ReflTransGen (cyclicGapDigraph M).Adj u 0 := by
      intro u
      have h := hreach_add u (cyclicStepDist u 0)
      rwa [add_cyclicStepDist_eq u 0] at h
    intro r s
    exact ⟨0, hreach_zero r, hreach_zero s⟩

/-- **Direct determinant positivity theorem**: if a real `n × n`
matrix `A` satisfies `(C1)` (`IsCyclicRowDecreasing A`), has strictly positive row sums
(`∀ i, 0 < (A *ᵥ 1) i`), and satisfies `(C5)` (`PreGapConnected A`), then `0 < A.det`. -/
theorem det_pos_of_mulVec_one_pos_of_preGapConnected {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) (hC5 : PreGapConnected A) :
    0 < A.det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 - t) • A + t • 1
    let f : ℝ → ℝ := fun t ↦ (M t).det
    have hM_cont : Continuous M :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hf_cont : Continuous f := hM_cont.matrix_det
    have hf0 : f 0 = A.det := by simp [f, M]
    have hf1 : f 1 = 1 := by simp [f, M]
    have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
      rintro t ⟨ht0, ht1⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
      · rw [hf0]
        exact det_ne_zero_of_mulVec_one_pos_of_preGapConnected hA hAe hC5
      · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
        · rw [hf1]
          exact one_ne_zero
        · have hMt_C1 : IsCyclicRowDecreasing (M t) :=
            (hA.smul (sub_nonneg.mpr ht1)).add (isCyclicRowDecreasing_one.smul ht0)
          have hMt_row : ∀ i : Fin n, 0 < (M t *ᵥ 1) i := fun i ↦ by
            have h_eq : (M t *ᵥ 1) i = (1 - t) * (A *ᵥ 1) i + t := by
              simp [M, add_mulVec, smul_mulVec]
            rw [h_eq]
            have h_nonneg : 0 ≤ (1 - t) * (A *ᵥ 1) i :=
              mul_nonneg (sub_nonneg.mpr ht1) (hAe i).le
            linarith
          have hMt_C5 : PreGapConnected (M t) := preGapConnected_convex_one hA ht0_pos ht1_lt
          exact det_ne_zero_of_mulVec_one_pos_of_preGapConnected hMt_C1 hMt_row hMt_C5
    by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
      rw [hf0, hf1]
      exact ⟨hle, zero_le_one⟩
    obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn h0_mem
    exact hf_ne t ht_mem ht_zero

/-- Unconditional non-degenerate `Fin 3` witness inhabiting all hypotheses and the strict
positivity conclusion of `det_pos_of_mulVec_one_pos_of_preGapConnected`. -/
theorem exists_preGapConnected_mulVec_one_pos_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      IsCyclicRowDecreasing A ∧
        (∀ i : Fin 3, 0 < (A *ᵥ 1) i) ∧ PreGapConnected A ∧ 0 < A.det := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 2, 1; 1, 0, 2]
  have hC1 : IsCyclicRowDecreasing A := by
    rw [isCyclicRowDecreasing_iff_step_le]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hrow : ∀ i : Fin 3, 0 < (A *ᵥ 1) i := by
    intro i
    fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_three]
  have hC5 : PreGapConnected A := by
    rw [preGapConnected_iff_forall_exists_reflTransGen]
    have h01 : (cyclicGapDigraph A).Adj 0 1 := by
      rw [cyclicGapDigraph_adj]
      norm_num [A]
    have h12 : (cyclicGapDigraph A).Adj 1 2 := by
      rw [cyclicGapDigraph_adj]
      norm_num [A]
    have h20 : (cyclicGapDigraph A).Adj 2 0 := by
      rw [cyclicGapDigraph_adj]
      norm_num [A]
    intro r s
    refine ⟨0, ?_, ?_⟩
    · fin_cases r
      · exact .refl
      · exact .head h12 (.single h20)
      · exact .single h20
    · fin_cases s
      · exact .refl
      · exact .head h12 (.single h20)
      · exact .single h20
  exact ⟨A, hC1, hrow, hC5, det_pos_of_mulVec_one_pos_of_preGapConnected hC1 hrow hC5⟩

end DirectDeterminantProof

end Papers.arxiv_2212_01788
