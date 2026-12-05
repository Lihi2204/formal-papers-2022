module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.CaseFiveChecker
public import Papers.arxiv_2205_07225.MinimalReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Box, Cycle, and Pair-Covering Soundness for `CaseFiveChecker`

This module defines `NodeInv` and proves soundness of the box, cycle, and two-interval
$f^{[2]}$-pair covering checks in `CaseFiveChecker` (`arXiv:2205.07225v1`, Section 2, Remark 2.9 /
Theorem 1.3), formalized under standard Lean axioms:

1. **Grid list helpers**: equation lemmas, indexing, length, membership, sorting, and filtering
   lemmas for `CaseFiveChecker` list utilities (`nthZero`, `mapGrid`, `mapNatFn`, `rangeFrom`,
   `memNat`, `insertSorted`, `insertSortedUnique`, `anyBetween`, `filterBetween`).
2. **Realization invariant & box soundness**: `NodeInv` ties `(wholes, pf, vf, active, propSubs)`
   to a continuous map `f : ℝ → ℝ` on closed intervals `[a m, b m]`, and `giBox_sound` /
   `foldPtBox0_sound` verify interval image inclusions.
3. **Cycle & pair-covering soundness**: `checkWholeLoop_sound` (including $f^{[2]}$ two-interval
   pair coverings via `exists_periodicPt_of_isIntervalCovering_two`) and `checkPropLoop_sound`.

## Main declarations

- `Papers.arxiv_2205_07225.NodeInv`, `Papers.arxiv_2205_07225.NodeInv.coord_le`: grid
  coordinate invariant connecting abstract checker state to a continuous realization.
- `Papers.arxiv_2205_07225.exists_periodicPt_of_isIntervalCovering_two`: direct period-$\le 2$
  theorem for continuous two-interval covering families.
- `Papers.arxiv_2205_07225.checkWholeLoop_sound`,
  `Papers.arxiv_2205_07225.checkPropLoop_sound`: soundness of whole-interval and proper-interval
  cycle verification loops.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 2, Remark 2.9 & Section 1, Theorem 1.3: soundness of the interval-box, cycle, and
    pair-covering reductions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-! ### 1. List and box accumulator soundness -/

private lemma natBeq_false_iff {x y : ℕ} : Nat.beq x y = false ↔ x ≠ y := by
  constructor
  · exact Nat.ne_of_beq_eq_false
  · intro h; by_contra htrue
    exact h (Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false htrue))

private lemma natBle_false_iff {x y : ℕ} : Nat.ble x y = false ↔ y < x := by
  constructor
  · intro h; exact Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by simp [h]))
  · intro h; by_contra htrue
    have hle : x ≤ y := Nat.le_of_ble_eq_true (Bool.eq_true_of_not_eq_false htrue)
    omega

/-- Equation lemma for `nthZero` on `[]`. -/
lemma nthZero_nil (n : ℕ) : nthZero [] n = 0 := rfl

/-- Equation lemma for `nthZero` at index `0`. -/
lemma nthZero_cons_zero (x : ℕ) (xs : List ℕ) : nthZero (x :: xs) 0 = x := rfl

/-- Equation lemma for `nthZero` at index `n + 1`. -/
lemma nthZero_cons_succ (x : ℕ) (xs : List ℕ) (n : ℕ) :
    nthZero (x :: xs) (n + 1) = nthZero xs n := rfl

/-- Equation lemma for `rangeFrom s 0`. -/
lemma rangeFrom_zero (s : ℕ) : rangeFrom s 0 = [] := rfl

/-- Equation lemma for `rangeFrom s (n + 1)`. -/
lemma rangeFrom_succ (s n : ℕ) : rangeFrom s (n + 1) = s :: rangeFrom (s + 1) n := rfl

/-- Equation lemma for `memNat` on `[]`. -/
lemma memNat_nil (x : ℕ) : memNat x [] = false := rfl

/-- Equation lemma for `memNat` on `y :: ys`. -/
lemma memNat_cons (x y : ℕ) (ys : List ℕ) :
    memNat x (y :: ys) = (match Nat.beq x y with | true => true | false => memNat x ys) := rfl

/-- Equation lemma for `insertSorted` on `[]`. -/
lemma insertSorted_nil (x : ℕ) : insertSorted x [] = [x] := rfl

/-- Equation lemma for `insertSorted` on `y :: ys`. -/
lemma insertSorted_cons (x y : ℕ) (ys : List ℕ) :
    insertSorted x (y :: ys) =
      (match Nat.ble x y with | true => x :: y :: ys | false => y :: insertSorted x ys) :=
  rfl

/-- Equation lemma for `insertSortedUnique` on `[]`. -/
lemma insertSortedUnique_nil (x : ℕ) : insertSortedUnique x [] = [x] := rfl

/-- Equation lemma for `insertSortedUnique` on `y :: ys`. -/
lemma insertSortedUnique_cons (x y : ℕ) (ys : List ℕ) :
    insertSortedUnique x (y :: ys) =
      (match Nat.beq x y with
      | true => y :: ys
      | false =>
        match Nat.ble x y with
        | true => x :: y :: ys
        | false => y :: insertSortedUnique x ys) :=
  rfl

/-- Equation lemma for `anyBetween` on `[]`. -/
lemma anyBetween_nil (lo hi : ℕ) : anyBetween lo hi [] = false := rfl

/-- Equation lemma for `anyBetween` on `q :: qs`. -/
lemma anyBetween_cons (lo hi q : ℕ) (qs : List ℕ) :
    anyBetween lo hi (q :: qs) =
      (match Nat.ble lo q && Nat.ble q hi with
      | true => true
      | false => anyBetween lo hi qs) :=
  rfl

/-- Equation lemma for `filterBetween` on `[]`. -/
lemma filterBetween_nil (lo hi : ℕ) : filterBetween lo hi [] = [] := rfl

/-- Equation lemma for `filterBetween` on `q :: qs`. -/
lemma filterBetween_cons (lo hi q : ℕ) (qs : List ℕ) :
    filterBetween lo hi (q :: qs) =
      (match Nat.ble lo q && Nat.ble q hi with
      | true => q :: filterBetween lo hi qs
      | false => filterBetween lo hi qs) :=
  rfl

/-- Indexing into `mapGrid f xs` scales `f (nthZero xs n)` by `gridStride`. -/
lemma nthZero_mapGrid (f : ℕ → ℕ) (xs : List ℕ) {n : ℕ} (hn : n < xs.length) :
    nthZero (mapGrid f xs) n = gridStride * f (nthZero xs n) := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih (Nat.lt_of_succ_lt_succ hn)

/-- Indexing into `mapNatFn f xs` applies `f` to `nthZero xs n`. -/
lemma nthZero_mapNatFn (f : ℕ → ℕ) (xs : List ℕ) {n : ℕ} (hn : n < xs.length) :
    nthZero (mapNatFn f xs) n = f (nthZero xs n) := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih (Nat.lt_of_succ_lt_succ hn)

/-- Indexing into `rangeFrom s m` at `n < m` gives `s + n`. -/
lemma nthZero_rangeFrom (s m n : ℕ) (hn : n < m) :
    nthZero (rangeFrom s m) n = s + n := by
  induction m generalizing s n with
  | zero => simp at hn
  | succ m ih =>
    cases n with
    | zero => rw [rangeFrom_succ, nthZero_cons_zero, Nat.add_zero]
    | succ n =>
      rw [rangeFrom_succ, nthZero_cons_succ, ih (s + 1) n (Nat.lt_of_succ_lt_succ hn)]
      omega

/-- Length of `rangeFrom s m`. -/
lemma length_rangeFrom (s m : ℕ) : (rangeFrom s m).length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [rangeFrom_succ, List.length_cons, ih (s + 1)]

/-- Membership characterization for `rangeFrom s m`. -/
lemma mem_rangeFrom_iff {s m x : ℕ} :
    x ∈ rangeFrom s m ↔ s ≤ x ∧ x < s + m := by
  induction m generalizing s with
  | zero => rw [rangeFrom_zero]; simp
  | succ m ih =>
    rw [rangeFrom_succ, List.mem_cons, ih]
    omega

/-- `memNat x xs = true` iff `x ∈ xs`. -/
lemma memNat_eq_true_iff {x : ℕ} {xs : List ℕ} : memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => rw [memNat_nil]; simp
  | cons y ys ih =>
    rw [memNat_cons]
    cases hxy : Nat.beq x y
    · simp only [natBeq_false_iff] at hxy
      simp [ih, hxy]
    · simp only [Nat.beq_eq] at hxy
      simp [hxy]

/-- Membership characterization for `insertSorted`. -/
lemma mem_insertSorted_iff {x y : ℕ} {xs : List ℕ} :
    y ∈ insertSorted x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => rw [insertSorted_nil]; simp
  | cons z zs ih =>
    rw [insertSorted_cons]
    cases Nat.ble x z <;> simp [ih, or_left_comm]

/-- Membership characterization for `insertSortedUnique`. -/
lemma mem_insertSortedUnique_iff {x y : ℕ} {xs : List ℕ} :
    y ∈ insertSortedUnique x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => rw [insertSortedUnique_nil]; simp
  | cons z zs ih =>
    rw [insertSortedUnique_cons]
    cases hxz : Nat.beq x z
    · simp only [natBeq_false_iff] at hxz
      cases Nat.ble x z <;> simp [ih, or_left_comm]
    · simp only [Nat.beq_eq] at hxz
      subst hxz; simp

/-- `insertSortedUnique` preserves strict sortedness. -/
lemma pairwise_lt_insertSortedUnique {x : ℕ} {xs : List ℕ}
    (hxs : xs.Pairwise (· < ·)) : (insertSortedUnique x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => rw [insertSortedUnique_nil]; simp
  | cons z zs ih =>
    rw [insertSortedUnique_cons]
    cases hxz : Nat.beq x z
    · simp only [natBeq_false_iff] at hxz
      cases hble : Nat.ble x z
      · simp only [natBle_false_iff] at hble
        refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih (List.pairwise_cons.mp hxs).2⟩
        rw [mem_insertSortedUnique_iff] at hy
        rcases hy with rfl | hy'
        · exact hble
        · exact (List.pairwise_cons.mp hxs).1 y hy'
      · simp only [Nat.ble_eq] at hble
        have hlt : x < z := lt_of_le_of_ne hble hxz
        exact List.pairwise_cons.mpr ⟨fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hlt
          · exact hlt.trans ((List.pairwise_cons.mp hxs).1 y hy'), hxs⟩
    · exact hxs

/-- `anyBetween lo hi xs = false` iff no element of `xs` lies in `[lo, hi]`. -/
lemma anyBetween_eq_false_iff {lo hi : ℕ} {xs : List ℕ} :
    anyBetween lo hi xs = false ↔ ∀ q ∈ xs, ¬ (lo ≤ q ∧ q ≤ hi) := by
  induction xs with
  | nil => rw [anyBetween_nil]; simp
  | cons q qs ih =>
    rw [anyBetween_cons]
    cases hq : (Nat.ble lo q && Nat.ble q hi)
    · simp only [Bool.and_eq_false_iff, natBle_false_iff] at hq
      rw [ih]; constructor
      · intro h y hy; rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact h y hy'
      · intro h y hy'; exact h y (List.mem_cons_of_mem q hy')
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hq
      simp only [Bool.true_eq_false, false_iff]
      intro h; exact h q List.mem_cons_self hq

/-- Elements returned by `filterBetween lo hi xs` lie in `xs` and in `[lo, hi]`. -/
lemma filterBetween_spec {lo hi q : ℕ} {xs : List ℕ} :
    q ∈ filterBetween lo hi xs → q ∈ xs ∧ lo ≤ q ∧ q ≤ hi := by
  induction xs with
  | nil => rw [filterBetween_nil]; simp
  | cons y ys ih =>
    rw [filterBetween_cons]
    cases h : (Nat.ble lo y && Nat.ble y hi)
    · dsimp; intro hq; rcases ih hq with ⟨h1, h2, h3⟩; exact ⟨List.mem_cons_of_mem y h1, h2, h3⟩
    · dsimp; intro hq; rcases List.mem_cons.mp hq with rfl | hq'
      · simp only [Bool.and_eq_true, Nat.ble_eq] at h
        exact ⟨List.mem_cons_self, h.1, h.2⟩
      · rcases ih hq' with ⟨h1, h2, h3⟩; exact ⟨List.mem_cons_of_mem y h1, h2, h3⟩

/-- `nthZero xs n` belongs to `xs` whenever `n < xs.length`. -/
lemma nthZero_mem_of_nonempty {xs : List ℕ} {n : ℕ} (hn : n < xs.length) :
    nthZero xs n ∈ xs := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => exact List.mem_cons_self
    | succ n => exact List.mem_cons_of_mem x (ih (Nat.lt_of_succ_lt_succ hn))

/-! ### 2. Realization invariant and box soundness -/

/-- Grid coordinate invariant tying checker state `(wholes, pf, vf, active, propSubs)` to a
continuous map `f : ℝ → ℝ` on closed intervals `[a m, b m]`. -/
structure NodeInv {k : ℕ} (a b c d : Fin k → ℝ) (f : ℝ → ℝ)
    (aIdx bIdx cIdx dIdx : List ℕ) (wholes : List WholeRule)
    (coord : ℕ → ℝ) (active : List ℕ)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) (propSubs : List (ℕ × ℕ)) : Prop where
  /-- Every coordinate in `active` carries strictly increasing real positions. -/
  mono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y
  /-- Endpoint lists match `a` and `b` and belong to `active`. -/
  a_len : aIdx.length = k
  b_len : bIdx.length = k
  c_len : cIdx.length = k
  d_len : dIdx.length = k
  a_mem : ∀ m : Fin k, nthZero aIdx m.1 ∈ active
  b_mem : ∀ m : Fin k, nthZero bIdx m.1 ∈ active
  c_mem : ∀ q : Fin k, nthZero cIdx q.1 ∈ active
  d_mem : ∀ q : Fin k, nthZero dIdx q.1 ∈ active
  a_coord : ∀ m : Fin k, coord (nthZero aIdx m.1) = a m
  b_coord : ∀ m : Fin k, coord (nthZero bIdx m.1) = b m
  c_coord : ∀ q : Fin k, coord (nthZero cIdx q.1) = c q
  d_coord : ∀ q : Fin k, coord (nthZero dIdx q.1) = d q
  /-- Each whole-interval rule represents `[coord u, coord v] ⊆ ⋃ m, [a m, b m]` with
  `f '' [coord u, coord v] = [coord cu, coord cv]`. -/
  wholes_sound : ∀ r ∈ wholes, r.a ∈ active ∧ r.b ∈ active ∧ r.c ∈ active ∧ r.d ∈ active ∧
    r.a < r.b ∧ r.c < r.d ∧
    (∃ m : Fin k, a m ≤ coord r.a ∧ coord r.b ≤ b m) ∧
    f '' Set.Icc (coord r.a) (coord r.b) = Set.Icc (coord r.c) (coord r.d)
  /-- Exact point constraints `(p, y) ∈ pf` satisfy `p, y ∈ active` and `f (coord p) = coord y`. -/
  pf_sound : ∀ item ∈ pf, item.1 ∈ active ∧ item.2 ∈ active ∧ f (coord item.1) = coord item.2
  /-- Interval constraints `⟨p, lo, hi, _⟩ ∈ vf` satisfy `p, lo, hi ∈ active`, `lo ≤ hi`, and
  `coord lo ≤ f (coord p) ≤ coord hi`. -/
  vf_sound : ∀ item ∈ vf, item.p ∈ active ∧ item.lo ∈ active ∧ item.hi ∈ active ∧
    item.lo ≤ item.hi ∧ coord item.lo ≤ f (coord item.p) ∧ f (coord item.p) ≤ coord item.hi
  /-- Candidate proper subintervals `(u, v) ∈ propSubs` satisfy `u < v` in `active` and lie inside
  some covering interval `[a m, b m]`. -/
  prop_sound : ∀ sub ∈ propSubs, sub.1 ∈ active ∧ sub.2 ∈ active ∧ sub.1 < sub.2 ∧
    ∃ m : Fin k, a m ≤ coord sub.1 ∧ coord sub.2 ≤ b m

/-- Weak monotonicity of `coord` on `active`. -/
lemma NodeInv.coord_le {k : ℕ} {a b c d : Fin k → ℝ} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {x y : ℕ} (hx : x ∈ active) (hy : y ∈ active) (hxy : x ≤ y) :
    coord x ≤ coord y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (hinv.mono x hx y hy hlt).le

private lemma Icc_subset_image_of_endpoints {f : ℝ → ℝ} {u v w₁ w₂ L R : ℝ}
    (hf : Continuous f) (hw₁ : w₁ ∈ f '' Set.Icc u v)
    (hw₂ : w₂ ∈ f '' Set.Icc u v) (hL : w₁ ≤ L) (hR : R ≤ w₂) :
    Set.Icc L R ⊆ f '' Set.Icc u v := by
  have hord : (f '' Set.Icc u v).OrdConnected :=
    (isPreconnected_Icc.image f hf.continuousOn).ordConnected
  exact (Set.Icc_subset_Icc hL hR).trans (hord.out hw₁ hw₂)

private lemma coord_mem_Icc_of_ble_and {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    {u ip v : ℕ} (hu : u ∈ active) (hip : ip ∈ active) (hv : v ∈ active)
    (hmatch : (Nat.ble u ip && Nat.ble ip v) = true) :
    coord ip ∈ Set.Icc (coord u) (coord v) := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at hmatch
  have hm1 : coord u ≤ coord ip := by
    rcases eq_or_lt_of_le hmatch.1 with heq | hlt
    · exact heq ▸ le_rfl
    · exact (hmono u hu ip hip hlt).le
  have hm2 : coord ip ≤ coord v := by
    rcases eq_or_lt_of_le hmatch.2 with heq | hlt
    · exact heq ▸ le_rfl
    · exact (hmono ip hip v hv hlt).le
  exact ⟨hm1, hm2⟩

private lemma foldVfBox1_nil (u v accL accR : ℕ) :
    foldVfBox1 u v [] accL accR =
      (match Nat.ble accL accR with | true => some (accL, accR) | false => none) :=
  rfl

private lemma foldVfBox1_cons (u v : ℕ) (p lo hi : ℕ) (gen : Bool)
    (rest : List VfItem) (accL accR : ℕ) :
    foldVfBox1 u v (⟨p, lo, hi, gen⟩ :: rest) accL accR =
      (match Nat.ble u p && Nat.ble p v with
      | true =>
        foldVfBox1 u v rest
          (match Nat.ble accL hi with | true => accL | false => hi)
          (match Nat.ble accR lo with | true => lo | false => accR)
      | false => foldVfBox1 u v rest accL accR) :=
  rfl

private lemma foldVfBox1_sound {f : ℝ → ℝ} (hf : Continuous f)
    {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    {u v : ℕ} (hu : u ∈ active) (hv_mem : v ∈ active)
    {vf : List VfItem}
    (hvf : ∀ it ∈ vf, it.p ∈ active ∧ it.lo ∈ active ∧ it.hi ∈ active ∧
      it.lo ≤ it.hi ∧ coord it.lo ≤ f (coord it.p) ∧ f (coord it.p) ≤ coord it.hi)
    {accL accR L R : ℕ} (haccL : accL ∈ active) (haccR : accR ∈ active)
    (hw₁ : ∃ w₁ ∈ f '' Set.Icc (coord u) (coord v), w₁ ≤ coord accL)
    (hw₂ : ∃ w₂ ∈ f '' Set.Icc (coord u) (coord v), coord accR ≤ w₂)
    (hfold : foldVfBox1 u v vf accL accR = some (L, R)) :
    L ∈ active ∧ R ∈ active ∧ L ≤ R ∧
      Set.Icc (coord L) (coord R) ⊆ f '' Set.Icc (coord u) (coord v) := by
  induction vf generalizing accL accR with
  | nil =>
    rw [foldVfBox1_nil] at hfold
    cases hble : Nat.ble accL accR
    · rw [hble] at hfold; simp at hfold
    · rw [hble] at hfold; dsimp only at hfold
      obtain ⟨hL, hR⟩ := Prod.mk.inj (Option.some.inj hfold)
      subst L R
      have hLR : accL ≤ accR := Nat.le_of_ble_eq_true hble
      rcases hw₁ with ⟨w₁, hw₁_im, hw₁_le⟩
      rcases hw₂ with ⟨w₂, hw₂_im, hw₂_ge⟩
      exact ⟨haccL, haccR, hLR,
        Icc_subset_image_of_endpoints hf hw₁_im hw₂_im hw₁_le hw₂_ge⟩
  | cons item rest ih =>
    have hitem := hvf item List.mem_cons_self
    have hrest : ∀ it ∈ rest, _ := fun it hit ↦ hvf it (List.mem_cons_of_mem item hit)
    rcases item with ⟨ip, ilo, ihi, igen⟩
    rw [foldVfBox1_cons] at hfold
    cases hmatch : (Nat.ble u ip && Nat.ble ip v)
    · rw [hmatch] at hfold; dsimp only at hfold
      exact ih hrest haccL haccR hw₁ hw₂ hfold
    · rw [hmatch] at hfold; dsimp only at hfold
      have hp_mem := coord_mem_Icc_of_ble_and hmono hu hitem.1 hv_mem hmatch
      have hfp_im : f (coord ip) ∈ f '' Set.Icc (coord u) (coord v) := ⟨_, hp_mem, rfl⟩
      let accL' := match Nat.ble accL ihi with | true => accL | false => ihi
      let accR' := match Nat.ble accR ilo with | true => ilo | false => accR
      have haccL' : accL' ∈ active := by
        dsimp [accL']; cases Nat.ble accL ihi; exacts [hitem.2.2.1, haccL]
      have haccR' : accR' ∈ active := by
        dsimp [accR']; cases Nat.ble accR ilo; exacts [haccR, hitem.2.1]
      have hw₁' : ∃ w₁ ∈ f '' Set.Icc (coord u) (coord v), w₁ ≤ coord accL' := by
        dsimp [accL']; cases Nat.ble accL ihi
        · exact ⟨f (coord ip), hfp_im, hitem.2.2.2.2.2⟩
        · exact hw₁
      have hw₂' : ∃ w₂ ∈ f '' Set.Icc (coord u) (coord v), coord accR' ≤ w₂ := by
        dsimp [accR']; cases Nat.ble accR ilo
        · exact hw₂
        · exact ⟨f (coord ip), hfp_im, hitem.2.2.2.2.1⟩
      exact ih hrest haccL' haccR' hw₁' hw₂' hfold

private lemma foldVfBox0_nil (u v : ℕ) : foldVfBox0 u v [] = none := rfl

private lemma foldVfBox0_cons (u v : ℕ) (p lo hi : ℕ) (gen : Bool) (rest : List VfItem) :
    foldVfBox0 u v (⟨p, lo, hi, gen⟩ :: rest) =
      (match Nat.ble u p && Nat.ble p v with
      | true => foldVfBox1 u v rest hi lo
      | false => foldVfBox0 u v rest) :=
  rfl

private lemma foldVfBox0_sound {f : ℝ → ℝ} (hf : Continuous f)
    {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    {u v : ℕ} (hu : u ∈ active) (hv : v ∈ active)
    {vf : List VfItem}
    (hvf : ∀ it ∈ vf, it.p ∈ active ∧ it.lo ∈ active ∧ it.hi ∈ active ∧
      it.lo ≤ it.hi ∧ coord it.lo ≤ f (coord it.p) ∧ f (coord it.p) ≤ coord it.hi)
    {L R : ℕ} (hfold : foldVfBox0 u v vf = some (L, R)) :
    L ∈ active ∧ R ∈ active ∧ L ≤ R ∧
      Set.Icc (coord L) (coord R) ⊆ f '' Set.Icc (coord u) (coord v) := by
  induction vf with
  | nil => rw [foldVfBox0_nil] at hfold; simp at hfold
  | cons item rest ih =>
    have hitem := hvf item List.mem_cons_self
    have hrest : ∀ it ∈ rest, _ := fun it hit ↦ hvf it (List.mem_cons_of_mem item hit)
    rcases item with ⟨ip, ilo, ihi, igen⟩
    rw [foldVfBox0_cons] at hfold
    cases hmatch : (Nat.ble u ip && Nat.ble ip v)
    · rw [hmatch] at hfold; dsimp only at hfold
      exact ih hrest hfold
    · rw [hmatch] at hfold; dsimp only at hfold
      have hp_mem := coord_mem_Icc_of_ble_and hmono hu hitem.1 hv hmatch
      have hfp_im : f (coord ip) ∈ f '' Set.Icc (coord u) (coord v) := ⟨_, hp_mem, rfl⟩
      exact foldVfBox1_sound hf hmono hu hv hrest hitem.2.2.1 hitem.2.1
        ⟨_, hfp_im, hitem.2.2.2.2.2⟩ ⟨_, hfp_im, hitem.2.2.2.2.1⟩ hfold

private lemma foldPtBox1_nil (u v : ℕ) (vf : List VfItem) (accL accR : ℕ) :
    foldPtBox1 u v vf [] accL accR = foldVfBox1 u v vf accL accR :=
  rfl

private lemma foldPtBox1_cons (u v : ℕ) (vf : List VfItem) (p y : ℕ)
    (rest : List (ℕ × ℕ)) (accL accR : ℕ) :
    foldPtBox1 u v vf ((p, y) :: rest) accL accR =
      (match Nat.ble u p && Nat.ble p v with
      | true =>
        foldPtBox1 u v vf rest
          (match Nat.ble accL y with | true => accL | false => y)
          (match Nat.ble accR y with | true => y | false => accR)
      | false => foldPtBox1 u v vf rest accL accR) :=
  rfl

private lemma foldPtBox1_sound {f : ℝ → ℝ} (hf : Continuous f)
    {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    {u v : ℕ} (hu : u ∈ active) (hv : v ∈ active)
    {vf : List VfItem}
    (hvf : ∀ it ∈ vf, it.p ∈ active ∧ it.lo ∈ active ∧ it.hi ∈ active ∧
      it.lo ≤ it.hi ∧ coord it.lo ≤ f (coord it.p) ∧ f (coord it.p) ≤ coord it.hi)
    {pf : List (ℕ × ℕ)}
    (hpf : ∀ it ∈ pf, it.1 ∈ active ∧ it.2 ∈ active ∧ f (coord it.1) = coord it.2)
    {accL accR L R : ℕ} (haccL : accL ∈ active) (haccR : accR ∈ active)
    (hw₁ : ∃ w₁ ∈ f '' Set.Icc (coord u) (coord v), w₁ ≤ coord accL)
    (hw₂ : ∃ w₂ ∈ f '' Set.Icc (coord u) (coord v), coord accR ≤ w₂)
    (hfold : foldPtBox1 u v vf pf accL accR = some (L, R)) :
    L ∈ active ∧ R ∈ active ∧ L ≤ R ∧
      Set.Icc (coord L) (coord R) ⊆ f '' Set.Icc (coord u) (coord v) := by
  induction pf generalizing accL accR with
  | nil =>
    rw [foldPtBox1_nil] at hfold
    exact foldVfBox1_sound hf hmono hu hv hvf haccL haccR hw₁ hw₂ hfold
  | cons item rest ih =>
    have hitem := hpf item List.mem_cons_self
    have hrest : ∀ it ∈ rest, _ := fun it hit ↦ hpf it (List.mem_cons_of_mem item hit)
    rcases item with ⟨ip, iy⟩
    rw [foldPtBox1_cons] at hfold
    cases hmatch : (Nat.ble u ip && Nat.ble ip v)
    · rw [hmatch] at hfold; dsimp only at hfold
      exact ih hrest haccL haccR hw₁ hw₂ hfold
    · rw [hmatch] at hfold; dsimp only at hfold
      have hp_mem := coord_mem_Icc_of_ble_and hmono hu hitem.1 hv hmatch
      have hy_im : coord iy ∈ f '' Set.Icc (coord u) (coord v) :=
        ⟨coord ip, hp_mem, hitem.2.2⟩
      let accL' := match Nat.ble accL iy with | true => accL | false => iy
      let accR' := match Nat.ble accR iy with | true => iy | false => accR
      have haccL' : accL' ∈ active := by
        dsimp [accL']; cases Nat.ble accL iy; exacts [hitem.2.1, haccL]
      have haccR' : accR' ∈ active := by
        dsimp [accR']; cases Nat.ble accR iy; exacts [haccR, hitem.2.1]
      have hw₁' : ∃ w₁ ∈ f '' Set.Icc (coord u) (coord v), w₁ ≤ coord accL' := by
        dsimp [accL']; cases Nat.ble accL iy; exacts [⟨_, hy_im, le_rfl⟩, hw₁]
      have hw₂' : ∃ w₂ ∈ f '' Set.Icc (coord u) (coord v), coord accR' ≤ w₂ := by
        dsimp [accR']; cases Nat.ble accR iy; exacts [hw₂, ⟨_, hy_im, le_rfl⟩]
      exact ih hrest haccL' haccR' hw₁' hw₂' hfold

private lemma foldPtBox0_nil (u v : ℕ) (vf : List VfItem) :
    foldPtBox0 u v vf [] = foldVfBox0 u v vf :=
  rfl

private lemma foldPtBox0_cons (u v : ℕ) (vf : List VfItem) (p y : ℕ) (rest : List (ℕ × ℕ)) :
    foldPtBox0 u v vf ((p, y) :: rest) =
      (match Nat.ble u p && Nat.ble p v with
      | true => foldPtBox1 u v vf rest y y
      | false => foldPtBox0 u v vf rest) :=
  rfl

private lemma foldPtBox0_sound {f : ℝ → ℝ} (hf : Continuous f)
    {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    {u v : ℕ} (hu : u ∈ active) (hv : v ∈ active)
    {vf : List VfItem}
    (hvf : ∀ it ∈ vf, it.p ∈ active ∧ it.lo ∈ active ∧ it.hi ∈ active ∧
      it.lo ≤ it.hi ∧ coord it.lo ≤ f (coord it.p) ∧ f (coord it.p) ≤ coord it.hi)
    {pf : List (ℕ × ℕ)}
    (hpf : ∀ it ∈ pf, it.1 ∈ active ∧ it.2 ∈ active ∧ f (coord it.1) = coord it.2)
    {L R : ℕ} (hfold : foldPtBox0 u v vf pf = some (L, R)) :
    L ∈ active ∧ R ∈ active ∧ L ≤ R ∧
      Set.Icc (coord L) (coord R) ⊆ f '' Set.Icc (coord u) (coord v) := by
  induction pf with
  | nil =>
    rw [foldPtBox0_nil] at hfold
    exact foldVfBox0_sound hf hmono hu hv hvf hfold
  | cons item rest ih =>
    have hitem := hpf item List.mem_cons_self
    have hrest : ∀ it ∈ rest, _ := fun it hit ↦ hpf it (List.mem_cons_of_mem item hit)
    rcases item with ⟨ip, iy⟩
    rw [foldPtBox0_cons] at hfold
    cases hmatch : (Nat.ble u ip && Nat.ble ip v)
    · rw [hmatch] at hfold; dsimp only at hfold
      exact ih hrest hfold
    · rw [hmatch] at hfold; dsimp only at hfold
      have hp_mem := coord_mem_Icc_of_ble_and hmono hu hitem.1 hv hmatch
      have hy_im : coord iy ∈ f '' Set.Icc (coord u) (coord v) :=
        ⟨coord ip, hp_mem, hitem.2.2⟩
      exact foldPtBox1_sound hf hmono hu hv hvf hrest hitem.2.1 hitem.2.1
        ⟨_, hy_im, le_rfl⟩ ⟨_, hy_im, le_rfl⟩ hfold

private lemma foldWholeBox1_nil (u v : ℕ) (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (accL accR : ℕ) :
    foldWholeBox1 u v pf vf [] accL accR = foldPtBox1 u v vf pf accL accR :=
  rfl

private lemma foldWholeBox1_cons (u v : ℕ) (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (ar br cr dr : ℕ) (rest : List WholeRule) (accL accR : ℕ) :
    foldWholeBox1 u v pf vf (⟨ar, br, cr, dr⟩ :: rest) accL accR =
      (match Nat.ble u ar && Nat.ble br v with
      | true =>
        foldWholeBox1 u v pf vf rest
          (match Nat.ble accL cr with | true => accL | false => cr)
          (match Nat.ble accR dr with | true => dr | false => accR)
      | false => foldWholeBox1 u v pf vf rest accL accR) :=
  rfl

private lemma foldWholeBox1_sound {f : ℝ → ℝ} (hf : Continuous f)
    {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    {u v : ℕ} (hu : u ∈ active) (hv : v ∈ active)
    {vf : List VfItem}
    (hvf : ∀ it ∈ vf, it.p ∈ active ∧ it.lo ∈ active ∧ it.hi ∈ active ∧
      it.lo ≤ it.hi ∧ coord it.lo ≤ f (coord it.p) ∧ f (coord it.p) ≤ coord it.hi)
    {pf : List (ℕ × ℕ)}
    (hpf : ∀ it ∈ pf, it.1 ∈ active ∧ it.2 ∈ active ∧ f (coord it.1) = coord it.2)
    {wholes : List WholeRule}
    (hwh : ∀ r ∈ wholes, r.a ∈ active ∧ r.b ∈ active ∧ r.c ∈ active ∧ r.d ∈ active ∧
      r.a < r.b ∧ r.c < r.d ∧
      f '' Set.Icc (coord r.a) (coord r.b) = Set.Icc (coord r.c) (coord r.d))
    {accL accR L R : ℕ} (haccL : accL ∈ active) (haccR : accR ∈ active)
    (hw₁ : ∃ w₁ ∈ f '' Set.Icc (coord u) (coord v), w₁ ≤ coord accL)
    (hw₂ : ∃ w₂ ∈ f '' Set.Icc (coord u) (coord v), coord accR ≤ w₂)
    (hfold : foldWholeBox1 u v pf vf wholes accL accR = some (L, R)) :
    L ∈ active ∧ R ∈ active ∧ L ≤ R ∧
      Set.Icc (coord L) (coord R) ⊆ f '' Set.Icc (coord u) (coord v) := by
  induction wholes generalizing accL accR with
  | nil =>
    rw [foldWholeBox1_nil] at hfold
    exact foldPtBox1_sound hf hmono hu hv hvf hpf haccL haccR hw₁ hw₂ hfold
  | cons item rest ih =>
    have hitem := hwh item List.mem_cons_self
    have hrest : ∀ r ∈ rest, _ := fun r hr ↦ hwh r (List.mem_cons_of_mem item hr)
    rcases item with ⟨ar, br, cr, dr⟩
    rw [foldWholeBox1_cons] at hfold
    cases hmatch : (Nat.ble u ar && Nat.ble br v)
    · rw [hmatch] at hfold; dsimp only at hfold
      exact ih hrest haccL haccR hw₁ hw₂ hfold
    · rw [hmatch] at hfold; dsimp only at hfold
      simp only [Bool.and_eq_true, Nat.ble_eq] at hmatch
      have hm1 : coord u ≤ coord ar := by
        rcases eq_or_lt_of_le hmatch.1 with heq | hlt; exacts [heq ▸ le_rfl,
          (hmono u hu ar hitem.1 hlt).le]
      have hm2 : coord br ≤ coord v := by
        rcases eq_or_lt_of_le hmatch.2 with heq | hlt; exacts [heq ▸ le_rfl,
          (hmono br hitem.2.1 v hv hlt).le]
      have hsub_im : Set.Icc (coord cr) (coord dr) ⊆ f '' Set.Icc (coord u) (coord v) := by
        rw [← hitem.2.2.2.2.2.2]
        exact Set.image_mono (Set.Icc_subset_Icc hm1 hm2)
      have hcd : coord cr ≤ coord dr :=
        (hmono cr hitem.2.2.1 dr hitem.2.2.2.1 hitem.2.2.2.2.2.1).le
      have hc_im := hsub_im (Set.left_mem_Icc.mpr hcd)
      have hd_im := hsub_im (Set.right_mem_Icc.mpr hcd)
      let accL' := match Nat.ble accL cr with | true => accL | false => cr
      let accR' := match Nat.ble accR dr with | true => dr | false => accR
      have haccL' : accL' ∈ active := by
        dsimp [accL']; cases Nat.ble accL cr; exacts [hitem.2.2.1, haccL]
      have haccR' : accR' ∈ active := by
        dsimp [accR']; cases Nat.ble accR dr; exacts [haccR, hitem.2.2.2.1]
      have hw₁' : ∃ w₁ ∈ f '' Set.Icc (coord u) (coord v), w₁ ≤ coord accL' := by
        dsimp [accL']; cases Nat.ble accL cr; exacts [⟨_, hc_im, le_rfl⟩, hw₁]
      have hw₂' : ∃ w₂ ∈ f '' Set.Icc (coord u) (coord v), coord accR' ≤ w₂ := by
        dsimp [accR']; cases Nat.ble accR dr; exacts [hw₂, ⟨_, hd_im, le_rfl⟩]
      exact ih hrest haccL' haccR' hw₁' hw₂' hfold

private lemma foldWholeBox0_nil (u v : ℕ) (pf : List (ℕ × ℕ)) (vf : List VfItem) :
    foldWholeBox0 u v pf vf [] = foldPtBox0 u v vf pf :=
  rfl

private lemma foldWholeBox0_cons (u v : ℕ) (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (ar br cr dr : ℕ) (rest : List WholeRule) :
    foldWholeBox0 u v pf vf (⟨ar, br, cr, dr⟩ :: rest) =
      (match Nat.ble u ar && Nat.ble br v with
      | true => foldWholeBox1 u v pf vf rest cr dr
      | false => foldWholeBox0 u v pf vf rest) :=
  rfl

private lemma foldWholeBox0_sound {f : ℝ → ℝ} (hf : Continuous f)
    {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    {u v : ℕ} (hu : u ∈ active) (hv : v ∈ active)
    {vf : List VfItem}
    (hvf : ∀ it ∈ vf, it.p ∈ active ∧ it.lo ∈ active ∧ it.hi ∈ active ∧
      it.lo ≤ it.hi ∧ coord it.lo ≤ f (coord it.p) ∧ f (coord it.p) ≤ coord it.hi)
    {pf : List (ℕ × ℕ)}
    (hpf : ∀ it ∈ pf, it.1 ∈ active ∧ it.2 ∈ active ∧ f (coord it.1) = coord it.2)
    {wholes : List WholeRule}
    (hwh : ∀ r ∈ wholes, r.a ∈ active ∧ r.b ∈ active ∧ r.c ∈ active ∧ r.d ∈ active ∧
      r.a < r.b ∧ r.c < r.d ∧
      f '' Set.Icc (coord r.a) (coord r.b) = Set.Icc (coord r.c) (coord r.d))
    {L R : ℕ} (hfold : foldWholeBox0 u v pf vf wholes = some (L, R)) :
    L ∈ active ∧ R ∈ active ∧ L ≤ R ∧
      Set.Icc (coord L) (coord R) ⊆ f '' Set.Icc (coord u) (coord v) := by
  have hle : ∀ {x y : ℕ}, x ∈ active → y ∈ active → x ≤ y → coord x ≤ coord y := fun hx hy h ↦
    (eq_or_lt_of_le h).elim (fun e ↦ e ▸ le_rfl) (fun l ↦ (hmono _ hx _ hy l).le)
  induction wholes with
  | nil =>
    rw [foldWholeBox0_nil] at hfold
    exact foldPtBox0_sound hf hmono hu hv hvf hpf hfold
  | cons item rest ih =>
    have hitem := hwh item List.mem_cons_self
    have hrest : ∀ r ∈ rest, _ := fun r hr ↦ hwh r (List.mem_cons_of_mem item hr)
    rcases item with ⟨ar, br, cr, dr⟩
    rw [foldWholeBox0_cons] at hfold
    cases hmatch : (Nat.ble u ar && Nat.ble br v)
    · rw [hmatch] at hfold; dsimp only at hfold
      exact ih hrest hfold
    · rw [hmatch] at hfold; dsimp only at hfold
      simp only [Bool.and_eq_true, Nat.ble_eq] at hmatch
      have hm1 := hle hu hitem.1 hmatch.1
      have hm2 := hle hitem.2.1 hv hmatch.2
      have hsub_im : Set.Icc (coord cr) (coord dr) ⊆ f '' Set.Icc (coord u) (coord v) := by
        rw [← hitem.2.2.2.2.2.2]
        exact Set.image_mono (Set.Icc_subset_Icc hm1 hm2)
      have hcd := (hmono cr hitem.2.2.1 dr hitem.2.2.2.1 hitem.2.2.2.2.2.1).le
      exact foldWholeBox1_sound hf hmono hu hv hvf hpf hrest
        hitem.2.2.1 hitem.2.2.2.1
        ⟨_, hsub_im (Set.left_mem_Icc.mpr hcd), le_rfl⟩
        ⟨_, hsub_im (Set.right_mem_Icc.mpr hcd), le_rfl⟩ hfold

private lemma giBox_sound {k : ℕ} {a b c d : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {u v L R : ℕ} (hu : u ∈ active) (hv : v ∈ active)
    (hgi : giBox u v wholes pf vf = some (L, R)) :
    L ∈ active ∧ R ∈ active ∧ L ≤ R ∧
      Set.Icc (coord L) (coord R) ⊆ f '' Set.Icc (coord u) (coord v) :=
  foldWholeBox0_sound hf hinv.mono hu hv hinv.vf_sound hinv.pf_sound
    (fun r hr ↦ by
      rcases hinv.wholes_sound r hr with ⟨h1, h2, h3, h4, h5, h6, _, h8⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h8⟩)
    hgi

/-! ### 3. Cycle, overlap, fixed-point, and intermediate-value soundness -/

private lemma exists_fixedPt_of_iterate_cover {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k)
    {a b : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {u₀ v₀ : ℝ} (huv : u₀ ≤ v₀) (hsub : ∃ m : Fin k, a m ≤ u₀ ∧ v₀ ≤ b m)
    (hcov : Set.Icc u₀ v₀ ⊆ (f^[l]) '' Set.Icc u₀ v₀) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l', 1 ≤ l' ∧ l' ≤ k ∧ f^[l'] x₀ = x₀ := by
  obtain ⟨x₀, hx₀, hfix⟩ :=
    exists_fixedPt_of_Icc_subset_image huv (hf.iterate l).continuousOn hcov
  rcases hsub with ⟨m, ham, hbm⟩
  exact ⟨x₀, Set.mem_iUnion.mpr ⟨m, ham.trans hx₀.1, hx₀.2.trans hbm⟩, l, hl1, hlk, hfix⟩

private lemma cycleTail_zero (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) (u₀ v₀ cu cv : ℕ) :
    cycleTail wholes pf vf u₀ v₀ 0 cu cv = false :=
  rfl

private lemma cycleTail_succ (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) (u₀ v₀ rem cu cv : ℕ) :
    cycleTail wholes pf vf u₀ v₀ (rem + 1) cu cv =
      (match giBox cu cv wholes pf vf with
      | none => false
      | some (L, R) =>
        match Nat.ble L u₀ && Nat.ble v₀ R with
        | true => true
        | false =>
          match Nat.ble R L || (Nat.beq cu L && Nat.beq cv R) with
          | true => false
          | false => cycleTail wholes pf vf u₀ v₀ rem L R) :=
  rfl

private lemma cycleTail_sound {k : ℕ} {a b c d : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {u₀ v₀ : ℕ} (hu₀ : u₀ ∈ active) (hv₀ : v₀ ∈ active) (hu₀v₀ : u₀ ≤ v₀)
    (hsub₀ : ∃ m : Fin k, a m ≤ coord u₀ ∧ coord v₀ ≤ b m)
    {base : ℕ} (hbase1 : 1 ≤ base)
    {rem cu cv : ℕ} (hrem : base + rem ≤ k)
    (hcu : cu ∈ active) (hcv : cv ∈ active)
    (hreach : Set.Icc (coord cu) (coord cv) ⊆ (f^[base]) '' Set.Icc (coord u₀) (coord v₀))
    (hcyc : cycleTail wholes pf vf u₀ v₀ rem cu cv = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction rem generalizing base cu cv with
  | zero => rw [cycleTail_zero] at hcyc; simp at hcyc
  | succ rem ih =>
    rw [cycleTail_succ] at hcyc
    cases hgi : giBox cu cv wholes pf vf with
    | none => rw [hgi] at hcyc; simp at hcyc
    | some p =>
      rcases p with ⟨L, R⟩
      rw [hgi] at hcyc; dsimp only at hcyc
      obtain ⟨hL, hR, _, hsub_LR⟩ := giBox_sound hf hinv hcu hcv hgi
      have hreach_succ :
          Set.Icc (coord L) (coord R) ⊆ (f^[base + 1]) '' Set.Icc (coord u₀) (coord v₀) := by
        rw [Function.iterate_succ', Set.image_comp]
        exact hsub_LR.trans (Set.image_mono hreach)
      cases hhit : (Nat.ble L u₀ && Nat.ble v₀ R)
      · rw [hhit] at hcyc; dsimp only at hcyc
        cases hstop : (Nat.ble R L || (Nat.beq cu L && Nat.beq cv R))
        · rw [hstop] at hcyc; dsimp only at hcyc
          exact ih (by omega) (by omega) hL hR hreach_succ hcyc
        · rw [hstop] at hcyc; simp at hcyc
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hhit
        have hcov0 : Set.Icc (coord u₀) (coord v₀) ⊆ Set.Icc (coord L) (coord R) :=
          Set.Icc_subset_Icc (hinv.coord_le hL hu₀ hhit.1) (hinv.coord_le hv₀ hR hhit.2)
        exact exists_fixedPt_of_iterate_cover (by omega) (by omega) hf
          (hinv.coord_le hu₀ hv₀ hu₀v₀) hsub₀ (hcov0.trans hreach_succ)

private lemma coveredByTwo_def (u v L₁ R₁ L₂ R₂ : ℕ) :
    coveredByTwo u v L₁ R₁ L₂ R₂ =
      ((Nat.ble L₁ u && Nat.ble v R₁) ||
        (Nat.ble L₂ u && Nat.ble v R₂) ||
        (Nat.ble L₁ u && Nat.ble v R₂ && Nat.ble L₂ R₁) ||
        (Nat.ble L₂ u && Nat.ble v R₁ && Nat.ble L₁ R₂)) :=
  rfl

private lemma coveredByTwo_subset {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    {u v L₁ R₁ L₂ R₂ : ℕ}
    (hu : u ∈ active) (hv : v ∈ active)
    (hL₁ : L₁ ∈ active) (hR₁ : R₁ ∈ active)
    (hL₂ : L₂ ∈ active) (hR₂ : R₂ ∈ active)
    (hcov : coveredByTwo u v L₁ R₁ L₂ R₂ = true) :
    Set.Icc (coord u) (coord v) ⊆
      Set.Icc (coord L₁) (coord R₁) ∪ Set.Icc (coord L₂) (coord R₂) := by
  have hle : ∀ {x y : ℕ}, x ∈ active → y ∈ active → x ≤ y → coord x ≤ coord y := fun hx hy h ↦
    (eq_or_lt_of_le h).elim (fun e ↦ e ▸ le_rfl) (fun l ↦ (hmono _ hx _ hy l).le)
  rw [coveredByTwo_def] at hcov
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hcov
  intro x hx
  rcases hcov with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨(hle hL₁ hu h1).trans hx.1, hx.2.trans (hle hv hR₁ h2)⟩
  · exact Or.inr ⟨(hle hL₂ hu h1).trans hx.1, hx.2.trans (hle hv hR₂ h2)⟩
  · rcases le_total x (coord R₁) with hxR | hRx
    · exact Or.inl ⟨(hle hL₁ hu h1).trans hx.1, hxR⟩
    · exact Or.inr ⟨(hle hL₂ hR₁ h3).trans hRx, hx.2.trans (hle hv hR₂ h2)⟩
  · rcases le_total x (coord R₂) with hxR | hRx
    · exact Or.inr ⟨(hle hL₂ hu h1).trans hx.1, hxR⟩
    · exact Or.inl ⟨(hle hL₁ hR₂ h3).trans hRx, hx.2.trans (hle hv hR₁ h2)⟩

/-- Direct existence of a periodic point of period at most $2$ for any continuous two-interval
covering family $(J_0, J_1; g)$. -/
theorem exists_periodicPt_of_isIntervalCovering_two
    {J : Fin 2 → Set ℝ} {g : ℝ → ℝ} (hJ : IsIntervalCovering J g) :
    ∃ x₀ ∈ ⋃ j, J j, ∃ l, 1 ≤ l ∧ l ≤ 2 ∧ g^[l] x₀ = x₀ := by
  obtain hper | ⟨a, b, c, d, π, ori, hsub, hmoc⟩ :=
    exists_minimalOrderedCovering_or_periodicPt (by decide : 1 ≤ 2) hJ
      fun k' hk1 hk2 K' g' hK' ↦ by
        obtain rfl : k' = 1 := by omega
        exact exists_periodicPt_of_isIntervalCovering_one hK'
  · exact hper
  · rcases hmoc with ⟨hg, hab_lt, hab_sep, hno_sub, hc_lt, hd_le_c, hbdry, hdich, hreal⟩
    have hc0 : c 0 = a 0 := (hbdry (by decide)).1
    have hd1 : d 1 = b 1 := (hbdry (by decide)).2
    have hwin_interval : ∀ {m : Fin 2},
        (a m ≤ c (π m) ∧ d (π m) ≤ b m) ∨ (c (π m) ≤ a m ∧ b m ≤ d (π m)) →
        ∃ x₀ ∈ ⋃ j, J j, ∃ l, 1 ≤ l ∧ l ≤ 2 ∧ g^[l] x₀ = x₀ := fun {m} hcond ↦ by
      have him := (hreal m).1
      rcases hcond with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
      · have hmaps : Set.MapsTo g (Set.Icc (a m) (b m)) (Set.Icc (a m) (b m)) := by
          intro x hx
          have hfx : g x ∈ Set.Icc (c (π m)) (d (π m)) := him ▸ Set.mem_image_of_mem g hx
          exact ⟨hac.trans hfx.1, hfx.2.trans hdb⟩
        obtain ⟨x₀, hx₀, hfix⟩ :=
          exists_mem_Icc_isFixedPt_of_mapsTo hg.continuousOn (hab_lt m).le hmaps
        exact ⟨x₀, hsub (Set.mem_iUnion.mpr ⟨m, hx₀⟩), 1, le_rfl, by decide,
          by simpa [Function.IsFixedPt] using hfix⟩
      · have hcov : Set.Icc (a m) (b m) ⊆ g '' Set.Icc (a m) (b m) :=
          (Set.Icc_subset_Icc hca hbd).trans him.symm.subset
        obtain ⟨x₀, hx₀, hfix⟩ :=
          exists_fixedPt_of_Icc_subset_image (hab_lt m).le hg.continuousOn hcov
        exact ⟨x₀, hsub (Set.mem_iUnion.mpr ⟨m, hx₀⟩), 1, le_rfl, by decide, by simpa using hfix⟩
    have hperm_cases : π 0 = 0 ∨ (π 0 = 1 ∧ π 1 = 0) := by
      have h0 := (π 0).isLt; have h1 := (π 1).isLt
      have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
      rcases Nat.lt_or_ge (π 0).1 1 with hp0 | hp0
      · left; exact Fin.ext (by omega)
      · right; constructor <;> ext <;> omega
    let q0 : Fin (2 - 1) := 0
    have hq0_0 : (⟨q0.1, by omega⟩ : Fin 2) = 0 := rfl
    have hq0_1 : (⟨q0.1 + 1, by omega⟩ : Fin 2) = 1 := rfl
    have hm0_0 : ∀ h : 0 < 2, (⟨(0 : Fin 1).1, h⟩ : Fin 2) = 0 := fun _ ↦ rfl
    have hm0_1 : ∀ h : 1 < 2, (⟨(0 : Fin 1).1 + 1, h⟩ : Fin 2) = 1 := fun _ ↦ rfl
    have hfin2 : ∀ m : Fin 2, m = 0 ∨ m = 1 := fun m ↦ by
      rcases Nat.lt_or_ge m.1 1 with h | h
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext (by have := m.isLt; omega)
    rcases hperm_cases with hpi0 | ⟨hpi0, hpi1⟩
    · refine hwin_interval (m := 0) ?_
      rw [hpi0, hc0]
      rcases le_or_gt (d 0) (b 0) with hdb | hbd
      · exact Or.inl ⟨le_rfl, hdb⟩
      · exact Or.inr ⟨le_rfl, hbd.le⟩
    · rcases le_or_gt (c 1) (b 0) with hcb | hbc
      · have hdc0 : d 0 ≤ b 0 := by
          have h := hd_le_c q0; simp only [hq0_0, hq0_1] at h; exact h.trans hcb
        have hga_end := (hreal 0).2
        have hgd1 : g (b 1) ≤ b 0 := by
          have hmem : g (b 1) ∈ Set.Icc (c (π 1)) (d (π 1)) :=
            (hreal 1).1 ▸ Set.mem_image_of_mem g (Set.right_mem_Icc.mpr (hab_lt 1).le)
          rw [hpi1] at hmem; exact hmem.2.trans hdc0
        have hend0 : (g (a 0) = c 1 ∧ g (b 0) = b 1) ∨ (g (a 0) = b 1 ∧ g (b 0) = c 1) := by
          rw [hpi0, hd1] at hga_end
          cases hori : ori 0
          · simp only [hori, Bool.false_eq_true, ↓reduceIte] at hga_end; exact Or.inr hga_end
          · simp only [hori, ↓reduceIte] at hga_end; exact Or.inl hga_end
        have hac1 : a 0 < c 1 := by
          rcases hdich q0 with ⟨heq, ⟨m, hm1, _⟩⟩ | ⟨_, ⟨m, _, hc_eq⟩⟩
          · simp only [hq0_0, hq0_1] at heq hm1
            rcases hfin2 m with rfl | rfl
            · exact heq ▸ hm1
            · linarith [hab_sep (by decide : (0 : Fin 2) < 1), hcb, hm1]
          · have hm0 : m = 0 := Fin.ext (by have := m.isLt; omega)
            subst hm0; simp only [hq0_1, hm0_1] at hc_eq
            exact (hab_lt 0).trans ((hab_sep (by decide : (0 : Fin 2) < 1)).trans_eq hc_eq.symm)
        obtain ⟨x₀, hx₀, hfix | hfix⟩ := exists_periodicPt_le_two_of_right_overlap hac1 hcb
            ((hab_sep (by decide : (0 : Fin 2) < 1)).trans (hab_lt 1)) hg hend0 hgd1
        · exact ⟨x₀, hsub (Set.mem_iUnion.mpr ⟨0, hx₀⟩), 1, le_rfl, by decide, by simpa using hfix⟩
        · exact ⟨x₀, hsub (Set.mem_iUnion.mpr ⟨0, hx₀⟩), 2, by decide, le_rfl, hfix⟩
      · have hbd0 : b 0 ≤ d 0 := by
          rcases hdich q0 with ⟨heq, _⟩ | ⟨_, ⟨m, hd_eq, _⟩⟩
          · simp only [hq0_0, hq0_1] at heq; exact heq ▸ hbc.le
          · have hm0 : m = 0 := Fin.ext (by have := m.isLt; omega)
            subst hm0; simp only [hq0_0, hm0_0] at hd_eq; exact hd_eq.ge
        rcases eq_or_lt_of_le hbd0 with heqd | hlt_d
        · have hc1_a1 : c 1 = a 1 := by
            rcases hdich q0 with ⟨heq, ⟨m, hm1, hm2⟩⟩ | ⟨_, ⟨m, _, hc_eq⟩⟩
            · simp only [hq0_0, hq0_1] at heq hm1 hm2
              have hm' := heq.symm.trans heqd.symm
              rcases hfin2 m with rfl | rfl <;> linarith [hab_sep (by decide : (0 : Fin 2) < 1)]
            · have hm0 : m = 0 := Fin.ext (by have := m.isLt; omega)
              subst hm0; simp only [hq0_1, hm0_1] at hc_eq; exact hc_eq
          let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
          have hperm_cov : ∀ i : Fin 2,
              Set.Icc (a (σ i)) (b (σ i)) ⊆ g '' Set.Icc (a i) (b i) := fun i ↦ by
            rw [(hreal i).1]
            rcases hfin2 i with rfl | rfl
            · simp [hpi0, hc1_a1, hd1, σ]
            · simp [hpi1, hc0, ← heqd, σ]
          obtain ⟨x₀, hx₀, l, hl1, hl2, hper⟩ :=
            exists_periodicPt_of_perm_covering (by decide : 1 ≤ 2)
              hg (fun i ↦ isClosedInterval_Icc (hab_lt i).le) σ hperm_cov 0
          exact ⟨x₀, hsub (Set.mem_iUnion.mpr ⟨0, hx₀⟩), l, hl1, hl2, hper⟩
        · have hdc1 : d 0 = c 1 := by
            rcases hdich q0 with ⟨heq, _⟩ | ⟨_, ⟨_, hd_eq, _⟩⟩
            · simp only [hq0_0, hq0_1] at heq; exact heq
            · have h_m0 : ∀ m : Fin 1, m = 0 := fun m ↦ Fin.ext (by have := m.isLt; omega)
              rename_i m _
              have hm0 := h_m0 m; subst hm0; simp only [hq0_0, hm0_0] at hd_eq
              linarith [hlt_d, hd_eq]
          have hda1 : a 1 ≤ d 0 := by
            rcases hdich q0 with ⟨_, ⟨m, hm1, hm2⟩⟩ | ⟨_, ⟨m, hd_eq, _⟩⟩
            · simp only [hq0_0] at hm1 hm2
              rcases hfin2 m with rfl | rfl
              · linarith [hlt_d, hm2]
              · exact hm1.le
            · have hm0 : m = 0 := Fin.ext (by have := m.isLt; omega)
              subst hm0; simp only [hq0_0, hm0_0] at hd_eq; linarith [hlt_d, hd_eq]
          have hdb1 : d 0 < b 1 := by
            rcases hdich q0 with ⟨_, ⟨m, _, hm2⟩⟩ | ⟨_, ⟨m, hd_eq, _⟩⟩
            · simp only [hq0_0] at hm2
              rcases hfin2 m with rfl | rfl
              · linarith [hlt_d, hm2]
              · exact hm2
            · have hm0 : m = 0 := Fin.ext (by have := m.isLt; omega)
              subst hm0; simp only [hq0_0, hm0_0] at hd_eq; linarith [hlt_d, hd_eq]
          have hga0 : a 1 ≤ g (a 0) := by
            have hmem : g (a 0) ∈ Set.Icc (c (π 0)) (d (π 0)) :=
              (hreal 0).1 ▸ Set.mem_image_of_mem g (Set.left_mem_Icc.mpr (hab_lt 0).le)
            rw [hpi0, ← hdc1] at hmem; exact hda1.trans hmem.1
          have hend1 : (g (a 1) = a 0 ∧ g (b 1) = d 0) ∨ (g (a 1) = d 0 ∧ g (b 1) = a 0) := by
            have h := (hreal 1).2; rw [hpi1, hc0] at h
            cases hori : ori 1
            · simp only [hori, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
            · simp only [hori, ↓reduceIte] at h; exact Or.inl h
          obtain ⟨x₀, hx₀, hfix | hfix⟩ := exists_periodicPt_le_two_of_left_overlap
            ((hab_lt 0).trans (hab_sep (by decide : (0 : Fin 2) < 1))) hda1 hdb1 hg hend1 hga0
          · exact ⟨x₀, hsub (Set.mem_iUnion.mpr ⟨1, hx₀⟩), 1, le_rfl,
              by decide, by simpa using hfix⟩
          · exact ⟨x₀, hsub (Set.mem_iUnion.mpr ⟨1, hx₀⟩), 2, by decide, le_rfl, hfix⟩

private lemma exists_periodicPt_of_two_f2_covering {k : ℕ} (hk4 : 4 ≤ k)
    {a b : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {u₁ v₁ u₂ v₂ : ℝ} (huv₁ : u₁ ≤ v₁) (huv₂ : u₂ ≤ v₂)
    (hsub₁ : ∃ m : Fin k, a m ≤ u₁ ∧ v₁ ≤ b m)
    (hsub₂ : ∃ m : Fin k, a m ≤ u₂ ∧ v₂ ≤ b m)
    (hc1 : Set.Icc u₁ v₁ ⊆
      (f^[2]) '' Set.Icc u₁ v₁ ∪ (f^[2]) '' Set.Icc u₂ v₂)
    (hc2 : Set.Icc u₂ v₂ ⊆
      (f^[2]) '' Set.Icc u₁ v₁ ∪ (f^[2]) '' Set.Icc u₂ v₂) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  let K : Fin 2 → Set ℝ := ![Set.Icc u₁ v₁, Set.Icc u₂ v₂]
  have hK_cov : IsIntervalCovering K (f^[2]) := by
    refine isIntervalCovering_iff.mpr ⟨hf.iterate 2, ?_, ?_⟩
    · intro j; fin_cases j <;> [exact isClosedInterval_Icc huv₁; exact isClosedInterval_Icc huv₂]
    · intro y hy
      rw [Set.mem_iUnion] at hy
      have himU : (f^[2]) '' (⋃ j : Fin 2, K j) =
          (f^[2]) '' Set.Icc u₁ v₁ ∪ (f^[2]) '' Set.Icc u₂ v₂ := by
        ext z; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_union, Fin.exists_fin_two, K,
          Matrix.cons_val_zero, Matrix.cons_val_one, or_and_right, exists_or]
      rw [himU]
      rcases hy with ⟨j, hj⟩
      fin_cases j
      · exact hc1 hj
      · exact hc2 hj
  have hU_sub : (⋃ j : Fin 2, K j) ⊆ ⋃ m, Set.Icc (a m) (b m) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    fin_cases j
    · rcases hsub₁ with ⟨m, hm1, hm2⟩
      exact Set.mem_iUnion.mpr ⟨m, hm1.trans hj.1, hj.2.trans hm2⟩
    · rcases hsub₂ with ⟨m, hm1, hm2⟩
      exact Set.mem_iUnion.mpr ⟨m, hm1.trans hj.1, hj.2.trans hm2⟩
  exact exists_periodicPt_of_iterate_subcovering (by decide : 1 ≤ 2) (by omega) hU_sub
    (exists_periodicPt_of_isIntervalCovering_two hK_cov)

private lemma checkPairWith_nil (u₁ v₁ L₁ R₁ : ℕ) :
    checkPairWith u₁ v₁ L₁ R₁ [] = false :=
  rfl

private lemma checkPairWith_cons (u₁ v₁ L₁ R₁ u₂ v₂ L₂ R₂ : ℕ) (rest : List WholeRule) :
    checkPairWith u₁ v₁ L₁ R₁ (⟨u₂, v₂, L₂, R₂⟩ :: rest) =
      (match coveredByTwo u₁ v₁ L₁ R₁ L₂ R₂ && coveredByTwo u₂ v₂ L₁ R₁ L₂ R₂ with
      | true => true
      | false => checkPairWith u₁ v₁ L₁ R₁ rest) :=
  rfl

private lemma checkPairWith_sound {k : ℕ} (hk4 : 4 ≤ k)
    {a b c d : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {u₁ v₁ L₁ R₁ : ℕ} (hu₁ : u₁ ∈ active) (hv₁ : v₁ ∈ active) (huv₁ : u₁ ≤ v₁)
    (hsub₁ : ∃ m : Fin k, a m ≤ coord u₁ ∧ coord v₁ ≤ b m)
    (hL₁ : L₁ ∈ active) (hR₁ : R₁ ∈ active)
    (h2_1 : Set.Icc (coord L₁) (coord R₁) ⊆ (f^[2]) '' Set.Icc (coord u₁) (coord v₁))
    {boxes : List WholeRule}
    (hboxes : ∀ r ∈ boxes, r.a ∈ active ∧ r.b ∈ active ∧ r.c ∈ active ∧ r.d ∈ active ∧
      r.a ≤ r.b ∧ r.c ≤ r.d ∧
      (∃ m : Fin k, a m ≤ coord r.a ∧ coord r.b ≤ b m) ∧
      Set.Icc (coord r.c) (coord r.d) ⊆ (f^[2]) '' Set.Icc (coord r.a) (coord r.b))
    (hcheck : checkPairWith u₁ v₁ L₁ R₁ boxes = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction boxes with
  | nil => rw [checkPairWith_nil] at hcheck; simp at hcheck
  | cons item rest ih =>
    have hitem := hboxes item List.mem_cons_self
    have hrest : ∀ r ∈ rest, _ := fun r hr ↦ hboxes r (List.mem_cons_of_mem item hr)
    rcases item with ⟨u₂, v₂, L₂, R₂⟩
    rw [checkPairWith_cons] at hcheck
    cases hmatch : (coveredByTwo u₁ v₁ L₁ R₁ L₂ R₂ && coveredByTwo u₂ v₂ L₁ R₁ L₂ R₂)
    · rw [hmatch] at hcheck; dsimp only at hcheck; exact ih hrest hcheck
    · simp only [Bool.and_eq_true] at hmatch
      have hcov1 := (coveredByTwo_subset hinv.mono hu₁ hv₁ hL₁ hR₁
        hitem.2.2.1 hitem.2.2.2.1 hmatch.1).trans
        (Set.union_subset_union h2_1 hitem.2.2.2.2.2.2.2)
      have hcov2 := (coveredByTwo_subset hinv.mono hitem.1 hitem.2.1 hL₁ hR₁
        hitem.2.2.1 hitem.2.2.2.1 hmatch.2).trans
        (Set.union_subset_union h2_1 hitem.2.2.2.2.2.2.2)
      exact exists_periodicPt_of_two_f2_covering hk4 hf
        (hinv.coord_le hu₁ hv₁ huv₁) (hinv.coord_le hitem.1 hitem.2.1 hitem.2.2.2.2.1)
        hsub₁ hitem.2.2.2.2.2.2.1 hcov1 hcov2

private lemma checkWholeLoop_nil (kSub2 : ℕ) (usePair2 : Bool) (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) (boxes2 : List WholeRule) :
    checkWholeLoop kSub2 usePair2 wholes pf vf [] boxes2 = false :=
  rfl

private lemma checkWholeLoop_cons (kSub2 : ℕ) (usePair2 : Bool) (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (u₀ v₀ c₀ d₀ : ℕ) (rest boxes2 : List WholeRule) :
    checkWholeLoop kSub2 usePair2 wholes pf vf (⟨u₀, v₀, c₀, d₀⟩ :: rest) boxes2 =
      match Nat.ble c₀ u₀ && Nat.ble v₀ d₀ with
      | true => true
      | false =>
        match giBox c₀ d₀ wholes pf vf with
        | none => checkWholeLoop kSub2 usePair2 wholes pf vf rest boxes2
        | some (L, R) =>
          match Nat.ble L u₀ && Nat.ble v₀ R with
          | true => true
          | false =>
            match usePair2 with
            | true =>
              match checkPairWith u₀ v₀ L R boxes2 with
              | true => true
              | false =>
                match Nat.ble R L || (Nat.beq c₀ L && Nat.beq d₀ R) with
                | true =>
                  checkWholeLoop kSub2 usePair2 wholes pf vf rest (⟨u₀, v₀, L, R⟩ :: boxes2)
                | false =>
                  match cycleTail wholes pf vf u₀ v₀ kSub2 L R with
                  | true => true
                  | false =>
                    checkWholeLoop kSub2 usePair2 wholes pf vf rest (⟨u₀, v₀, L, R⟩ :: boxes2)
            | false =>
              match Nat.ble R L || (Nat.beq c₀ L && Nat.beq d₀ R) with
              | true => checkWholeLoop kSub2 usePair2 wholes pf vf rest boxes2
              | false =>
                match cycleTail wholes pf vf u₀ v₀ kSub2 L R with
                | true => true
                | false => checkWholeLoop kSub2 usePair2 wholes pf vf rest boxes2 :=
  rfl

/-- Soundness of `checkWholeLoop`: every checked 1-cycle, `f^[2]` 2-covering pair, or `≤ k`-cycle
certifies a periodic point of period at most `k`. -/
theorem checkWholeLoop_sound {k kSub2 : ℕ} (hk : 2 ≤ k) (hkSub2 : kSub2 = k - 2)
    (usePair2 : Bool) (hpair2 : usePair2 = true → 4 ≤ k)
    {a b c d : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {rem boxes2 : List WholeRule}
    (hrem : ∀ r ∈ rem, r ∈ wholes)
    (hboxes : ∀ r ∈ boxes2, r.a ∈ active ∧ r.b ∈ active ∧ r.c ∈ active ∧ r.d ∈ active ∧
      r.a ≤ r.b ∧ r.c ≤ r.d ∧
      (∃ m : Fin k, a m ≤ coord r.a ∧ coord r.b ≤ b m) ∧
      Set.Icc (coord r.c) (coord r.d) ⊆ (f^[2]) '' Set.Icc (coord r.a) (coord r.b))
    (hcheck : checkWholeLoop kSub2 usePair2 wholes pf vf rem boxes2 = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction rem generalizing boxes2 with
  | nil => rw [checkWholeLoop_nil] at hcheck; simp at hcheck
  | cons item rest ih =>
    have hitem := hinv.wholes_sound item (hrem item List.mem_cons_self)
    have hrest : ∀ r ∈ rest, r ∈ wholes := fun r hr ↦ hrem r (List.mem_cons_of_mem item hr)
    rcases item with ⟨u₀, v₀, c₀, d₀⟩
    rw [checkWholeLoop_cons] at hcheck
    cases h1 : (Nat.ble c₀ u₀ && Nat.ble v₀ d₀)
    · rw [h1] at hcheck; dsimp only at hcheck
      cases hgi : giBox c₀ d₀ wholes pf vf with
      | none => rw [hgi] at hcheck; dsimp only at hcheck; exact ih hrest hboxes hcheck
      | some p =>
        rcases p with ⟨L, R⟩
        rw [hgi] at hcheck; dsimp only at hcheck
        obtain ⟨hL, hR, hLR, hsub_LR⟩ :=
          giBox_sound hf hinv hitem.2.2.1 hitem.2.2.2.1 hgi
        have hreach2 : Set.Icc (coord L) (coord R) ⊆
            (f^[2]) '' Set.Icc (coord u₀) (coord v₀) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ', Set.image_comp,
            Function.iterate_one, hitem.2.2.2.2.2.2.2]
          exact hsub_LR
        cases h2 : (Nat.ble L u₀ && Nat.ble v₀ R)
        · rw [h2] at hcheck; dsimp only at hcheck
          cases usePair2
          · dsimp only at hcheck
            cases hstop : (Nat.ble R L || (Nat.beq c₀ L && Nat.beq d₀ R))
            · rw [hstop] at hcheck; dsimp only at hcheck
              cases hcyc : cycleTail wholes pf vf u₀ v₀ kSub2 L R
              · rw [hcyc] at hcheck; dsimp only at hcheck; exact ih hrest hboxes hcheck
              · exact cycleTail_sound hf hinv hitem.1 hitem.2.1 hitem.2.2.2.2.1.le
                  hitem.2.2.2.2.2.2.1 (by decide) (rem := kSub2) (by omega) hL hR hreach2 hcyc
            · rw [hstop] at hcheck; dsimp only at hcheck
              exact ih hrest hboxes hcheck
          · dsimp only at hcheck
            cases hpw : checkPairWith u₀ v₀ L R boxes2
            · rw [hpw] at hcheck; dsimp only at hcheck
              have hboxes' : ∀ r ∈ (⟨u₀, v₀, L, R⟩ :: boxes2), r.a ∈ active ∧ r.b ∈ active ∧
                  r.c ∈ active ∧ r.d ∈ active ∧ r.a ≤ r.b ∧ r.c ≤ r.d ∧
                  (∃ m : Fin k, a m ≤ coord r.a ∧ coord r.b ≤ b m) ∧
                  Set.Icc (coord r.c) (coord r.d) ⊆
                    (f^[2]) '' Set.Icc (coord r.a) (coord r.b) := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | hr'
                · exact ⟨hitem.1, hitem.2.1, hL, hR, hitem.2.2.2.2.1.le, hLR,
                    hitem.2.2.2.2.2.2.1, hreach2⟩
                · exact hboxes r hr'
              cases hstop : (Nat.ble R L || (Nat.beq c₀ L && Nat.beq d₀ R))
              · rw [hstop] at hcheck; dsimp only at hcheck
                cases hcyc : cycleTail wholes pf vf u₀ v₀ kSub2 L R
                · rw [hcyc] at hcheck; dsimp only at hcheck; exact ih hrest hboxes' hcheck
                · exact cycleTail_sound hf hinv hitem.1 hitem.2.1 hitem.2.2.2.2.1.le
                    hitem.2.2.2.2.2.2.1 (by decide) (rem := kSub2) (by omega)
                    hL hR hreach2 hcyc
              · rw [hstop] at hcheck; dsimp only at hcheck
                exact ih hrest hboxes' hcheck
            · exact checkPairWith_sound (hpair2 rfl) hf hinv hitem.1 hitem.2.1
                hitem.2.2.2.2.1.le hitem.2.2.2.2.2.2.1 hL hR hreach2 hboxes hpw
        · simp only [Bool.and_eq_true, Nat.ble_eq] at h2
          have hcov : Set.Icc (coord u₀) (coord v₀) ⊆ (f^[2]) '' Set.Icc (coord u₀) (coord v₀) :=
            (Set.Icc_subset_Icc (hinv.coord_le hL hitem.1 h2.1)
              (hinv.coord_le hitem.2.1 hR h2.2)).trans hreach2
          exact exists_fixedPt_of_iterate_cover (by decide) hk hf
            (hinv.coord_le hitem.1 hitem.2.1 hitem.2.2.2.2.1.le) hitem.2.2.2.2.2.2.1 hcov
    · simp only [Bool.and_eq_true, Nat.ble_eq] at h1
      have hcov : Set.Icc (coord u₀) (coord v₀) ⊆ (f^[1]) '' Set.Icc (coord u₀) (coord v₀) := by
        rw [Function.iterate_one, hitem.2.2.2.2.2.2.2]
        exact Set.Icc_subset_Icc (hinv.coord_le hitem.2.2.1 hitem.1 h1.1)
          (hinv.coord_le hitem.2.1 hitem.2.2.2.1 h1.2)
      exact exists_fixedPt_of_iterate_cover le_rfl (by omega) hf
        (hinv.coord_le hitem.1 hitem.2.1 hitem.2.2.2.2.1.le) hitem.2.2.2.2.2.2.1 hcov

private lemma checkPropLoop_nil (kSub1 : ℕ) (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) :
    checkPropLoop kSub1 wholes pf vf [] = false :=
  rfl

private lemma checkPropLoop_cons (kSub1 : ℕ) (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) (u₀ v₀ : ℕ) (rest : List (ℕ × ℕ)) :
    checkPropLoop kSub1 wholes pf vf ((u₀, v₀) :: rest) =
      match foldPtBox0 u₀ v₀ vf pf with
      | none => checkPropLoop kSub1 wholes pf vf rest
      | some (L, R) =>
        match Nat.ble L u₀ && Nat.ble v₀ R with
        | true => true
        | false =>
          match Nat.ble R L || (Nat.beq u₀ L && Nat.beq v₀ R) with
          | true => checkPropLoop kSub1 wholes pf vf rest
          | false =>
            match cycleTail wholes pf vf u₀ v₀ kSub1 L R with
            | true => true
            | false => checkPropLoop kSub1 wholes pf vf rest :=
  rfl

/-- Soundness of `checkPropLoop`: every certified proper candidate subinterval yields a periodic
point of period at most `k`. -/
theorem checkPropLoop_sound {k kSub1 : ℕ} (hk : 1 ≤ k) (hkSub1 : kSub1 = k - 1)
    {a b c d : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {subs : List (ℕ × ℕ)} (hsubs : ∀ s ∈ subs, s ∈ propSubs)
    (hcheck : checkPropLoop kSub1 wholes pf vf subs = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction subs with
  | nil => rw [checkPropLoop_nil] at hcheck; simp at hcheck
  | cons sub rest ih =>
    have hsub := hinv.prop_sound sub (hsubs sub List.mem_cons_self)
    have hrest : ∀ s ∈ rest, s ∈ propSubs := fun s hs ↦ hsubs s (List.mem_cons_of_mem sub hs)
    rcases sub with ⟨u₀, v₀⟩
    rw [checkPropLoop_cons] at hcheck
    cases hpt : foldPtBox0 u₀ v₀ vf pf with
    | none => rw [hpt] at hcheck; dsimp only at hcheck; exact ih hrest hcheck
    | some p =>
      rcases p with ⟨L, R⟩
      rw [hpt] at hcheck; dsimp only at hcheck
      obtain ⟨hL, hR, _, hsub_LR⟩ :=
        foldPtBox0_sound hf hinv.mono hsub.1 hsub.2.1 hinv.vf_sound hinv.pf_sound hpt
      have hreach1 : Set.Icc (coord L) (coord R) ⊆ (f^[1]) '' Set.Icc (coord u₀) (coord v₀) := by
        simpa only [Function.iterate_one] using hsub_LR
      cases h1 : (Nat.ble L u₀ && Nat.ble v₀ R)
      · rw [h1] at hcheck; dsimp only at hcheck
        cases hstop : (Nat.ble R L || (Nat.beq u₀ L && Nat.beq v₀ R))
        · rw [hstop] at hcheck; dsimp only at hcheck
          cases hcyc : cycleTail wholes pf vf u₀ v₀ kSub1 L R
          · rw [hcyc] at hcheck; dsimp only at hcheck; exact ih hrest hcheck
          · exact cycleTail_sound hf hinv hsub.1 hsub.2.1 hsub.2.2.1.le hsub.2.2.2
              le_rfl (rem := kSub1) (by omega) hL hR hreach1 hcyc
        · rw [hstop] at hcheck; dsimp only at hcheck
          exact ih hrest hcheck
      · simp only [Bool.and_eq_true, Nat.ble_eq] at h1
        have hcov : Set.Icc (coord u₀) (coord v₀) ⊆ (f^[1]) '' Set.Icc (coord u₀) (coord v₀) :=
          (Set.Icc_subset_Icc (hinv.coord_le hL hsub.1 h1.1)
            (hinv.coord_le hsub.2.1 hR h1.2)).trans hreach1
        exact exists_fixedPt_of_iterate_cover le_rfl hk hf
          (hinv.coord_le hsub.1 hsub.2.1 hsub.2.2.1.le) hsub.2.2.2 hcov

end Papers.arxiv_2205_07225
