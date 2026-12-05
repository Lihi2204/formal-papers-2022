module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Integer Interval Exchange Transformations: Definitions and Lemma 1

This module defines integer interval exchange transformations (Section 2) and partial integer
interval exchange transformations (Section 3) from David Eppstein, *"Reflections in an octagonal
mirror maze"* (`arXiv:2206.11413`), proves **Lemma 1** (`lem:unco-undom`, `main.tex:70-73`), and
establishes the weighted-band first-return composition theorem used by the fast iteration
algorithm.

## Main definitions

* `Papers.arxiv_2206_11413.Band`: an unweighted translated subinterval
  `[srcStart, srcStart + len) ↦ [tgtStart, tgtStart + len)`.
* `Papers.arxiv_2206_11413.PartialIET`: a partial integer interval exchange transformation on
  `[0, rangeLen)`.
* `Papers.arxiv_2206_11413.CompleteIET`: a bijective integer interval exchange transformation on
  `[0, rangeLen)`.
* `Papers.arxiv_2206_11413.WeightedBand`, `Papers.arxiv_2206_11413.IsValidWeightedIET`:
  weighted bands partitioning `[0, M)` bijectively.
* `Papers.arxiv_2206_11413.weightedAdvance`, `Papers.arxiv_2206_11413.IsFirstReturn`:
  budgeted iteration specification and first-return relation.

## Main results

* `Papers.arxiv_2206_11413.partialIET_reaches_outside_domain` (`lem:unco-undom`): every element
  of `[0, M)` outside the codomain of a partial IET reaches an element outside its domain in
  strictly fewer than `M` iterations.
* `Papers.arxiv_2206_11413.partialIET_exit_unique`: uniqueness of the exit point and step count.
* `Papers.arxiv_2206_11413.weightedAdvance_of_isFirstReturn`: master composition theorem for
  first-return reductions.
-/

public section

namespace Papers.arxiv_2206_11413

/-! ### Bands, Partial IETs, and Complete IETs -/

/-- A translated subinterval `[srcStart, srcStart + len) ↦ [tgtStart, tgtStart + len)` of a
partial or complete integer interval exchange transformation. -/
@[ext]
structure Band where
  /-- Left endpoint of the source subinterval. -/
  srcStart : ℕ
  /-- Left endpoint of the target subinterval. -/
  tgtStart : ℕ
  /-- Length of the subinterval. -/
  len : ℕ
  deriving DecidableEq, Repr

/-- Membership in the source subinterval `[b.srcStart, b.srcStart + b.len)`. -/
def Band.inSrc (b : Band) (x : ℕ) : Prop :=
  b.srcStart ≤ x ∧ x < b.srcStart + b.len

/-- Membership in the target subinterval `[b.tgtStart, b.tgtStart + b.len)`. -/
def Band.inTgt (b : Band) (y : ℕ) : Prop :=
  b.tgtStart ≤ y ∧ y < b.tgtStart + b.len

theorem Band.inSrc_iff (b : Band) (x : ℕ) :
    b.inSrc x ↔ b.srcStart ≤ x ∧ x < b.srcStart + b.len := Iff.rfl

theorem Band.inTgt_iff (b : Band) (y : ℕ) :
    b.inTgt y ↔ b.tgtStart ≤ y ∧ y < b.tgtStart + b.len := Iff.rfl

instance (b : Band) (x : ℕ) : Decidable (b.inSrc x) :=
  inferInstanceAs (Decidable (b.srcStart ≤ x ∧ x < b.srcStart + b.len))

instance (b : Band) (y : ℕ) : Decidable (b.inTgt y) :=
  inferInstanceAs (Decidable (b.tgtStart ≤ y ∧ y < b.tgtStart + b.len))

/-- Apply the translation of band `b` to `x`. -/
@[expose] def Band.apply (b : Band) (x : ℕ) : ℕ :=
  x - b.srcStart + b.tgtStart

/-- Apply the inverse translation of band `b` to `y`. -/
@[expose] def Band.invApply (b : Band) (y : ℕ) : ℕ :=
  y - b.tgtStart + b.srcStart

theorem Band.apply_eq (b : Band) (x : ℕ) : b.apply x = x - b.srcStart + b.tgtStart := by
  simp [Band.apply]

theorem Band.invApply_eq (b : Band) (y : ℕ) : b.invApply y = y - b.tgtStart + b.srcStart := by
  simp [Band.invApply]

theorem Band.inTgt_apply {b : Band} {x : ℕ} (hx : b.inSrc x) : b.inTgt (b.apply x) := by
  unfold Band.inSrc Band.inTgt Band.apply at *
  omega

theorem Band.inSrc_invApply {b : Band} {y : ℕ} (hy : b.inTgt y) : b.inSrc (b.invApply y) := by
  unfold Band.inSrc Band.inTgt Band.invApply at *
  omega

theorem Band.invApply_apply {b : Band} {x : ℕ} (hx : b.inSrc x) :
    b.invApply (b.apply x) = x := by
  unfold Band.inSrc Band.apply Band.invApply at *
  omega

theorem Band.apply_invApply {b : Band} {y : ℕ} (hy : b.inTgt y) :
    b.apply (b.invApply y) = y := by
  unfold Band.inTgt Band.apply Band.invApply at *
  omega

/-- A partial integer interval exchange transformation on `[0, rangeLen)`, defined by a finite
system of pairwise disjoint source subintervals mapped by translations onto pairwise disjoint
target subintervals inside `[0, rangeLen)`. -/
@[ext]
structure PartialIET where
  /-- Length `M` of the ambient range `[0, M - 1]`. -/
  rangeLen : ℕ
  /-- System of translated subintervals. -/
  bands : List Band
  /-- Each subinterval has positive length. -/
  len_pos : ∀ b ∈ bands, 0 < b.len
  /-- Each source subinterval lies within `[0, rangeLen)`. -/
  src_le : ∀ b ∈ bands, b.srcStart + b.len ≤ rangeLen
  /-- Each target subinterval lies within `[0, rangeLen)`. -/
  tgt_le : ∀ b ∈ bands, b.tgtStart + b.len ≤ rangeLen
  /-- Source subintervals are pairwise disjoint. -/
  src_disjoint : ∀ (i j : Fin bands.length), i ≠ j →
    ∀ x, ¬ (bands[i].inSrc x ∧ bands[j].inSrc x)
  /-- Target subintervals are pairwise disjoint. -/
  tgt_disjoint : ∀ (i j : Fin bands.length), i ≠ j →
    ∀ y, ¬ (bands[i].inTgt y ∧ bands[j].inTgt y)

/-- Evaluate a list of bands on an integer `x`, returning `some (b.apply x)` for the first
matching band or `none` if `x` is outside all source subintervals. -/
def evalBands : List Band → ℕ → Option ℕ
  | [], _ => none
  | b :: bs, x => if b.inSrc x then some (b.apply x) else evalBands bs x

/-- Evaluate the inverse of a list of bands on `y`. -/
def invEvalBands : List Band → ℕ → Option ℕ
  | [], _ => none
  | b :: bs, y => if b.inTgt y then some (b.invApply y) else invEvalBands bs y

/-- Evaluate a partial IET `f` at `x`. -/
def PartialIET.eval (f : PartialIET) (x : ℕ) : Option ℕ :=
  evalBands f.bands x

/-- Evaluate the partial inverse of `f` at `y`. -/
def PartialIET.invEval (f : PartialIET) (y : ℕ) : Option ℕ :=
  invEvalBands f.bands y

/-- Whether `x` belongs to the domain of `f` (the union of its source subintervals). -/
def PartialIET.inDomain (f : PartialIET) (x : ℕ) : Prop :=
  ∃ b ∈ f.bands, b.inSrc x

/-- Whether `y` belongs to the codomain of `f` (the union of its target subintervals). -/
def PartialIET.inCodomain (f : PartialIET) (y : ℕ) : Prop :=
  ∃ b ∈ f.bands, b.inTgt y

theorem PartialIET.inDomain_iff (f : PartialIET) (x : ℕ) :
    f.inDomain x ↔ ∃ b ∈ f.bands, b.inSrc x := Iff.rfl

theorem PartialIET.inCodomain_iff (f : PartialIET) (y : ℕ) :
    f.inCodomain y ↔ ∃ b ∈ f.bands, b.inTgt y := Iff.rfl

instance (f : PartialIET) (x : ℕ) : Decidable (f.inDomain x) :=
  inferInstanceAs (Decidable (∃ b ∈ f.bands, b.inSrc x))

instance (f : PartialIET) (y : ℕ) : Decidable (f.inCodomain y) :=
  inferInstanceAs (Decidable (∃ b ∈ f.bands, b.inTgt y))

private theorem evalBands_eq_some_iff_of_disjoint {bs : List Band}
    (hdisj : ∀ (i j : Fin bs.length), i ≠ j → ∀ x, ¬ (bs[i].inSrc x ∧ bs[j].inSrc x))
    {x y : ℕ} :
    evalBands bs x = some y ↔ ∃ b ∈ bs, b.inSrc x ∧ b.apply x = y := by
  induction bs with
  | nil => simp [evalBands]
  | cons b bs ih =>
    simp only [evalBands]
    by_cases hx : b.inSrc x
    · simp only [hx, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; exact ⟨b, List.mem_cons_self, hx, h⟩
      · rintro ⟨b', hb', hbx', hby'⟩
        rcases List.mem_cons.mp hb' with rfl | hb'mem
        · exact hby'
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb'mem
          exact absurd ⟨hx, hbx'⟩ (hdisj ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp) x)
    · simp only [hx, ↓reduceIte]
      have hdisj' : ∀ (i j : Fin bs.length), i ≠ j → ∀ z, ¬ (bs[i].inSrc z ∧ bs[j].inSrc z) :=
        fun i j hij z => hdisj i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) z
      rw [ih hdisj']
      constructor
      · rintro ⟨b', hb', h1, h2⟩; exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩
      · rintro ⟨b', hb', h1, h2⟩
        rcases List.mem_cons.mp hb' with rfl | hb'mem
        · exact (hx h1).elim
        · exact ⟨b', hb'mem, h1, h2⟩

private theorem invEvalBands_eq_some_iff_of_disjoint {bs : List Band}
    (hdisj : ∀ (i j : Fin bs.length), i ≠ j → ∀ y, ¬ (bs[i].inTgt y ∧ bs[j].inTgt y))
    {y x : ℕ} :
    invEvalBands bs y = some x ↔ ∃ b ∈ bs, b.inTgt y ∧ b.invApply y = x := by
  induction bs with
  | nil => simp [invEvalBands]
  | cons b bs ih =>
    simp only [invEvalBands]
    by_cases hy : b.inTgt y
    · simp only [hy, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; exact ⟨b, List.mem_cons_self, hy, h⟩
      · rintro ⟨b', hb', hby', hbx'⟩
        rcases List.mem_cons.mp hb' with rfl | hb'mem
        · exact hbx'
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb'mem
          exact absurd ⟨hy, hby'⟩ (hdisj ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp) y)
    · simp only [hy, ↓reduceIte]
      have hdisj' : ∀ (i j : Fin bs.length), i ≠ j → ∀ z, ¬ (bs[i].inTgt z ∧ bs[j].inTgt z) :=
        fun i j hij z => hdisj i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) z
      rw [ih hdisj']
      constructor
      · rintro ⟨b', hb', h1, h2⟩; exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩
      · rintro ⟨b', hb', h1, h2⟩
        rcases List.mem_cons.mp hb' with rfl | hb'mem
        · exact (hy h1).elim
        · exact ⟨b', hb'mem, h1, h2⟩

/-- Characterization of `f.eval x = some y`. -/
theorem PartialIET.eval_eq_some_iff (f : PartialIET) {x y : ℕ} :
    f.eval x = some y ↔ ∃ b ∈ f.bands, b.inSrc x ∧ b.apply x = y :=
  evalBands_eq_some_iff_of_disjoint f.src_disjoint

/-- Characterization of `f.invEval y = some x`. -/
theorem PartialIET.invEval_eq_some_iff (f : PartialIET) {y x : ℕ} :
    f.invEval y = some x ↔ ∃ b ∈ f.bands, b.inTgt y ∧ b.invApply y = x :=
  invEvalBands_eq_some_iff_of_disjoint f.tgt_disjoint

/-- `f.eval x` is `some` iff `x` lies in the domain of `f`. -/
theorem PartialIET.isSome_eval_iff (f : PartialIET) (x : ℕ) :
    (f.eval x).isSome ↔ f.inDomain x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨b, hb, hx, _⟩ := f.eval_eq_some_iff.mp hy
    exact ⟨b, hb, hx⟩
  · rintro ⟨b, hb, hx⟩
    rw [Option.isSome_iff_exists]
    exact ⟨b.apply x, f.eval_eq_some_iff.mpr ⟨b, hb, hx, rfl⟩⟩

/-- `f.eval x = none` iff `x` does not lie in the domain of `f`. -/
theorem PartialIET.eval_eq_none_iff (f : PartialIET) (x : ℕ) :
    f.eval x = none ↔ ¬ f.inDomain x := by
  rw [← Option.not_isSome_iff_eq_none, f.isSome_eval_iff]

/-- If `f.eval x = some y`, then `y < f.rangeLen` and `y` belongs to the codomain of `f`. -/
theorem PartialIET.eval_mem_codomain (f : PartialIET) {x y : ℕ} (h : f.eval x = some y) :
    y < f.rangeLen ∧ f.inCodomain y := by
  obtain ⟨b, hb, hx, rfl⟩ := f.eval_eq_some_iff.mp h
  have hy := b.inTgt_apply hx
  exact ⟨lt_of_lt_of_le hy.2 (f.tgt_le b hb), b, hb, hy⟩

/-- Every partial IET is injective on its domain. -/
theorem PartialIET.eval_injective (f : PartialIET) {x₁ x₂ y : ℕ}
    (h₁ : f.eval x₁ = some y) (h₂ : f.eval x₂ = some y) : x₁ = x₂ := by
  obtain ⟨b₁, hb₁, hx₁, rfl⟩ := f.eval_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, hx₂, heq⟩ := f.eval_eq_some_iff.mp h₂
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hb₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hb₂
  have hy₁ := f.bands[i₁].inTgt_apply hx₁
  have hy₂ : f.bands[i₂].inTgt (f.bands[i₁].apply x₁) := heq ▸ f.bands[i₂].inTgt_apply hx₂
  have hi : (⟨i₁, hi₁⟩ : Fin f.bands.length) = ⟨i₂, hi₂⟩ := by
    by_contra hne
    exact f.tgt_disjoint ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hne _ ⟨hy₁, hy₂⟩
  have hidx : i₁ = i₂ := congrArg Fin.val hi
  subst hidx
  have hinv := congrArg f.bands[i₁].invApply heq
  rw [f.bands[i₁].invApply_apply hx₂, f.bands[i₁].invApply_apply hx₁] at hinv
  exact hinv.symm

/-- `f.eval x = some y` iff `f.invEval y = some x`. -/
theorem PartialIET.eval_eq_some_iff_invEval (f : PartialIET) {x y : ℕ} :
    f.eval x = some y ↔ f.invEval y = some x := by
  rw [f.eval_eq_some_iff, f.invEval_eq_some_iff]
  constructor
  · rintro ⟨b, hb, hx, rfl⟩
    exact ⟨b, hb, b.inTgt_apply hx, b.invApply_apply hx⟩
  · rintro ⟨b, hb, hy, rfl⟩
    exact ⟨b, hb, b.inSrc_invApply hy, b.apply_invApply hy⟩

/-! ### Lemma 1 (`lem:unco-undom`): Iterating from Outside the Codomain -/

/-- The `t`-step partial orbit relation `f.ReachesIn t x y`: applying `f` exactly `t` times
starting at `x` succeeds at every step and ends at `y`. -/
inductive PartialIET.ReachesIn (f : PartialIET) : ℕ → ℕ → ℕ → Prop
  | zero (x : ℕ) : f.ReachesIn 0 x x
  | succ {t x z y : ℕ} : f.eval x = some z → f.ReachesIn t z y → f.ReachesIn (t + 1) x y

/-- Determinism of `PartialIET.ReachesIn`. -/
theorem PartialIET.ReachesIn.unique {f : PartialIET} {t x y₁ y₂ : ℕ}
    (h₁ : f.ReachesIn t x y₁) (h₂ : f.ReachesIn t x y₂) : y₁ = y₂ := by
  induction h₁ generalizing y₂ with
  | zero _ =>
    cases h₂
    rfl
  | succ hev _ ih =>
    cases h₂ with
    | succ hev' hrest' =>
      rw [hev] at hev'
      injection hev' with hz
      subst hz
      exact ih hrest'

/-- Transitivity of `PartialIET.ReachesIn`. -/
theorem PartialIET.ReachesIn.trans {f : PartialIET} {t₁ t₂ x y z : ℕ}
    (h₁ : f.ReachesIn t₁ x y) (h₂ : f.ReachesIn t₂ y z) :
    f.ReachesIn (t₁ + t₂) x z := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hev _ ih =>
    rw [Nat.succ_add]
    exact .succ hev (ih h₂)

/-- Every vertex reached after `t ≥ 1` steps belongs to the codomain and `< f.rangeLen`. -/
theorem PartialIET.ReachesIn.mem_codomain_of_pos {f : PartialIET} {t x y : ℕ}
    (ht : 0 < t) (h : f.ReachesIn t x y) : y < f.rangeLen ∧ f.inCodomain y := by
  induction h with
  | zero _ => omega
  | @succ t' _ _ _ hev hrest ih =>
    cases t' with
    | zero =>
      cases hrest
      exact f.eval_mem_codomain hev
    | succ k =>
      exact ih (Nat.succ_pos k)

/-- If `x < f.rangeLen` and `f.ReachesIn t x y`, then `y < f.rangeLen`. -/
theorem PartialIET.ReachesIn.lt_rangeLen {f : PartialIET} {t x y : ℕ}
    (hx : x < f.rangeLen) (h : f.ReachesIn t x y) : y < f.rangeLen := by
  cases t with
  | zero => cases h; exact hx
  | succ k => exact (h.mem_codomain_of_pos (Nat.succ_pos k)).1

/-- Iterated partial evaluation as a computable `Option ℕ` function. -/
def PartialIET.evalIter (f : PartialIET) : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | t + 1, x => match f.eval x with
    | none => none
    | some z => f.evalIter t z

theorem PartialIET.evalIter_eq_some_iff (f : PartialIET) (t x y : ℕ) :
    f.evalIter t x = some y ↔ f.ReachesIn t x y := by
  induction t generalizing x with
  | zero =>
    simp only [PartialIET.evalIter, Option.some.injEq]
    constructor
    · rintro rfl; exact .zero x
    · intro h; cases h; rfl
  | succ k ih =>
    simp only [PartialIET.evalIter]
    cases hev : f.eval x with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with
      | succ h' _ => rw [hev] at h'; cases h'
    | some z =>
      rw [ih z]
      constructor
      · intro h; exact .succ hev h
      · intro h; cases h with
        | succ h' hrest =>
          rw [hev] at h'
          injection h' with hz
          subst hz
          exact hrest

private theorem PartialIET.reachesIn_split_last {f : PartialIET} {r a c : ℕ}
    (h : f.ReachesIn (r + 1) a c) :
    ∃ w, f.ReachesIn r a w ∧ f.eval w = some c := by
  induction r generalizing a with
  | zero =>
    cases h with
    | succ he h0 => cases h0; exact ⟨a, .zero a, he⟩
  | succ r' ih =>
    cases h with
    | succ he hrest =>
      obtain ⟨w, hw1, hw2⟩ := ih hrest
      exact ⟨w, .succ he hw1, hw2⟩

/-- Starting from `x ∉ codom(f)`, points reached at strictly different times `m < n` are
distinct. -/
theorem PartialIET.reachesIn_ne_of_lt {f : PartialIET} {x : ℕ}
    (hx : ¬ f.inCodomain x) {m n u v : ℕ} (hmn : m < n)
    (hm : f.ReachesIn m x u) (hn : f.ReachesIn n x v) : u ≠ v := by
  induction m generalizing n u v with
  | zero =>
    cases hm
    intro hEq
    exact hx (hEq ▸ (hn.mem_codomain_of_pos hmn).2)
  | succ m' ih =>
    intro hEq
    obtain ⟨w₁, hw₁, hew₁⟩ := f.reachesIn_split_last hm
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨w₂, hw₂, hew₂⟩ := f.reachesIn_split_last hn
    have hw : w₁ = w₂ := f.eval_injective hew₁ (hEq ▸ hew₂)
    exact ih (by omega) hw₁ hw₂ hw

private theorem PartialIET.reachesIn_prefix {f : PartialIET} {a b x z : ℕ}
    (h : f.ReachesIn (a + b) x z) : ∃ u, f.ReachesIn a x u := by
  induction a generalizing x with
  | zero => exact ⟨x, .zero x⟩
  | succ a' ih =>
    rw [Nat.succ_add] at h
    cases h with
    | succ hev hrest =>
      obtain ⟨u, hu⟩ := ih hrest
      exact ⟨u, .succ hev hu⟩

/-- **Lemma 1** (`lem:unco-undom`, `main.tex:70-73`):
If a partial integer interval exchange transformation `f` on `[0, M)` is repeatedly applied to an
input `x < M` that does not belong to the codomain of `f`, it reaches a value `y < M` outside the
domain of `f` in `t < M` iterations. -/
theorem partialIET_reaches_outside_domain (f : PartialIET) {x : ℕ}
    (hx_lt : x < f.rangeLen) (hx_ncod : ¬ f.inCodomain x) :
    ∃ t y, t < f.rangeLen ∧ y < f.rangeLen ∧ f.ReachesIn t x y ∧ ¬ f.inDomain y := by
  have hnone : f.evalIter f.rangeLen x = none := by
    by_contra hne
    obtain ⟨yM, hyM⟩ := Option.ne_none_iff_exists'.mp hne
    have hRM : f.ReachesIn f.rangeLen x yM := (f.evalIter_eq_some_iff f.rangeLen x yM).mp hyM
    have hprefix : ∀ k ≤ f.rangeLen, ∃ u, f.ReachesIn k x u := by
      intro k hk
      have hRM' : f.ReachesIn (k + (f.rangeLen - k)) x yM := by rwa [Nat.add_sub_of_le hk]
      exact f.reachesIn_prefix hRM'
    let g : Fin (f.rangeLen + 1) → Fin f.rangeLen := fun k =>
      ⟨(hprefix k.1 (Nat.le_of_lt_succ k.2)).choose,
        (hprefix k.1 (Nat.le_of_lt_succ k.2)).choose_spec.lt_rangeLen hx_lt⟩
    obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    have hval : (g i).1 = (g j).1 := congrArg Fin.val hge
    have hi_spec := (hprefix i.1 (Nat.le_of_lt_succ i.2)).choose_spec
    have hj_spec := (hprefix j.1 (Nat.le_of_lt_succ j.2)).choose_spec
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact f.reachesIn_ne_of_lt hx_ncod hlt hi_spec hj_spec hval
    · exact f.reachesIn_ne_of_lt hx_ncod hgt hj_spec hi_spec hval.symm
  have haux : ∀ n z, f.evalIter n z = none →
      ∃ t < n, ∃ y, f.ReachesIn t z y ∧ f.eval y = none := by
    intro n
    induction n with
    | zero => intro z h; simp [PartialIET.evalIter] at h
    | succ k ih =>
      intro z h
      simp only [PartialIET.evalIter] at h
      cases hev : f.eval z with
      | none => exact ⟨0, Nat.succ_pos k, z, .zero z, hev⟩
      | some w =>
        rw [hev] at h
        obtain ⟨t, htk, y, hty, hynone⟩ := ih w h
        exact ⟨t + 1, Nat.succ_lt_succ htk, y, .succ hev hty, hynone⟩
  obtain ⟨t, ht, y, hxy, hynone⟩ := haux f.rangeLen x hnone
  exact ⟨t, y, ht, hxy.lt_rangeLen hx_lt, hxy, (f.eval_eq_none_iff y).mp hynone⟩

/-- Uniqueness of the exit pair `(t, y)` in Lemma 1 (`lem:unco-undom`). -/
theorem partialIET_exit_unique (f : PartialIET) {x t₁ t₂ y₁ y₂ : ℕ}
    (h₁ : f.ReachesIn t₁ x y₁) (hn₁ : ¬ f.inDomain y₁)
    (h₂ : f.ReachesIn t₂ x y₂) (hn₂ : ¬ f.inDomain y₂) :
    t₁ = t₂ ∧ y₁ = y₂ := by
  have hstep : ∀ {k z w}, f.ReachesIn k z w → ∀ r < k, ∃ p, f.ReachesIn r z p ∧ f.inDomain p := by
    intro k z w hk
    induction hk with
    | zero _ => intro r hr; omega
    | @succ k' z' _ _ hev _ ih =>
      intro r hr
      cases r with
      | zero => exact ⟨z', .zero z', (f.isSome_eval_iff z').mp (by simp [hev])⟩
      | succ r' =>
        obtain ⟨p, hp, hdom⟩ := ih r' (by omega)
        exact ⟨p, .succ hev hp, hdom⟩
  have hstop : ∀ {a b u v}, f.ReachesIn a x u → ¬ f.inDomain u →
      f.ReachesIn b x v → a ≤ b → a = b := by
    intro a b u v ha hnu hb hab
    by_contra hne
    obtain ⟨p, hp, hdom⟩ := hstep hb a (lt_of_le_of_ne hab hne)
    exact hnu (ha.unique hp ▸ hdom)
  have ht : t₁ = t₂ := by
    rcases le_total t₁ t₂ with hle | hle
    · exact hstop h₁ hn₁ h₂ hle
    · exact (hstop h₂ hn₂ h₁ hle).symm
  subst ht
  exact ⟨rfl, h₁.unique h₂⟩

/-! ### Complete Integer Interval Exchange Transformations -/

/-- A complete (bijective) integer interval exchange transformation on `[0, rangeLen)`. -/
@[ext]
structure CompleteIET extends PartialIET where
  /-- Source subintervals cover `[0, rangeLen)`. -/
  src_cover : ∀ x < rangeLen, ∃ b ∈ bands, b.inSrc x
  /-- Target subintervals cover `[0, rangeLen)`. -/
  tgt_cover : ∀ y < rangeLen, ∃ b ∈ bands, b.inTgt y

/-- Total evaluation function of a complete IET (maps `x ∉ [0, M)` to `x`). -/
def CompleteIET.evalTotal (μ : CompleteIET) (x : ℕ) : ℕ :=
  (μ.toPartialIET.eval x).getD x

theorem CompleteIET.eval_eq_some_evalTotal (μ : CompleteIET) {x : ℕ} (hx : x < μ.rangeLen) :
    μ.toPartialIET.eval x = some (μ.evalTotal x) := by
  obtain ⟨b, hb, hbx⟩ := μ.src_cover x hx
  have hev : μ.toPartialIET.eval x = some (b.apply x) :=
    μ.toPartialIET.eval_eq_some_iff.mpr ⟨b, hb, hbx, rfl⟩
  simp [CompleteIET.evalTotal, hev]

theorem CompleteIET.evalTotal_lt (μ : CompleteIET) {x : ℕ} (hx : x < μ.rangeLen) :
    μ.evalTotal x < μ.rangeLen :=
  (μ.toPartialIET.eval_mem_codomain (μ.eval_eq_some_evalTotal hx)).1

theorem CompleteIET.evalTotal_eq_of_mem (μ : CompleteIET) {b : Band} (hb : b ∈ μ.bands)
    {x : ℕ} (hx : b.inSrc x) : μ.evalTotal x = b.apply x := by
  have hev : μ.toPartialIET.eval x = some (b.apply x) :=
    μ.toPartialIET.eval_eq_some_iff.mpr ⟨b, hb, hx, rfl⟩
  simp [CompleteIET.evalTotal, hev]

/-! ### Weighted Bands and First-Return Specification -/

/-- A weighted band `[srcStart, srcStart + len) ↦ [tgtStart, tgtStart + len)` representing a
return trajectory of `weight` original steps. -/
@[ext]
structure WeightedBand where
  /-- Left endpoint of the source subinterval. -/
  srcStart : ℕ
  /-- Left endpoint of the target subinterval. -/
  tgtStart : ℕ
  /-- Length of the subinterval. -/
  len : ℕ
  /-- Number of original IET steps represented by crossing this band. -/
  weight : ℕ
  deriving DecidableEq, Repr

/-- Membership in the source subinterval of a weighted band. -/
def WeightedBand.inSrc (b : WeightedBand) (x : ℕ) : Prop :=
  b.srcStart ≤ x ∧ x < b.srcStart + b.len

/-- Membership in the target subinterval of a weighted band. -/
def WeightedBand.inTgt (b : WeightedBand) (y : ℕ) : Prop :=
  b.tgtStart ≤ y ∧ y < b.tgtStart + b.len

theorem WeightedBand.inSrc_iff (b : WeightedBand) (x : ℕ) :
    b.inSrc x ↔ b.srcStart ≤ x ∧ x < b.srcStart + b.len := Iff.rfl

theorem WeightedBand.inTgt_iff (b : WeightedBand) (y : ℕ) :
    b.inTgt y ↔ b.tgtStart ≤ y ∧ y < b.tgtStart + b.len := Iff.rfl

instance (b : WeightedBand) (x : ℕ) : Decidable (b.inSrc x) :=
  inferInstanceAs (Decidable (b.srcStart ≤ x ∧ x < b.srcStart + b.len))

instance (b : WeightedBand) (y : ℕ) : Decidable (b.inTgt y) :=
  inferInstanceAs (Decidable (b.tgtStart ≤ y ∧ y < b.tgtStart + b.len))

/-- Convert an unweighted `Band` to a unit-weight `WeightedBand`. -/
@[expose] def Band.toWeighted (b : Band) : WeightedBand :=
  ⟨b.srcStart, b.tgtStart, b.len, 1⟩

@[simp]
theorem Band.toWeighted_srcStart (b : Band) : b.toWeighted.srcStart = b.srcStart := by
  simp [Band.toWeighted]

@[simp]
theorem Band.toWeighted_tgtStart (b : Band) : b.toWeighted.tgtStart = b.tgtStart := by
  simp [Band.toWeighted]

@[simp]
theorem Band.toWeighted_len (b : Band) : b.toWeighted.len = b.len := by
  simp [Band.toWeighted]

@[simp]
theorem Band.toWeighted_weight (b : Band) : b.toWeighted.weight = 1 := by
  simp [Band.toWeighted]

theorem Band.toWeighted_mk (b : Band) :
    b.toWeighted = ⟨b.srcStart, b.tgtStart, b.len, 1⟩ := rfl

/-- Validity invariant for a system of weighted bands partitioning `[0, M)` bijectively. -/
structure IsValidWeightedIET (M : ℕ) (bands : List WeightedBand) : Prop where
  /-- Every band has positive length. -/
  len_pos : ∀ b ∈ bands, 0 < b.len
  /-- Every band has positive step weight. -/
  weight_pos : ∀ b ∈ bands, 0 < b.weight
  /-- Every source subinterval lies in `[0, M)`. -/
  src_le : ∀ b ∈ bands, b.srcStart + b.len ≤ M
  /-- Every target subinterval lies in `[0, M)`. -/
  tgt_le : ∀ b ∈ bands, b.tgtStart + b.len ≤ M
  /-- Source subintervals form a partition of `[0, M)`. -/
  src_part : ∀ x < M, ∃! i : Fin bands.length, bands[i].inSrc x
  /-- Target subintervals form a partition of `[0, M)`. -/
  tgt_part : ∀ y < M, ∃! i : Fin bands.length, bands[i].inTgt y

/-- One weighted step of `bands` at `x`: returns `(nextPos, stepWeight)`. -/
@[expose] def weightedStep : List WeightedBand → ℕ → ℕ × ℕ
  | [], x => (x, 1)
  | b :: bs, x =>
    if b.srcStart ≤ x ∧ x < b.srcStart + b.len then (x - b.srcStart + b.tgtStart, b.weight)
    else weightedStep bs x

theorem weightedStep_nil (x : ℕ) : weightedStep [] x = (x, 1) := rfl

theorem weightedStep_cons (b : WeightedBand) (bs : List WeightedBand) (x : ℕ) :
    weightedStep (b :: bs) x =
      if b.srcStart ≤ x ∧ x < b.srcStart + b.len then (x - b.srcStart + b.tgtStart, b.weight)
      else weightedStep bs x := rfl

/-- Fuel-indexed weighted advance: repeatedly apply `weightedStep` while `budget ≥ weight`. -/
def weightedAdvanceAux (bands : List WeightedBand) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, K => (x, K)
  | fuel + 1, x, K =>
    let p := weightedStep bands x
    if K < p.2 then (x, K)
    else weightedAdvanceAux bands fuel p.1 (K - p.2)

/-- Specification of advancing `x` under `bands` with step budget `K`. -/
def weightedAdvance (bands : List WeightedBand) (x K : ℕ) : ℕ × ℕ :=
  weightedAdvanceAux bands K x K

/-- Iterating `weightedStep` for `s` steps from `x`, accumulating total weight. -/
def weightedSteps (bands : List WeightedBand) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x, 0)
  | s + 1, x =>
    let p := weightedStep bands x
    let q := weightedSteps bands s p.1
    (q.1, p.2 + q.2)

@[simp]
theorem weightedSteps_zero (bands : List WeightedBand) (x : ℕ) :
    weightedSteps bands 0 x = (x, 0) := by
  simp [weightedSteps]

@[simp]
theorem weightedSteps_succ (bands : List WeightedBand) (s x : ℕ) :
    weightedSteps bands (s + 1) x =
      let p := weightedStep bands x
      let q := weightedSteps bands s p.1
      (q.1, p.2 + q.2) := by
  simp [weightedSteps]

theorem weightedSteps_one (bands : List WeightedBand) (x : ℕ) :
    weightedSteps bands 1 x = weightedStep bands x := by
  simp [weightedSteps]

theorem weightedSteps_succ_right (bands : List WeightedBand) (s x : ℕ) :
    weightedSteps bands (s + 1) x =
      let r := weightedSteps bands s x
      let p := weightedStep bands r.1
      (p.1, r.2 + p.2) := by
  induction s generalizing x with
  | zero => simp [weightedSteps]
  | succ k ih =>
    rw [weightedSteps_succ bands (k + 1) x, weightedSteps_succ bands k x]
    dsimp only
    rw [ih]
    ext
    · rfl
    · dsimp only; omega

/-- First-return map relation: every step of `bands'` on `[0, cut)` equals `s ≥ 1` steps of
`bands` with exact matching destination and accumulated weight. -/
def IsFirstReturn (bands bands' : List WeightedBand) (cut : ℕ) : Prop :=
  ∀ y < cut, ∃ s ≥ 1, weightedSteps bands s y = weightedStep bands' y

theorem isFirstReturn_iff (bands bands' : List WeightedBand) (cut : ℕ) :
    IsFirstReturn bands bands' cut ↔
      ∀ y < cut, ∃ s ≥ 1, weightedSteps bands s y = weightedStep bands' y := Iff.rfl

theorem weightedStep_eq_of_mem {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x : ℕ} {i : Fin bands.length}
    (hi : bands[i].inSrc x) :
    weightedStep bands x = (x - bands[i].srcStart + bands[i].tgtStart, bands[i].weight) := by
  have hx : x < M := lt_of_lt_of_le hi.2 (hv.src_le _ (List.getElem_mem i.2))
  have huniq : ∀ j : Fin bands.length, bands[j].inSrc x → j = i := by
    intro j hj
    obtain ⟨k, _, hk⟩ := hv.src_part x hx
    exact (hk j hj).trans (hk i hi).symm
  have hgen : ∀ (l : List WeightedBand) (k : Fin l.length),
      l[k].inSrc x → (∀ j : Fin l.length, l[j].inSrc x → j = k) →
      weightedStep l x = (x - l[k].srcStart + l[k].tgtStart, l[k].weight) := by
    intro l
    induction l with
    | nil => intro k; exact k.elim0
    | cons b bs ih =>
      intro k hk hu
      simp only [weightedStep]
      by_cases hb : b.inSrc x
      · have hk0 : (⟨0, by simp⟩ : Fin (b :: bs).length) = k := hu ⟨0, by simp⟩ hb
        cases hk0
        have hb' : b.srcStart ≤ x ∧ x < b.srcStart + b.len := hb
        simp only [hb', and_self, ↓reduceIte]
        rfl
      · have hb' : ¬(b.srcStart ≤ x ∧ x < b.srcStart + b.len) := hb
        simp only [hb', ↓reduceIte]
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · exact (hb hk).elim
        · exact ih k' hk (fun j hj => Fin.succ_injective _ (hu j.succ hj))
  exact hgen bands i hi huniq

theorem weightedStep_eq_of_mem_nat {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x i : ℕ} (hi : i < bands.length)
    (hsrc : bands[i].inSrc x) :
    weightedStep bands x = (x - bands[i].srcStart + bands[i].tgtStart, bands[i].weight) :=
  weightedStep_eq_of_mem hv (i := ⟨i, hi⟩) hsrc

theorem weightedStep_eq_of_mem_band {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x : ℕ} {b : WeightedBand}
    (hb : b ∈ bands) (hsrc : b.inSrc x) :
    weightedStep bands x = (x - b.srcStart + b.tgtStart, b.weight) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  exact weightedStep_eq_of_mem_nat hv hi hsrc

theorem weightedStep_lt {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x : ℕ} (hx : x < M) :
    (weightedStep bands x).1 < M ∧ 0 < (weightedStep bands x).2 := by
  obtain ⟨i, hi, _⟩ := hv.src_part x hx
  rw [weightedStep_eq_of_mem hv hi]
  have hle := hv.tgt_le _ (List.getElem_mem i.2)
  have hwp := hv.weight_pos _ (List.getElem_mem i.2)
  have hi' : bands[i.1].srcStart ≤ x ∧ x < bands[i.1].srcStart + bands[i.1].len := hi
  exact ⟨by dsimp only [Fin.getElem_fin]; omega, hwp⟩

theorem weightedAdvanceAux_eq_of_le {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {fuel₁ fuel₂ x K : ℕ}
    (hx : x < M) (h₁ : K ≤ fuel₁) (h₂ : K ≤ fuel₂) :
    weightedAdvanceAux bands fuel₁ x K = weightedAdvanceAux bands fuel₂ x K := by
  induction K using Nat.strong_induction_on generalizing fuel₁ fuel₂ x with
  | ind K ih =>
    cases fuel₁ with
    | zero =>
      have hK0 : K = 0 := by omega
      subst hK0
      cases fuel₂ with
      | zero => rfl
      | succ f₂ =>
        simp only [weightedAdvanceAux]
        have hpos := (weightedStep_lt hv hx).2
        simp [hpos]
    | succ f₁ =>
      cases fuel₂ with
      | zero =>
        have hK0 : K = 0 := by omega
        subst hK0
        simp only [weightedAdvanceAux]
        have hpos := (weightedStep_lt hv hx).2
        simp [hpos]
      | succ f₂ =>
        simp only [weightedAdvanceAux]
        split_ifs with hlt
        · rfl
        · have ⟨hnx, hw⟩ := weightedStep_lt hv hx
          exact ih (K - (weightedStep bands x).2) (by omega) hnx (by omega) (by omega)

theorem weightedAdvance_unfold {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x K : ℕ} (hx : x < M) :
    weightedAdvance bands x K =
      let p := weightedStep bands x
      if K < p.2 then (x, K) else weightedAdvance bands p.1 (K - p.2) := by
  have ⟨hnx, hw⟩ := weightedStep_lt hv hx
  have h1 : weightedAdvance bands x K = weightedAdvanceAux bands (K + 1) x K :=
    weightedAdvanceAux_eq_of_le hv hx (le_refl K) (Nat.le_succ K)
  rw [h1]
  simp only [weightedAdvanceAux]
  split_ifs with hlt
  · rfl
  · exact weightedAdvanceAux_eq_of_le hv hnx (by omega) (le_refl _)

theorem weightedAdvance_lt_and_rem {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x K : ℕ} (hx : x < M) :
    (weightedAdvance bands x K).1 < M ∧
      (weightedAdvance bands x K).2 < (weightedStep bands (weightedAdvance bands x K).1).2 := by
  induction K using Nat.strong_induction_on generalizing x with
  | ind K ih =>
    rw [weightedAdvance_unfold hv hx]
    dsimp only
    split_ifs with hlt
    · exact ⟨hx, hlt⟩
    · have ⟨hnx, hw⟩ := weightedStep_lt hv hx
      exact ih (K - (weightedStep bands x).2) (by omega) hnx

theorem weightedAdvance_steps {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {s x K : ℕ} (hx : x < M)
    (hK : (weightedSteps bands s x).2 ≤ K) :
    weightedAdvance bands x K =
      weightedAdvance bands (weightedSteps bands s x).1 (K - (weightedSteps bands s x).2) := by
  induction s generalizing x K with
  | zero => simp [weightedSteps]
  | succ s ih =>
    simp only [weightedSteps] at hK ⊢
    have ⟨hnx, _⟩ := weightedStep_lt hv hx
    rw [weightedAdvance_unfold hv hx]
    dsimp only
    have hnot : ¬ (K < (weightedStep bands x).2) := by omega
    simp only [hnot, ↓reduceIte]
    rw [ih hnx (by omega), Nat.sub_sub]

/-- **Master First-Return Composition Theorem**: if `bands'` is a first-return map of `bands` on
`[0, cut)`, then advancing under `bands` from any `x < cut` equals advancing under `bands'` to
`(y₁, rem₁)` and then finishing the residual budget `rem₁` under `bands`. -/
theorem weightedAdvance_of_isFirstReturn {M cut : ℕ} {bands bands' : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hv' : IsValidWeightedIET cut bands')
    (hcut : cut ≤ M) (hfr : IsFirstReturn bands bands' cut)
    {x K : ℕ} (hx : x < cut) :
    let r := weightedAdvance bands' x K
    weightedAdvance bands x K = weightedAdvance bands r.1 r.2 := by
  induction K using Nat.strong_induction_on generalizing x with
  | ind K ih =>
    dsimp only
    rw [weightedAdvance_unfold hv' hx]
    dsimp only
    split_ifs with hlt
    · rfl
    · obtain ⟨s, _, hs⟩ := hfr x hx
      have ⟨hnx', hw'⟩ := weightedStep_lt hv' hx
      have hK_ge : (weightedSteps bands s x).2 ≤ K := by
        rw [hs]; exact not_lt.mp hlt
      rw [weightedAdvance_steps hv (lt_of_lt_of_le hx hcut) hK_ge, hs]
      exact ih (K - (weightedStep bands' x).2) (by omega) hnx'

/-- Converting a `CompleteIET` to unit-weight `WeightedBand`s satisfies `IsValidWeightedIET`. -/
theorem CompleteIET.isValidWeightedIET (μ : CompleteIET) :
    IsValidWeightedIET μ.rangeLen (μ.bands.map Band.toWeighted) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; exact μ.len_pos c hc
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; simp [Band.toWeighted]
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; exact μ.src_le c hc
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; exact μ.tgt_le c hc
  · intro x hx
    obtain ⟨b, hb, hbx⟩ := μ.src_cover x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    refine ⟨⟨i, by simpa using hi⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_map, WeightedBand.inSrc, Band.toWeighted]
      exact hbx
    · intro j hj
      by_contra hne
      have hne' : (⟨j.1, by simpa using j.2⟩ : Fin μ.bands.length) ≠ ⟨i, hi⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg (fun k : Fin μ.bands.length => k.1) h))
      have hj' : μ.bands[j.1]'(by simpa using j.2) |>.inSrc x := by
        simpa [WeightedBand.inSrc, Band.inSrc, Band.toWeighted] using hj
      exact μ.src_disjoint _ _ hne' x ⟨hj', hbx⟩
  · intro y hy
    obtain ⟨b, hb, hby⟩ := μ.tgt_cover y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    refine ⟨⟨i, by simpa using hi⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_map, WeightedBand.inTgt, Band.toWeighted]
      exact hby
    · intro j hj
      by_contra hne
      have hne' : (⟨j.1, by simpa using j.2⟩ : Fin μ.bands.length) ≠ ⟨i, hi⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg (fun k : Fin μ.bands.length => k.1) h))
      have hj' : μ.bands[j.1]'(by simpa using j.2) |>.inTgt y := by
        simpa [WeightedBand.inTgt, Band.inTgt, Band.toWeighted] using hj
      exact μ.tgt_disjoint _ _ hne' y ⟨hj', hby⟩

/-- On a unit-weight `CompleteIET`, `weightedAdvance` computes exact `K`-fold iteration. -/
theorem CompleteIET.weightedAdvance_eq_iterate (μ : CompleteIET) {x K : ℕ} (hx : x < μ.rangeLen) :
    weightedAdvance (μ.bands.map Band.toWeighted) x K = (μ.evalTotal^[K] x, 0) := by
  have hv := μ.isValidWeightedIET
  have hstep : ∀ z < μ.rangeLen,
      weightedStep (μ.bands.map Band.toWeighted) z = (μ.evalTotal z, 1) := by
    intro z hz
    obtain ⟨b, hb, hbz⟩ := μ.src_cover z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have h1 : μ.toPartialIET.eval z = some (μ.bands[i].apply z) :=
      μ.toPartialIET.eval_eq_some_iff.mpr ⟨μ.bands[i], List.getElem_mem hi, hbz, rfl⟩
    have h2 : μ.evalTotal z = μ.bands[i].apply z := by simp [CompleteIET.evalTotal, h1]
    let idx : Fin (μ.bands.map Band.toWeighted).length := ⟨i, by simpa using hi⟩
    have hin : (μ.bands.map Band.toWeighted)[idx].inSrc z := by
      simp only [idx, Fin.getElem_fin, List.getElem_map, WeightedBand.inSrc, Band.toWeighted]
      exact hbz
    rw [weightedStep_eq_of_mem hv hin]
    simp [idx, Band.toWeighted, Band.apply, h2]
  induction K generalizing x with
  | zero =>
    rw [weightedAdvance_unfold hv hx, hstep x hx]
    simp
  | succ k ih =>
    rw [weightedAdvance_unfold hv hx, hstep x hx]
    simp only [Nat.not_lt.mpr (Nat.succ_pos k), ↓reduceIte, Nat.add_sub_cancel]
    rw [Function.iterate_succ_apply]
    exact ih (μ.evalTotal_lt hx)

/-- Helper: every `IsValidWeightedIET` list has pairwise distinct elements. -/
theorem IsValidWeightedIET.nodup {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) : bands.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hval
  have hpos := hv.len_pos _ (List.getElem_mem i.2)
  have hle := hv.src_le _ (List.getElem_mem i.2)
  have hi' : bands[i].inSrc bands[i].srcStart := by
    simp only [Fin.getElem_fin, WeightedBand.inSrc]; omega
  have hj' : bands[j].inSrc bands[i].srcStart := by
    change bands[j].inSrc bands[i].srcStart
    have heq : bands[i] = bands[j] := hval
    rw [← heq]; exact hi'
  obtain ⟨k, _, hk⟩ := hv.src_part bands[i].srcStart (by simp only [Fin.getElem_fin]; omega)
  exact (hk i hi').trans (hk j hj').symm

/-- Distinct indices in a valid weighted IET have disjoint source subintervals. -/
theorem IsValidWeightedIET.src_disjoint {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {i j : Fin bands.length} (hij : i ≠ j) {x : ℕ} :
    ¬ (bands[i].inSrc x ∧ bands[j].inSrc x) := by
  rintro ⟨hi, hj⟩
  have hx : x < M := lt_of_lt_of_le hi.2 (hv.src_le _ (List.getElem_mem i.2))
  obtain ⟨k, _, hk⟩ := hv.src_part x hx
  exact hij ((hk i hi).trans (hk j hj).symm)

/-- Distinct indices in a valid weighted IET have disjoint target subintervals. -/
theorem IsValidWeightedIET.tgt_disjoint {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {i j : Fin bands.length} (hij : i ≠ j) {y : ℕ} :
    ¬ (bands[i].inTgt y ∧ bands[j].inTgt y) := by
  rintro ⟨hi, hj⟩
  have hy : y < M := lt_of_lt_of_le hi.2 (hv.tgt_le _ (List.getElem_mem i.2))
  obtain ⟨k, _, hk⟩ := hv.tgt_part y hy
  exact hij ((hk i hi).trans (hk j hj).symm)

/-- Distinct member bands in a valid weighted IET have disjoint source subintervals. -/
theorem IsValidWeightedIET.src_disjoint_mem {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {b₁ b₂ : WeightedBand}
    (h₁ : b₁ ∈ bands) (h₂ : b₂ ∈ bands) (hne : b₁ ≠ b₂) {x : ℕ} :
    ¬ (b₁.inSrc x ∧ b₂.inSrc x) := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h₂
  exact hv.src_disjoint (i := ⟨i₁, hi₁⟩) (j := ⟨i₂, hi₂⟩)
    (fun h => hne (congrArg (fun k : Fin bands.length => bands[k]) h))

/-- Distinct member bands in a valid weighted IET have disjoint target subintervals. -/
theorem IsValidWeightedIET.tgt_disjoint_mem {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {b₁ b₂ : WeightedBand}
    (h₁ : b₁ ∈ bands) (h₂ : b₂ ∈ bands) (hne : b₁ ≠ b₂) {y : ℕ} :
    ¬ (b₁.inTgt y ∧ b₂.inTgt y) := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h₂
  exact hv.tgt_disjoint (i := ⟨i₁, hi₁⟩) (j := ⟨i₂, hi₂⟩)
    (fun h => hne (congrArg (fun k : Fin bands.length => bands[k]) h))

/-- Swap the source and target coordinates of a weighted band (duality between Moves 1/3a and
Moves 2/3b). -/
def WeightedBand.flip (b : WeightedBand) : WeightedBand :=
  ⟨b.tgtStart, b.srcStart, b.len, b.weight⟩

@[simp]
theorem WeightedBand.flip_srcStart (b : WeightedBand) : b.flip.srcStart = b.tgtStart := by
  simp [WeightedBand.flip]

@[simp]
theorem WeightedBand.flip_tgtStart (b : WeightedBand) : b.flip.tgtStart = b.srcStart := by
  simp [WeightedBand.flip]

@[simp]
theorem WeightedBand.flip_len (b : WeightedBand) : b.flip.len = b.len := by
  simp [WeightedBand.flip]

@[simp]
theorem WeightedBand.flip_weight (b : WeightedBand) : b.flip.weight = b.weight := by
  simp [WeightedBand.flip]

@[simp]
theorem WeightedBand.flip_flip (b : WeightedBand) : b.flip.flip = b := by
  simp [WeightedBand.flip]

theorem IsValidWeightedIET.flip {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) :
    IsValidWeightedIET M (bands.map WeightedBand.flip) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; exact hv.len_pos c hc
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; exact hv.weight_pos c hc
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; exact hv.tgt_le c hc
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; exact hv.src_le c hc
  · intro x hx
    obtain ⟨i, hi, huniq⟩ := hv.tgt_part x hx
    refine ⟨⟨i.1, by simp⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_map, WeightedBand.inSrc, WeightedBand.flip]
      exact hi
    · intro j hj
      let j' : Fin bands.length := ⟨j.1, by simpa using j.2⟩
      have hj' : bands[j'].inTgt x := by
        simpa [j', WeightedBand.inSrc, WeightedBand.inTgt, WeightedBand.flip] using hj
      have hEq : j' = i := huniq j' hj'
      exact Fin.ext (by simpa [j'] using congrArg (fun k : Fin bands.length => k.1) hEq)
  · intro y hy
    obtain ⟨i, hi, huniq⟩ := hv.src_part y hy
    refine ⟨⟨i.1, by simp⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_map, WeightedBand.inTgt, WeightedBand.flip]
      exact hi
    · intro j hj
      let j' : Fin bands.length := ⟨j.1, by simpa using j.2⟩
      have hj' : bands[j'].inSrc y := by
        simpa [j', WeightedBand.inSrc, WeightedBand.inTgt, WeightedBand.flip] using hj
      have hEq : j' = i := huniq j' hj'
      exact Fin.ext (by simpa [j'] using congrArg (fun k : Fin bands.length => k.1) hEq)

end Papers.arxiv_2206_11413
