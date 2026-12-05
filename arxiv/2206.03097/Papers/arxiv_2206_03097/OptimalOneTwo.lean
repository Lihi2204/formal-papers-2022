module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Mingfu Shao, "Locality-sensitive
   bucketing functions for the edit distance", arXiv:2206.03097,
   https://arxiv.org/abs/2206.03097, DOI: https://doi.org/10.4230/LIPIcs.WABI.2022.22. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03097.Defs
public import Mathlib.Data.Finset.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Optimal `(1, 2)`-Sensitive Bucketing Functions (Section 3)

Formalization of Section 3 (`sec:integers`) of Ke Chen and Mingfu Shao,
*Locality-sensitive bucketing functions for the edit distance* (`arXiv:2206.03097`).

## Main definitions

* `Papers.arxiv_2206_03097.algHRun`: literal functional implementation of Algorithm H
  (lines 381–398 of `main.tex`), iterating over an arbitrary complete traversal `order` of `α^n`,
  every position `i : Fin n`, and every alphabet symbol via an ordering `σ : Fin |α| ≃ α`.
* `Papers.arxiv_2206_03097.algH`: the resulting bucketing function `(Fin n → α) → Finset ℕ`.

## Main results

* `Papers.arxiv_2206_03097.IsLSB.card_ge_length`: **Lemma 2 (`lem:int-1-fs-minimum`)** —
  any `(1, 2)`-sensitive bucketing function satisfies `|f(s)| ≥ n` for every `s ∈ α^n`.
* `Papers.arxiv_2206_03097.IsLSB.card_buckets_ge`: **Lemma 3 (`lem:int-1-minimum`)** —
  any `(1, 2)`-sensitive bucketing function uses at least `n |α|^{n-1}` buckets.
* `Papers.arxiv_2206_03097.algH_optimal`: **Lemma 4 (`lem:int-1-optimal`)** —
  Algorithm H produces `n |α|^{n-1}` buckets, each containing `|α|` sequences, and assigns each
  sequence to exactly `n` buckets.
* `Papers.arxiv_2206_03097.algH_isLSB`: **Lemma 5 (`lem:int-1-sensitive`)** —
  Algorithm H produces a `(1, 2)`-sensitive bucketing function for `0 < n`.
* `Papers.arxiv_2206_03097.exists_optimal_one_two_lsb`: **Theorem 1 (`thm:ints-1`)** —
  existence and simultaneous optimality (in both `|B|` and `|f(s)|`) of a `(1, 2)`-sensitive
  bucketing function on `B = Fin (n |α|^{n-1})`.
-/

public section

namespace Papers.arxiv_2206_03097

section LowerBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma 2 (`lem:int-1-fs-minimum`)**: If `f : α^n → P(B)` is `(1, 2)`-sensitive over an
alphabet with `|α| > 1`, then `|f(s)| ≥ n` for every `s ∈ α^n`. -/
theorem IsLSB.card_ge_length {B : Type*} {n : ℕ} (hα : 1 < Fintype.card α)
    {f : (Fin n → α) → Finset B} (hf : IsLSB f 1 2) (s : Fin n → α) :
    n ≤ (f s).card := by
  have hdiff : ∀ i : Fin n, ∃ c : α, c ≠ s i := fun i ↦ by
    have hcard : 1 < (Finset.univ : Finset α).card := by simpa using hα
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hcard
    by_cases ha : a = s i
    · exact ⟨b, by rwa [← ha, ne_comm]⟩
    · exact ⟨a, ha⟩
  choose c hc using hdiff
  let t : Fin n → (Fin n → α) := fun i ↦ Function.update s i (c i)
  have ht_inj : Function.Injective t := by
    intro i j hij
    by_contra hne
    have hval := congrFun hij i
    simp only [t, Function.update_self, Function.update_of_ne hne] at hval
    exact hc i hval
  let X : Finset (Fin n → α) := Finset.univ.image t
  have hX_card : X.card = n := by
    rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_fin]
  have hX_sub : X ⊆ neighborhood n 1 s := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_neighborhood_iff]
    exact seqEditDist_update_self_le_one s i (c i)
  have hX_sep : ∀ u₁ ∈ X, ∀ u₂ ∈ X, u₁ ≠ u₂ → 2 ≤ seqEditDist u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu₂
    have hij : i ≠ j := fun h ↦ hne (congrArg t h)
    exact two_le_seqEditDist_update_update s hij (hc i) (hc j)
  calc n = X.card := hX_card.symm
    _ ≤ (f s).card := hf.card_ge_of_pairwise_dist s hX_sub hX_sep

/-- In any `(1, 2)`-sensitive bucketing function, each bucket contains at most `|α|` sequences. -/
private theorem card_bucket_le_card_alphabet {B : Type*} [DecidableEq B] {n : ℕ}
    (hα : 0 < Fintype.card α) {f : (Fin n → α) → Finset B} (hf : IsLSB f 1 2) (b : B) :
    (Finset.univ.filter fun s : Fin n → α ↦ b ∈ f s).card ≤ Fintype.card α := by
  let Sb : Finset (Fin n → α) := Finset.univ.filter fun s ↦ b ∈ f s
  change Sb.card ≤ Fintype.card α
  by_cases hempty : Sb = ∅
  · simp [hempty]
  obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hs₀b : b ∈ f s₀ := (Finset.mem_filter.mp hs₀).2
  by_cases hsub : ∀ u ∈ Sb, u = s₀
  · have hle1 : Sb.card ≤ 1 := by
      have : Sb ⊆ {s₀} := fun u hu ↦ Finset.mem_singleton.mpr (hsub u hu)
      exact (Finset.card_le_card this).trans (by simp)
    omega
  push Not at hsub
  obtain ⟨u₀, hu₀, hu₀ne⟩ := hsub
  have hu₀b : b ∈ f u₀ := (Finset.mem_filter.mp hu₀).2
  have hdist_u₀ : seqEditDist s₀ u₀ ≤ 1 := by
    by_contra hgt
    have hdisj := hf.far s₀ u₀ (by omega)
    exact Finset.disjoint_left.mp hdisj hs₀b hu₀b
  have hham_u₀ : hammingDist s₀ u₀ ≤ 1 :=
    seqEditDist_le_one_iff_hammingDist_le_one.mp hdist_u₀
  have hpos_ham : 0 < hammingDist s₀ u₀ := hammingDist_pos.mpr (Ne.symm hu₀ne)
  have h1 : (Finset.univ.filter fun i : Fin n ↦ s₀ i ≠ u₀ i).card = 1 := by
    change hammingDist s₀ u₀ = 1; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
  have hi₀_ne : u₀ i₀ ≠ s₀ i₀ := by
    have hmem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ s₀ i ≠ u₀ i := by rw [hi₀]; simp
    exact Ne.symm (Finset.mem_filter.mp hmem).2
  have hu₀_eq : u₀ = Function.update s₀ i₀ (u₀ i₀) := by
    funext j
    by_cases hji : j = i₀
    · subst hji; simp
    · rw [Function.update_of_ne hji]
      by_contra hne
      have hmem : j ∈ Finset.univ.filter fun i : Fin n ↦ s₀ i ≠ u₀ i := by
        simp [Ne.symm hne]
      rw [hi₀, Finset.mem_singleton] at hmem
      exact hji hmem
  have hcard_le : Sb.card ≤ (Finset.univ : Finset α).card := by
    refine Finset.card_le_card_of_injOn (fun v : Fin n → α ↦ v i₀)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁b : b ∈ f v₁ := (Finset.mem_filter.mp hv₁).2
    have hv₂b : b ∈ f v₂ := (Finset.mem_filter.mp hv₂).2
    have h1s : seqEditDist s₀ v₁ ≤ 1 := by
      by_contra hgt
      exact Finset.disjoint_left.mp (hf.far s₀ v₁ (by omega)) hs₀b hv₁b
    have h1u : seqEditDist (Function.update s₀ i₀ (u₀ i₀)) v₁ ≤ 1 := by
      rw [← hu₀_eq]
      by_contra hgt
      exact Finset.disjoint_left.mp (hf.far u₀ v₁ (by omega)) hu₀b hv₁b
    have h2s : seqEditDist s₀ v₂ ≤ 1 := by
      by_contra hgt
      exact Finset.disjoint_left.mp (hf.far s₀ v₂ (by omega)) hs₀b hv₂b
    have h2u : seqEditDist (Function.update s₀ i₀ (u₀ i₀)) v₂ ≤ 1 := by
      rw [← hu₀_eq]
      by_contra hgt
      exact Finset.disjoint_left.mp (hf.far u₀ v₂ (by omega)) hu₀b hv₂b
    have hv₁_upd := eq_update_of_seqEditDist_le_one_update hi₀_ne h1s h1u
    have hv₂_upd := eq_update_of_seqEditDist_le_one_update hi₀_ne h2s h2u
    dsimp only at heq
    rw [hv₁_upd, hv₂_upd, heq]
  simpa only [Finset.card_univ] using hcard_le

/-- **Lemma 3 (`lem:int-1-minimum`)**: If `f : α^n → P(B)` is `(1, 2)`-sensitive over an
alphabet with `|α| > 1`, then `|B| ≥ n |α|^{n-1}`. -/
theorem IsLSB.card_buckets_ge {B : Type*} [Fintype B] {n : ℕ} (hα : 1 < Fintype.card α)
    {f : (Fin n → α) → Finset B} (hf : IsLSB f 1 2) :
    n * Fintype.card α ^ (n - 1) ≤ Fintype.card B := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    have hlow : (m + 1) * Fintype.card α ^ (m + 1) ≤
        ∑ s : Fin (m + 1) → α, (f s).card := by
      calc (m + 1) * Fintype.card α ^ (m + 1)
          = ∑ _s : Fin (m + 1) → α, (m + 1) := by
            simp [Finset.sum_const, Fintype.card_fin, Nat.mul_comm]
        _ ≤ ∑ s : Fin (m + 1) → α, (f s).card :=
            Finset.sum_le_sum fun s _ ↦ hf.card_ge_length hα s
    have hdouble : ∑ s : Fin (m + 1) → α, (f s).card =
        ∑ b : B, (Finset.univ.filter fun s : Fin (m + 1) → α ↦ b ∈ f s).card := by
      calc ∑ s : Fin (m + 1) → α, (f s).card
          = ∑ s : Fin (m + 1) → α, ∑ b : B, if b ∈ f s then 1 else 0 := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.card_filter]
            congr 1
            ext b
            simp
        _ = ∑ b : B, ∑ s : Fin (m + 1) → α, if b ∈ f s then 1 else 0 := Finset.sum_comm
        _ = ∑ b : B, (Finset.univ.filter fun s : Fin (m + 1) → α ↦ b ∈ f s).card := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.card_filter]
    have hhigh : ∑ b : B, (Finset.univ.filter fun s : Fin (m + 1) → α ↦ b ∈ f s).card ≤
        Fintype.card B * Fintype.card α := by
      calc ∑ b : B, (Finset.univ.filter fun s : Fin (m + 1) → α ↦ b ∈ f s).card
          ≤ ∑ _b : B, Fintype.card α :=
            Finset.sum_le_sum fun b _ ↦ card_bucket_le_card_alphabet (by omega) hf b
        _ = Fintype.card B * Fintype.card α := by simp
    have hcomb : ((m + 1) * Fintype.card α ^ m) * Fintype.card α ≤
        Fintype.card B * Fintype.card α := by
      calc ((m + 1) * Fintype.card α ^ m) * Fintype.card α
          = (m + 1) * Fintype.card α ^ (m + 1) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ Fintype.card B * Fintype.card α := by linarith
    have hpos : 0 < Fintype.card α := by omega
    simpa only [Nat.add_sub_cancel] using Nat.le_of_mul_le_mul_right hcomb hpos

end LowerBounds

/-! ### Algorithm H and optimality of the `(1, 2)`-sensitive construction -/

section AlgorithmH

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Inner loop of Algorithm H (lines 390–393 of `main.tex`): for a sequence `s` and position `i`,
insert bucket label `m` into `f(t)` for every `t` obtained by substituting `σ j` at position `i`. -/
def algHInnerLoop {n : ℕ} (σ : Fin (Fintype.card α) ≃ α) (s : Fin n → α) (i : Fin n) (m : ℕ)
    (f : (Fin n → α) → Finset ℕ) : (Fin n → α) → Finset ℕ :=
  (List.finRange (Fintype.card α)).foldl
    (fun acc j ↦
      let t := Function.update s i (σ j)
      Function.update acc t (insert m (acc t)))
    f

/-- Middle-loop body of Algorithm H (lines 389–395): if `s i = σ 0`, allocate bucket `m` to all
single-position substitutions of `s` at `i` and increment `m`. -/
def algHPosStep {n : ℕ} (hα : 0 < Fintype.card α) (σ : Fin (Fintype.card α) ≃ α)
    (s : Fin n → α) (st : ((Fin n → α) → Finset ℕ) × ℕ) (i : Fin n) :
    ((Fin n → α) → Finset ℕ) × ℕ :=
  if s i = σ ⟨0, hα⟩ then
    (algHInnerLoop σ s i st.2 st.1, st.2 + 1)
  else
    st

/-- Full execution of Algorithm H (lines 385–397 of `main.tex`) over a traversal list `order` of
sequences, starting from empty bucket sets and bucket counter `m = 1`. Returns `(f, m_final)`. -/
def algHRun {n : ℕ} (hα : 0 < Fintype.card α) (σ : Fin (Fintype.card α) ≃ α)
    (order : List (Fin n → α)) : ((Fin n → α) → Finset ℕ) × ℕ :=
  order.foldl (fun st s ↦ (List.finRange n).foldl (algHPosStep hα σ s) st) (fun _ ↦ ∅, 1)

/-- The bucketing function `f : α^n → P(ℕ)` constructed by Algorithm H. -/
def algH {n : ℕ} (hα : 0 < Fintype.card α) (σ : Fin (Fintype.card α) ≃ α)
    (order : List (Fin n → α)) : (Fin n → α) → Finset ℕ :=
  (algHRun hα σ order).1

/-- Ordered list of anchor pairs `(s, i)` with `s i = c₀` encountered during Algorithm H. -/
def algHAnchors {n : ℕ} (c₀ : α) (order : List (Fin n → α)) : List ((Fin n → α) × Fin n) :=
  order.flatMap fun s ↦ ((List.finRange n).filter fun i ↦ s i = c₀).map fun i ↦ (s, i)

private theorem algHInnerLoop_fold_spec {n : ℕ} (σ : Fin (Fintype.card α) ≃ α) (s : Fin n → α)
    (i : Fin n) (m : ℕ) :
    ∀ (js : List (Fin (Fintype.card α))) (f : (Fin n → α) → Finset ℕ) (t : Fin n → α),
      (js.foldl
        (fun acc j ↦
          let u := Function.update s i (σ j)
          Function.update acc u (insert m (acc u)))
        f) t =
        if ∃ j ∈ js, t = Function.update s i (σ j) then insert m (f t) else f t
  | [], f, t => by simp
  | j₀ :: js, f, t => by
    rw [List.foldl_cons, algHInnerLoop_fold_spec σ s i m js]
    by_cases ht0 : t = Function.update s i (σ j₀)
    · subst ht0
      simp only [List.mem_cons, exists_eq_or_imp, true_or, ↓reduceIte, Function.update_self]
      split_ifs <;> simp
    · simp only [List.mem_cons, exists_eq_or_imp, ht0, false_or, Function.update_of_ne ht0]

private theorem algHInnerLoop_apply {n : ℕ} (σ : Fin (Fintype.card α) ≃ α) (s : Fin n → α)
    (i : Fin n) (m : ℕ) (f : (Fin n → α) → Finset ℕ) (c₀ : α) (hsi : s i = c₀) (t : Fin n → α) :
    algHInnerLoop σ s i m f t =
      if Function.update t i c₀ = s then insert m (f t) else f t := by
  rw [algHInnerLoop, algHInnerLoop_fold_spec]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨j, _, rfl⟩
    rw [Function.update_idem, ← hsi, Function.update_eq_self]
  · intro h
    refine ⟨σ.symm (t i), List.mem_finRange _, ?_⟩
    rw [Equiv.apply_symm_apply, ← h, Function.update_idem, Function.update_eq_self]

/-- Helper fold that replays the anchor list directly to match `algHRun`. -/
private def applyAnchors {n : ℕ} (c₀ : α) (anchors : List ((Fin n → α) × Fin n))
    (st : ((Fin n → α) → Finset ℕ) × ℕ) : ((Fin n → α) → Finset ℕ) × ℕ :=
  anchors.foldl
    (fun acc p ↦
      (fun t ↦ if Function.update t p.2 c₀ = p.1 then insert acc.2 (acc.1 t) else acc.1 t,
        acc.2 + 1))
    st

private theorem foldl_algHPosStep_eq_applyAnchors {n : ℕ} (hα : 0 < Fintype.card α)
    (σ : Fin (Fintype.card α) ≃ α) (s : Fin n → α) :
    ∀ (is : List (Fin n)) (st : ((Fin n → α) → Finset ℕ) × ℕ),
      is.foldl (algHPosStep hα σ s) st =
        applyAnchors (σ ⟨0, hα⟩)
          ((is.filter fun i ↦ s i = σ ⟨0, hα⟩).map fun i ↦ (s, i)) st
  | [], st => rfl
  | i :: is, st => by
    rw [List.foldl_cons, List.filter_cons]
    by_cases hsi : s i = σ ⟨0, hα⟩
    · simp only [algHPosStep, hsi, ↓reduceIte, decide_true, List.map_cons, applyAnchors,
        List.foldl_cons]
      rw [foldl_algHPosStep_eq_applyAnchors hα σ s is]
      congr 1
      refine Prod.ext (funext fun t ↦ ?_) rfl
      exact algHInnerLoop_apply σ s i st.2 st.1 (σ ⟨0, hα⟩) hsi t
    · simp only [algHPosStep, hsi, ↓reduceIte, decide_false, Bool.false_eq_true]
      exact foldl_algHPosStep_eq_applyAnchors hα σ s is st

private theorem algHRun_eq_applyAnchors {n : ℕ} (hα : 0 < Fintype.card α)
    (σ : Fin (Fintype.card α) ≃ α) :
    ∀ (order : List (Fin n → α)) (st : ((Fin n → α) → Finset ℕ) × ℕ),
      order.foldl (fun acc s ↦ (List.finRange n).foldl (algHPosStep hα σ s) acc) st =
        applyAnchors (σ ⟨0, hα⟩) (algHAnchors (σ ⟨0, hα⟩) order) st
  | [], st => rfl
  | s :: order, st => by
    simp only [List.foldl_cons, algHAnchors, List.flatMap_cons, applyAnchors, List.foldl_append]
    rw [foldl_algHPosStep_eq_applyAnchors hα σ s (List.finRange n) st]
    exact algHRun_eq_applyAnchors hα σ order _

omit [Fintype α] in
private theorem applyAnchors_snd {n : ℕ} (c₀ : α) :
    ∀ (anchors : List ((Fin n → α) × Fin n)) (st : ((Fin n → α) → Finset ℕ) × ℕ),
      (applyAnchors c₀ anchors st).2 = st.2 + anchors.length
  | [], st => by simp [applyAnchors]
  | p :: anchors, st => by
    rw [applyAnchors, List.foldl_cons]
    change (applyAnchors c₀ anchors _).2 = _
    rw [applyAnchors_snd]
    simp only [List.length_cons]
    omega

omit [Fintype α] in
private theorem mem_applyAnchors_fst {n : ℕ} (c₀ : α) :
    ∀ (anchors : List ((Fin n → α) × Fin n)) (st : ((Fin n → α) → Finset ℕ) × ℕ)
      (t : Fin n → α) (b : ℕ),
      b ∈ (applyAnchors c₀ anchors st).1 t ↔
        b ∈ st.1 t ∨
        ∃ k : Fin anchors.length, b = st.2 + k.1 ∧
          Function.update t (anchors[k.1]).2 c₀ = (anchors[k.1]).1
  | [], st, t, b => by simp [applyAnchors]
  | p :: anchors, st, t, b => by
    rw [applyAnchors, List.foldl_cons]
    change b ∈ (applyAnchors c₀ anchors _).1 t ↔ _
    rw [mem_applyAnchors_fst]
    constructor
    · rintro (h | ⟨k, hbk, hupd⟩)
      · dsimp only at h
        split_ifs at h with hmatch
        · rcases Finset.mem_insert.mp h with rfl | hmem
          · right
            exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, hmatch⟩
          · exact Or.inl hmem
        · exact Or.inl h
      · right
        exact ⟨⟨k.1 + 1, Nat.succ_lt_succ k.2⟩, by dsimp only; omega, hupd⟩
    · rintro (h | ⟨k, hbk, hupd⟩)
      · left
        dsimp only
        split_ifs
        · exact Finset.mem_insert_of_mem h
        · exact h
      · cases hk : k.1 with
        | zero =>
          simp only [hk, Nat.add_zero] at hbk
          simp only [hk, List.getElem_cons_zero] at hupd
          left
          simp [hupd, hbk]
        | succ k' =>
          have hk' : k' < anchors.length := by have := k.2; simp at this; omega
          simp only [hk, List.getElem_cons_succ] at hupd
          right
          exact ⟨⟨k', hk'⟩, by dsimp only; omega, hupd⟩

/-- Characterization of bucket membership for `algH`: bucket `b` contains `t` iff `b = k + 1`
for some index `k` in `algHAnchors` whose anchor `(r, i)` equals `(Function.update t i c₀, i)`. -/
theorem mem_algH_iff {n : ℕ} (hα : 0 < Fintype.card α) (σ : Fin (Fintype.card α) ≃ α)
    (order : List (Fin n → α)) (t : Fin n → α) (b : ℕ) :
    b ∈ algH hα σ order t ↔
      ∃ k : Fin (algHAnchors (σ ⟨0, hα⟩) order).length,
        b = 1 + k.1 ∧
        Function.update t ((algHAnchors (σ ⟨0, hα⟩) order)[k.1]).2 (σ ⟨0, hα⟩) =
          ((algHAnchors (σ ⟨0, hα⟩) order)[k.1]).1 := by
  rw [algH, algHRun, algHRun_eq_applyAnchors, mem_applyAnchors_fst]
  simp

omit [Fintype α] in
private theorem algHAnchors_nodup {n : ℕ} (c₀ : α) {order : List (Fin n → α)}
    (hnodup : order.Nodup) : (algHAnchors c₀ order).Nodup := by
  rw [algHAnchors, List.nodup_flatMap]
  refine ⟨fun s _ ↦ ?_, ?_⟩
  · refine ((List.nodup_finRange n).filter _).map ?_
    intro i j hij
    exact congrArg Prod.snd hij
  · refine hnodup.imp_of_mem fun {s₁ s₂} _ _ hne ↦ ?_
    intro p hp₁ hp₂
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hp₁ hp₂
    obtain ⟨i₁, _, rfl⟩ := hp₁
    obtain ⟨i₂, _, heq⟩ := hp₂
    exact hne (congrArg Prod.fst heq).symm

omit [Fintype α] in
private theorem mem_algHAnchors_iff {n : ℕ} (c₀ : α) {order : List (Fin n → α)}
    (hcomplete : ∀ s : Fin n → α, s ∈ order) (p : (Fin n → α) × Fin n) :
    p ∈ algHAnchors c₀ order ↔ p.1 p.2 = c₀ := by
  simp only [algHAnchors, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, i, hsi, rfl⟩
    exact hsi
  · intro hp
    exact ⟨p.1, hcomplete p.1, p.2, hp, Prod.eta p⟩

private theorem card_seq_fix_pos {n : ℕ} (c₀ : α) (i : Fin n) :
    (Finset.univ.filter fun s : Fin n → α ↦ s i = c₀).card = Fintype.card α ^ (n - 1) := by
  let e : {s : Fin n → α // s i = c₀} ≃ ({j : Fin n // j ≠ i} → α) :=
    { toFun := fun s j ↦ s.1 j.1
      invFun := fun g ↦
        ⟨fun j ↦ if hj : j = i then c₀ else g ⟨j, hj⟩, by simp⟩
      left_inv := fun s ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp [s.2]
        · simp [hj]
      right_inv := fun g ↦ by
        ext j
        simp [j.2] }
  have h1 : (Finset.univ.filter fun s : Fin n → α ↦ s i = c₀).card =
      Fintype.card {s : Fin n → α // s i = c₀} := by
    rw [Fintype.card_subtype]
  have h2 : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, h2]

/-- The number of buckets created by Algorithm H is `n * |α|^{n-1}`. -/
theorem length_algHAnchors {n : ℕ} (c₀ : α) {order : List (Fin n → α)}
    (hnodup : order.Nodup) (hcomplete : ∀ s : Fin n → α, s ∈ order) :
    (algHAnchors c₀ order).length = n * Fintype.card α ^ (n - 1) := by
  have htoFinset : (algHAnchors c₀ order).toFinset =
      Finset.univ.filter fun p : (Fin n → α) × Fin n ↦ p.1 p.2 = c₀ := by
    ext p
    simp [mem_algHAnchors_iff c₀ hcomplete]
  rw [← List.toFinset_card_of_nodup (algHAnchors_nodup c₀ hnodup), htoFinset]
  have hpart : (Finset.univ.filter fun p : (Fin n → α) × Fin n ↦ p.1 p.2 = c₀) =
      Finset.univ.biUnion fun i : Fin n ↦
        (Finset.univ.filter fun s : Fin n → α ↦ s i = c₀).image fun s ↦ (s, i) := by
    ext ⟨s, i⟩
    simp
  rw [hpart, Finset.card_biUnion]
  · calc ∑ i : Fin n, ((Finset.univ.filter fun s : Fin n → α ↦ s i = c₀).image
            fun s ↦ (s, i)).card
        = ∑ _i : Fin n, Fintype.card α ^ (n - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
          exact card_seq_fix_pos c₀ i
      _ = n * Fintype.card α ^ (n - 1) := by simp
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hpi hpj
    obtain ⟨_, _, rfl⟩ := hpi
    obtain ⟨_, _, heq⟩ := hpj
    exact hij (congrArg Prod.snd heq).symm

/-- **Lemma 4 (`lem:int-1-optimal`)**: For any ordering `σ` of `α` and any complete duplicate-free
enumeration `order` of `α^n`, the bucketing function `f = algH hα σ order` satisfies:
(i) every bucket `b ∈ {1, …, n |α|^{n-1}}` contains exactly `|α|` sequences,
(ii) `|f(s)| = n` for every `s ∈ α^n`, and
(iii) the total number of allocated buckets (all belonging to `{1, …, n |α|^{n-1}}`) is
`n |α|^{n-1}`. -/
theorem algH_optimal {n : ℕ} (hα : 0 < Fintype.card α)
    (σ : Fin (Fintype.card α) ≃ α) {order : List (Fin n → α)}
    (hnodup : order.Nodup) (hcomplete : ∀ s : Fin n → α, s ∈ order) :
    (∀ b ∈ Finset.Icc 1 (n * Fintype.card α ^ (n - 1)),
      (Finset.univ.filter fun s : Fin n → α ↦ b ∈ algH hα σ order s).card = Fintype.card α) ∧
    (∀ s : Fin n → α, (algH hα σ order s).card = n) ∧
    (∀ s : Fin n → α, algH hα σ order s ⊆ Finset.Icc 1 (n * Fintype.card α ^ (n - 1))) ∧
    (Finset.Icc 1 (n * Fintype.card α ^ (n - 1))).card = n * Fintype.card α ^ (n - 1) ∧
    (algHRun hα σ order).2 = 1 + n * Fintype.card α ^ (n - 1) := by
  let c₀ : α := σ ⟨0, hα⟩
  let A := algHAnchors c₀ order
  have hlen : A.length = n * Fintype.card α ^ (n - 1) :=
    length_algHAnchors c₀ hnodup hcomplete
  have hAnodup : A.Nodup := algHAnchors_nodup c₀ hnodup
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i) Each bucket b ∈ [1, n |α|^{n-1}] contains |α| sequences.
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hklt : b - 1 < A.length := by omega
    let p := A[b - 1]
    have hpmem : p ∈ A := List.getElem_mem hklt
    have hpc : p.1 p.2 = c₀ := (mem_algHAnchors_iff c₀ hcomplete p).mp hpmem
    have hfilt : (Finset.univ.filter fun s : Fin n → α ↦ b ∈ algH hα σ order s) =
        Finset.univ.image (Function.update p.1 p.2) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        mem_algH_iff hα σ order]
      constructor
      · rintro ⟨k, hbk, hupd⟩
        have hk_eq : k.1 = b - 1 := by omega
        have hp_eq : A[k.1] = p := by simp [p, hk_eq]
        rw [hp_eq] at hupd
        refine ⟨s p.2, ?_⟩
        rw [← hupd, Function.update_idem, Function.update_eq_self]
      · rintro ⟨c, rfl⟩
        refine ⟨⟨b - 1, hklt⟩, by dsimp only; omega, ?_⟩
        change Function.update (Function.update p.1 p.2 c) p.2 c₀ = p.1
        rw [Function.update_idem, ← hpc, Function.update_eq_self]
    rw [hfilt, Finset.card_image_of_injective _ (Function.update_injective p.1 p.2),
      Finset.card_univ]
  · -- (ii) Every sequence s lies in exactly n buckets.
    intro s
    have hidx : ∀ i : Fin n, ∃ k : Fin A.length, A[k.1] = (Function.update s i c₀, i) := by
      intro i
      have hmem : (Function.update s i c₀, i) ∈ A :=
        (mem_algHAnchors_iff c₀ hcomplete _).mpr (by simp)
      obtain ⟨k, hklt, hkeq⟩ := List.getElem_of_mem hmem
      exact ⟨⟨k, hklt⟩, hkeq⟩
    choose idx hidx_eq using hidx
    have hset : algH hα σ order s = Finset.univ.image (fun i : Fin n ↦ 1 + (idx i).1) := by
      ext b
      simp only [mem_algH_iff hα σ order, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl, hupd⟩
        refine ⟨(A[k.1]).2, ?_⟩
        have heq_entry : A[(idx (A[k.1]).2).1] = A[k.1] := by
          rw [hidx_eq, hupd, Prod.eta]
        have hk_eq : (idx (A[k.1]).2).1 = k.1 :=
          (List.Nodup.getElem_inj_iff hAnodup).mp heq_entry
        omega
      · rintro ⟨i, rfl⟩
        refine ⟨idx i, rfl, ?_⟩
        change Function.update s (A[(idx i).1]).2 c₀ = (A[(idx i).1]).1
        rw [hidx_eq]
    have hinj : Function.Injective (fun i : Fin n ↦ 1 + (idx i).1) := by
      intro i j hij
      dsimp only at hij
      have hk : idx i = idx j := Fin.ext (by omega)
      have h1 := hidx_eq i
      have h2 := hidx_eq j
      rw [hk] at h1
      exact congrArg Prod.snd (h1.symm.trans h2)
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · -- All buckets assigned lie in {1, ..., n |α|^{n-1}}.
    intro s b hb
    rw [mem_algH_iff] at hb
    obtain ⟨k, rfl, _⟩ := hb
    rw [Finset.mem_Icc]
    have hklt : k.1 < A.length := k.2
    omega
  · -- Cardinality of {1, ..., n |α|^{n-1}}.
    simp
  · -- Final counter equals 1 + n |α|^{n-1}.
    rw [algHRun, algHRun_eq_applyAnchors, applyAnchors_snd]
    exact congrArg (1 + ·) hlen

/-- **Lemma 5 (`lem:int-1-sensitive`)**: For `0 < n`, `0 < |α|`, any ordering `σ` of `α`, and any
complete enumeration `order` of `α^n`, the bucketing function `algH hα σ order` constructed by
Algorithm H is `(1, 2)`-sensitive. -/
theorem algH_isLSB {n : ℕ} (hn : 0 < n) (hα : 0 < Fintype.card α)
    (σ : Fin (Fintype.card α) ≃ α) {order : List (Fin n → α)}
    (hcomplete : ∀ s : Fin n → α, s ∈ order) :
    IsLSB (algH hα σ order) 1 2 := by
  let c₀ : α := σ ⟨0, hα⟩
  let A := algHAnchors c₀ order
  refine ⟨?_, ?_⟩
  · -- LSB-property (1): edit(s, t) ≤ 1 → f(s) ∩ f(t) ≠ ∅.
    intro s t hdist
    have hham : hammingDist s t ≤ 1 := seqEditDist_le_one_iff_hammingDist_le_one.mp hdist
    have hex_pos : ∃ i : Fin n, Function.update s i c₀ = Function.update t i c₀ := by
      by_cases hst : s = t
      · subst hst; exact ⟨⟨0, hn⟩, rfl⟩
      · have hpos : 0 < hammingDist s t := hammingDist_pos.mpr hst
        have h1 : (Finset.univ.filter fun i : Fin n ↦ s i ≠ t i).card = 1 := by
          change hammingDist s t = 1; omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
        refine ⟨i, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
          by_contra hne
          have hmem : j ∈ Finset.univ.filter fun k : Fin n ↦ s k ≠ t k := by simp [hne]
          rw [hi, Finset.mem_singleton] at hmem
          exact hji hmem
    obtain ⟨i, hupd⟩ := hex_pos
    have hmem : (Function.update s i c₀, i) ∈ A :=
      (mem_algHAnchors_iff c₀ hcomplete _).mpr (by simp)
    obtain ⟨k, hklt, hkeq⟩ := List.getElem_of_mem hmem
    refine ⟨1 + k, ?_, ?_⟩
    · rw [mem_algH_iff]
      exact ⟨⟨k, hklt⟩, rfl, by change Function.update s (A[k]).2 c₀ = (A[k]).1; rw [hkeq]⟩
    · rw [mem_algH_iff]
      exact ⟨⟨k, hklt⟩, rfl,
        by change Function.update t (A[k]).2 c₀ = (A[k]).1; rw [hkeq, ← hupd]⟩
  · -- LSB-property (2): edit(s, t) ≥ 2 → Disjoint (f s) (f t).
    intro s t hdist
    rw [Finset.disjoint_left]
    intro b hbs hbt
    rw [mem_algH_iff] at hbs hbt
    obtain ⟨k₁, hb₁, hupd₁⟩ := hbs
    obtain ⟨k₂, hb₂, hupd₂⟩ := hbt
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    let i := (A[k₁.1]).2
    have hagree : ∀ j : Fin n, j ≠ i → s j = t j := by
      intro j hji
      have h1 : Function.update s i c₀ j = Function.update t i c₀ j :=
        congrFun (hupd₁.trans hupd₂.symm) j
      simpa only [Function.update_of_ne hji] using h1
    have hsub : (Finset.univ.filter fun j : Fin n ↦ s j ≠ t j) ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact (Finset.mem_filter.mp hj).2 (hagree j hne)
    have hham : hammingDist s t ≤ 1 := by
      calc hammingDist s t ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton i
    have hle1 : seqEditDist s t ≤ 1 := seqEditDist_le_one_iff_hammingDist_le_one.mpr hham
    omega

/-- **Theorem 1 (`thm:ints-1`)**: For `0 < n` and `|α| > 1`, with bucket set
`B = Fin (n * |α|^{n-1})`, there exists a `(1, 2)`-sensitive bucketing function `f : α^n → P(B)`
with `|f(s)| = n` for every `s ∈ α^n`. Moreover, no `(1, 2)`-sensitive bucketing function exists
with fewer than `n * |α|^{n-1}` buckets or with `|f(s)| < n` for any `s ∈ α^n`. -/
theorem exists_optimal_one_two_lsb {n : ℕ} (hn : 0 < n) (hα : 1 < Fintype.card α) :
    (∃ f : (Fin n → α) → Finset (Fin (n * Fintype.card α ^ (n - 1))),
      IsLSB f 1 2 ∧ ∀ s : Fin n → α, (f s).card = n) ∧
    (∀ (B : Type*) [Fintype B] (f : (Fin n → α) → Finset B),
      IsLSB f 1 2 → n * Fintype.card α ^ (n - 1) ≤ Fintype.card B ∧ ∀ s, n ≤ (f s).card) := by
  classical
  refine ⟨?_, fun B _ f hf ↦ ⟨hf.card_buckets_ge hα, hf.card_ge_length hα⟩⟩
  have hα_pos : 0 < Fintype.card α := by omega
  let σ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let order : List (Fin n → α) := (Finset.univ : Finset (Fin n → α)).toList
  have hnodup : order.Nodup := Finset.nodup_toList _
  have hcomplete : ∀ s : Fin n → α, s ∈ order := fun s ↦
    Finset.mem_toList.mpr (Finset.mem_univ s)
  have hopt := algH_optimal hα_pos σ hnodup hcomplete
  have hlsb := algH_isLSB hn hα_pos σ hcomplete
  let m : ℕ := n * Fintype.card α ^ (n - 1)
  let f : (Fin n → α) → Finset (Fin m) := fun s ↦
    Finset.univ.filter fun b : Fin m ↦ b.1 + 1 ∈ algH hα_pos σ order s
  have hmem_f : ∀ s (b : Fin m), b ∈ f s ↔ b.1 + 1 ∈ algH hα_pos σ order s := fun s b ↦ by
    simp [f]
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro s t hdist
    obtain ⟨b, hbs, hbt⟩ := hlsb.near s t hdist
    have hb_icc := Finset.mem_Icc.mp (hopt.2.2.1 s hbs)
    refine ⟨⟨b - 1, by omega⟩, ?_, ?_⟩
    · rw [hmem_f]; simpa [Nat.sub_add_cancel hb_icc.1] using hbs
    · rw [hmem_f]; simpa [Nat.sub_add_cancel hb_icc.1] using hbt
  · intro s t hdist
    rw [Finset.disjoint_left]
    intro b hbs hbt
    rw [hmem_f] at hbs hbt
    exact Finset.disjoint_left.mp (hlsb.far s t hdist) hbs hbt
  · intro s
    have hbij : (f s).card = (algH hα_pos σ order s).card := by
      refine Finset.card_bij (fun b _ ↦ b.1 + 1) ?_ ?_ ?_
      · intro b hb; exact (hmem_f s b).mp hb
      · intro b₁ _ b₂ _ heq; exact Fin.ext (by omega)
      · intro k hk
        have hk_icc := Finset.mem_Icc.mp (hopt.2.2.1 s hk)
        refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp only; omega⟩
        rw [hmem_f]
        simpa [Nat.sub_add_cancel hk_icc.1] using hk
    rw [hbij, hopt.2.1 s]

end AlgorithmH

end Papers.arxiv_2206_03097
