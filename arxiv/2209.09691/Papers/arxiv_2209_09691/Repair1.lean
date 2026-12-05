module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo
   Bai, Hanxu Hou, "Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower
   Repair Bandwidth", arXiv:2209.09691 (v1), https://arxiv.org/abs/2209.09691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09691.Code1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Request-List Linear Repair Builder and Active Piggyback Cell Decomposition

This module provides the shared linear-repair and active-cell infrastructure for Section III of
Shi, Jiang, Huang, Bai, and Hou (`arXiv:2209.09691v1`) on the first
piggybacking code `\mathcal{C}_1(n, k, m, L)`:

* **Request-list linear repair builder** (`hasLinearRepair_of_requests`): any list of surviving
  helper cell projections equipped with an `F`-linear decoder induces `TauCeti.HasLinearRepair`
  with total symbol download equal to the list length.
* **Active piggyback cell decomposition** (`piggyback1Cells`, `length_piggyback1Cells`,
  `sum_piggyback1Cells`, `nodup_row_piggyback1Cells`): explicit list of active `(row, col)` cells
  whose codeword entries sum to `piggyback1 hMDS hdim a α β`, with exact length
  `piggyback1TermCount n k m L α β` and pairwise distinct row coordinates.

## Main declarations

* `Papers.arxiv_2209_09691.reqCount`,
  `Papers.arxiv_2209_09691.hasLinearRepair_of_requests`:
  per-node request counting and linear repair scheme construction from helper cell lists.
* `Papers.arxiv_2209_09691.piggyback1Cells`,
  `Papers.arxiv_2209_09691.length_piggyback1Cells`,
  `Papers.arxiv_2209_09691.sum_piggyback1Cells`,
  `Papers.arxiv_2209_09691.nodup_row_piggyback1Cells`:
  active cell list for `piggyback1`, its cardinality, codeword sum identity, and row uniqueness.
* `Papers.arxiv_2209_09691.restCells`,
  `Papers.arxiv_2209_09691.restCells_props_of_nodup`:
  surviving-node cell filtering and sum/length extraction under row uniqueness.

## Source correspondence

* `piggyback-v9.tex`:
  * Section III (, lines 344–347) and Section II (, ,
    lines 237–256): active cell decomposition of the piggyback functions `g(\alpha, \beta)`.
  * Section III.A–B (, , lines 348–442): surviving-node cell
    extraction for data-node and parity-node repair.

## Formalization Notes

* None in this module (see `DataRepair1.lean` and `ParityRepair1.lean` for Section III.A–B
  algorithm and Example 1 errata notes).
-/

@[expose] public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Request-list linear repair builder -/

section RequestRepair

variable {F : Type*} [Field F] {n m : ℕ}

/-- Number of symbol requests directed to node `i : Fin n` in request list `reqs`. -/
def reqCount (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (i : Fin n) : ℕ :=
  (reqs.filter (fun r ↦ decide (r.1 = i))).length

private lemma reqCount_nil (i : Fin n) :
    reqCount ([] : List (Fin n × ((Fin m → F) →ₗ[F] F))) i = 0 := rfl

private lemma reqCount_cons (r : Fin n × ((Fin m → F) →ₗ[F] F))
    (rs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (i : Fin n) :
    reqCount (r :: rs) i = if r.1 = i then reqCount rs i + 1 else reqCount rs i := by
  dsimp [reqCount]
  rw [List.filter_cons]
  by_cases h : r.1 = i
  · simp [h]
  · simp [h]

private lemma sum_reqCount_compl (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (t : Fin n)
    (hsurv : ∀ r ∈ reqs, r.1 ≠ t) :
    ∑ i : ({t}ᶜ : Set (Fin n)), reqCount reqs i.1 = reqs.length := by
  induction reqs with
  | nil =>
    simp [reqCount_nil]
  | cons r rs ih =>
    have hr_ne : r.1 ≠ t := hsurv r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, r'.1 ≠ t := fun r' hr' ↦ hsurv r' (List.mem_cons_of_mem _ hr')
    simp_rw [reqCount_cons]
    have hsplit : (∑ i : ({t}ᶜ : Set (Fin n)),
        if r.1 = i.1 then reqCount rs i.1 + 1 else reqCount rs i.1) =
        (∑ i : ({t}ᶜ : Set (Fin n)), reqCount rs i.1) +
        (∑ i : ({t}ᶜ : Set (Fin n)), if r.1 = i.1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h1 : (∑ i : ({t}ᶜ : Set (Fin n)), if r.1 = i.1 then (1 : ℕ) else 0) = 1 := by
      rw [← Finset.card_filter]
      have hset : (Finset.univ.filter fun i : ({t}ᶜ : Set (Fin n)) ↦ r.1 = i.1) =
          {⟨r.1, hr_ne⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.ext_iff]
        exact eq_comm
      rw [hset, Finset.card_singleton]
    rw [hsplit, ih hrs, h1, List.length_cons]

private def reqHelperFun : (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) → (i : Fin n) →
    (Fin m → F) → (Fin (reqCount reqs i) → F)
  | [], _, _, k => Fin.elim0 (Fin.cast (reqCount_nil _) k)
  | r :: rs, i, v, k =>
    if h : r.1 = i then
      if hk0 : k.1 = 0 then r.2 v
      else reqHelperFun rs i v ⟨k.1 - 1, by
        have hk : k.1 < reqCount rs i + 1 :=
          Nat.lt_of_lt_of_eq k.2 (by rw [reqCount_cons]; simp [h])
        omega⟩
    else
      reqHelperFun rs i v ⟨k.1,
        Nat.lt_of_lt_of_eq k.2 (by rw [reqCount_cons]; simp [h])⟩

private lemma reqHelperFun_add (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (i : Fin n)
    (v₁ v₂ : Fin m → F) :
    reqHelperFun reqs i (v₁ + v₂) = reqHelperFun reqs i v₁ + reqHelperFun reqs i v₂ := by
  induction reqs with
  | nil =>
    ext k
    exact Fin.elim0 (Fin.cast (reqCount_nil _) k)
  | cons r rs ih =>
    ext k
    simp only [Pi.add_apply, reqHelperFun]
    split_ifs with h hk0
    · exact map_add r.2 v₁ v₂
    · exact congrFun ih _
    · exact congrFun ih _

private lemma reqHelperFun_smul (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (i : Fin n)
    (c : F) (v : Fin m → F) :
    reqHelperFun reqs i (c • v) = c • reqHelperFun reqs i v := by
  induction reqs with
  | nil =>
    ext k
    exact Fin.elim0 (Fin.cast (reqCount_nil _) k)
  | cons r rs ih =>
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, reqHelperFun]
    split_ifs with h hk0
    · exact map_smul r.2 c v
    · exact congrFun ih _
    · exact congrFun ih _

private def reqHelper (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (i : Fin n) :
    (Fin m → F) →ₗ[F] (Fin (reqCount reqs i) → F) where
  toFun := reqHelperFun reqs i
  map_add' := reqHelperFun_add reqs i
  map_smul' := reqHelperFun_smul reqs i

private def reqGatherTail (r : Fin n × ((Fin m → F) →ₗ[F] F))
    (rs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (t : Fin n)
    (f : ∀ i : ({t}ᶜ : Set (Fin n)), Fin (reqCount (r :: rs) i.1) → F)
    (i : ({t}ᶜ : Set (Fin n))) (k : Fin (reqCount rs i.1)) : F :=
  if h : r.1 = i.1 then
    f i ⟨k.1 + 1, by
      rw [reqCount_cons]; simp only [h, ite_true]; exact Nat.add_lt_add_right k.2 1⟩
  else
    f i ⟨k.1, by rw [reqCount_cons]; simp only [h, ite_false]; exact k.2⟩

private def reqGatherFun : (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) → (t : Fin n) →
    (∀ r ∈ reqs, r.1 ≠ t) →
    (∀ i : ({t}ᶜ : Set (Fin n)), Fin (reqCount reqs i.1) → F) → (Fin reqs.length → F)
  | [], _, _, _, idx => Fin.elim0 idx
  | r :: rs, t, hsurv, f, idx =>
    let i₀ : ({t}ᶜ : Set (Fin n)) := ⟨r.1, hsurv r List.mem_cons_self⟩
    let hrs : ∀ r' ∈ rs, r'.1 ≠ t := fun r' hr' ↦ hsurv r' (List.mem_cons_of_mem _ hr')
    if h0 : idx.1 = 0 then
      f i₀ ⟨0, by rw [reqCount_cons]; simp [i₀]⟩
    else
      reqGatherFun rs t hrs (reqGatherTail r rs t f)
        ⟨idx.1 - 1, by have hidx := idx.2; simp only [List.length_cons] at hidx; omega⟩

private lemma reqGatherFun_add (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (t : Fin n)
    (hsurv : ∀ r ∈ reqs, r.1 ≠ t)
    (f₁ f₂ : ∀ i : ({t}ᶜ : Set (Fin n)), Fin (reqCount reqs i.1) → F) :
    reqGatherFun reqs t hsurv (f₁ + f₂) =
      reqGatherFun reqs t hsurv f₁ + reqGatherFun reqs t hsurv f₂ := by
  induction reqs with
  | nil =>
    ext idx
    exact Fin.elim0 idx
  | cons r rs ih =>
    ext idx
    let hrs : ∀ r' ∈ rs, r'.1 ≠ t := fun r' hr' ↦ hsurv r' (List.mem_cons_of_mem _ hr')
    have htail : reqGatherTail r rs t (f₁ + f₂) =
        reqGatherTail r rs t f₁ + reqGatherTail r rs t f₂ := by
      ext i k
      dsimp [reqGatherTail]
      split_ifs <;> rfl
    simp only [Pi.add_apply, reqGatherFun]
    split_ifs with h0
    · rfl
    · rw [htail, ih hrs]
      rfl

private lemma reqGatherFun_smul (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (t : Fin n)
    (hsurv : ∀ r ∈ reqs, r.1 ≠ t) (c : F)
    (f : ∀ i : ({t}ᶜ : Set (Fin n)), Fin (reqCount reqs i.1) → F) :
    reqGatherFun reqs t hsurv (c • f) = c • reqGatherFun reqs t hsurv f := by
  induction reqs with
  | nil =>
    ext idx
    exact Fin.elim0 idx
  | cons r rs ih =>
    ext idx
    let hrs : ∀ r' ∈ rs, r'.1 ≠ t := fun r' hr' ↦ hsurv r' (List.mem_cons_of_mem _ hr')
    have htail : reqGatherTail r rs t (c • f) = c • reqGatherTail r rs t f := by
      ext i k
      dsimp [reqGatherTail]
      split_ifs <;> rfl
    simp only [Pi.smul_apply, smul_eq_mul, reqGatherFun]
    split_ifs with h0
    · rfl
    · rw [htail, ih hrs]
      rfl

private def reqGather (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (t : Fin n)
    (hsurv : ∀ r ∈ reqs, r.1 ≠ t) :
    (∀ i : ({t}ᶜ : Set (Fin n)), Fin (reqCount reqs i.1) → F) →ₗ[F] (Fin reqs.length → F) where
  toFun := reqGatherFun reqs t hsurv
  map_add' := reqGatherFun_add reqs t hsurv
  map_smul' := reqGatherFun_smul reqs t hsurv

private lemma reqGather_apply (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F))) (t : Fin n)
    (hsurv : ∀ r ∈ reqs, r.1 ≠ t) (c : Fin n → (Fin m → F)) :
    reqGather reqs t hsurv (fun i ↦ reqHelper reqs i.1 (c i.1)) =
      fun idx : Fin reqs.length ↦ (reqs[idx]).2 (c (reqs[idx]).1) := by
  induction reqs with
  | nil =>
    ext idx
    exact Fin.elim0 idx
  | cons r rs ih =>
    ext idx
    let hrs : ∀ r' ∈ rs, r'.1 ≠ t := fun r' hr' ↦ hsurv r' (List.mem_cons_of_mem _ hr')
    simp only [reqGather, LinearMap.coe_mk, AddHom.coe_mk, reqGatherFun]
    split_ifs with h0
    · have hidx0 : idx = ⟨0, Nat.zero_lt_succ rs.length⟩ := Fin.ext h0
      subst hidx0
      simp [reqHelper, reqHelperFun]
    · have htail : reqGatherTail r rs t (fun i ↦ reqHelper (r :: rs) i.1 (c i.1)) =
          fun i : ({t}ᶜ : Set (Fin n)) ↦ reqHelper rs i.1 (c i.1) := by
        ext i k
        dsimp [reqGatherTail]
        split_ifs with h
        · simp only [reqHelper, LinearMap.coe_mk, AddHom.coe_mk, reqHelperFun, h,
            ↓reduceDIte, Nat.succ_ne_zero]
          rfl
        · simp only [reqHelper, LinearMap.coe_mk, AddHom.coe_mk, reqHelperFun, h, ↓reduceDIte]
      change reqGather rs t hrs (reqGatherTail r rs t (fun i ↦ reqHelper (r :: rs) i.1 (c i.1)))
        ⟨idx.1 - 1, _⟩ = (r :: rs)[idx].2 (c (r :: rs)[idx].1)
      rw [htail, ih hrs]
      have hidx_eq : idx = (⟨idx.1 - 1, by
          have hidx := idx.2; simp only [List.length_cons] at hidx; omega⟩ : Fin rs.length).succ :=
        Fin.ext (by dsimp; omega)
      conv_rhs => rw [hidx_eq]
      rfl

/-- Any list `reqs` of surviving-node linear cell projections accompanied by an `F`-linear decoder
`dec` induces a linear exact-repair scheme `TauCeti.HasLinearRepair C t {t}ᶜ β` with total
download `∑ i : ({t}ᶜ : Set (Fin n)), β i = reqs.length`. -/
theorem hasLinearRepair_of_requests (C : TauCeti.LinearArrayCode F (Fin n) (Fin m)) (t : Fin n)
    (reqs : List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (hsurv : ∀ r ∈ reqs, r.1 ≠ t)
    (dec : (Fin reqs.length → F) →ₗ[F] (Fin m → F))
    (hdec : ∀ c ∈ C, dec (fun idx : Fin reqs.length ↦ (reqs[idx]).2 (c (reqs[idx]).1)) = c t) :
    ∃ β : ({t}ᶜ : Set (Fin n)) → ℕ,
      TauCeti.HasLinearRepair C t {t}ᶜ β ∧
      ∑ i : ({t}ᶜ : Set (Fin n)), β i = reqs.length := by
  refine ⟨fun i ↦ reqCount reqs i.1, ⟨Set.notMem_compl_iff.mpr (Set.mem_singleton t), ?_⟩,
    sum_reqCount_compl reqs t hsurv⟩
  refine ⟨fun i ↦ reqHelper reqs i.1, dec.comp (reqGather reqs t hsurv), fun c hc ↦ ?_⟩
  rw [LinearMap.comp_apply, reqGather_apply]
  exact hdec c hc

end RequestRepair

section Projections

/-- Linear projection extracting column `col : Fin m` from a node's `m`-symbol column vector. -/
def colProj (F : Type*) [Semiring F] {m : ℕ} (col : Fin m) : (Fin m → F) →ₗ[F] F where
  toFun v := v col
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem colProj_apply {F : Type*} [Semiring F] {m : ℕ} (col : Fin m) (v : Fin m → F) :
    colProj F col v = v col := rfl

end Projections

section RequestSplit

variable {F : Type*} [Field F] {n m : ℕ}

/-- Linear projection onto the left component of a concatenated request list `l₁ ++ l₂`. -/
def splitAppendLeft {α : Type*} (l₁ l₂ : List α) :
    (Fin (l₁ ++ l₂).length → F) →ₗ[F] (Fin l₁.length → F) where
  toFun v i := v ⟨i.1, by rw [List.length_append]; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem splitAppendLeft_apply {α : Type*} (l₁ l₂ : List α)
    (v : Fin (l₁ ++ l₂).length → F) (i : Fin l₁.length) :
    splitAppendLeft l₁ l₂ v i = v ⟨i.1, by rw [List.length_append]; omega⟩ := rfl

/-- Linear projection onto the right component of a concatenated request list `l₁ ++ l₂`. -/
def splitAppendRight {α : Type*} (l₁ l₂ : List α) :
    (Fin (l₁ ++ l₂).length → F) →ₗ[F] (Fin l₂.length → F) where
  toFun v j := v ⟨l₁.length + j.1, by rw [List.length_append]; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem splitAppendRight_apply {α : Type*} (l₁ l₂ : List α)
    (v : Fin (l₁ ++ l₂).length → F) (j : Fin l₂.length) :
    splitAppendRight l₁ l₂ v j = v ⟨l₁.length + j.1, by rw [List.length_append]; omega⟩ := rfl

/-- Starting index in `l.flatMap g` of the `i`-th sublist `g l[i]`. -/
def flatMapOffset {α β : Type*} : (l : List β) → (g : β → List α) → Fin l.length → ℕ
  | [], _, i => Fin.elim0 i
  | b :: bs, g, i => Fin.cases 0 (fun j ↦ (g b).length + flatMapOffset bs g j) i

/-- Index bound `flatMapOffset l g i + k < (l.flatMap g).length`. -/
lemma flatMapOffset_lt {α β : Type*} : (l : List β) → (g : β → List α) →
    (i : Fin l.length) → (k : Fin (g l[i]).length) →
    flatMapOffset l g i + k.1 < (l.flatMap g).length
  | [], _, i, _ => Fin.elim0 i
  | b :: bs, g, ⟨0, hi⟩, k => by
    change Fin.cases 0 (fun j ↦ (g b).length + flatMapOffset bs g j) (0 : Fin (bs.length + 1)) +
      k.1 < (g b ++ bs.flatMap g).length
    rw [Fin.cases_zero, zero_add, List.length_append]
    have hk : k.1 < (g b).length := k.2
    omega
  | b :: bs, g, ⟨idx + 1, hi⟩, k => by
    change Fin.cases 0 (fun j ↦ (g b).length + flatMapOffset bs g j)
      (⟨idx, Nat.lt_of_succ_lt_succ hi⟩ : Fin bs.length).succ + k.1 < (g b ++ bs.flatMap g).length
    rw [Fin.cases_succ, List.length_append]
    have hj := flatMapOffset_lt bs g ⟨idx, Nat.lt_of_succ_lt_succ hi⟩ k
    omega

/-- Indexing `l.flatMap g` at `flatMapOffset l g i + k` yields `(g l[i])[k]`. -/
lemma flatMap_get_offset {α β : Type*} : (l : List β) → (g : β → List α) →
    (i : Fin l.length) → (k : Fin (g l[i]).length) →
    (l.flatMap g)[flatMapOffset l g i + k.1]'(flatMapOffset_lt l g i k) = (g l[i])[k]
  | [], _, i, _ => Fin.elim0 i
  | b :: bs, g, ⟨0, hi⟩, k => by
    have hoff : flatMapOffset (b :: bs) g ⟨0, hi⟩ + k.1 = k.1 := by
      change Fin.cases 0 (fun j ↦ (g b).length + flatMapOffset bs g j)
        (0 : Fin (bs.length + 1)) + k.1 = k.1
      rw [Fin.cases_zero, zero_add]
    simp only [List.flatMap_cons, hoff]
    exact List.getElem_append_left k.2
  | b :: bs, g, ⟨idx + 1, hi⟩, k => by
    let j : Fin bs.length := ⟨idx, Nat.lt_of_succ_lt_succ hi⟩
    have hoff : flatMapOffset (b :: bs) g ⟨idx + 1, hi⟩ + k.1 =
        (g b).length + (flatMapOffset bs g j + k.1) := by
      change Fin.cases 0 (fun j ↦ (g b).length + flatMapOffset bs g j) j.succ + k.1 = _
      rw [Fin.cases_succ, add_assoc]
    simp only [List.flatMap_cons, hoff]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    have hsub : (g b).length + (flatMapOffset bs g j + k.1) - (g b).length =
        flatMapOffset bs g j + k.1 := Nat.add_sub_cancel_left _ _
    simp_rw [hsub]
    exact flatMap_get_offset bs g j k

/-- `F`-linear decomposition of a vector indexed by `l.flatMap g` into its block components. -/
def splitFlatMap {α β : Type*} (l : List β) (g : β → List α) :
    (Fin (l.flatMap g).length → F) →ₗ[F] (∀ i : Fin l.length, Fin (g l[i]).length → F) where
  toFun v i k := v ⟨flatMapOffset l g i + k.1, flatMapOffset_lt l g i k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem splitFlatMap_apply {α β : Type*} (l : List β) (g : β → List α)
    (v : Fin (l.flatMap g).length → F) (i : Fin l.length) (k : Fin (g l[i]).length) :
    splitFlatMap l g v i k = v ⟨flatMapOffset l g i + k.1, flatMapOffset_lt l g i k⟩ := rfl

/-- Evaluation of `splitFlatMap l g` on the left block of `(l.flatMap g) ++ l₂`. -/
lemma splitFlatMap_obs_left {β : Type*} {n m : ℕ} (l : List β)
    (g : β → List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (l₂ : List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (c : Fin n → (Fin m → F))
    (obs : Fin (l.flatMap g ++ l₂).length → F)
    (hobs : ∀ idx : Fin (l.flatMap g ++ l₂).length,
      obs idx = ((l.flatMap g ++ l₂)[idx]).2 (c ((l.flatMap g ++ l₂)[idx]).1))
    (i : Fin l.length) (k : Fin (g l[i]).length) :
    splitFlatMap l g (splitAppendLeft (l.flatMap g) l₂ obs) i k =
      ((g l[i])[k]).2 (c ((g l[i])[k]).1) := by
  dsimp [splitFlatMap, splitAppendLeft]
  rw [hobs]
  have hlt := flatMapOffset_lt l g i k
  have hget := flatMap_get_offset l g i k
  have heq : (l.flatMap g ++ l₂)[flatMapOffset l g i + k.1]'(
      by rw [List.length_append]; omega) = (g l[i])[k] := by
    rw [List.getElem_append_left hlt, hget]
  simp only [heq, Fin.getElem_fin]

/-- Evaluation of `splitFlatMap l g` on the right block of `l₁ ++ (l.flatMap g)`. -/
lemma splitFlatMap_obs_right {β : Type*} {n m : ℕ}
    (l₁ : List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (l : List β) (g : β → List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (c : Fin n → (Fin m → F))
    (obs : Fin (l₁ ++ l.flatMap g).length → F)
    (hobs : ∀ idx : Fin (l₁ ++ l.flatMap g).length,
      obs idx = ((l₁ ++ l.flatMap g)[idx]).2 (c ((l₁ ++ l.flatMap g)[idx]).1))
    (i : Fin l.length) (k : Fin (g l[i]).length) :
    splitFlatMap l g (splitAppendRight l₁ (l.flatMap g) obs) i k =
      ((g l[i])[k]).2 (c ((g l[i])[k]).1) := by
  dsimp [splitFlatMap, splitAppendRight]
  rw [hobs]
  have hlt := flatMapOffset_lt l g i k
  have hget := flatMap_get_offset l g i k
  have heq : (l₁ ++ l.flatMap g)[l₁.length + (flatMapOffset l g i + k.1)]'(
      by rw [List.length_append]; omega) = (g l[i])[k] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact hget
  simp only [heq, Fin.getElem_fin]

/-- Evaluation of `splitFlatMap l g` on the middle block of `l₁ ++ ((l.flatMap g) ++ l₃)`. -/
lemma splitFlatMap_obs_mid {β : Type*} {n m : ℕ}
    (l₁ : List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (l : List β) (g : β → List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (l₃ : List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (c : Fin n → (Fin m → F))
    (obs : Fin (l₁ ++ (l.flatMap g ++ l₃)).length → F)
    (hobs : ∀ idx : Fin (l₁ ++ (l.flatMap g ++ l₃)).length,
      obs idx = ((l₁ ++ (l.flatMap g ++ l₃))[idx]).2
        (c ((l₁ ++ (l.flatMap g ++ l₃))[idx]).1))
    (i : Fin l.length) (k : Fin (g l[i]).length) :
    splitFlatMap l g
      (splitAppendLeft (l.flatMap g) l₃ (splitAppendRight l₁ (l.flatMap g ++ l₃) obs)) i k =
      ((g l[i])[k]).2 (c ((g l[i])[k]).1) := by
  dsimp [splitFlatMap, splitAppendLeft, splitAppendRight]
  rw [hobs]
  have hlt := flatMapOffset_lt l g i k
  have hget := flatMap_get_offset l g i k
  have heq : (l₁ ++ (l.flatMap g ++ l₃))[l₁.length + (flatMapOffset l g i + k.1)]'(
      by rw [List.length_append, List.length_append]; omega) = (g l[i])[k] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hlt]
    exact hget
  simp only [heq, Fin.getElem_fin]

/-- Evaluation of `splitFlatMap l g` on the tail block of `l₁ ++ (l₂ ++ (l.flatMap g))`. -/
lemma splitFlatMap_obs_tail {β : Type*} {n m : ℕ}
    (l₁ l₂ : List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (l : List β) (g : β → List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (c : Fin n → (Fin m → F))
    (obs : Fin (l₁ ++ (l₂ ++ l.flatMap g)).length → F)
    (hobs : ∀ idx : Fin (l₁ ++ (l₂ ++ l.flatMap g)).length,
      obs idx = ((l₁ ++ (l₂ ++ l.flatMap g))[idx]).2
        (c ((l₁ ++ (l₂ ++ l.flatMap g))[idx]).1))
    (i : Fin l.length) (k : Fin (g l[i]).length) :
    splitFlatMap l g
      (splitAppendRight l₂ (l.flatMap g) (splitAppendRight l₁ (l₂ ++ l.flatMap g) obs)) i k =
      ((g l[i])[k]).2 (c ((g l[i])[k]).1) := by
  dsimp [splitFlatMap, splitAppendRight]
  rw [hobs]
  have hlt := flatMapOffset_lt l g i k
  have hget := flatMap_get_offset l g i k
  have heq : (l₁ ++ (l₂ ++ l.flatMap g))[
      l₁.length + (l₂.length + (flatMapOffset l g i + k.1))]'(
      by rw [List.length_append, List.length_append]; omega) = (g l[i])[k] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact hget
  simp only [heq, Fin.getElem_fin]

/-- Locates an element `x ∈ l` and returns its index in `Fin l.length`. -/
def findRowIdx {n : ℕ} : (l : List (Fin n)) → (x : Fin n) → x ∈ l → Fin l.length
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx =>
    if h : y = x then ⟨0, Nat.zero_lt_succ ys.length⟩
    else (findRowIdx ys x ((List.mem_cons.mp hx).resolve_left (Ne.symm h))).succ

/-- Indexing `l` at `findRowIdx l x hx` returns `x`. -/
lemma getElem_findRowIdx {n : ℕ} : (l : List (Fin n)) → (x : Fin n) → (hx : x ∈ l) →
    l[findRowIdx l x hx] = x
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    dsimp [findRowIdx]
    split_ifs with h
    · exact h
    · exact getElem_findRowIdx ys x ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

end RequestSplit

/-! ### Active cell decomposition of piggyback functions -/

section PiggybackCells

/-- Active Protect Symbol cell list for `piggyback1` when `β.1 < L - 1`. -/
def piggyback1CellsLt (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) (β : Fin L) :
    List (Fin n × Fin m) :=
  (List.finRange (piggyback1Count n k m L α β)).map fun ℓ ↦
    let idx := ℓ.1 * (n - k - 1) + α.1
    let w := m - (β.1 + 1)
    (⟨(phiOffset n L β.1 + idx / w) % n, Nat.mod_lt _ (by have := α.2; omega)⟩,
     ⟨(idx % w) % m, Nat.mod_lt _ hm⟩)

/-- Defining equation for `piggyback1CellsLt`. -/
theorem piggyback1CellsLt_def (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1CellsLt n k m L hm α β =
      (List.finRange (piggyback1Count n k m L α β)).map fun ℓ ↦
        let idx := ℓ.1 * (n - k - 1) + α.1
        let w := m - (β.1 + 1)
        (⟨(phiOffset n L β.1 + idx / w) % n, Nat.mod_lt _ (by have := α.2; omega)⟩,
         ⟨(idx % w) % m, Nat.mod_lt _ hm⟩) := rfl

/-- Active Protect Symbol cell list for `piggyback1` in the final subset `β.1 = L - 1`. -/
def piggyback1ProtectCellsLast (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) (β : Fin L) :
    List (Fin n × Fin m) :=
  let c := ((m - L) * (n - k)) % (n - k - 1)
  ((List.finRange (piggyback1Count n k m L α β)).filter fun ℓ ↦
      decide ((1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ))).map
    fun ℓ ↦
      let idx := ℓ.1 * (n - k - 1) + α.1 - c
      let w := m - L
      (⟨(phiOffset n L β.1 + idx / w) % n, Nat.mod_lt _ (by have := α.2; omega)⟩,
       ⟨(idx % w) % m, Nat.mod_lt _ hm⟩)

/-- Defining equation for `piggyback1ProtectCellsLast`. -/
theorem piggyback1ProtectCellsLast_def (n k m L : ℕ) (hm : 0 < m)
    (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1ProtectCellsLast n k m L hm α β =
      let c := ((m - L) * (n - k)) % (n - k - 1)
      ((List.finRange (piggyback1Count n k m L α β)).filter fun ℓ ↦
          decide ((1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ))).map
        fun ℓ ↦
          let idx := ℓ.1 * (n - k - 1) + α.1 - c
          let w := m - L
          (⟨(phiOffset n L β.1 + idx / w) % n, Nat.mod_lt _ (by have := α.2; omega)⟩,
           ⟨(idx % w) % m, Nat.mod_lt _ hm⟩) := rfl

/-- Active parity cell list for `piggyback1` in the final subset `β.1 = L - 1`. -/
def piggyback1ParityCellsLast (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) :
    List (Fin n × Fin m) :=
  (((List.finRange (n - k)).product (List.finRange (m - L))).filter fun p ↦
      decide (p.1.1 + p.2.1 = α.1 ∨ p.1.1 + p.2.1 + 1 = α.1 + (n - k))).map
    fun p ↦
      (⟨(k + p.1.1) % n, Nat.mod_lt _ (by have := α.2; omega)⟩,
       ⟨p.2.1 % m, Nat.mod_lt _ hm⟩)

/-- Defining equation for `piggyback1ParityCellsLast`. -/
theorem piggyback1ParityCellsLast_def (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) :
    piggyback1ParityCellsLast n k m L hm α =
      (((List.finRange (n - k)).product (List.finRange (m - L))).filter fun p ↦
          decide (p.1.1 + p.2.1 = α.1 ∨ p.1.1 + p.2.1 + 1 = α.1 + (n - k))).map
        fun p ↦
          (⟨(k + p.1.1) % n, Nat.mod_lt _ (by have := α.2; omega)⟩,
           ⟨p.2.1 % m, Nat.mod_lt _ hm⟩) := rfl

/-- Active cell list `(row, col)` whose codeword entries sum to `piggyback1 hMDS hdim a α β`. -/
def piggyback1Cells (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) (β : Fin L) :
    List (Fin n × Fin m) :=
  if β.1 < L - 1 then
    piggyback1CellsLt n k m L hm α β
  else
    piggyback1ProtectCellsLast n k m L hm α β ++ piggyback1ParityCellsLast n k m L hm α

/-- Defining equation for `piggyback1Cells`. -/
theorem piggyback1Cells_def (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1Cells n k m L hm α β =
      if β.1 < L - 1 then
        piggyback1CellsLt n k m L hm α β
      else
        piggyback1ProtectCellsLast n k m L hm α β ++ piggyback1ParityCellsLast n k m L hm α := rfl

/-- Equivalence between `List.sum` over `(List.finRange N).map f` and `Finset.sum` over `Fin N`. -/
lemma list_map_finRange_sum {F : Type*} [AddCommMonoid F] {N : ℕ} (f : Fin N → F) :
    ((List.finRange N).map f).sum = ∑ i : Fin N, f i := by
  rw [← Fin.sum_ofFn]
  congr 1
  exact List.ofFn_eq_map.symm

private lemma list_map_filter_sum {α F : Type*} [AddCommMonoid F] (l : List α)
    (P : α → Prop) [DecidablePred P] (f : α → F) :
    ((l.filter (fun x ↦ decide (P x))).map f).sum =
      (l.map (fun x ↦ if P x then f x else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.map_cons]
    by_cases hx : P x
    · simp [hx, List.map_cons, List.sum_cons, ih]
    · simp [hx, List.sum_cons, ih]

private lemma list_map_filter_finRange_sum {F : Type*} [AddCommMonoid F] {N : ℕ}
    (P : Fin N → Prop) [DecidablePred P] (f : Fin N → F) :
    (((List.finRange N).filter (fun i ↦ decide (P i))).map f).sum =
      ∑ i : Fin N, if P i then f i else 0 := by
  rw [list_map_filter_sum, list_map_finRange_sum]

private lemma list_map_prod_finRange_sum {F : Type*} [AddCommMonoid F] {A B : ℕ}
    (f : Fin A × Fin B → F) :
    (((List.finRange A).product (List.finRange B)).map f).sum =
      ∑ x : Fin A, ∑ y : Fin B, f (x, y) := by
  rw [← list_map_finRange_sum (fun x : Fin A ↦ ∑ y : Fin B, f (x, y))]
  simp_rw [← list_map_finRange_sum (fun y : Fin B ↦ f (_, y))]
  induction (List.finRange A) with
  | nil => simp [List.product]
  | cons x xs ih =>
    have hprod : (x :: xs).product (List.finRange B) =
        (List.finRange B).map (fun y ↦ (x, y)) ++ xs.product (List.finRange B) := rfl
    rw [hprod, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, ih]
    rfl

private lemma list_map_filter_prod_finRange_sum {F : Type*} [AddCommMonoid F] {A B : ℕ}
    (P : Fin A × Fin B → Prop) [DecidablePred P] (f : Fin A × Fin B → F) :
    ((((List.finRange A).product (List.finRange B)).filter (fun p ↦ decide (P p))).map f).sum =
      ∑ x : Fin A, ∑ y : Fin B, if P (x, y) then f (x, y) else 0 := by
  rw [list_map_filter_sum, list_map_prod_finRange_sum]

private lemma length_filter_finRange_eq_card {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    ((List.finRange N).filter (fun i ↦ decide (P i))).length =
      (Finset.univ.filter P).card := by
  have h1 := list_map_filter_finRange_sum P (fun _ ↦ (1 : ℕ))
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1
  rw [h1, Finset.card_filter]

private lemma length_filter_product_finRange_eq_card {A B : ℕ} (P : Fin A × Fin B → Prop)
    [DecidablePred P] :
    (((List.finRange A).product (List.finRange B)).filter (fun p ↦ decide (P p))).length =
      (Finset.univ.filter P).card := by
  have h1 := list_map_filter_prod_finRange_sum P (fun _ ↦ (1 : ℕ))
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]

/-- `piggyback1Cells n k m L hm α β` has exact length `piggyback1TermCount n k m L α β`. -/
theorem length_piggyback1Cells (n k m L : ℕ) (hm : 0 < m)
    (α : Fin (n - k - 1)) (β : Fin L) :
    (piggyback1Cells n k m L hm α β).length = piggyback1TermCount n k m L α β := by
  dsimp [piggyback1Cells]
  split_ifs with hlt
  · simp [piggyback1CellsLt, piggyback1TermCount_def, piggyback1ActiveCount_def, hlt]
  · rw [List.length_append, piggyback1TermCount_def, piggyback1ActiveCount_def]
    simp only [hlt, ite_false]
    congr 1
    · dsimp [piggyback1ProtectCellsLast]
      rw [List.length_map]
      exact length_filter_finRange_eq_card _
    · dsimp [piggyback1ParityCellsLast]
      rw [List.length_map]
      exact length_filter_product_finRange_eq_card _

/-- Natural-number quotient form of `piggyback1Count n k m L α β` in the final subset
`β = L - 1`. -/
lemma piggyback1Count_last_nat_eq {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hnL : n - k ≤ n / L)
    (α : Fin (n - k - 1)) (β : Fin L) (hnot : ¬ (β.1 < L - 1)) :
    piggyback1Count n k m L α β =
      ((phiSize n L β - (n - k)) * (m - L) + (n - k - 1 - (α.1 + 1)) +
        ((m - L) * (n - k)) % (n - k - 1)) / (n - k - 1) := by
  have hd : 0 < n - k - 1 := by omega
  have hβ_eq : β = ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩ := by
    ext; dsimp; have := β.2; omega
  let c := ((m - L) * (n - k)) % (n - k - 1)
  let M := phiSize n L ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
  have hM : n - k ≤ M := by
    dsimp [M]; rw [phiSize_last n hL1]; exact hnL
  have hα_le : α.1 + 1 ≤ n - k - 1 := α.2
  have hβ_size : phiSize n L β = M := by rw [hβ_eq]
  rw [hβ_size]
  set num : ℤ :=
    ((M : ℤ) - (n - k : ℤ)) * ((m - L : ℕ) : ℤ) - ((α.1 + 1 : ℕ) : ℤ) + (c : ℤ)
  set numNat : ℕ :=
    (M - (n - k)) * (m - L) + (n - k - 1 - (α.1 + 1)) + c
  have hnum : num + ((n - k - 1 : ℕ) : ℤ) = (numNat : ℤ) := by
    dsimp [num, numNat]
    have hsubM : ((M - (n - k) : ℕ) : ℤ) = (M : ℤ) - ((n - k : ℕ) : ℤ) := Nat.cast_sub hM
    have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub (by omega)
    have hsubA : ((n - k - 1 - (α.1 + 1) : ℕ) : ℤ) =
        ((n - k - 1 : ℕ) : ℤ) - ((α.1 + 1 : ℕ) : ℤ) := Nat.cast_sub hα_le
    rw [hsubM, hsubA, hnk]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hdZ : ((n - k - 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hediv : 1 + Int.ediv num ((n - k - 1 : ℕ) : ℤ) = ((numNat / (n - k - 1) : ℕ) : ℤ) := by
    calc
      1 + Int.ediv num ((n - k - 1 : ℕ) : ℤ)
          = Int.ediv num ((n - k - 1 : ℕ) : ℤ) + 1 := add_comm _ _
      _ = Int.ediv (num + 1 * ((n - k - 1 : ℕ) : ℤ)) ((n - k - 1 : ℕ) : ℤ) :=
          (Int.add_mul_ediv_right num 1 hdZ).symm
      _ = Int.ediv (num + ((n - k - 1 : ℕ) : ℤ)) ((n - k - 1 : ℕ) : ℤ) := by rw [one_mul]
      _ = Int.ediv (numNat : ℤ) ((n - k - 1 : ℕ) : ℤ) := by rw [hnum]
      _ = ((numNat / (n - k - 1) : ℕ) : ℤ) := by
          have hmod_lt : ((numNat % (n - k - 1) : ℕ) : ℤ) < ((n - k - 1 : ℕ) : ℤ) :=
            Nat.cast_lt.mpr (Nat.mod_lt numNat hd)
          have hmod_nn : (0 : ℤ) ≤ ((numNat % (n - k - 1) : ℕ) : ℤ) := Nat.cast_nonneg _
          have hdiv_eq : (numNat : ℤ) = ((numNat % (n - k - 1) : ℕ) : ℤ) +
              ((numNat / (n - k - 1) : ℕ) : ℤ) * ((n - k - 1 : ℕ) : ℤ) := by
            have h := (Nat.mod_add_div numNat (n - k - 1)).symm
            have hcast : (numNat : ℤ) =
                ((numNat % (n - k - 1) + (n - k - 1) * (numNat / (n - k - 1)) : ℕ) : ℤ) :=
              congrArg Nat.cast h
            simp only [Nat.cast_add, Nat.cast_mul] at hcast
            rw [mul_comm ((n - k - 1 : ℕ) : ℤ)] at hcast
            exact hcast
          rw [hdiv_eq]
          change (((numNat % (n - k - 1) : ℕ) : ℤ) +
            ((numNat / (n - k - 1) : ℕ) : ℤ) * ((n - k - 1 : ℕ) : ℤ)) /
            ((n - k - 1 : ℕ) : ℤ) = ((numNat / (n - k - 1) : ℕ) : ℤ)
          rw [Int.add_mul_ediv_right _ _ hdZ, Int.ediv_eq_zero_of_lt hmod_nn hmod_lt, zero_add]
  rw [piggyback1Count_def]
  simp only [hnot, ite_false]
  change (1 + Int.ediv num ((n - k - 1 : ℕ) : ℤ)).toNat = numNat / (n - k - 1)
  rw [hediv, Int.toNat_natCast]

/-- Linear index upper bound for active Protect Symbol terms in `piggyback1Count`. -/
lemma active_protect_idx_bound {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (α : Fin (n - k - 1)) (β : Fin L) (ℓ : Fin (piggyback1Count n k m L α β)) :
    (β.1 < L - 1 →
      ℓ.1 * (n - k - 1) + α.1 < phiSize n L β * (m - (β.1 + 1))) ∧
    (¬ (β.1 < L - 1) →
      (1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) -
        ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ) →
      ℓ.1 * (n - k - 1) + α.1 - (((m - L) * (n - k)) % (n - k - 1)) <
        (phiSize n L β - (n - k)) * (m - L)) := by
  have hd : 0 < n - k - 1 := by omega
  have hα : α.1 + 1 ≤ n - k - 1 := α.2
  constructor
  · intro hlt
    have hphi : n - k ≤ phiSize n L β := by
      have hdiv : n / L ≤ phiSize n L β := by
        simp only [phiSize_def]
        split_ifs <;> omega
      exact hnL.trans hdiv
    have hw : 1 ≤ m - (β.1 + 1) := by omega
    have hN : α.1 + 1 < phiSize n L β * (m - (β.1 + 1)) := by
      have h1 : 1 * (n - k) ≤ (m - (β.1 + 1)) * phiSize n L β := Nat.mul_le_mul hw hphi
      rw [one_mul, mul_comm] at h1
      omega
    have hcnt : piggyback1Count n k m L α β =
        (phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1)) / (n - k - 1) + 1 := by
      rw [piggyback1Count_def]
      simp only [hlt, ite_true]
    have hℓ : ℓ.1 ≤ (phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1)) / (n - k - 1) := by
      have := ℓ.2
      omega
    have hmul : ℓ.1 * (n - k - 1) ≤ phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1) := by
      calc
        ℓ.1 * (n - k - 1) ≤
            ((phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1)) / (n - k - 1)) * (n - k - 1) :=
          Nat.mul_le_mul_right _ hℓ
        _ ≤ phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1) :=
          Nat.div_mul_le_self _ _
    omega
  · intro hnot hpos
    let c := ((m - L) * (n - k)) % (n - k - 1)
    have hcnt := piggyback1Count_last_nat_eq (m := m) hr hL1 hnL α β hnot
    have hℓ_lt : ℓ.1 <
        ((phiSize n L β - (n - k)) * (m - L) + (n - k - 1 - (α.1 + 1)) + c) / (n - k - 1) :=
      hcnt ▸ ℓ.2
    have hmul : (ℓ.1 + 1) * (n - k - 1) ≤
        (phiSize n L β - (n - k)) * (m - L) + (n - k - 1 - (α.1 + 1)) + c := by
      have hsucc : ℓ.1 + 1 ≤
          ((phiSize n L β - (n - k)) * (m - L) + (n - k - 1 - (α.1 + 1)) + c) / (n - k - 1) :=
        hℓ_lt
      calc
        (ℓ.1 + 1) * (n - k - 1) ≤
            (((phiSize n L β - (n - k)) * (m - L) + (n - k - 1 - (α.1 + 1)) + c) /
              (n - k - 1)) * (n - k - 1) := Nat.mul_le_mul_right _ hsucc
        _ ≤ (phiSize n L β - (n - k)) * (m - L) + (n - k - 1 - (α.1 + 1)) + c :=
          Nat.div_mul_le_self _ _
    have hring : (ℓ.1 + 1) * (n - k - 1) = ℓ.1 * (n - k - 1) + (n - k - 1) := by ring
    omega

/-- The entries of `code1Encode m L hMDS hdim a` at `piggyback1Cells n k m L hm α β` sum to
`piggyback1 hMDS hdim a α β`. -/
theorem sum_piggyback1Cells {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (a : Fin m → (Fin k → F)) (α : Fin (n - k - 1)) (β : Fin L) :
    ((piggyback1Cells n k m L (by omega) α β).map fun p ↦
        code1Encode m L hMDS hdim a p.1 p.2).sum =
      piggyback1 hMDS hdim a α β := by
  have hk_le : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  dsimp [piggyback1Cells]
  split_ifs with hlt
  · rw [piggyback1_of_lt_last hMDS hdim a α hlt]
    dsimp [piggyback1CellsLt]
    rw [List.map_map, list_map_finRange_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp only [Function.comp_apply]
    let idx := ℓ.1 * (n - k - 1) + α.1
    let w := m - (β.1 + 1)
    have hw : 0 < w := by omega
    have hidx_lt : idx < phiSize n L β * w :=
      (active_protect_idx_bound hr hL1 hLm hnL α β ℓ).1 hlt
    have hdiv_lt : idx / w < phiSize n L β :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)
    have hmod_lt : idx % w < w := Nat.mod_lt _ hw
    have hrow_lt_n : phiOffset n L β.1 + idx / w < n := by
      have h1 : phiOffset n L β.1 + idx / w < phiOffset n L (β.1 + 1) := by
        rw [phiOffset_succ]
        omega
      exact h1.trans_le (phiOffset_le_self n hL1 β.2)
    have hcol_lt_m : idx % w < m := by omega
    have hmem : (⟨phiOffset n L β.1 + idx / w, hrow_lt_n⟩ : Fin n) ∈ phiSet n L β := by
      rw [mem_phiSet_iff, phiOffset_succ]
      exact ⟨Nat.le_add_right _ _, by dsimp; omega⟩
    have hrow_lt_k : phiOffset n L β.1 + idx / w < k := by
      have h1 := lt_of_mem_phiSet_of_lt_last hL1 hnL hlt hmem
      dsimp at h1
      omega
    have heq_cell : (code1Encode m L hMDS hdim a)
        ⟨(phiOffset n L β.1 + idx / w) % n, Nat.mod_lt _ (by have := α.2; omega)⟩
        ⟨(idx % w) % m, Nat.mod_lt _ (by omega)⟩ =
        (code1Encode m L hMDS hdim a) ⟨phiOffset n L β.1 + idx / w, hrow_lt_n⟩
          ⟨idx % w, hcol_lt_m⟩ :=
      congrArg₂ (code1Encode m L hMDS hdim a)
        (Fin.ext (Nat.mod_eq_of_lt hrow_lt_n)) (Fin.ext (Nat.mod_eq_of_lt hcol_lt_m))
    rw [heq_cell, code1Encode_data m L hMDS hdim a _ hrow_lt_k]
    have hps := protectSym1_table hMDS hdim a β ⟨idx / w, hdiv_lt⟩ ⟨idx % w, hmod_lt⟩
    have hlin : (idx / w) * w + (idx % w) + 1 = ℓ.1 * (n - k - 1) + (α.1 + 1) := by
      calc
        (idx / w) * w + (idx % w) + 1 = (w * (idx / w) + idx % w) + 1 := by ring
        _ = idx + 1 := by rw [Nat.div_add_mod idx w]
        _ = ℓ.1 * (n - k - 1) + (α.1 + 1) := by dsimp [idx]; omega
    have hcast : (((idx / w) * w + (idx % w) + 1 : ℕ) : ℤ) =
        ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) := congrArg Nat.cast hlin
    rw [hcast] at hps
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hps
    rw [hps, psTable1_eq_data hMDS hdim a β ⟨idx / w, hdiv_lt⟩ ⟨idx % w, hmod_lt⟩ hrow_lt_k]
  · rw [piggyback1_last hMDS hdim a α (by have := β.2; omega)]
    rw [List.map_append, List.sum_append]
    congr 1
    · dsimp [piggyback1ProtectCellsLast]
      rw [List.map_map, list_map_filter_finRange_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [Function.comp_apply]
      let c := ((m - L) * (n - k)) % (n - k - 1)
      split_ifs with hpos
      · let idx := ℓ.1 * (n - k - 1) + α.1 - c
        let w := m - L
        have hw : 0 < w := by omega
        have hidx_lt : idx < (phiSize n L β - (n - k)) * w :=
          (active_protect_idx_bound hr hL1 hLm hnL α β ℓ).2 hlt hpos
        have hdiv_lt_sub : idx / w < phiSize n L β - (n - k) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)
        have hphi_ge : n - k ≤ phiSize n L β := by
          have hdiv : n / L ≤ phiSize n L β := by
            simp only [phiSize_def]
            split_ifs <;> omega
          exact hnL.trans hdiv
        have hdiv_lt : idx / w < phiSize n L β := by omega
        have hmod_lt : idx % w < w := Nat.mod_lt _ hw
        have hrow_lt_n : phiOffset n L β.1 + idx / w < n := by
          have h1 : phiOffset n L β.1 + idx / w < phiOffset n L (β.1 + 1) := by
            rw [phiOffset_succ]
            omega
          exact h1.trans_le (phiOffset_le_self n hL1 β.2)
        have hβ_eq : β.1 = L - 1 := by
          have := β.2
          omega
        have hlast_off : phiOffset n L β.1 + phiSize n L β = n := by
          rw [← phiOffset_succ, hβ_eq, Nat.sub_add_cancel hL1, phiOffset_last n hL1]
        have hrow_lt_k : phiOffset n L β.1 + idx / w < k := by omega
        have hcol_lt_m : idx % w < m := by omega
        have heq_cell : (code1Encode m L hMDS hdim a)
            ⟨(phiOffset n L β.1 + idx / w) % n, Nat.mod_lt _ (by have := α.2; omega)⟩
            ⟨(idx % w) % m, Nat.mod_lt _ (by omega)⟩ =
            (code1Encode m L hMDS hdim a) ⟨phiOffset n L β.1 + idx / w, hrow_lt_n⟩
              ⟨idx % w, hcol_lt_m⟩ :=
          congrArg₂ (code1Encode m L hMDS hdim a)
            (Fin.ext (Nat.mod_eq_of_lt hrow_lt_n)) (Fin.ext (Nat.mod_eq_of_lt hcol_lt_m))
        rw [heq_cell, code1Encode_data m L hMDS hdim a _ hrow_lt_k]
        have hm_eq : m - (β.1 + 1) = w := by
          dsimp [w]
          omega
        have hps := protectSym1_table hMDS hdim a β ⟨idx / w, hdiv_lt⟩
          ⟨idx % w, by omega⟩
        have hlin : (idx / w) * (m - (β.1 + 1)) + (idx % w) + 1 =
            ℓ.1 * (n - k - 1) + α.1 - c + 1 := by
          calc
            (idx / w) * (m - (β.1 + 1)) + (idx % w) + 1
                = (w * (idx / w) + idx % w) + 1 := by rw [hm_eq]; ring
            _ = idx + 1 := by rw [Nat.div_add_mod idx w]
            _ = ℓ.1 * (n - k - 1) + α.1 - c + 1 := rfl
        have hcast : (((idx / w) * (m - (β.1 + 1)) + (idx % w) + 1 : ℕ) : ℤ) =
            ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ) := by
          have hc_eq : (c : ℤ) =
              ((m - L : ℕ) : ℤ) * ((n - k : ℕ) : ℤ) % ((n - k - 1 : ℕ) : ℤ) := by
            dsimp [c]
          have hc_le : c ≤ ℓ.1 * (n - k - 1) + α.1 := by omega
          have h1 : (((idx / w) * (m - (β.1 + 1)) + (idx % w) + 1 : ℕ) : ℤ) =
              ((ℓ.1 * (n - k - 1) + α.1 - c + 1 : ℕ) : ℤ) := congrArg Nat.cast hlin
          rw [h1]
          omega
        rw [hcast] at hps
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hps
        dsimp [c] at hps
        rw [hps, encodeMDS_data hMDS hdim _ _ hrow_lt_k]
      · symm
        apply protectSym1_of_nonpos
        omega
    · dsimp [piggyback1ParityCellsLast]
      rw [List.map_map, list_map_filter_prod_finRange_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [Function.comp_apply]
      split_ifs with hcond
      · have hx_lt : k + x.1 < n := by omega
        have hy_lt : y.1 < m := by omega
        have heq_cell : (code1Encode m L hMDS hdim a)
            ⟨(k + x.1) % n, Nat.mod_lt _ (by have := α.2; omega)⟩
            ⟨y.1 % m, Nat.mod_lt _ (by omega)⟩ =
            (code1Encode m L hMDS hdim a) ⟨k + x.1, hx_lt⟩ ⟨y.1, hy_lt⟩ :=
          congrArg₂ (code1Encode m L hMDS hdim a)
            (Fin.ext (Nat.mod_eq_of_lt hx_lt)) (Fin.ext (Nat.mod_eq_of_lt hy_lt))
        rw [heq_cell, code1Encode_parity_unpiggybacked m L hMDS hdim a ⟨k + x.1, hx_lt⟩
          (Nat.le_add_right k x.1) ⟨y.1, hy_lt⟩ y.2]
        exact congrArg (fun x' ↦ paritySym hMDS hdim x' (a ⟨y.1, hy_lt⟩))
          (Fin.ext (by dsimp; omega))
      · rfl

/-- Surviving-node cells in `cells` with row coordinate `≠ t`. -/
def restCells {n m : ℕ} (cells : List (Fin n × Fin m)) (t : Fin n) :
    List (Fin n × Fin m) :=
  cells.filter (fun p ↦ decide (p.1 ≠ t))

/-- Every cell in `restCells cells t` has row coordinate `≠ t`. -/
lemma mem_restCells_row_ne {n m : ℕ} (cells : List (Fin n × Fin m)) (t : Fin n)
    {r : Fin n × Fin m} (hr : r ∈ restCells cells t) : r.1 ≠ t := by
  dsimp [restCells] at hr
  exact of_decide_eq_true (List.mem_filter.mp hr).2

/-- Length and sum extraction for `restCells cells t` when `cells` has distinct row coordinates
and contains `(t, col)`. -/
lemma restCells_props_of_nodup {F : Type*} [AddCommMonoid F] {n m : ℕ}
    (cells : List (Fin n × Fin m)) (hnodup : (cells.map Prod.fst).Nodup)
    (t : Fin n) (col : Fin m) (hmem : (t, col) ∈ cells) (g : Fin n × Fin m → F) :
    (restCells cells t).length = cells.length - 1 ∧
      ((restCells cells t).map g).sum + g (t, col) = (cells.map g).sum := by
  induction cells with
  | nil =>
    cases hmem
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_notMem, hps_nodup⟩
    by_cases hpt : p.1 = t
    · have hp_eq : p = (t, col) := by
        rcases List.mem_cons.mp hmem with h1 | h2
        · exact h1.symm
        · exact absurd (hpt ▸ List.mem_map_of_mem (f := Prod.fst) h2) hp_notMem
      have hfilt : restCells (p :: ps) t = ps := by
        dsimp [restCells]
        rw [List.filter_cons_of_neg (by simp [hpt])]
        refine List.filter_eq_self.mpr fun q hq ↦ ?_
        simp only [decide_eq_true_eq]
        intro hqt
        exact hp_notMem (hpt.trans hqt.symm ▸ List.mem_map_of_mem (f := Prod.fst) hq)
      rw [hfilt]
      refine ⟨rfl, ?_⟩
      rw [hp_eq, List.map_cons, List.sum_cons, add_comm]
    · have hmem_ps : (t, col) ∈ ps := by
        rcases List.mem_cons.mp hmem with h1 | h2
        · exact absurd (congrArg Prod.fst h1).symm hpt
        · exact h2
      have hlen_pos : 1 ≤ ps.length := List.length_pos_of_mem hmem_ps
      have hfilt : restCells (p :: ps) t = p :: restCells ps t := by
        dsimp [restCells]
        rw [List.filter_cons_of_pos (by simp [hpt])]
      rcases ih hps_nodup hmem_ps with ⟨hlen_ih, hsum_ih⟩
      rw [hfilt]
      refine ⟨by simp [hlen_ih]; omega, ?_⟩
      simp only [List.map_cons, List.sum_cons, add_assoc, hsum_ih]

private lemma div_eq_imp_lt {a b w : ℕ} (hw : 0 < w) (h : a / w = b / w) : a < b + w := by
  calc
    a = w * (a / w) + a % w := (Nat.div_add_mod a w).symm
    _ = w * (b / w) + a % w := by rw [h]
    _ < w * (b / w) + w := Nat.add_lt_add_left (Nat.mod_lt a hw) _
    _ ≤ (w * (b / w) + b % w) + w := Nat.add_le_add_right (Nat.le_add_right _ _) _
    _ = b + w := by rw [Nat.div_add_mod b w]

/-- Every cell in `piggyback1Cells n k m L hm α β` has a distinct row coordinate. -/
theorem nodup_row_piggyback1Cells {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (α : Fin (n - k - 1)) (β : Fin L) :
    ((piggyback1Cells n k m L (by omega) α β).map Prod.fst).Nodup := by
  dsimp [piggyback1Cells]
  split_ifs with hlt
  · dsimp [piggyback1CellsLt]
    rw [List.map_map]
    refine (List.nodup_finRange _).map_on fun ℓ₁ _ ℓ₂ _ heq ↦ ?_
    dsimp only [Function.comp_apply] at heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    let idx₁ := ℓ₁.1 * (n - k - 1) + α.1
    let idx₂ := ℓ₂.1 * (n - k - 1) + α.1
    let w := m - (β.1 + 1)
    have hw : 0 < w := by omega
    have hw_le : w ≤ n - k - 1 := by omega
    have hidx₁ : idx₁ < phiSize n L β * w :=
      (active_protect_idx_bound hr hL1 hLm hnL α β ℓ₁).1 hlt
    have hidx₂ : idx₂ < phiSize n L β * w :=
      (active_protect_idx_bound hr hL1 hLm hnL α β ℓ₂).1 hlt
    have hdiv₁ : idx₁ / w < phiSize n L β :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx₁)
    have hdiv₂ : idx₂ / w < phiSize n L β :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx₂)
    have hrow₁ : phiOffset n L β.1 + idx₁ / w < n :=
      (by rw [phiOffset_succ]; omega : phiOffset n L β.1 + idx₁ / w <
        phiOffset n L (β.1 + 1)).trans_le (phiOffset_le_self n hL1 β.2)
    have hrow₂ : phiOffset n L β.1 + idx₂ / w < n :=
      (by rw [phiOffset_succ]; omega : phiOffset n L β.1 + idx₂ / w <
        phiOffset n L (β.1 + 1)).trans_le (phiOffset_le_self n hL1 β.2)
    rw [Nat.mod_eq_of_lt hrow₁, Nat.mod_eq_of_lt hrow₂] at hv
    have hdiv_eq : idx₁ / w = idx₂ / w := by omega
    have h12 := div_eq_imp_lt hw hdiv_eq
    have h21 := div_eq_imp_lt hw hdiv_eq.symm
    have hℓ_eq : ℓ₁.1 = ℓ₂.1 := by
      rcases lt_trichotomy ℓ₁.1 ℓ₂.1 with hlt12 | heq12 | hgt12
      · have hmul : (ℓ₁.1 + 1) * (n - k - 1) ≤ ℓ₂.1 * (n - k - 1) :=
          Nat.mul_le_mul_right _ hlt12
        have hring : (ℓ₁.1 + 1) * (n - k - 1) = ℓ₁.1 * (n - k - 1) + (n - k - 1) := by ring
        dsimp [idx₁, idx₂] at h21
        omega
      · exact heq12
      · have hmul : (ℓ₂.1 + 1) * (n - k - 1) ≤ ℓ₁.1 * (n - k - 1) :=
          Nat.mul_le_mul_right _ hgt12
        have hring : (ℓ₂.1 + 1) * (n - k - 1) = ℓ₂.1 * (n - k - 1) + (n - k - 1) := by ring
        dsimp [idx₁, idx₂] at h12
        omega
    exact Fin.ext hℓ_eq
  · rw [List.map_append, List.nodup_append]
    let c := ((m - L) * (n - k)) % (n - k - 1)
    let w := m - L
    have hw : 0 < w := by omega
    have hw_le : w ≤ n - k - 1 := by omega
    have hβ_eq : β.1 = L - 1 := by
      have := β.2
      omega
    have hlast_off : phiOffset n L β.1 + phiSize n L β = n := by
      rw [← phiOffset_succ, hβ_eq, Nat.sub_add_cancel hL1, phiOffset_last n hL1]
    have hprot_lt_k : ∀ ℓ ∈ (List.finRange (piggyback1Count n k m L α β)).filter (fun ℓ ↦
        decide ((1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ))),
        phiOffset n L β.1 + (ℓ.1 * (n - k - 1) + α.1 - c) / w < k := by
      intro ℓ hℓ
      have hpos : (1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ) :=
        of_decide_eq_true (List.mem_filter.mp hℓ).2
      have hidx_lt := (active_protect_idx_bound hr hL1 hLm hnL α β ℓ).2 hlt hpos
      have hdiv_lt : (ℓ.1 * (n - k - 1) + α.1 - c) / w < phiSize n L β - (n - k) :=
        Nat.div_lt_of_lt_mul
          (by dsimp [c, w]; rw [mul_comm (m - L) (phiSize n L β - (n - k))]; exact hidx_lt)
      have hphi_ge : n - k ≤ phiSize n L β := by
        have hdiv : n / L ≤ phiSize n L β := by
          simp only [phiSize_def]
          split_ifs <;> omega
        exact hnL.trans hdiv
      omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp [piggyback1ProtectCellsLast]
      rw [List.map_map]
      refine ((List.nodup_finRange _).filter _).map_on fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ ?_
      dsimp only [Function.comp_apply] at heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      have hk₁ := hprot_lt_k ℓ₁ hℓ₁
      have hk₂ := hprot_lt_k ℓ₂ hℓ₂
      have hn₁ : phiOffset n L β.1 + (ℓ₁.1 * (n - k - 1) + α.1 - c) / w < n := by omega
      have hn₂ : phiOffset n L β.1 + (ℓ₂.1 * (n - k - 1) + α.1 - c) / w < n := by omega
      rw [Nat.mod_eq_of_lt hn₁, Nat.mod_eq_of_lt hn₂] at hv
      have hdiv_eq : (ℓ₁.1 * (n - k - 1) + α.1 - c) / w =
          (ℓ₂.1 * (n - k - 1) + α.1 - c) / w := by omega
      have h12 := div_eq_imp_lt hw hdiv_eq
      have h21 := div_eq_imp_lt hw hdiv_eq.symm
      have hpos₁ : (1 : ℤ) ≤ ((ℓ₁.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ) :=
        of_decide_eq_true (List.mem_filter.mp hℓ₁).2
      have hpos₂ : (1 : ℤ) ≤ ((ℓ₂.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ) :=
        of_decide_eq_true (List.mem_filter.mp hℓ₂).2
      have hℓ_eq : ℓ₁.1 = ℓ₂.1 := by
        rcases lt_trichotomy ℓ₁.1 ℓ₂.1 with hlt12 | heq12 | hgt12
        · have hmul : (ℓ₁.1 + 1) * (n - k - 1) ≤ ℓ₂.1 * (n - k - 1) :=
            Nat.mul_le_mul_right _ hlt12
          have hring : (ℓ₁.1 + 1) * (n - k - 1) = ℓ₁.1 * (n - k - 1) + (n - k - 1) := by ring
          omega
        · exact heq12
        · have hmul : (ℓ₂.1 + 1) * (n - k - 1) ≤ ℓ₁.1 * (n - k - 1) :=
            Nat.mul_le_mul_right _ hgt12
          have hring : (ℓ₂.1 + 1) * (n - k - 1) = ℓ₂.1 * (n - k - 1) + (n - k - 1) := by ring
          omega
      exact Fin.ext hℓ_eq
    · dsimp [piggyback1ParityCellsLast]
      rw [List.map_map]
      refine (((List.nodup_finRange (n - k)).product (List.nodup_finRange (m - L))).filter
        _).map_on fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
      dsimp only [Function.comp_apply] at heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      have hn₁ : k + p₁.1.1 < n := by omega
      have hn₂ : k + p₂.1.1 < n := by omega
      rw [Nat.mod_eq_of_lt hn₁, Nat.mod_eq_of_lt hn₂] at hv
      have hx_eq : p₁.1 = p₂.1 := Fin.ext (by omega)
      have hc₁ : p₁.1.1 + p₁.2.1 = α.1 ∨ p₁.1.1 + p₁.2.1 + 1 = α.1 + (n - k) :=
        of_decide_eq_true (List.mem_filter.mp hp₁).2
      have hc₂ : p₂.1.1 + p₂.2.1 = α.1 ∨ p₂.1.1 + p₂.2.1 + 1 = α.1 + (n - k) :=
        of_decide_eq_true (List.mem_filter.mp hp₂).2
      rw [← hx_eq] at hc₂
      have hy_eq : p₁.2 = p₂.2 := lemma1_part1 hmr hL1 α p₁.1 hc₁ hc₂
      exact Prod.ext hx_eq hy_eq
    · intro r₁ hr₁ r₂ hr₂ hpeq
      rw [List.mem_map] at hr₁ hr₂
      rcases hr₁ with ⟨p₁, hp₁, rfl⟩
      rcases hr₂ with ⟨p₂, hp₂, rfl⟩
      dsimp [piggyback1ProtectCellsLast, piggyback1ParityCellsLast] at hp₁ hp₂
      rw [List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨ℓ₁, hℓ₁, rfl⟩
      rcases hp₂ with ⟨q₂, _, rfl⟩
      have hv := congrArg Fin.val hpeq
      dsimp at hv
      have hk₁ := hprot_lt_k ℓ₁ hℓ₁
      have hn₁ : phiOffset n L β.1 + (ℓ₁.1 * (n - k - 1) + α.1 - c) / w < n := by omega
      have hn₂ : k + q₂.1.1 < n := by omega
      rw [Nat.mod_eq_of_lt hn₁, Nat.mod_eq_of_lt hn₂] at hv
      omega

end PiggybackCells

end Papers.arxiv_2209_09691
