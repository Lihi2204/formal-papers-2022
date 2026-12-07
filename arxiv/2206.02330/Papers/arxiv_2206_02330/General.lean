module

public import Papers.arxiv_2206_02330.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# General Multi-Block Linear MSRD Code Construction (Theorem 3.1)

This module formalizes Theorem 3.1 in Section 3 of Hao Chen, *Linear MSRD Codes with Various Matrix
Sizes and Unrestricted Lengths* (`arXiv:2206.02330v3`).

Given $t$ positive integers $n_0 > n_1 > \cdots > n_{t-1}$ and minimum sum-rank distance
$d_{sr} = \sum_{i < j} n_i + d_1$ with $1 \le d_1 \le n_j$ (corresponding to
$d_{sr} = \sum_{i < j} n_i + \delta + 1$ with $\delta = d_1 - 1 \in \{0, \ldots, n_j - 1\}$ in
Section 1 line 44), assuming:
1. for every block $i < j$ (equivalently $n_{j-1}$ when $j > 0$ under $n_0 > \cdots > n_{t-1}$),
   $n_i \ge n_j (n_j - d_1 + 1) + \sum_{s > j} n_s^2$, and
2. $n_j \ge \sum_{s > j} n_s^2$,

`generalMSRDCode` explicitly constructs an $\mathbb{F}_q$-linear MSRD code in
$\prod_{i < t} M_{n_i \times n_i}(\mathbb{F}_q)$ of $F$-dimension
$n_j (n_j - d_1 + 1) + \sum_{s > j} n_s^2$ (hence cardinality
$q^{n_j (n_j - d_1 + 1) + \sum_{s > j} n_s^2}$) and exact minimum sum-rank distance
$\sum_{i < j} n_i + d_1$.

## Main declarations

* `Papers.arxiv_2206_02330.GeneralMSRDParam`, `Papers.arxiv_2206_02330.generalMSRDMap`,
  `Papers.arxiv_2206_02330.generalMSRDCode`: parameter type, explicit $F$-linear encoding map
  from coupled repetition subcodes, and constructed code for Theorem 3.1.
* `Papers.arxiv_2206_02330.finrank_generalMSRDCode`,
  `Papers.arxiv_2206_02330.card_generalMSRDCode`,
  `Papers.arxiv_2206_02330.minSumRankDist_generalMSRDCode`,
  `Papers.arxiv_2206_02330.isMSRD_generalMSRDCode`: Theorem 3.1 (exact dimension, cardinality,
  exact minimum sum-rank distance, and `SumRankMetric.IsMSRD`).
* `Papers.arxiv_2206_02330.minSumRankDist_eq_and_isMSRD_of_ge_and_finrank`: reusable Singleton
  optimality lemma deducing exact minimum sum-rank distance and `IsMSRD` from the lower distance
  bound and matching dimension.

## Source correspondence

* `main.tex`: Section 3, Theorem 3.1 (lines 77--93).

## Formalization Notes

* Line 77 writes $0 \le d_1 \le n_j - 1$ in $d_{sr} = \sum_{i=1}^{j-1} n_i + d_1$, omitting `+ 1`
  relative to Section 1 line 44 ($d_{sr} = \sum_{i=1}^{j-1} n_i + \delta + 1$, $0 \le \delta \le
  n_j - 1$, i.e. $d_1 = \delta + 1 \in \{1, \ldots, n_j\}$). See `README.md#formalization-notes` and
  `Papers.arxiv_2206_02330.no_code_at_literal_d1_zero` in `Papers/arxiv_2206_02330/Main.lean`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2206_02330

/-- Parameter space for the explicit MSRD construction of Theorem 3.1 at block index `j : Fin t`
and intra-block distance `1 ≤ d₁ ≤ n j`:
- first factor: `Fin (n j - d₁ + 1) → extField F (n j)`, contributing dimension
  `(n j - d₁ + 1) * n j`;
- second factor: `∀ s : {s : Fin t // j < s}, Fin (n s.1) → extField F (n s.1)`, contributing
  dimension `∑ s > j, (n s)^2`. -/
abbrev GeneralMSRDParam (F : Type*) [Field F] [Finite F] {t : ℕ} (n : Fin t → ℕ)
    (j : Fin t) (d₁ : ℕ) : Type :=
  (Fin (n j - d₁ + 1) → extField F (n j)) ×
    (∀ s : {s : Fin t // j < s}, Fin (n s.1) → extField F (n s.1))

/-- Flattened index type for all `(n j - d₁ + 1) + ∑ s > j, n s` subspace components embedded into
the `x^{q^0}` coefficient space of blocks `i < j` in Theorem 3.1. -/
abbrev PreBlockSlot {t : ℕ} (n : Fin t → ℕ) (j : Fin t) (d₁ : ℕ) : Type :=
  Fin (n j - d₁ + 1) ⊕ (Σ s : {s : Fin t // j < s}, Fin (n s.1))

/-- Degree assignment on `PreBlockSlot n j d₁`: `.inl _` has degree `n j`, and `.inr ⟨s, _⟩` has
degree `n s.1`. -/
@[expose] def preBlockSlotDeg {t : ℕ} (n : Fin t → ℕ) (j : Fin t) (d₁ : ℕ) :
    PreBlockSlot n j d₁ → ℕ
  | Sum.inl _ => n j
  | Sum.inr p => n p.1.1

local instance instNeZeroPreBlockSlotDeg {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (j : Fin t) (d₁ : ℕ) (w : PreBlockSlot n j d₁) :
    NeZero (preBlockSlotDeg n j d₁ w) := by
  cases w with
  | inl _ => exact inferInstanceAs (NeZero (n j))
  | inr p => exact inferInstanceAs (NeZero (n p.1.1))

/-- Sum of degrees over `PreBlockSlot n j d₁` equals `(n j - d₁ + 1) * n j + ∑ s > j, n s * n s`. -/
theorem sum_preBlockSlotDeg {t : ℕ} (n : Fin t → ℕ) (j : Fin t) (d₁ : ℕ) :
    ∑ w : PreBlockSlot n j d₁, preBlockSlotDeg n j d₁ w =
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ x : Fin (n j - d₁ + 1), preBlockSlotDeg n j d₁ (Sum.inl x) =
      (n j - d₁ + 1) * n j := by
    simp [preBlockSlotDeg, Finset.sum_const, smul_eq_mul]
  have h2 : ∑ x : Σ s : {s : Fin t // j < s}, Fin (n s.1), preBlockSlotDeg n j d₁ (Sum.inr x) =
      ∑ s ∈ Finset.Ioi j, n s * n s := by
    simp only [preBlockSlotDeg, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [← Finset.sum_coe_sort (Finset.Ioi j) (fun s ↦ n s * n s)]
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun s ↦ Finset.mem_Ioi.symm)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [h1, h2]

/-- Tail slot index type `Σ s : {s : Fin t // j < s}, Fin (n s.1)` for the `x^{q^{n j - d₁ + 1}}`
coefficient space in block `j` (used when `2 ≤ d₁`). -/
abbrev TailSlot {t : ℕ} (n : Fin t → ℕ) (j : Fin t) : Type :=
  Σ s : {s : Fin t // j < s}, Fin (n s.1)

/-- Degree assignment on `TailSlot n j`: `⟨s, _⟩ ↦ n s.1`. -/
@[expose] def tailSlotDeg {t : ℕ} (n : Fin t → ℕ) (j : Fin t) (p : TailSlot n j) : ℕ :=
  n p.1.1

local instance instNeZeroTailSlotDeg {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (j : Fin t) (p : TailSlot n j) : NeZero (tailSlotDeg n j p) :=
  inferInstanceAs (NeZero (n p.1.1))

/-- Sum of degrees over `TailSlot n j` equals `∑ s > j, n s * n s`. -/
theorem sum_tailSlotDeg {t : ℕ} (n : Fin t → ℕ) (j : Fin t) :
    ∑ p : TailSlot n j, tailSlotDeg n j p = ∑ s ∈ Finset.Ioi j, n s * n s := by
  simp only [tailSlotDeg, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [← Finset.sum_coe_sort (Finset.Ioi j) (fun s ↦ n s * n s)]
  exact Finset.sum_equiv (Equiv.subtypeEquivRight fun s ↦ Finset.mem_Ioi.symm)
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- Direct-sum embedding of `(w : α) → extField F (deg w)` into `extField F m` for any `Fintype α`
with `∑ w : α, deg w ≤ m`, wrapping `subspaceSliceMap` via `Fintype.equivFin`. -/
noncomputable def indexedSubspaceMap (F : Type*) [Field F] [Fintype F]
    (m : ℕ) [NeZero m] {α : Type*} [Fintype α] (deg : α → ℕ) [∀ w, NeZero (deg w)]
    (hsum : ∑ w : α, deg w ≤ m) :
    (∀ w : α, extField F (deg w)) →ₗ[F] extField F m :=
  let eqv : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hsum' : ∑ s : Fin (Fintype.card α), deg (eqv s) ≤ m := by
    have heq : ∑ s : Fin (Fintype.card α), deg (eqv s) = ∑ w : α, deg w :=
      Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)
    omega
  let pull : (∀ w : α, extField F (deg w)) →ₗ[F]
      (∀ s : Fin (Fintype.card α), extField F (deg (eqv s))) :=
    { toFun := fun u s ↦ u (eqv s)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (subspaceSliceMap F m (fun s ↦ deg (eqv s)) hsum').comp pull

/-- Injectivity of `indexedSubspaceMap`. -/
theorem indexedSubspaceMap_injective (F : Type*) [Field F] [Fintype F]
    (m : ℕ) [NeZero m] {α : Type*} [Fintype α] (deg : α → ℕ) [∀ w, NeZero (deg w)]
    (hsum : ∑ w : α, deg w ≤ m) :
    Function.Injective (indexedSubspaceMap F m deg hsum) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  unfold indexedSubspaceMap at hu
  let eqv : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hpull0 := (subspaceSliceMap_eq_zero_iff F m (fun s ↦ deg (eqv s)) _).mp hu
  ext w
  have hw := congr_fun hpull0 (eqv.symm w)
  dsimp at hw
  rwa [eqv.apply_symm_apply] at hw

@[simp]
theorem indexedSubspaceMap_eq_zero_iff (F : Type*) [Field F] [Fintype F]
    (m : ℕ) [NeZero m] {α : Type*} [Fintype α] (deg : α → ℕ) [∀ w, NeZero (deg w)]
    (hsum : ∑ w : α, deg w ≤ m) {u : ∀ w : α, extField F (deg w)} :
    indexedSubspaceMap F m deg hsum u = 0 ↔ u = 0 := by
  constructor
  · intro h
    exact indexedSubspaceMap_injective F m deg hsum (h.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _

/-- Bundles a `GeneralMSRDParam` tuple into a function on `PreBlockSlot n j d₁`. -/
noncomputable def paramToPreBlockSlot (F : Type*) [Field F] [Finite F] {t : ℕ} (n : Fin t → ℕ)
    [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ) :
    GeneralMSRDParam F n j d₁ →ₗ[F]
      ∀ w : PreBlockSlot n j d₁, extField F (preBlockSlotDeg n j d₁ w) where
  toFun
    | (a, _), Sum.inl r => a r
    | (_, b), Sum.inr p => b p.1 p.2
  map_add' p q := by
    rcases p with ⟨a1, b1⟩
    rcases q with ⟨a2, b2⟩
    ext w
    cases w <;> rfl
  map_smul' c p := by
    rcases p with ⟨a, b⟩
    ext w
    cases w <;> rfl

/-- Injectivity of `paramToPreBlockSlot`. -/
theorem paramToPreBlockSlot_injective (F : Type*) [Field F] [Finite F] {t : ℕ} (n : Fin t → ℕ)
    [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ) :
    Function.Injective (paramToPreBlockSlot F n j d₁) := by
  rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  have ha : a1 = a2 := by
    ext r
    exact congr_fun h (Sum.inl r)
  have hb : b1 = b2 := by
    ext s r
    exact congr_fun h (Sum.inr ⟨s, r⟩)
  exact Prod.ext ha hb

/-- Bundles the tail part of `GeneralMSRDParam` into a function on `TailSlot n j`. -/
noncomputable def tailToTailSlot (F : Type*) [Field F] [Finite F] {t : ℕ} (n : Fin t → ℕ)
    [∀ i, NeZero (n i)] (j : Fin t) :
    (∀ s : {s : Fin t // j < s}, Fin (n s.1) → extField F (n s.1)) →ₗ[F]
      ∀ p : TailSlot n j, extField F (tailSlotDeg n j p) where
  toFun b p := b p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Injectivity of `tailToTailSlot`. -/
theorem tailToTailSlot_injective (F : Type*) [Field F] [Finite F] {t : ℕ} (n : Fin t → ℕ)
    [∀ i, NeZero (n i)] (j : Fin t) :
    Function.Injective (tailToTailSlot F n j) := by
  intro b1 b2 h
  ext s r
  exact congr_fun h ⟨s, r⟩

/-- Coefficient map for block `j` in Theorem 3.1:
- When `d₁ = 1`: `p.1` fills `x^{q^0}, ..., x^{q^{n_j - 1}}`.
- When `2 ≤ d₁ ≤ n j`: `p.1` fills `x^{q^0}, ..., x^{q^{n_j - d₁}}`, and `p.2` embeds via
  `indexedSubspaceMap` into the `x^{q^{n_j - d₁ + 1}}` coefficient using
  `∑ s > j, (n s)^2 ≤ n j`. -/
noncomputable def generalBlockJCoeff (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    GeneralMSRDParam F n j d₁ →ₗ[F] (Fin (n j) → extField F (n j)) :=
  let htail : ∑ p : TailSlot n j, tailSlotDeg n j p ≤ n j := by
    rw [sum_tailSlotDeg]
    exact h2
  let tailSlice := (indexedSubspaceMap F (n j) (tailSlotDeg n j) htail).comp
    (tailToTailSlot F n j)
  { toFun := fun p r ↦
      if hr : r.1 < n j - d₁ + 1 then p.1 ⟨r.1, hr⟩
      else if d₁ ≠ 1 ∧ r.1 = n j - d₁ + 1 then tailSlice p.2
      else 0
    map_add' := fun p q ↦ by
      ext r
      dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
      split_ifs with hr hcond
      · rfl
      · exact map_add tailSlice p.2 q.2
      · simp
    map_smul' := fun c p ↦ by
      ext r
      dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
      split_ifs with hr hcond
      · rfl
      · exact map_smul tailSlice c p.2
      · simp }

@[simp]
theorem generalBlockJCoeff_apply_lt (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j)
    (p : GeneralMSRDParam F n j d₁) {r : Fin (n j)} (hr : r.1 < n j - d₁ + 1) :
    generalBlockJCoeff F n j d₁ h2 p r = p.1 ⟨r.1, hr⟩ := by
  unfold generalBlockJCoeff
  exact dite_eq_left hr

theorem generalBlockJCoeff_apply_eq (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j)
    (p : GeneralMSRDParam F n j d₁) (hd₁_ne : d₁ ≠ 1)
    {r : Fin (n j)} (heq : r.1 = n j - d₁ + 1) :
    generalBlockJCoeff F n j d₁ h2 p r =
      indexedSubspaceMap F (n j) (tailSlotDeg n j)
        (by rw [sum_tailSlotDeg]; exact h2) (tailToTailSlot F n j p.2) := by
  unfold generalBlockJCoeff
  have hnot : ¬ r.1 < n j - d₁ + 1 := by omega
  have hcond : d₁ ≠ 1 ∧ r.1 = n j - d₁ + 1 := ⟨hd₁_ne, heq⟩
  change (if hr : r.1 < n j - d₁ + 1 then p.1 ⟨r.1, hr⟩
    else if d₁ ≠ 1 ∧ r.1 = n j - d₁ + 1 then _ else 0) = _
  rw [dite_eq_right_of_eq_false (eq_false hnot), ite_eq_left hcond]
  rfl

theorem generalBlockJCoeff_apply_gt (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j)
    (p : GeneralMSRDParam F n j d₁) {r : Fin (n j)} (hgt : n j - d₁ + 2 ≤ r.1) :
    generalBlockJCoeff F n j d₁ h2 p r = 0 := by
  unfold generalBlockJCoeff
  have hnot : ¬ r.1 < n j - d₁ + 1 := by omega
  have hnotcond : ¬ (d₁ ≠ 1 ∧ r.1 = n j - d₁ + 1) := by omega
  change (if hr : r.1 < n j - d₁ + 1 then p.1 ⟨r.1, hr⟩
    else if d₁ ≠ 1 ∧ r.1 = n j - d₁ + 1 then _ else 0) = 0
  rw [dite_eq_right_of_eq_false (eq_false hnot), ite_eq_right hnotcond]

/-- **Explicit multi-block MSRD encoding map** (Theorem 3.1, lines 83--92): maps each parameter
tuple `p = (a, b) : GeneralMSRDParam F n j d₁` to a codeword in
`∀ i : Fin t, Matrix (Fin (n i)) (Fin (n i)) F`. -/
noncomputable def generalMSRDMap (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    GeneralMSRDParam F n j d₁ →ₗ[F]
      (∀ i : Fin t, Matrix (Fin (n i)) (Fin (n i)) F) :=
  LinearMap.pi fun i ↦
    if hij : i < j then
      let hpre : ∑ w : PreBlockSlot n j d₁, preBlockSlotDeg n j d₁ w ≤ n i := by
        rw [sum_preBlockSlotDeg]
        exact h1 i hij
      let preSlice := (indexedSubspaceMap F (n i) (preBlockSlotDeg n j d₁) hpre).comp
        (paramToPreBlockSlot F n j d₁)
      (qPolyMatrixLinearMap F (n i)).comp
        ((LinearMap.single (R := F) (φ := fun _ : Fin (n i) ↦ extField F (n i))
          ⟨0, NeZero.pos (n i)⟩).comp preSlice)
    else if heq : i = j then
      heq ▸ (qPolyMatrixLinearMap F (n j)).comp (generalBlockJCoeff F n j d₁ h2)
    else
      let hgt : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq)
      let projTail : GeneralMSRDParam F n j d₁ →ₗ[F] (Fin (n i) → extField F (n i)) :=
        { toFun := fun p ↦ p.2 ⟨i, hgt⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      (qPolyMatrixLinearMap F (n i)).comp projTail

theorem generalMSRDMap_apply_lt (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j)
    (p : GeneralMSRDParam F n j d₁) {i : Fin t} (hij : i < j) :
    generalMSRDMap F n j d₁ h1 h2 p i =
      qPolyMatrix F (n i) (Pi.single ⟨0, NeZero.pos (n i)⟩
        (indexedSubspaceMap F (n i) (preBlockSlotDeg n j d₁)
          (by rw [sum_preBlockSlotDeg]; exact h1 i hij)
          (paramToPreBlockSlot F n j d₁ p))) := by
  unfold generalMSRDMap
  rw [LinearMap.pi_apply, dite_eq_left hij]
  simp only [LinearMap.comp_apply, LinearMap.single_apply, qPolyMatrixLinearMap_apply]

theorem generalMSRDMap_apply_eq (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j)
    (p : GeneralMSRDParam F n j d₁) :
    generalMSRDMap F n j d₁ h1 h2 p j =
      qPolyMatrix F (n j) (generalBlockJCoeff F n j d₁ h2 p) := by
  unfold generalMSRDMap
  have hnotlt : ¬ j < j := lt_irrefl j
  rw [LinearMap.pi_apply, dite_eq_right_of_eq_false (eq_false hnotlt), dite_eq_left rfl]
  simp only [LinearMap.comp_apply, qPolyMatrixLinearMap_apply]

theorem generalMSRDMap_apply_gt (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j)
    (p : GeneralMSRDParam F n j d₁) {i : Fin t} (hgt : j < i) :
    generalMSRDMap F n j d₁ h1 h2 p i =
      qPolyMatrix F (n i) (p.2 ⟨i, hgt⟩) := by
  unfold generalMSRDMap
  have hnotlt : ¬ i < j := not_lt_of_gt hgt
  have hne : i ≠ j := hgt.ne'
  rw [LinearMap.pi_apply, dite_eq_right_of_eq_false (eq_false hnotlt),
    dite_eq_right_of_eq_false (eq_false hne)]
  simp only [LinearMap.comp_apply, qPolyMatrixLinearMap_apply]
  rfl

/-- **Explicit linear MSRD code of Theorem 3.1**: the range of `generalMSRDMap`. -/
noncomputable def generalMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    Submodule F (∀ i : Fin t, Matrix (Fin (n i)) (Fin (n i)) F) :=
  LinearMap.range (generalMSRDMap F n j d₁ h1 h2)

/-- Injectivity of `generalMSRDMap`: blocks `i ≥ j` uniquely recover both `a` and `b`. -/
theorem generalMSRDMap_injective (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) {d₁ : ℕ}
    (hd₁1 : 1 ≤ d₁)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    Function.Injective (generalMSRDMap F n j d₁ h1 h2) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hp0
  have hb : b = 0 := by
    ext ⟨i, hgt⟩ r
    have hi := congr_fun hp0 i
    rw [generalMSRDMap_apply_gt F n j d₁ h1 h2 (a, b) hgt, Pi.zero_apply] at hi
    have hbi := (qPolyMatrix_eq_zero_iff F (n i)).mp hi
    exact congr_fun hbi r
  have hj := congr_fun hp0 j
  rw [generalMSRDMap_apply_eq F n j d₁ h1 h2 (a, b), Pi.zero_apply] at hj
  have hfj := (qPolyMatrix_eq_zero_iff F (n j)).mp hj
  have hnj : 0 < n j := NeZero.pos (n j)
  have ha : a = 0 := by
    ext r
    have hr_lt : r.1 < n j := by omega
    have hval := congr_fun hfj ⟨r.1, hr_lt⟩
    rw [generalBlockJCoeff_apply_lt F n j d₁ h2 (a, b) (r := ⟨r.1, hr_lt⟩) r.2] at hval
    exact hval
  exact Prod.ext ha hb

/-- Exact $F$-dimension of `GeneralMSRDParam`. -/
theorem finrank_generalMSRDParam (F : Type*) [Field F] [Finite F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) (d₁ : ℕ) :
    Module.finrank F (GeneralMSRDParam F n j d₁) =
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    finrank_extField]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.Ioi j) (fun s ↦ n s * n s)]
  exact Finset.sum_equiv (Equiv.subtypeEquivRight fun s ↦ Finset.mem_Ioi.symm)
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- **Exact $F$-dimension of `generalMSRDCode`** (Theorem 3.1):
$\dim_F C = (n_j - d_1 + 1) n_j + \sum_{s > j} n_s^2$. -/
theorem finrank_generalMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) {d₁ : ℕ}
    (hd₁1 : 1 ≤ d₁)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    Module.finrank F (generalMSRDCode F n j d₁ h1 h2) =
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s := by
  rw [generalMSRDCode,
    LinearMap.finrank_range_of_inj (generalMSRDMap_injective F n j hd₁1 h1 h2),
    finrank_generalMSRDParam]

/-- **Exact cardinality of `generalMSRDCode`** (Theorem 3.1, line 80):
$|C| = |F|^{n_j (n_j - d_1 + 1) + \sum_{s > j} n_s^2}$. -/
theorem card_generalMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) {d₁ : ℕ}
    (hd₁1 : 1 ≤ d₁)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    Nat.card (generalMSRDCode F n j d₁ h1 h2) =
      Fintype.card F ^ ((n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s) := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    finrank_generalMSRDCode F n j hd₁1 h1 h2]

/-- `generalMSRDCode` is always nonzero. -/
theorem generalMSRDCode_ne_bot (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) {d₁ : ℕ}
    (hd₁1 : 1 ≤ d₁)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    generalMSRDCode F n j d₁ h1 h2 ≠ ⊥ := by
  intro hbot
  have hdim := finrank_generalMSRDCode F n j hd₁1 h1 h2
  rw [hbot, finrank_bot] at hdim
  have hnj : 0 < n j := NeZero.pos (n j)
  have hpos : 0 < (n j - d₁ + 1) * n j := Nat.mul_pos (by omega) hnj
  omega

/-- Sum-rank weight lower bound for every nonzero codeword in `generalMSRDCode` (Theorem 3.1,
lines 87--92). -/
theorem le_sumRankWeight_generalMSRDMap (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) {d₁ : ℕ}
    (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n j)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j)
    {p : GeneralMSRDParam F n j d₁} (hp : p ≠ 0) :
    ∑ i ∈ Finset.Iio j, n i + d₁ ≤
      SumRankMetric.sumRankWeight (generalMSRDMap F n j d₁ h1 h2 p) := by
  let x := generalMSRDMap F n j d₁ h1 h2 p
  have hsplit : SumRankMetric.sumRankWeight x =
      ∑ i ∈ Finset.Iio j, (x i).rank + (x j).rank + ∑ i ∈ Finset.Ioi j, (x i).rank := by
    rw [SumRankMetric.sumRankWeight_def]
    have huniv : (Finset.univ : Finset (Fin t)) = Finset.Iio j ∪ insert j (Finset.Ioi j) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
        Finset.mem_Ioi, true_iff]
      omega
    rw [huniv, Finset.sum_union, Finset.sum_insert Finset.notMem_Ioi_self]
    · omega
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Iio] at hi1
      simp only [Finset.mem_insert, Finset.mem_Ioi] at hi2
      omega
  have hpre_full : ∀ i ∈ Finset.Iio j, (x i).rank = n i := by
    intro i hi
    have hij : i < j := Finset.mem_Iio.mp hi
    have hpre_ne : paramToPreBlockSlot F n j d₁ p ≠ 0 :=
      fun h0 ↦ hp (paramToPreBlockSlot_injective F n j d₁ (h0.trans (map_zero _).symm))
    have hsum_i : ∑ w : PreBlockSlot n j d₁, preBlockSlotDeg n j d₁ w ≤ n i := by
      rw [sum_preBlockSlotDeg]
      exact h1 i hij
    have hslice_ne :
        indexedSubspaceMap F (n i) (preBlockSlotDeg n j d₁) hsum_i
          (paramToPreBlockSlot F n j d₁ p) ≠ 0 :=
      (indexedSubspaceMap_eq_zero_iff F (n i) (preBlockSlotDeg n j d₁) hsum_i).not.mpr hpre_ne
    have hxi : x i = qPolyMatrix F (n i) (Pi.single ⟨0, NeZero.pos (n i)⟩
        (indexedSubspaceMap F (n i) (preBlockSlotDeg n j d₁) hsum_i
          (paramToPreBlockSlot F n j d₁ p))) :=
      generalMSRDMap_apply_lt F n j d₁ h1 h2 p hij
    rw [hxi]
    exact rank_qPolyMatrix_single_ne_zero ⟨0, NeZero.pos (n i)⟩ hslice_ne
  have hsum_pre : ∑ i ∈ Finset.Iio j, (x i).rank = ∑ i ∈ Finset.Iio j, n i :=
    Finset.sum_congr rfl hpre_full
  rcases p with ⟨a, b⟩
  have hxj : x j = qPolyMatrix F (n j) (generalBlockJCoeff F n j d₁ h2 (a, b)) :=
    generalMSRDMap_apply_eq F n j d₁ h1 h2 (a, b)
  have htail_ge : d₁ ≤ (x j).rank + ∑ i ∈ Finset.Ioi j, (x i).rank := by
    by_cases hb : b = 0
    · have ha_ne : a ≠ 0 := fun ha ↦ hp (Prod.ext ha hb)
      let fj := generalBlockJCoeff F n j d₁ h2 (a, b)
      have hfj_ne : fj ≠ 0 := by
        obtain ⟨r, hr⟩ := Function.ne_iff.mp ha_ne
        intro h0
        apply hr
        have hr_lt : r.1 < n j := by omega
        have hval := congr_fun h0 ⟨r.1, hr_lt⟩
        dsimp only [fj, Pi.zero_apply] at hval
        rw [generalBlockJCoeff_apply_lt F n j d₁ h2 (a, b) (r := ⟨r.1, hr_lt⟩) r.2] at hval
        exact hval
      have hsupp : ∀ r : Fin (n j), n j - d₁ + 1 ≤ r.1 → fj r = 0 := by
        intro r hr
        by_cases hcond : d₁ ≠ 1 ∧ r.1 = n j - d₁ + 1
        · dsimp only [fj]
          rw [generalBlockJCoeff_apply_eq F n j d₁ h2 (a, b) hcond.1 hcond.2]
          simp [hb]
        · dsimp only [fj]
          exact generalBlockJCoeff_apply_gt F n j d₁ h2 (a, b) (by omega)
      have hrankJ := le_rank_qPolyMatrix_of_support_subset
        (κ := n j - d₁ + 1) (by omega) (by omega) hfj_ne hsupp
      rw [hxj]
      have harith : d₁ ≤ n j - (n j - d₁ + 1) + 1 := by omega
      exact harith.trans (hrankJ.trans (Nat.le_add_right _ _))
    · obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hb
      have hxs₀ : x s₀.1 = qPolyMatrix F (n s₀.1) (b s₀) :=
        generalMSRDMap_apply_gt F n j d₁ h1 h2 (a, b) s₀.2
      have hxs₀_ne : x s₀.1 ≠ 0 := by
        rw [hxs₀]
        exact (qPolyMatrix_eq_zero_iff F (n s₀.1)).not.mpr hs₀
      have hranks₀ : 1 ≤ (x s₀.1).rank := by
        have h0 : (x s₀.1).rank ≠ 0 := by
          intro hr0
          have hwt : SumRankMetric.sumRankWeight (fun _ : Fin 1 ↦ x s₀.1) = 0 := by
            simp [SumRankMetric.sumRankWeight_def, hr0]
          have hzero := (SumRankMetric.sumRankWeight_eq_zero_iff _).mp hwt
          exact hxs₀_ne (congr_fun hzero 0)
        omega
      have hsum_gt : 1 ≤ ∑ i ∈ Finset.Ioi j, (x i).rank :=
        hranks₀.trans (Finset.single_le_sum (f := fun i ↦ (x i).rank)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ioi.mpr s₀.2))
      by_cases hd₁_eq1 : d₁ = 1
      · omega
      · let fj := generalBlockJCoeff F n j d₁ h2 (a, b)
        have htail_ne : tailToTailSlot F n j b ≠ 0 :=
          fun h0 ↦ hb (tailToTailSlot_injective F n j (h0.trans (map_zero _).symm))
        have htail_sum : ∑ p : TailSlot n j, tailSlotDeg n j p ≤ n j := by
          rw [sum_tailSlotDeg]
          exact h2
        have hslice_ne :
            indexedSubspaceMap F (n j) (tailSlotDeg n j) htail_sum (tailToTailSlot F n j b) ≠ 0 :=
          (indexedSubspaceMap_eq_zero_iff F (n j) (tailSlotDeg n j) htail_sum).not.mpr htail_ne
        have hfj_ne : fj ≠ 0 := by
          intro h0
          apply hslice_ne
          have hv_lt : n j - d₁ + 1 < n j := by omega
          have hval := congr_fun h0 ⟨n j - d₁ + 1, hv_lt⟩
          dsimp only [fj, Pi.zero_apply] at hval
          rw [generalBlockJCoeff_apply_eq F n j d₁ h2 (a, b) hd₁_eq1
            (r := ⟨n j - d₁ + 1, hv_lt⟩) rfl] at hval
          exact hval
        have hsupp : ∀ r : Fin (n j), n j - d₁ + 2 ≤ r.1 → fj r = 0 :=
          fun r hr ↦ generalBlockJCoeff_apply_gt F n j d₁ h2 (a, b) hr
        have hrankJ := le_rank_qPolyMatrix_of_support_subset
          (κ := n j - d₁ + 2) (by omega) (by omega) hfj_ne hsupp
        rw [hxj]
        have harith : d₁ ≤ (n j - (n j - d₁ + 2) + 1) + 1 := by omega
        exact harith.trans (Nat.add_le_add hrankJ hsum_gt)
  rw [hsplit, hsum_pre]
  omega

/-- Auxiliary Singleton-bound reverse inequality: any $F$-linear sum-rank-metric code $C$ with
minimum sum-rank distance $\ge \sum_{i < j} n_i + d_1$ ($1 \le d_1 \le n_j$) and $F$-dimension
equal to `(n j - d₁ + 1) * n j + ∑ s > j, n s * n s` has exact minimum sum-rank distance
$\sum_{i < j} n_i + d_1$ and satisfies `SumRankMetric.IsMSRD n n C`. -/
theorem minSumRankDist_eq_and_isMSRD_of_ge_and_finrank {F : Type*} [Field F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    {C : Submodule F (∀ i : Fin t, Matrix (Fin (n i)) (Fin (n i)) F)} (hC : C ≠ ⊥)
    (j : Fin t) {d₁ : ℕ} (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n j)
    (hd_ge : ∑ i ∈ Finset.Iio j, n i + d₁ ≤ SumRankMetric.minSumRankDist (SetLike.coe C))
    (hdim : Module.finrank F C = (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s) :
    SumRankMetric.minSumRankDist (SetLike.coe C) = ∑ i ∈ Finset.Iio j, n i + d₁ ∧
      SumRankMetric.IsMSRD n n C := by
  have hd_eq : SumRankMetric.minSumRankDist (SetLike.coe C) = ∑ i ∈ Finset.Iio j, n i + d₁ := by
    apply le_antisymm _ hd_ge
    by_contra hlt
    push Not at hlt
    have hmax := SumRankMetric.minSumRankDist_le_sum_min_card hC
    have hsum_card : ∑ i : Fin t,
        min (Fintype.card (Fin (n i))) (Fintype.card (Fin (n i))) = ∑ i : Fin t, n i := by
      simp
    rw [hsum_card] at hmax
    have hd_next_le : ∑ i ∈ Finset.Iio j, n i + d₁ + 1 ≤ ∑ i : Fin t, n i := by omega
    obtain ⟨⟨j', δ'⟩, ⟨hδ', hdecomp⟩, -⟩ :=
      SumRankMetric.existsUnique_block_decomp n
        (d := ∑ i ∈ Finset.Iio j, n i + d₁ + 1) (by omega) hd_next_le
    dsimp only at hδ' hdecomp
    have hsing := SumRankMetric.finrank_le_sumRankSingletonDim C hδ'
      (by rw [← hdecomp]; omega)
    rw [SumRankMetric.sumRankSingletonDim_eq_add n n j' hδ'.le, hdim] at hsing
    rcases lt_trichotomy j' j with hj_lt | rfl | hj_gt
    · have hsub : insert j' (Finset.Iio j') ⊆ Finset.Iio j := by
        intro x hx
        rw [Finset.mem_Iio]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hj_lt
        · exact lt_trans (Finset.mem_Iio.mp hx') hj_lt
      have hsum_le := Finset.sum_le_sum_of_subset (f := n) hsub
      rw [Finset.sum_insert Finset.notMem_Iio_self] at hsum_le
      omega
    · have hδ'_eq : d₁ = δ' := by omega
      subst hδ'_eq
      have hnj_pos : 0 < n j' := NeZero.pos (n j')
      have hsucc : (n j' - d₁ + 1) * n j' = (n j' - d₁) * n j' + n j' :=
        Nat.succ_mul (n j' - d₁) (n j')
      omega
    · have hsub_ioi : insert j' (Finset.Ioi j') ⊆ Finset.Ioi j := by
        intro x hx
        rw [Finset.mem_Ioi]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hj_gt
        · exact lt_trans hj_gt (Finset.mem_Ioi.mp hx')
      have hsum_ioi := Finset.sum_le_sum_of_subset (f := fun s ↦ n s * n s) hsub_ioi
      rw [Finset.sum_insert Finset.notMem_Ioi_self] at hsum_ioi
      have hle_j' : (n j' - δ') * n j' ≤ n j' * n j' :=
        Nat.mul_le_mul_right (n j') (Nat.sub_le _ _)
      have hnj_pos : 0 < (n j - d₁ + 1) * n j :=
        Nat.mul_pos (by omega) (NeZero.pos (n j))
      omega
  refine ⟨hd_eq, SumRankMetric.isMSRD_of_decomp hC (j := j) (δ := d₁ - 1) (by omega) ?_ ?_⟩
  · rw [hd_eq]
    omega
  · rw [hdim, SumRankMetric.sumRankSingletonDim_eq_add n n j (by omega)]
    have hsub : n j - (d₁ - 1) = n j - d₁ + 1 := by omega
    rw [hsub]

/-- **Theorem 3.1 — Exact minimum sum-rank distance**: `generalMSRDCode` has minimum sum-rank
distance equal to $\sum_{i < j} n_i + d_1$. -/
theorem minSumRankDist_generalMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) {d₁ : ℕ}
    (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n j)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    SumRankMetric.minSumRankDist
      (SetLike.coe (generalMSRDCode F n j d₁ h1 h2)) =
      ∑ i ∈ Finset.Iio j, n i + d₁ := by
  have hne := generalMSRDCode_ne_bot F n j hd₁1 h1 h2
  have hd_ge : ∑ i ∈ Finset.Iio j, n i + d₁ ≤
      SumRankMetric.minSumRankDist (SetLike.coe (generalMSRDCode F n j d₁ h1 h2)) := by
    rw [SumRankMetric.le_minSumRankDist_iff_forall_ne_zero hne]
    rintro _ ⟨p, rfl⟩ hx0
    have hp0 : p ≠ 0 := fun h ↦ hx0 (by rw [h, map_zero])
    exact le_sumRankWeight_generalMSRDMap F n j hd₁1 hd₁n h1 h2 hp0
  exact (minSumRankDist_eq_and_isMSRD_of_ge_and_finrank n hne j hd₁1 hd₁n hd_ge
    (finrank_generalMSRDCode F n j hd₁1 h1 h2)).1

/-- **Theorem 3.1 — MSRD optimality**: `generalMSRDCode` is an MSRD code
(`SumRankMetric.IsMSRD n n`). -/
theorem isMSRD_generalMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)] (j : Fin t) {d₁ : ℕ}
    (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n j)
    (h1 : ∀ i : Fin t, i < j →
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    SumRankMetric.IsMSRD n n (generalMSRDCode F n j d₁ h1 h2) := by
  have hne := generalMSRDCode_ne_bot F n j hd₁1 h1 h2
  have hd_ge : ∑ i ∈ Finset.Iio j, n i + d₁ ≤
      SumRankMetric.minSumRankDist (SetLike.coe (generalMSRDCode F n j d₁ h1 h2)) := by
    rw [minSumRankDist_generalMSRDCode F n j hd₁1 hd₁n h1 h2]
  exact (minSumRankDist_eq_and_isMSRD_of_ge_and_finrank n hne j hd₁1 hd₁n hd_ge
    (finrank_generalMSRDCode F n j hd₁1 h1 h2)).2

/-- **Theorem 3.1 (verbatim `StrictAnti` + predecessor hypothesis `n_{j-1}`)**
(`main.tex`, lines 77--80): let $n_0 > n_1 > \cdots > n_{t-1}$ be $t$ positive integers and let
$d_{sr} = \sum_{i < j} n_i + d_1$ ($1 \le d_1 \le n_j$, corresponding to $d_1 = \delta + 1$ in
Section 1 line 44). If
1. when $j > 0$, $n_{j - 1} \ge n_j (n_j - d_1 + 1) + \sum_{s > j} n_s^2$, and
2. $n_j \ge \sum_{s > j} n_s^2$,

then `generalMSRDCode` gives an explicit $F$-linear MSRD code of cardinality
$|F|^{n_j (n_j - d_1 + 1) + \sum_{s > j} n_s^2}$ and exact minimum sum-rank distance
$\sum_{i < j} n_i + d_1$. -/
theorem theorem31_msrd_code (F : Type*) [Field F] [Fintype F]
    {t : ℕ} {n : Fin t → ℕ} [∀ i, NeZero (n i)] (hstrict : StrictAnti n)
    (j : Fin t) {d₁ : ℕ} (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n j)
    (h1_pred : ∀ hj : 0 < j.1,
      (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤
        n ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj Nat.zero_lt_one) j.2⟩)
    (h2 : ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j) :
    let h1 : ∀ i : Fin t, i < j →
        (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i := fun i hij ↦ by
      have hj : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le i.1) hij
      have hle_pred : i ≤ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj Nat.zero_lt_one) j.2⟩ :=
        Fin.le_def.mpr (Nat.le_sub_one_of_lt hij)
      exact (h1_pred hj).trans (hstrict.antitone hle_pred)
    let C := generalMSRDCode F n j d₁ h1 h2
    Nat.card C = Fintype.card F ^ ((n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s) ∧
      SumRankMetric.minSumRankDist (SetLike.coe C) = ∑ i ∈ Finset.Iio j, n i + d₁ ∧
      SumRankMetric.IsMSRD n n C := by
  intro h1 C
  exact ⟨card_generalMSRDCode F n j hd₁1 h1 h2,
    minSumRankDist_generalMSRDCode F n j hd₁1 hd₁n h1 h2,
    isMSRD_generalMSRDCode F n j hd₁1 hd₁n h1 h2⟩

end Papers.arxiv_2206_02330

end
