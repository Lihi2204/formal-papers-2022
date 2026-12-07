module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v2), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04159.Construction

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Block Matrix Reductions and Single-Root Peeling for MSR Codes

This module implements the block-submatrix reductions, canonical node indexing, the general
single-root peeling lemma for hybrid Vandermonde/MSR block matrices, and Lemma `\ref{lm:idt}`
for the $(n, k)$ MSR array code construction of Wang–Li–Hu–Ye (`arXiv:2208.04159v2`).

## Main declarations

* **Submatrices and canonical indexing**:
  `Papers.arxiv_2208_04159.msrSubmatrix`, `Papers.arxiv_2208_04159.hybridSubmatrix`,
  `Papers.arxiv_2208_04159.canonSumZ`, `Papers.arxiv_2208_04159.canonCountZ`,
  `Papers.arxiv_2208_04159.canonNodeEmb`,
  `Papers.arxiv_2208_04159.canonNodeEmb_append_eq`,
  `Papers.arxiv_2208_04159.canonNodeEmb_update_two`,
  `Papers.arxiv_2208_04159.canonNodeEmb_update_one`,
  `Papers.arxiv_2208_04159.canonBlockMat`,
  `Papers.arxiv_2208_04159.submatrix_msrParityMatrix_injective_iff_canonBlockMat`, and
  `Papers.arxiv_2208_04159.canonBlockMat_mulVecLin_injective_iff_det_ne_zero`.
* **General single-root peel lemma and Lemma `\ref{lm:idt}`**:
  `Papers.arxiv_2208_04159.msrActivePoints`,
  `Papers.arxiv_2208_04159.msrActivePoints_of_inj`,
  `Papers.arxiv_2208_04159.msrActivePoints_of_forall_ne`,
  `Papers.arxiv_2208_04159.hybridSubmatrix_mulVec_eq_zero_snoc`,
  `Papers.arxiv_2208_04159.hybridSubmatrix_mulVec_eq_zero_two`,
  `Papers.arxiv_2208_04159.hybridSubmatrix_mulVec_eq_zero_snoc_tail`,
  `Papers.arxiv_2208_04159.case2Q`,
  `Papers.arxiv_2208_04159.case2Q_mulVec_eq_zero_of_canonBlockMat`, and
  `Papers.arxiv_2208_04159.det_case2Q_reindex_ne_zero`.

## Source correspondence

`main.tex`:
* Unlabeled block reduction (lines 827–829):
  `Papers.arxiv_2208_04159.submatrix_msrParityMatrix_injective_iff_canonBlockMat`.
* `Lemma \ref{lm:idt}` (lines 1422–1711):
  `Papers.arxiv_2208_04159.hybridSubmatrix_mulVec_eq_zero_snoc`,
  `Papers.arxiv_2208_04159.case2Q`,
  `Papers.arxiv_2208_04159.case2Q_mulVec_eq_zero_of_canonBlockMat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix

private lemma msrBlockVec_cast {F : Type*} [CommRing F] {v w r : ℕ} (hw : v = w)
    (lam : Fin (6 * v) → F) (p : Fin (3 * v)) (a b : Fin (2 ^ v)) :
    msrBlockVec v r lam p a b =
      msrBlockVec w r (fun j ↦ lam ⟨j.1, by rw [hw]; exact j.2⟩)
        (finCongr (congrArg (3 * ·) hw) p) (finCongr (congrArg (2 ^ ·) hw) a)
        (finCongr (congrArg (2 ^ ·) hw) b) := by subst hw; rfl

/-! ### Block submatrices, canonical indexing, and unlabeled reduction (lines 827–829) -/

section BlockSubmatrices

/-- Block submatrix of an MSR parity-check matrix on selected node indices `u : Fin k → Fin (3 * w)`
with subpacketization `2 ^ w` and block column height `h`. -/
def msrSubmatrix {F : Type*} [CommRing F] (w h k : ℕ) (lam : Fin (6 * w) → F)
    (u : Fin k → Fin (3 * w)) :
    Matrix (Fin (2 ^ w) × Fin h) (Fin k × Fin (2 ^ w)) F :=
  Matrix.of fun (a, l) (t, b) ↦ msrBlockVec w h lam (u t) a b l

/-- Unfolding identity for `msrSubmatrix`. -/
theorem msrSubmatrix_def {F : Type*} [CommRing F] (w h k : ℕ) (lam : Fin (6 * w) → F)
    (u : Fin k → Fin (3 * w)) :
    msrSubmatrix w h k lam u =
      Matrix.of fun (a, l) (t, b) ↦ msrBlockVec w h lam (u t) a b l := rfl

@[simp, grind =]
theorem msrSubmatrix_apply {F : Type*} [CommRing F] (w h k : ℕ) (lam : Fin (6 * w) → F)
    (u : Fin k → Fin (3 * w)) (row : Fin (2 ^ w) × Fin h) (col : Fin k × Fin (2 ^ w)) :
    msrSubmatrix w h k lam u row col = msrBlockVec w h lam (u col.1) row.1 col.2 row.2 := rfl

/-- When `u = id`, `msrSubmatrix` coincides with `msrParityMatrix`. -/
theorem msrSubmatrix_id_eq_msrParityMatrix {F : Type*} [CommRing F] (w h : ℕ)
    (lam : Fin (6 * w) → F) :
    msrSubmatrix w h (3 * w) lam id = msrParityMatrix w h lam := by ext ⟨a, l⟩ ⟨p, b⟩; simp

/-- Hybrid block submatrix combining `k` MSR node blocks along `u : Fin k → Fin (3 * w)` and `s`
diagonal Vandermonde blocks `(coeff j * I) ⊗ vandermondeCol h (μ j)`. -/
def hybridSubmatrix {F : Type*} [CommRing F] (w h k s : ℕ) (lam : Fin (6 * w) → F)
    (u : Fin k → Fin (3 * w)) (μ coeff : Fin s → F) :
    Matrix (Fin (2 ^ w) × Fin h) ((Fin k ⊕ Fin s) × Fin (2 ^ w)) F :=
  Matrix.of fun (a, l) (q, b) ↦ match q with
    | Sum.inl t => msrBlockVec w h lam (u t) a b l
    | Sum.inr j => if a = b then coeff j * vandermondeCol h (μ j) l else 0

/-- Unfolding identity for `hybridSubmatrix`. -/
theorem hybridSubmatrix_def {F : Type*} [CommRing F] (w h k s : ℕ) (lam : Fin (6 * w) → F)
    (u : Fin k → Fin (3 * w)) (μ coeff : Fin s → F) :
    hybridSubmatrix w h k s lam u μ coeff =
      Matrix.of fun (a, l) (q, b) ↦ match q with
        | Sum.inl t => msrBlockVec w h lam (u t) a b l
        | Sum.inr j => if a = b then coeff j * vandermondeCol h (μ j) l else 0 := rfl

@[simp, grind =]
theorem hybridSubmatrix_apply_inl {F : Type*} [CommRing F] (w h k s : ℕ) (lam : Fin (6 * w) → F)
    (u : Fin k → Fin (3 * w)) (μ coeff : Fin s → F) (row : Fin (2 ^ w) × Fin h)
    (t : Fin k) (b : Fin (2 ^ w)) :
    hybridSubmatrix w h k s lam u μ coeff row (Sum.inl t, b) =
      msrBlockVec w h lam (u t) row.1 b row.2 := rfl

@[simp, grind =]
theorem hybridSubmatrix_apply_inr {F : Type*} [CommRing F] (w h k s : ℕ) (lam : Fin (6 * w) → F)
    (u : Fin k → Fin (3 * w)) (μ coeff : Fin s → F) (row : Fin (2 ^ w) × Fin h)
    (j : Fin s) (b : Fin (2 ^ w)) :
    hybridSubmatrix w h k s lam u μ coeff row (Sum.inr j, b) =
      if row.1 = b then coeff j * vandermondeCol h (μ j) row.2 else 0 := rfl

/-- When `u = id`, `hybridSubmatrix` coincides with `hybridParityMatrix`. -/
theorem hybridSubmatrix_id_eq_hybridParityMatrix {F : Type*} [CommRing F] (w h s : ℕ)
    (lam : Fin (6 * w) → F) (μ coeff : Fin s → F) :
    hybridSubmatrix w h (3 * w) s lam id μ coeff = hybridParityMatrix w h s lam μ coeff := by
  ext ⟨a, l⟩ ⟨q, b⟩; cases q <;> simp

/-- Total number of active node groups `∑ t, z t` for a canonical pattern type `z : Fin 7 → ℕ`. -/
def canonSumZ (z : Fin 7 → ℕ) : ℕ := z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6

/-- Unfolding identity for `canonSumZ`. -/
theorem canonSumZ_def (z : Fin 7 → ℕ) :
    canonSumZ z = z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 := rfl

/-- `canonSumZ` specialized to Case 1 `(z₁, 0, ..., 0)`. -/
theorem canonSumZ_case1 (z₁ : ℕ) : canonSumZ ![z₁, 0, 0, 0, 0, 0, 0] = z₁ := by
  simp [canonSumZ_def]

@[simp, grind =]
theorem canonSumZ_case2 (z₁ z₂ : ℕ) : canonSumZ ![z₁, z₂, 0, 0, 0, 0, 0] = z₁ + z₂ := by
  simp [canonSumZ_def]

/-- Total number of erased nodes `3z₀ + 2z₁ + 2z₂ + 2z₃ + z₄ + z₅ + z₆`. -/
def canonCountZ (z : Fin 7 → ℕ) : ℕ :=
  3 * z 0 + 2 * z 1 + 2 * z 2 + 2 * z 3 + z 4 + z 5 + z 6

/-- Unfolding identity for `canonCountZ`. -/
theorem canonCountZ_def (z : Fin 7 → ℕ) :
    canonCountZ z = 3 * z 0 + 2 * z 1 + 2 * z 2 + 2 * z 3 + z 4 + z 5 + z 6 := rfl

/-- `canonCountZ` specialized to Case 1 `(z₁, 0, ..., 0)`. -/
theorem canonCountZ_case1 (z₁ : ℕ) : canonCountZ ![z₁, 0, 0, 0, 0, 0, 0] = 3 * z₁ := by
  simp [canonCountZ_def]

@[simp, grind =]
theorem canonCountZ_case2 (z₁ z₂ : ℕ) :
    canonCountZ ![z₁, z₂, 0, 0, 0, 0, 0] = 3 * z₁ + 2 * z₂ := by simp [canonCountZ_def]

/-- Canonical node count never exceeds `3 * canonSumZ z`. -/
theorem canonCountZ_le_three_mul_canonSumZ (z : Fin 7 → ℕ) :
    canonCountZ z ≤ 3 * canonSumZ z := by rw [canonCountZ_def, canonSumZ_def]; omega

/-- Every node in `msrCanonicalSet z` lies in the first `canonSumZ z` groups. -/
theorem div_three_lt_canonSumZ_of_mem_msrCanonicalSet {w : ℕ} {z : Fin 7 → ℕ}
    {p : Fin (3 * w)} (hp : p ∈ msrCanonicalSet z) : p.1 / 3 < canonSumZ z := by
  rw [mem_msrCanonicalSet_iff] at hp; rw [canonSumZ_def]
  rcases hp with h | h | h | h | h | h | h <;> omega

/-- Every node in `msrCanonicalSet z` has raw index `< 3 * canonSumZ z`. -/
theorem val_lt_three_mul_canonSumZ_of_mem_msrCanonicalSet {w : ℕ} {z : Fin 7 → ℕ}
    {p : Fin (3 * w)} (hp : p ∈ msrCanonicalSet z) : p.1 < 3 * canonSumZ z := by
  have hdiv := div_three_lt_canonSumZ_of_mem_msrCanonicalSet hp; omega

/-- Membership in `msrCanonicalSet z` is preserved when casting along `w₁ ≤ w₂`. -/
theorem mem_msrCanonicalSet_castLE {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (z : Fin 7 → ℕ)
    (p : Fin (3 * w₁)) :
    (⟨p.1, by omega⟩ : Fin (3 * w₂)) ∈ msrCanonicalSet z ↔ p ∈ msrCanonicalSet z := by
  simp [mem_msrCanonicalSet_iff]

/-- Constructive finset of canonical node indices on `Fin (3 * canonSumZ z)`. -/
def canonFinset (z : Fin 7 → ℕ) : Finset (Fin (3 * canonSumZ z)) :=
  @Finset.filter (Fin (3 * canonSumZ z)) (· ∈ msrCanonicalSet z)
    (fun p ↦ decidable_of_iff' _ (mem_msrCanonicalSet_iff z p)) Finset.univ

/-- Unfolding identity for `canonFinset`. -/
theorem canonFinset_def (z : Fin 7 → ℕ) :
    canonFinset z = @Finset.filter (Fin (3 * canonSumZ z)) (· ∈ msrCanonicalSet z)
      (fun p ↦ decidable_of_iff' _ (mem_msrCanonicalSet_iff z p)) Finset.univ := rfl

@[simp, grind =]
theorem mem_canonFinset (z : Fin 7 → ℕ) (p : Fin (3 * canonSumZ z)) :
    p ∈ canonFinset z ↔ p ∈ msrCanonicalSet z := by
  rw [canonFinset_def, @Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

/-- Cardinality of `canonFinset z`. -/
theorem card_canonFinset (z : Fin 7 → ℕ) : (canonFinset z).card = canonCountZ z := by
  have hcoe : (canonFinset z : Set (Fin (3 * canonSumZ z))) = msrCanonicalSet z := by ext p; simp
  rw [← Set.ncard_coe_finset, hcoe]; exact ncard_msrCanonicalSet (w := canonSumZ z) le_rfl

/-- Increasing enumeration `Fin (canonCountZ z) ↪o Fin (3 * canonSumZ z)` of `msrCanonicalSet z`. -/
def canonNodeEmb (z : Fin 7 → ℕ) : Fin (canonCountZ z) ↪o Fin (3 * canonSumZ z) :=
  (canonFinset z).orderEmbOfFin (card_canonFinset z)

/-- Unfolding identity for `canonNodeEmb`. -/
theorem canonNodeEmb_def (z : Fin 7 → ℕ) :
    canonNodeEmb z = (canonFinset z).orderEmbOfFin (card_canonFinset z) := rfl

/-- The range of `canonNodeEmb z` equals `msrCanonicalSet z` on `Fin (3 * canonSumZ z)`. -/
theorem range_canonNodeEmb (z : Fin 7 → ℕ) : Set.range (canonNodeEmb z) = msrCanonicalSet z := by
  rw [canonNodeEmb, Finset.range_orderEmbOfFin]; ext p; simp

/-- Every value of `canonNodeEmb z` belongs to `msrCanonicalSet z`. -/
theorem canonNodeEmb_mem (z : Fin 7 → ℕ) (t : Fin (canonCountZ z)) :
    canonNodeEmb z t ∈ msrCanonicalSet z := by
  rw [← range_canonNodeEmb z]; exact Set.mem_range_self t

/-- In Case 1 (`z = ![z₁, 0, 0, 0, 0, 0, 0]`), `canonNodeEmb z` is `t ↦ t`. -/
theorem canonNodeEmb_case1 (z₁ : ℕ) (t : Fin (canonCountZ ![z₁, 0, 0, 0, 0, 0, 0])) :
    (canonNodeEmb ![z₁, 0, 0, 0, 0, 0, 0] t).1 = t.1 := by
  let z : Fin 7 → ℕ := ![z₁, 0, 0, 0, 0, 0, 0]
  have heq_cnt : canonCountZ z = 3 * canonSumZ z := by simp [z]
  let f : Fin (canonCountZ z) ↪o Fin (3 * canonSumZ z) :=
    (Fin.castOrderIso heq_cnt).toOrderEmbedding
  have hf_mem : ∀ x : Fin (canonCountZ z), f x ∈ canonFinset z := fun x ↦ by
    rw [mem_canonFinset, mem_msrCanonicalSet_iff]; left
    have hlt : (f x).1 < 3 * canonSumZ z := (f x).2
    have hsum : canonSumZ z = z₁ := canonSumZ_case1 z₁; change (f x).1 / 3 < z₁; omega
  have huniq : f = canonNodeEmb z := Finset.orderEmbOfFin_unique' (card_canonFinset z) hf_mem
  rw [← huniq]; rfl

/-- General prefix/tail uniqueness principle for `canonNodeEmb`. -/
theorem canonNodeEmb_append_eq {z' z : Fin 7 → ℕ} {d : ℕ}
    (hsum : canonSumZ z' ≤ canonSumZ z) (hcount : canonCountZ z = canonCountZ z' + d)
    (hpref : ∀ t : Fin (canonCountZ z'),
      (⟨(canonNodeEmb z' t).1, by omega⟩ : Fin (3 * canonSumZ z)) ∈ msrCanonicalSet z)
    (tail : Fin d ↪o Fin (3 * canonSumZ z)) (htail_mem : ∀ j : Fin d, tail j ∈ msrCanonicalSet z)
    (htail_ge : ∀ j : Fin d, 3 * canonSumZ z' ≤ (tail j).1) :
    (∀ t : Fin (canonCountZ z'), (canonNodeEmb z ⟨t.1, by omega⟩).1 = (canonNodeEmb z' t).1) ∧
    (∀ j : Fin d, canonNodeEmb z ⟨canonCountZ z' + j.1, by omega⟩ = tail j) := by
  let gFun : Fin (canonCountZ z' + d) → Fin (3 * canonSumZ z) := fun x ↦
    if hx : x.1 < canonCountZ z' then ⟨(canonNodeEmb z' ⟨x.1, hx⟩).1, by omega⟩
    else tail ⟨x.1 - canonCountZ z', by omega⟩
  have hg_mono : StrictMono gFun := fun a b hab ↦ by
    change a.1 < b.1 at hab
    by_cases ha : a.1 < canonCountZ z' <;> by_cases hb : b.1 < canonCountZ z'
    · simp only [gFun, ha, hb, ↓reduceDIte]; exact (canonNodeEmb z').strictMono (Fin.lt_def.mpr hab)
    · simp only [gFun, ha, hb, ↓reduceDIte]
      have h1 : (canonNodeEmb z' ⟨a.1, ha⟩).1 < 3 * canonSumZ z' := (canonNodeEmb z' _).2
      have h2 := htail_ge ⟨b.1 - canonCountZ z', by omega⟩; exact Fin.lt_def.mpr (by dsimp; omega)
    · exfalso; omega
    · simp only [gFun, ha, hb, ↓reduceDIte]; exact tail.strictMono (Fin.lt_def.mpr (by simp; omega))
  let g : Fin (canonCountZ z) ↪o Fin (3 * canonSumZ z) :=
    (Fin.castOrderIso hcount).toOrderEmbedding.trans (OrderEmbedding.ofStrictMono gFun hg_mono)
  have huniq : g = canonNodeEmb z := Finset.orderEmbOfFin_unique' (card_canonFinset z) fun x ↦ by
    rw [mem_canonFinset]; dsimp [g, gFun]; split_ifs
    · exact hpref _
    · exact htail_mem _
  refine ⟨fun t ↦ ?_, fun j ↦ ?_⟩
  · rw [← congrArg Fin.val (DFunLike.congr_fun huniq ⟨t.1, by omega⟩)]; simp [g, gFun, t.2]
  · rw [← DFunLike.congr_fun huniq ⟨canonCountZ z' + j.1, by omega⟩]
    simp [g, gFun]

/-- Incrementing `z' i` adds `1` to `canonSumZ`. -/
theorem canonSumZ_update {z' : Fin 7 → ℕ} {i : Fin 7} :
    canonSumZ (Function.update z' i (z' i + 1)) = canonSumZ z' + 1 := by
  fin_cases i <;> simp [canonSumZ_def, Function.update] <;> omega

private lemma mem_msrCanonicalSet_update_of_gt_eq_zero {z' : Fin 7 → ℕ} {i : Fin 7}
    (hi : ∀ k : Fin 7, i < k → z' k = 0) (p : Fin (3 * canonSumZ z'))
    (hp : p ∈ msrCanonicalSet z') :
    (⟨p.1, by have := canonSumZ_update (z' := z') (i := i); omega⟩ :
        Fin (3 * canonSumZ (Function.update z' i (z' i + 1)))) ∈
      msrCanonicalSet (Function.update z' i (z' i + 1)) := by
  have hdiv : p.1 / 3 < z' 0 + z' 1 + z' 2 + z' 3 + z' 4 + z' 5 + z' 6 := by
    rw [← canonSumZ_def]; exact div_three_lt_canonSumZ_of_mem_msrCanonicalSet hp
  rw [mem_msrCanonicalSet_iff] at hp ⊢
  fin_cases i <;> simp only [Function.update_apply, Fin.isValue] at * <;>
    (try have h1 := hi 1 (by decide)) <;> (try have h2 := hi 2 (by decide)) <;>
    (try have h3 := hi 3 (by decide)) <;> (try have h4 := hi 4 (by decide)) <;>
    (try have h5 := hi 5 (by decide)) <;> (try have h6 := hi 6 (by decide)) <;>
    rcases hp with h | h | h | h | h | h | h <;> simp_all <;> omega

/-- General two-node extension lemma for `canonNodeEmb` (Cases 2, 3, 4). -/
theorem canonNodeEmb_update_two {z' : Fin 7 → ℕ} {i : Fin 7}
    (hi : ∀ k : Fin 7, i < k → z' k = 0) (m₀ m₁ : ℕ) (hm01 : m₀ < m₁) (hm1 : m₁ < 3)
    (hcnt : canonCountZ (Function.update z' i (z' i + 1)) = canonCountZ z' + 2)
    (hm_mem0 : (⟨3 * canonSumZ z' + m₀, by rw [canonSumZ_update]; omega⟩ :
        Fin (3 * canonSumZ (Function.update z' i (z' i + 1)))) ∈
        msrCanonicalSet (Function.update z' i (z' i + 1)))
    (hm_mem1 : (⟨3 * canonSumZ z' + m₁, by rw [canonSumZ_update]; omega⟩ :
        Fin (3 * canonSumZ (Function.update z' i (z' i + 1)))) ∈
        msrCanonicalSet (Function.update z' i (z' i + 1))) :
    let z := Function.update z' i (z' i + 1)
    (∀ t : Fin (canonCountZ z'),
      (canonNodeEmb z ⟨t.1, by rw [hcnt]; omega⟩).1 = (canonNodeEmb z' t).1) ∧
    (canonNodeEmb z ⟨canonCountZ z', by rw [hcnt]; omega⟩).1 = 3 * canonSumZ z' + m₀ ∧
    (canonNodeEmb z ⟨canonCountZ z' + 1, by rw [hcnt]; omega⟩).1 = 3 * canonSumZ z' + m₁ := by
  let z := Function.update z' i (z' i + 1)
  have hsum : canonSumZ z = canonSumZ z' + 1 := canonSumZ_update
  let p₀ : Fin (3 * canonSumZ z) := ⟨3 * canonSumZ z' + m₀, by omega⟩
  let p₁ : Fin (3 * canonSumZ z) := ⟨3 * canonSumZ z' + m₁, by omega⟩
  let tail : Fin 2 ↪o Fin (3 * canonSumZ z) := OrderEmbedding.ofStrictMono ![p₀, p₁] fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | exact Fin.lt_def.mpr (by dsimp [p₀, p₁]; omega)
  have hres := canonNodeEmb_append_eq (z' := z') (z := z) (by omega) hcnt
    (fun t ↦ mem_msrCanonicalSet_update_of_gt_eq_zero hi _ (canonNodeEmb_mem z' t))
    tail (fun j ↦ by fin_cases j <;> assumption)
    (fun j ↦ by
      fin_cases j
      · exact Nat.le_add_right _ m₀
      · exact Nat.le_add_right _ m₁)
  exact ⟨hres.1, congrArg Fin.val (hres.2 0), congrArg Fin.val (hres.2 1)⟩

/-- General one-node extension lemma for `canonNodeEmb` (Cases 5, 6, 7). -/
theorem canonNodeEmb_update_one {z' : Fin 7 → ℕ} {i : Fin 7}
    (hi : ∀ k : Fin 7, i < k → z' k = 0) (m₀ : ℕ) (hm0 : m₀ < 3)
    (hcnt : canonCountZ (Function.update z' i (z' i + 1)) = canonCountZ z' + 1)
    (hm_mem0 : (⟨3 * canonSumZ z' + m₀, by rw [canonSumZ_update]; omega⟩ :
        Fin (3 * canonSumZ (Function.update z' i (z' i + 1)))) ∈
        msrCanonicalSet (Function.update z' i (z' i + 1))) :
    let z := Function.update z' i (z' i + 1)
    (∀ t : Fin (canonCountZ z'),
      (canonNodeEmb z ⟨t.1, by rw [hcnt]; omega⟩).1 = (canonNodeEmb z' t).1) ∧
    (canonNodeEmb z ⟨canonCountZ z', by rw [hcnt]; omega⟩).1 = 3 * canonSumZ z' + m₀ := by
  let z := Function.update z' i (z' i + 1)
  have hsum : canonSumZ z = canonSumZ z' + 1 := canonSumZ_update
  let p₀ : Fin (3 * canonSumZ z) := ⟨3 * canonSumZ z' + m₀, by omega⟩
  let tail : Fin 1 ↪o Fin (3 * canonSumZ z) := OrderEmbedding.ofStrictMono (fun _ ↦ p₀)
    fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)
  have hres := canonNodeEmb_append_eq (z' := z') (z := z) (by omega) hcnt
    (fun t ↦ mem_msrCanonicalSet_update_of_gt_eq_zero hi _ (canonNodeEmb_mem z' t))
    tail (fun j ↦ by fin_cases j; exact hm_mem0)
    (fun j ↦ by fin_cases j; change 3 * canonSumZ z' ≤ p₀.1; dsimp [p₀]; omega)
  exact ⟨hres.1, congrArg Fin.val (hres.2 0)⟩

/-- Canonical reduced block matrix `M_{\vec{z}}` on `canonSumZ z` groups and `canonCountZ z`
erased nodes of type `z : Fin 7 → ℕ`. -/
def canonBlockMat {F : Type*} [CommRing F] (z : Fin 7 → ℕ) (r : ℕ)
    (lam : Fin (6 * canonSumZ z) → F) :
    Matrix (Fin (2 ^ canonSumZ z) × Fin r) (Fin (canonCountZ z) × Fin (2 ^ canonSumZ z)) F :=
  msrSubmatrix (canonSumZ z) r (canonCountZ z) lam (canonNodeEmb z)

/-- Unfolding identity for `canonBlockMat`. -/
theorem canonBlockMat_def {F : Type*} [CommRing F] (z : Fin 7 → ℕ) (r : ℕ)
    (lam : Fin (6 * canonSumZ z) → F) :
    canonBlockMat z r lam =
      msrSubmatrix (canonSumZ z) r (canonCountZ z) lam (canonNodeEmb z) := rfl

@[simp, grind =]
theorem canonBlockMat_apply {F : Type*} [CommRing F] (z : Fin 7 → ℕ) (r : ℕ)
    (lam : Fin (6 * canonSumZ z) → F) (row : Fin (2 ^ canonSumZ z) × Fin r)
    (col : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z)) :
    canonBlockMat z r lam row col =
      msrBlockVec (canonSumZ z) r lam (canonNodeEmb z col.1) row.1 col.2 row.2 := rfl

/-- Block reduction for canonical erasures: testing injectivity of the parity-check submatrix on
`msrCanonicalSet z` across `w ≥ canonSumZ z` groups reduces to testing injectivity of
`canonBlockMat z (canonCountZ z)` on `canonSumZ z` groups. -/
theorem submatrix_msrParityMatrix_injective_iff_canonBlockMat {F : Type*} [CommRing F]
    {w : ℕ} {z : Fin 7 → ℕ} (hz : canonSumZ z ≤ w) (lam : Fin (6 * w) → F)
    (Ffin : Finset (Fin (3 * w))) (hFfin : ∀ p, p ∈ Ffin ↔ p ∈ msrCanonicalSet z) :
    Function.Injective
        ((msrParityMatrix w (canonCountZ z) lam).submatrix id
          (fun p : Ffin × Fin (2 ^ w) ↦ (p.1.1, p.2))).mulVecLin ↔
      Function.Injective
        (canonBlockMat z (canonCountZ z)
          (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.mul_le_mul_left 6 hz)⟩)).mulVecLin := by
  let v := canonSumZ z; let r := canonCountZ z
  let lam' : Fin (6 * v) → F :=
    fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.mul_le_mul_left 6 hz)⟩
  let Hsub := (msrParityMatrix w r lam).submatrix id (fun p : Ffin × Fin (2 ^ w) ↦ (p.1.1, p.2))
  let toFfin : Fin r → Ffin := fun t ↦
    ⟨⟨(canonNodeEmb z t).1, by have := (canonNodeEmb z t).2; omega⟩,
      (hFfin _).mpr ((mem_msrCanonicalSet_castLE hz z (canonNodeEmb z t)).mpr
        (canonNodeEmb_mem z t))⟩
  have hbij_F : Function.Bijective toFfin := by
    refine ⟨fun t₁ t₂ h ↦ (canonNodeEmb z).injective (Fin.ext (congrArg (fun x ↦ x.1.1) h)), ?_⟩
    rintro ⟨p, hp⟩; have hp_mem := (hFfin p).mp hp
    have hlt := val_lt_three_mul_canonSumZ_of_mem_msrCanonicalSet hp_mem
    have hp_mem' := (mem_msrCanonicalSet_castLE hz z ⟨p.1, hlt⟩).mp hp_mem
    rw [← range_canonNodeEmb z] at hp_mem'; obtain ⟨t, ht⟩ := hp_mem'
    exact ⟨t, Subtype.ext (Fin.ext (by simpa [toFfin] using congrArg Fin.val ht))⟩
  let eF : Fin r ≃ Ffin := Equiv.ofBijective toFfin hbij_F
  let eLH := msrLowHighEquiv v w hz
  let eCol : Fin (2 ^ (w - v)) × (Fin r × Fin (2 ^ v)) ≃ Ffin × Fin (2 ^ w) :=
    { toFun := fun (q, (t, b')) ↦ (eF t, eLH.symm (q, b'))
      invFun := fun (p, b) ↦ ((eLH b).1, (eF.symm p, (eLH b).2))
      left_inv := fun (q, (t, b')) ↦ by simp
      right_inv := fun (p, b) ↦ by simp }
  have heCol : ∀ q t b', eCol (q, (t, b')) = (eF t, eLH.symm (q, b')) := fun _ _ _ ↦ rfl
  have heF : ∀ t, (eF t).1 = ⟨(canonNodeEmb z t).1, by have := (canonNodeEmb z t).2; omega⟩ :=
    fun _ ↦ rfl
  have hmul_eq : ∀ (x : Ffin × Fin (2 ^ w) → F) (q₁ : Fin (2 ^ (w - v)))
      (a' : Fin (2 ^ v)) (l : Fin r),
      (Hsub *ᵥ x) (eLH.symm (q₁, a'), l) =
        (canonBlockMat z r lam' *ᵥ fun tb ↦ x (eF tb.1, eLH.symm (q₁, tb.2))) (a', l) := by
    intro x q₁ a' l
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← eCol.sum_comp,
      Fintype.sum_prod_type]
    have hsum_q : ∀ q₂ : Fin (2 ^ (w - v)), q₂ ≠ q₁ →
        (∑ tb : Fin r × Fin (2 ^ v),
          Hsub (eLH.symm (q₁, a'), l) (eCol (q₂, tb)) * x (eCol (q₂, tb))) = 0 := by
      intro q₂ hq; refine Finset.sum_eq_zero fun tb _ ↦ ?_; rw [heCol]
      change msrBlockVec w r lam (eF tb.1).1 (eLH.symm (q₁, a')) (eLH.symm (q₂, tb.2)) l * _ = 0
      rw [heF]; have hb := congrFun (msrBlockVec_msrLowHighEquiv_symm (r := r) hz lam
        (canonNodeEmb z tb.1) q₁ q₂ a' tb.2) l
      rw [ite_eq_right (fun h ↦ absurd h hq.symm), Pi.zero_apply] at hb; rw [hb, zero_mul]
    rw [Finset.sum_eq_single q₁ (fun q₂ _ hq ↦ hsum_q q₂ hq)
      (fun h ↦ absurd (Finset.mem_univ q₁) h)]
    refine Finset.sum_congr rfl fun tb _ ↦ ?_; rw [heCol]
    change msrBlockVec w r lam (eF tb.1).1 (eLH.symm (q₁, a')) (eLH.symm (q₁, tb.2)) l * _ =
      msrBlockVec v r lam' (canonNodeEmb z tb.1) a' tb.2 l * _
    rw [heF]; have hblk := congrFun (msrBlockVec_msrLowHighEquiv_symm (r := r) hz lam
      (canonNodeEmb z tb.1) q₁ q₁ a' tb.2) l
    rw [ite_eq_left rfl] at hblk; exact congrArg (· * _) hblk
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]; simp only [Matrix.mulVecLin_apply]
  constructor
  · intro hH y hy
    let x : Ffin × Fin (2 ^ w) → F := fun c ↦
      let p := eCol.symm c; if p.1 = ⟨0, Nat.two_pow_pos _⟩ then y p.2 else 0
    have hx0 : Hsub *ᵥ x = 0 := by
      ext ⟨a, l⟩; rw [(eLH.symm_apply_apply a).symm]
      change (Hsub *ᵥ x) (eLH.symm ((eLH a).1, (eLH a).2), l) = 0
      rw [hmul_eq x (eLH a).1 (eLH a).2 l]
      by_cases hq : (eLH a).1 = ⟨0, Nat.two_pow_pos _⟩
      · have hfn : (fun tb : Fin r × Fin (2 ^ v) ↦
            x (eF tb.1, eLH.symm ((eLH a).1, tb.2))) = y := by
          ext tb; have hsym : eCol.symm (eF tb.1, eLH.symm ((eLH a).1, tb.2)) = ((eLH a).1, tb) :=
            eCol.symm_apply_apply ((eLH a).1, tb)
          simp only [x]; rw [hsym]; simp [hq]
        rw [hfn]; exact congrFun hy ((eLH a).2, l)
      · have hfn : (fun tb : Fin r × Fin (2 ^ v) ↦
            x (eF tb.1, eLH.symm ((eLH a).1, tb.2))) = 0 := by
          ext tb; have hsym : eCol.symm (eF tb.1, eLH.symm ((eLH a).1, tb.2)) = ((eLH a).1, tb) :=
            eCol.symm_apply_apply ((eLH a).1, tb)
          simp only [x]; rw [hsym]; exact ite_eq_right (fun h ↦ absurd h hq)
        rw [hfn, Matrix.mulVec_zero]; rfl
    have hx_eq := hH x hx0
    ext tb
    simpa [x, eCol.symm_apply_apply] using congrFun hx_eq (eCol (⟨0, Nat.two_pow_pos _⟩, tb))
  · intro hC x hx; ext c; obtain ⟨⟨q₁, tb⟩, rfl⟩ := eCol.surjective c
    have hy : canonBlockMat z r lam' *ᵥ (fun tb' ↦ x (eF tb'.1, eLH.symm (q₁, tb'.2))) = 0 := by
      ext ⟨a', l⟩; rw [← hmul_eq x q₁ a' l]; exact congrFun hx (eLH.symm (q₁, a'), l)
    exact congrFun (hC _ hy) tb

/-- Over any integral domain `F`, injectivity of `(canonBlockMat z (canonCountZ z) lam).mulVecLin`
is equivalent to nonvanishing of the square determinant. -/
theorem canonBlockMat_mulVecLin_injective_iff_det_ne_zero {F : Type*} [CommRing F] [IsDomain F]
    {z : Fin 7 → ℕ} (lam : Fin (6 * canonSumZ z) → F) :
    Function.Injective (canonBlockMat z (canonCountZ z) lam).mulVecLin ↔
      ((canonBlockMat z (canonCountZ z) lam).reindex
        (Equiv.prodComm (Fin (2 ^ canonSumZ z)) (Fin (canonCountZ z)))
        (Equiv.refl _)).det ≠ 0 := by
  let e := Equiv.prodComm (Fin (2 ^ canonSumZ z)) (Fin (canonCountZ z))
  let Msq := (canonBlockMat z (canonCountZ z) lam).reindex e (Equiv.refl _)
  rw [injective_iff_map_eq_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff (M := Msq)]
  simp only [Matrix.mulVecLin_apply, not_exists, not_and]
  have hmul : ∀ (y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F) l a,
      (Msq *ᵥ y) (l, a) = (canonBlockMat z (canonCountZ z) lam *ᵥ y) (a, l) := fun y l a ↦ by
    simp [Msq, e, Matrix.mulVec, dotProduct]
  constructor
  · intro h y hy0 hy; apply hy0; apply h y; ext ⟨a, l⟩; rw [← hmul y l a]; exact congrFun hy (l, a)
  · intro h y hy; by_contra hy0; apply h y hy0
    ext ⟨l, a⟩; rw [hmul y l a]; exact congrFun hy (a, l)

end BlockSubmatrices

/-! ### General single-root peel lemma and Lemma `\ref{lm:idt}` -/

section SingleRootPeelAndCase2

/-- Both active evaluation points `λ_{6*(p/3)+2*(p%3)}` and `λ_{6*(p/3)+2*(p%3)+1}` of node `p`
are distinct from `ρ`. -/
def msrActivePoints {F : Type*} (w : ℕ) (lam : Fin (6 * w) → F) (p : Fin (3 * w)) (ρ : F) :
    Prop :=
  lam ⟨6 * (p.1 / 3) + 2 * (p.1 % 3), by omega⟩ ≠ ρ ∧
    lam ⟨6 * (p.1 / 3) + 2 * (p.1 % 3) + 1, by omega⟩ ≠ ρ

/-- Unfolding identity for `msrActivePoints`. -/
theorem msrActivePoints_def {F : Type*} (w : ℕ) (lam : Fin (6 * w) → F) (p : Fin (3 * w))
    (ρ : F) :
    msrActivePoints w lam p ρ ↔
      lam ⟨6 * (p.1 / 3) + 2 * (p.1 % 3), by omega⟩ ≠ ρ ∧
        lam ⟨6 * (p.1 / 3) + 2 * (p.1 % 3) + 1, by omega⟩ ≠ ρ := Iff.rfl

@[simp, grind =]
theorem msrActivePoints_iff {F : Type*} (w : ℕ) (lam : Fin (6 * w) → F) (p : Fin (3 * w))
    (ρ : F) :
    msrActivePoints w lam p ρ ↔
      lam ⟨6 * (p.1 / 3) + 2 * (p.1 % 3), by omega⟩ ≠ ρ ∧
        lam ⟨6 * (p.1 / 3) + 2 * (p.1 % 3) + 1, by omega⟩ ≠ ρ := Iff.rfl

/-- If `lam` is injective and `g : Fin (6 * w)` lies outside node `p`'s group, then
`msrActivePoints w lam p (lam g)`. -/
theorem msrActivePoints_of_inj {F : Type*} {w : ℕ} {lam : Fin (6 * w) → F}
    (hlam : Function.Injective lam) (p : Fin (3 * w)) {g : Fin (6 * w)}
    (hg : g.1 / 6 ≠ p.1 / 3) : msrActivePoints w lam p (lam g) := by
  rw [msrActivePoints_def]; constructor <;> refine hlam.ne (Fin.ne_of_val_ne ?_) <;> dsimp <;> omega

/-- If `ρ` differs from every `lam j`, then `msrActivePoints w lam p ρ` holds for all `p`. -/
theorem msrActivePoints_of_forall_ne {F : Type*} {w : ℕ} {lam : Fin (6 * w) → F}
    (p : Fin (3 * w)) {ρ : F} (hρ : ∀ j : Fin (6 * w), lam j ≠ ρ) :
    msrActivePoints w lam p ρ := ⟨hρ _, hρ _⟩

private def flipBit {w : ℕ} (i : Fin w) (a : Fin (2 ^ w)) : Fin (2 ^ w) :=
  (msrBitsEquiv w).symm (Function.update (msrBitsEquiv w a) i (!(msrBitAt w a i)))

private lemma msrBitAt_flipBit_self {w : ℕ} (i : Fin w) (a : Fin (2 ^ w)) :
    msrBitAt w (flipBit i a) i = !(msrBitAt w a i) := by simp [flipBit]

private lemma msrBitAt_flipBit_of_ne {w : ℕ} {i j : Fin w} (hji : j ≠ i) (a : Fin (2 ^ w)) :
    msrBitAt w (flipBit i a) j = msrBitAt w a j := by simp [flipBit, Function.update_of_ne hji]

private lemma flipBit_ne_self {w : ℕ} (i : Fin w) (a : Fin (2 ^ w)) : flipBit i a ≠ a := by
  intro h; have hb := congrArg (fun x ↦ msrBitAt w x i) h; rw [msrBitAt_flipBit_self] at hb
  cases h0 : msrBitAt w a i <;> simp [h0] at hb

private lemma partner_eq_flipBit {w : ℕ} {i : Fin w} {a b : Fin (2 ^ w)}
    (hflip : msrBitAt w b i = !(msrBitAt w a i))
    (hother : ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) : b = flipBit i a := by
  apply msrBitAt_ext; intro j; by_cases hji : j = i
  · subst hji; simp [msrBitAt_flipBit_self, hflip]
  · simp [msrBitAt_flipBit_of_ne hji, hother j hji]

private lemma msrBlockVec_peel_node_sum {F : Type*} [CommRing F] {w h' : ℕ}
    (lam : Fin (6 * w) → F) (ρ : F) (p : Fin (3 * w)) (a : Fin (2 ^ w)) (l : Fin h')
    (y : Fin (2 ^ w) → F) :
    let i : Fin w := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
    let y' : Fin (2 ^ w) → F := fun b ↦
      if p.1 % 3 = 0 then
        if msrBitAt w b i = true then (lam ⟨6 * i.1 + 1, by omega⟩ - ρ) * y b
        else (lam ⟨6 * i.1, by omega⟩ - ρ) * (y b + y (flipBit i b)) -
          (lam ⟨6 * i.1 + 1, by omega⟩ - ρ) * y (flipBit i b)
      else if p.1 % 3 = 1 then
        if msrBitAt w b i = false then (lam ⟨6 * i.1 + 2, by omega⟩ - ρ) * y b
        else (lam ⟨6 * i.1 + 3, by omega⟩ - ρ) * (y b + y (flipBit i b)) -
          (lam ⟨6 * i.1 + 2, by omega⟩ - ρ) * y (flipBit i b)
      else (lam ⟨6 * i.1 + 4 + (msrBitAt w b i).toNat, by
        cases msrBitAt w b i <;> simp <;> omega⟩ - ρ) * y b
    (∑ b : Fin (2 ^ w),
      (msrBlockVec w (h' + 1) lam p a b l.succ * y b -
       ρ * (msrBlockVec w (h' + 1) lam p a b l.castSucc * y b))) =
      ∑ b : Fin (2 ^ w), msrBlockVec w h' lam p a b l * y' b := by
  intro i y'
  have hfl_ne := flipBit_ne_self i a
  have hfl_other : ∀ j : Fin w, j ≠ i → msrBitAt w a j = msrBitAt w (flipBit i a) j :=
    fun j hj ↦ (msrBitAt_flipBit_of_ne hj a).symm
  have hm_lt : p.1 % 3 < 3 := Nat.mod_lt p.1 (by decide)
  rcases (by omega : p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2) with hm | hm | hm
  · rw [show p = ⟨3 * i.1, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    simp_rw [msrBlockVec_three_mul]
    by_cases hai : msrBitAt w a i = false
    · have hfl_bit : msrBitAt w (flipBit i a) i = true := by rw [msrBitAt_flipBit_self, hai]; rfl
      have hnot : ∀ b, b ≠ a ∧ b ≠ flipBit i a → ¬ (msrBitAt w a i = false ∧
          msrBitAt w b i = true ∧ ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) := by
        rintro b ⟨_, hbfl⟩ ⟨-, hbi, hoth⟩; exact hbfl (partner_eq_flipBit (by simp [hai, hbi]) hoth)
      rw [Fintype.sum_eq_add a (flipBit i a) hfl_ne.symm
          (fun b hb ↦ by simp [hb.1.symm, hnot b hb]),
        Fintype.sum_eq_add a (flipBit i a) hfl_ne.symm
          (fun b hb ↦ by simp [hb.1.symm, hnot b hb])]
      simp only [hai, y', hm, ↓reduceIte, hfl_ne.symm, hfl_bit, eq_true hfl_other, true_and,
        Bool.false_eq_true, Bool.toNat_false, add_zero, Pi.sub_apply, vandermondeCol_succ,
        vandermondeCol_castSucc]
      ring
    · have htrue : msrBitAt w a i = true := Bool.eq_true_of_not_eq_false hai
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm, htrue])
          (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm, htrue])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp only [htrue, y', hm, ↓reduceIte, Bool.toNat_true, vandermondeCol_succ,
        vandermondeCol_castSucc]; ring
  · rw [show p = ⟨3 * i.1 + 1, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    simp_rw [msrBlockVec_three_mul_add_one]
    by_cases hai : msrBitAt w a i = false
    · rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm, hai])
          (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm, hai])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp only [hai, y', hm, show ¬ (1 = 0) by decide, ↓reduceIte, Bool.toNat_false, add_zero,
        vandermondeCol_succ, vandermondeCol_castSucc]; ring
    · have htrue : msrBitAt w a i = true := Bool.eq_true_of_not_eq_false hai
      have hfl_bit : msrBitAt w (flipBit i a) i = false := by
        rw [msrBitAt_flipBit_self, htrue]; rfl
      have hnot : ∀ b, b ≠ a ∧ b ≠ flipBit i a → ¬ (msrBitAt w a i = true ∧
          msrBitAt w b i = false ∧ ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) := by
        rintro b ⟨_, hbfl⟩ ⟨-, hbi, hoth⟩
        exact hbfl (partner_eq_flipBit (by simp [htrue, hbi]) hoth)
      rw [Fintype.sum_eq_add a (flipBit i a) hfl_ne.symm
          (fun b hb ↦ by simp [hb.1.symm, hnot b hb]),
        Fintype.sum_eq_add a (flipBit i a) hfl_ne.symm
          (fun b hb ↦ by simp [hb.1.symm, hnot b hb])]
      simp only [htrue, y', hm, show ¬ (1 = 0) by decide, ↓reduceIte, hfl_ne.symm, hfl_bit,
        eq_true hfl_other, true_and, Bool.true_eq_false, Bool.toNat_true, Pi.sub_apply,
        vandermondeCol_succ, vandermondeCol_castSucc]; ring
  · rw [show p = ⟨3 * i.1 + 2, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    simp_rw [msrBlockVec_three_mul_add_two]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp only [↓reduceIte, y', hm, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
      vandermondeCol_succ, vandermondeCol_castSucc]; ring

/-- **General single-root peel lemma**: appending one nonzero diagonal Vandermonde block
`(c₀ * I) ⊗ vandermondeCol (h' + 1) ρ` to an injective `hybridSubmatrix w h' k s lam u μ coeff`
preserves trivial right kernel whenever `c₀ ≠ 0`, `∀ j, μ j ≠ ρ`, and
`∀ t, msrActivePoints w lam (u t) ρ`. -/
theorem hybridSubmatrix_mulVec_eq_zero_snoc {F : Type*} [CommRing F] [IsDomain F]
    {w h' k s : ℕ} {lam : Fin (6 * w) → F} {u : Fin k → Fin (3 * w)}
    {μ coeff : Fin s → F} {ρ c₀ : F}
    (hprev : ∀ y : (Fin k ⊕ Fin s) × Fin (2 ^ w) → F,
      hybridSubmatrix w h' k s lam u μ coeff *ᵥ y = 0 → y = 0)
    (hc₀ : c₀ ≠ 0) (hμ : ∀ j : Fin s, μ j ≠ ρ)
    (hlam : ∀ t : Fin k, msrActivePoints w lam (u t) ρ) :
    ∀ y : (Fin k ⊕ Fin (s + 1)) × Fin (2 ^ w) → F,
      hybridSubmatrix w (h' + 1) k (s + 1) lam u (Fin.snoc μ ρ) (Fin.snoc coeff c₀) *ᵥ y = 0 →
        y = 0 := by
  intro y hy
  let M := hybridSubmatrix w (h' + 1) k (s + 1) lam u (Fin.snoc μ ρ) (Fin.snoc coeff c₀)
  let M' := hybridSubmatrix w h' k s lam u μ coeff
  let y' : (Fin k ⊕ Fin s) × Fin (2 ^ w) → F := fun (q, b) ↦ match q with
    | Sum.inr j => (μ j - ρ) * y (Sum.inr j.castSucc, b)
    | Sum.inl t =>
      let p := u t; let i : Fin w := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
      if p.1 % 3 = 0 then
        if msrBitAt w b i = true then (lam ⟨6 * i.1 + 1, by omega⟩ - ρ) * y (Sum.inl t, b)
        else (lam ⟨6 * i.1, by omega⟩ - ρ) * (y (Sum.inl t, b) + y (Sum.inl t, flipBit i b)) -
          (lam ⟨6 * i.1 + 1, by omega⟩ - ρ) * y (Sum.inl t, flipBit i b)
      else if p.1 % 3 = 1 then
        if msrBitAt w b i = false then (lam ⟨6 * i.1 + 2, by omega⟩ - ρ) * y (Sum.inl t, b)
        else (lam ⟨6 * i.1 + 3, by omega⟩ - ρ) * (y (Sum.inl t, b) + y (Sum.inl t, flipBit i b)) -
          (lam ⟨6 * i.1 + 2, by omega⟩ - ρ) * y (Sum.inl t, flipBit i b)
      else (lam ⟨6 * i.1 + 4 + (msrBitAt w b i).toNat, by
        cases msrBitAt w b i <;> simp <;> omega⟩ - ρ) * y (Sum.inl t, b)
  have hy' : M' *ᵥ y' = 0 := by
    ext ⟨a, l⟩
    have hrow := congrArg (fun v ↦ v (a, l.succ) - ρ * v (a, l.castSucc)) hy
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_zero, sub_zero] at hrow ⊢
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hrow
    simp_rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc] at hrow
    simp_rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hlast : (∑ b : Fin (2 ^ w),
        (M (a, l.succ) (Sum.inr (Fin.last s), b) * y (Sum.inr (Fin.last s), b) -
         ρ * (M (a, l.castSucc) (Sum.inr (Fin.last s), b) * y (Sum.inr (Fin.last s), b)))) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        by_cases hab : a = b
        · subst hab; simp only [M, hybridSubmatrix_apply_inr, Fin.snoc_last, ↓reduceIte,
            vandermondeCol_succ, vandermondeCol_castSucc]; ring
        · simp [M, hab]
    have hinr : (∑ j : Fin s, ∑ b : Fin (2 ^ w),
        (M (a, l.succ) (Sum.inr j.castSucc, b) * y (Sum.inr j.castSucc, b) -
         ρ * (M (a, l.castSucc) (Sum.inr j.castSucc, b) * y (Sum.inr j.castSucc, b)))) =
        ∑ j : Fin s, ∑ b : Fin (2 ^ w), M' (a, l) (Sum.inr j, b) * y' (Sum.inr j, b) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        by_cases hab : a = b
        · subst hab; simp only [M, M', hybridSubmatrix_apply_inr, Fin.snoc_castSucc, ↓reduceIte, y',
            vandermondeCol_succ, vandermondeCol_castSucc]; ring
        · simp [M, M', hab]
    have hinl : (∑ t : Fin k, ∑ b : Fin (2 ^ w),
        (M (a, l.succ) (Sum.inl t, b) * y (Sum.inl t, b) -
         ρ * (M (a, l.castSucc) (Sum.inl t, b) * y (Sum.inl t, b)))) =
        ∑ t : Fin k, ∑ b : Fin (2 ^ w), M' (a, l) (Sum.inl t, b) * y' (Sum.inl t, b) :=
      Finset.sum_congr rfl fun t _ ↦
        msrBlockVec_peel_node_sum lam ρ (u t) a l (fun b ↦ y (Sum.inl t, b))
    rw [hlast, add_zero, hinr, hinl] at hrow; exact hrow
  have hy'_zero := hprev y' hy'
  have hy_inl : ∀ t b, y (Sum.inl t, b) = 0 := fun t ↦ by
    let p := u t; let i : Fin w := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
    have hact := hlam t; rw [msrActivePoints_def] at hact
    have hne0 := sub_ne_zero.mpr hact.1; have hne1 := sub_ne_zero.mpr hact.2
    have hm_lt : p.1 % 3 < 3 := Nat.mod_lt p.1 (by decide)
    rcases (by omega : p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2) with hm | hm | hm
    · have ha0 : lam ⟨6 * i.1, by omega⟩ - ρ ≠ 0 := by simpa [p, i, hm] using hne0
      have ha1 : lam ⟨6 * i.1 + 1, by omega⟩ - ρ ≠ 0 := by simpa [p, i, hm] using hne1
      have htrue : ∀ b, msrBitAt w b i = true → y (Sum.inl t, b) = 0 := fun b hb ↦ by
        have h0 := congrFun hy'_zero (Sum.inl t, b)
        simp only [y', p, i, hm, ↓reduceIte, hb, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha1
      intro b; cases hb : msrBitAt w b i
      · have hyfl := htrue (flipBit i b) (by rw [msrBitAt_flipBit_self, hb]; rfl)
        have h0 := congrFun hy'_zero (Sum.inl t, b)
        simp only [y', p, i, hm, ↓reduceIte, hb, Bool.false_eq_true, hyfl, add_zero, mul_zero,
          sub_zero, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha0
      · exact htrue b hb
    · have ha2 : lam ⟨6 * i.1 + 2, by omega⟩ - ρ ≠ 0 := by simpa [p, i, hm] using hne0
      have ha3 : lam ⟨6 * i.1 + 3, by omega⟩ - ρ ≠ 0 := by simpa [p, i, hm] using hne1
      have hfalse : ∀ b, msrBitAt w b i = false → y (Sum.inl t, b) = 0 := fun b hb ↦ by
        have h0 := congrFun hy'_zero (Sum.inl t, b)
        simp only [y', p, i, hm, show ¬ (1 = 0) by decide, ↓reduceIte, hb, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha2
      intro b; cases hb : msrBitAt w b i
      · exact hfalse b hb
      · have hyfl := hfalse (flipBit i b) (by rw [msrBitAt_flipBit_self, hb]; rfl)
        have h0 := congrFun hy'_zero (Sum.inl t, b)
        simp only [y', p, i, hm, show ¬ (1 = 0) by decide, ↓reduceIte, hb, Bool.true_eq_false,
          hyfl, add_zero, mul_zero, sub_zero, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha3
    · intro b; have h0 := congrFun hy'_zero (Sum.inl t, b)
      simp only [y', p, hm, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte,
        Pi.zero_apply] at h0
      cases hb : msrBitAt w b i
      · have ha4 : lam ⟨6 * i.1 + 4, by omega⟩ - ρ ≠ 0 := by simpa [p, i, hm] using hne0
        simp only [i, p, hb, Bool.toNat_false, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha4
      · have ha5 : lam ⟨6 * i.1 + 5, by omega⟩ - ρ ≠ 0 := by simpa [p, i, hm] using hne1
        simp only [i, p, hb, Bool.toNat_true] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha5
  have hy_cast : ∀ (j : Fin s) (b : Fin (2 ^ w)), y (Sum.inr j.castSucc, b) = 0 := fun j b ↦ by
    have h0 := congrFun hy'_zero (Sum.inr j, b); simp only [y', Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hμ j))
  have hy_last : ∀ b : Fin (2 ^ w), y (Sum.inr (Fin.last s), b) = 0 := fun a ↦ by
    have hrow := congrFun hy (a, 0); rw [Matrix.mulVec, dotProduct] at hrow
    simp_rw [Fintype.sum_prod_type, Fintype.sum_sum_type, hy_inl, mul_zero, Finset.sum_const_zero,
      zero_add, Fin.sum_univ_castSucc, hy_cast, mul_zero, Finset.sum_const_zero, zero_add] at hrow
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h)] at hrow
    simp only [hybridSubmatrix_apply_inr, Fin.snoc_last, ↓reduceIte, vandermondeCol_zero,
      mul_one, Pi.zero_apply] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left hc₀
  ext ⟨q, b⟩; cases q with
  | inl t => exact hy_inl t b
  | inr j => exact Fin.lastCases (hy_last b) (fun j' ↦ hy_cast j' b) j

private lemma hybridSubmatrix_mulVec_eq_zero_base {F : Type*} [CommRing F]
    {w h' k : ℕ} {lam : Fin (6 * w) → F} {u : Fin k → Fin (3 * w)} {μ coeff : Fin 0 → F}
    (hprev : ∀ y : Fin k × Fin (2 ^ w) → F, msrSubmatrix w h' k lam u *ᵥ y = 0 → y = 0) :
    ∀ y : (Fin k ⊕ Fin 0) × Fin (2 ^ w) → F,
      hybridSubmatrix w h' k 0 lam u μ coeff *ᵥ y = 0 → y = 0 := by
  intro y hy
  let y₀ : Fin k × Fin (2 ^ w) → F := fun (t, b) ↦ y (Sum.inl t, b)
  have hy₀ : msrSubmatrix w h' k lam u *ᵥ y₀ = 0 := by
    ext ⟨a, l⟩; have h := congrFun hy (a, l)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type] at h
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, y₀] using h
  have hy₀_zero := hprev y₀ hy₀
  ext ⟨q, b⟩; rcases q with t | j
  · exact congrFun hy₀_zero (t, b)
  · exact Fin.elim0 j

/-- Peeling two diagonal Vandermonde blocks `![ρ₀, ρ₁]` with weights `![c₀, c₁]` off an
injective `msrSubmatrix w h' k lam u`. -/
theorem hybridSubmatrix_mulVec_eq_zero_two {F : Type*} [CommRing F] [IsDomain F]
    {w h' k : ℕ} {lam : Fin (6 * w) → F} {u : Fin k → Fin (3 * w)} {ρ₀ ρ₁ c₀ c₁ : F}
    (hprev : ∀ y : Fin k × Fin (2 ^ w) → F, msrSubmatrix w h' k lam u *ᵥ y = 0 → y = 0)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hρ : ρ₀ ≠ ρ₁)
    (hlam₀ : ∀ t : Fin k, msrActivePoints w lam (u t) ρ₀)
    (hlam₁ : ∀ t : Fin k, msrActivePoints w lam (u t) ρ₁) :
    ∀ y : (Fin k ⊕ Fin 2) × Fin (2 ^ w) → F,
      hybridSubmatrix w (h' + 2) k 2 lam u ![ρ₀, ρ₁] ![c₀, c₁] *ᵥ y = 0 → y = 0 := by
  have h0 := hybridSubmatrix_mulVec_eq_zero_base (μ := Fin.elim0) (coeff := Fin.elim0) hprev
  have h1 := hybridSubmatrix_mulVec_eq_zero_snoc h0 hc₀ (fun j ↦ Fin.elim0 j) hlam₀
  have h2 := hybridSubmatrix_mulVec_eq_zero_snoc h1 hc₁
    (fun j ↦ by fin_cases j; exact hρ) hlam₁
  have hsnoc_ρ : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → F) ρ₀) ρ₁ = ![ρ₀, ρ₁] := by
    ext j; fin_cases j <;> rfl
  have hsnoc_c : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → F) c₀) c₁ = ![c₀, c₁] := by
    ext j; fin_cases j <;> rfl
  simpa [hsnoc_ρ, hsnoc_c] using h2

/-- Extending `msrSubmatrix w h' k lam u` by `s` diagonal Vandermonde blocks at height
`h = h' + s` preserves trivial right kernel whenever `μ` is injective, `∀ j, coeff j ≠ 0`, and
every active `lam` point of `u t` differs from every `μ j`. -/
theorem hybridSubmatrix_mulVec_eq_zero_snoc_tail {F : Type*} [CommRing F] [IsDomain F]
    {w h h' k s : ℕ} (hh : h = h' + s) {lam : Fin (6 * w) → F} {u : Fin k → Fin (3 * w)}
    {μ coeff : Fin s → F}
    (hprev : ∀ y : Fin k × Fin (2 ^ w) → F, msrSubmatrix w h' k lam u *ᵥ y = 0 → y = 0)
    (hμ : Function.Injective μ) (hcoeff : ∀ j : Fin s, coeff j ≠ 0)
    (hlam : ∀ t : Fin k, ∀ j : Fin s, msrActivePoints w lam (u t) (μ j)) :
    ∀ y : (Fin k ⊕ Fin s) × Fin (2 ^ w) → F,
      hybridSubmatrix w h k s lam u μ coeff *ᵥ y = 0 → y = 0 := by
  induction s generalizing h with
  | zero => subst hh; exact hybridSubmatrix_mulVec_eq_zero_base hprev
  | succ s ih =>
    obtain ⟨h₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    let μ' : Fin s → F := Fin.init μ; let coeff' : Fin s → F := Fin.init coeff
    have ih' := ih (h := h₁) (by omega) (μ := μ') (coeff := coeff')
      (fun j₁ j₂ eq ↦ Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val (hμ eq)))
      (fun j ↦ hcoeff j.castSucc) (fun t j ↦ hlam t j.castSucc)
    have hstep := hybridSubmatrix_mulVec_eq_zero_snoc ih' (hcoeff (Fin.last s))
      (fun j ↦ hμ.ne (Fin.castSucc_lt_last j).ne) (fun t ↦ hlam t (Fin.last s))
    simpa [μ', coeff', Fin.snoc_init_self] using hstep

/-- Square matrix `Q_{\vec{z}}` for the Case 2 inductive step (`\vec{z} = ![z₁, z₂ + 1, 0, ...]`),
combining the `3z₁ + 2z₂` MSR block columns on `z₁ + z₂` groups with `I ⊗ L_{6(z₁+z₂)}` and
`I ⊗ L_{6(z₁+z₂)+3}`. -/
noncomputable def case2Q {F : Type*} [CommRing F] (z₁ z₂ : ℕ)
    (lam : Fin (6 * (z₁ + z₂ + 1)) → F) :
    Matrix (Fin (2 ^ (z₁ + z₂)) × Fin (3 * z₁ + 2 * z₂ + 2))
      ((Fin (3 * z₁ + 2 * z₂) ⊕ Fin 2) × Fin (2 ^ (z₁ + z₂))) F :=
  hybridSubmatrix (z₁ + z₂) (3 * z₁ + 2 * z₂ + 2) (3 * z₁ + 2 * z₂) 2
    (fun j ↦ lam ⟨j.1, by omega⟩)
    (fun t ↦ finCongr (by simp [canonSumZ_case2])
      (canonNodeEmb ![z₁, z₂, 0, 0, 0, 0, 0] (finCongr (by simp [canonCountZ_case2]) t)))
    ![lam ⟨6 * (z₁ + z₂), by omega⟩, lam ⟨6 * (z₁ + z₂) + 3, by omega⟩] ![1, 1]

/-- Unfolding identity for `case2Q`. -/
theorem case2Q_def {F : Type*} [CommRing F] (z₁ z₂ : ℕ) (lam : Fin (6 * (z₁ + z₂ + 1)) → F) :
    case2Q z₁ z₂ lam =
      hybridSubmatrix (z₁ + z₂) (3 * z₁ + 2 * z₂ + 2) (3 * z₁ + 2 * z₂) 2
        (fun j ↦ lam ⟨j.1, by omega⟩)
        (fun t ↦ finCongr (by simp [canonSumZ_case2])
          (canonNodeEmb ![z₁, z₂, 0, 0, 0, 0, 0] (finCongr (by simp [canonCountZ_case2]) t)))
        ![lam ⟨6 * (z₁ + z₂), by omega⟩, lam ⟨6 * (z₁ + z₂) + 3, by omega⟩] ![1, 1] := rfl

@[simp, grind =]
theorem case2Q_apply_inl {F : Type*} [CommRing F] (z₁ z₂ : ℕ) (lam : Fin (6 * (z₁ + z₂ + 1)) → F)
    (row : Fin (2 ^ (z₁ + z₂)) × Fin (3 * z₁ + 2 * z₂ + 2))
    (t : Fin (3 * z₁ + 2 * z₂)) (b : Fin (2 ^ (z₁ + z₂))) :
    case2Q z₁ z₂ lam row (Sum.inl t, b) =
      msrBlockVec (z₁ + z₂) (3 * z₁ + 2 * z₂ + 2) (fun j ↦ lam ⟨j.1, by omega⟩)
        (finCongr (by simp [canonSumZ_case2])
          (canonNodeEmb ![z₁, z₂, 0, 0, 0, 0, 0] (finCongr (by simp [canonCountZ_case2]) t)))
        row.1 b row.2 := rfl

@[simp, grind =]
theorem case2Q_apply_inr {F : Type*} [CommRing F] (z₁ z₂ : ℕ) (lam : Fin (6 * (z₁ + z₂ + 1)) → F)
    (row : Fin (2 ^ (z₁ + z₂)) × Fin (3 * z₁ + 2 * z₂ + 2))
    (j : Fin 2) (b : Fin (2 ^ (z₁ + z₂))) :
    case2Q z₁ z₂ lam row (Sum.inr j, b) =
      if row.1 = b then
        vandermondeCol (3 * z₁ + 2 * z₂ + 2)
          (![lam ⟨6 * (z₁ + z₂), by omega⟩, lam ⟨6 * (z₁ + z₂) + 3, by omega⟩] j) row.2
      else 0 := by rw [case2Q_def, hybridSubmatrix_apply_inr]; fin_cases j <;> simp

/-- Kernel invertibility for the two-node inductive step: if
`canonBlockMat ![z₁, z₂, 0, 0, 0, 0, 0]` on `z₁ + z₂` groups has trivial right kernel and `lam` is
injective over an integral domain, then `case2Q z₁ z₂ lam` has trivial right kernel. -/
theorem case2Q_mulVec_eq_zero_of_canonBlockMat {F : Type*} [CommRing F] [IsDomain F]
    {z₁ z₂ : ℕ} {lam : Fin (6 * (z₁ + z₂ + 1)) → F}
    (hprev : ∀ y : Fin (canonCountZ ![z₁, z₂, 0, 0, 0, 0, 0]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, 0, 0, 0, 0, 0]) → F,
      canonBlockMat ![z₁, z₂, 0, 0, 0, 0, 0] (3 * z₁ + 2 * z₂)
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp [canonSumZ_case2])⟩) *ᵥ y = 0 →
        y = 0)
    (hlam : Function.Injective lam) :
    ∀ y : (Fin (3 * z₁ + 2 * z₂) ⊕ Fin 2) × Fin (2 ^ (z₁ + z₂)) → F,
      case2Q z₁ z₂ lam *ᵥ y = 0 → y = 0 := by
  let z' : Fin 7 → ℕ := ![z₁, z₂, 0, 0, 0, 0, 0]
  let lam' : Fin (6 * (z₁ + z₂)) → F := fun j ↦ lam ⟨j.1, by omega⟩
  let u : Fin (3 * z₁ + 2 * z₂) → Fin (3 * (z₁ + z₂)) := fun t ↦
    finCongr (by rw [canonSumZ_case2])
      (canonNodeEmb z' (finCongr (by rw [canonCountZ_case2]) t))
  have hprev' : ∀ y : Fin (3 * z₁ + 2 * z₂) × Fin (2 ^ (z₁ + z₂)) → F,
      msrSubmatrix (z₁ + z₂) (3 * z₁ + 2 * z₂) (3 * z₁ + 2 * z₂) lam' u *ᵥ y = 0 → y = 0 := by
    intro y hy
    let eCnt := finCongr (canonCountZ_case2 z₁ z₂)
    let ePow := finCongr (congrArg (2 ^ ·) (canonSumZ_case2 z₁ z₂))
    let y₀ : Fin (canonCountZ z') × Fin (2 ^ canonSumZ z') → F :=
      fun (t, b) ↦ y (eCnt t, ePow b)
    have hy₀ : canonBlockMat z' (3 * z₁ + 2 * z₂)
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by rw [canonSumZ_case2]; omega)⟩) *ᵥ y₀ =
        0 := by
      ext ⟨a, l⟩; have ha := congrFun hy (ePow a, l)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at ha ⊢
      let e := eCnt.prodCongr ePow; rw [← e.sum_comp] at ha; rw [← ha]
      refine Finset.sum_congr rfl fun ⟨t, b⟩ _ ↦ ?_
      have hblk := congrFun (msrBlockVec_cast (canonSumZ_case2 z₁ z₂)
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by rw [canonSumZ_case2]; omega)⟩)
        (canonNodeEmb z' t) a b (r := 3 * z₁ + 2 * z₂)) l
      have hu_eq : finCongr (by simp [z']) (canonNodeEmb z' t) = u (eCnt t) := by
        simp [u, eCnt, z']
      simp only [canonBlockMat_apply, msrSubmatrix_apply, y₀, e, Equiv.prodCongr_apply,
        Prod.map_apply]
      rw [hblk, hu_eq]
    have hy₀_zero := hprev y₀ hy₀
    ext ⟨t, b⟩; simpa [y₀, eCnt, ePow] using congrFun hy₀_zero (eCnt.symm t, ePow.symm b)
  have hρ : lam ⟨6 * (z₁ + z₂), by omega⟩ ≠ lam ⟨6 * (z₁ + z₂) + 3, by omega⟩ :=
    hlam.ne (Fin.ne_of_val_ne (by simp))
  have hlam₀ : ∀ t : Fin (3 * z₁ + 2 * z₂),
      msrActivePoints (z₁ + z₂) lam' (u t) (lam ⟨6 * (z₁ + z₂), by omega⟩) :=
    fun t ↦ msrActivePoints_of_forall_ne (u t) fun j ↦
      hlam.ne (Fin.ne_of_val_ne (by have := j.2; dsimp; omega))
  have hlam₁ : ∀ t : Fin (3 * z₁ + 2 * z₂),
      msrActivePoints (z₁ + z₂) lam' (u t) (lam ⟨6 * (z₁ + z₂) + 3, by omega⟩) :=
    fun t ↦ msrActivePoints_of_forall_ne (u t) fun j ↦
      hlam.ne (Fin.ne_of_val_ne (by have := j.2; dsimp; omega))
  exact hybridSubmatrix_mulVec_eq_zero_two hprev' one_ne_zero one_ne_zero hρ hlam₀ hlam₁

/-- Determinant nonvanishing for the two-node inductive step: any square reindexing of
`case2Q z₁ z₂ lam` has nonzero determinant when `hprev` holds and `lam` is injective. -/
theorem det_case2Q_reindex_ne_zero {F : Type*} [CommRing F] [IsDomain F]
    {z₁ z₂ : ℕ} {lam : Fin (6 * (z₁ + z₂ + 1)) → F}
    (hprev : ∀ y : Fin (canonCountZ ![z₁, z₂, 0, 0, 0, 0, 0]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, 0, 0, 0, 0, 0]) → F,
      canonBlockMat ![z₁, z₂, 0, 0, 0, 0, 0] (3 * z₁ + 2 * z₂)
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp [canonSumZ_case2])⟩) *ᵥ y = 0 →
        y = 0)
    (hlam : Function.Injective lam) :
    ((case2Q z₁ z₂ lam).reindex
      ((Equiv.prodComm (Fin (2 ^ (z₁ + z₂))) (Fin (3 * z₁ + 2 * z₂ + 2))).trans
        (finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin (2 ^ (z₁ + z₂))))))
      (Equiv.refl _)).det ≠ 0 := by
  let e₁ := (Equiv.prodComm (Fin (2 ^ (z₁ + z₂))) (Fin (3 * z₁ + 2 * z₂ + 2))).trans
    (finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin (2 ^ (z₁ + z₂)))))
  let Msq := (case2Q z₁ z₂ lam).reindex e₁ (Equiv.refl _)
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff (M := Msq)]
  rintro ⟨y, hy0, hy⟩; apply hy0
  apply case2Q_mulVec_eq_zero_of_canonBlockMat hprev hlam y
  ext ⟨a, l⟩; simpa [Msq, e₁, Matrix.mulVec, dotProduct] using congrFun hy (e₁ (a, l))

end SingleRootPeelAndCase2

end Papers.arxiv_2208_04159
