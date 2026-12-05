module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2210_08480.Defs

import Mathlib.Algebra.Polynomial.Roots

/-!
# Residue, Substitution, and Subset-Deletion Identities for `Φ` (Lemmas 2 and 3)

This module formalizes Lemma 3 and Lemma 2 of
`arXiv:2210.08480v1` polymorphically over any field `K` (`[Field K]`), simultaneously covering
complex variables `λ_i ∈ ℂ` (as stated in Lemma 2) and real eigenvalues `λ_i ∈ ℝ` (as used in
Sections 4–6), under standard Lean axioms:

- **Lemma 3(1)–(3): extraction, substitution, and cleared-residue identities**
  (`phiFactor_extract`, `phiFactor_eq_signed_extract`, `one_sub_mul_phiFactor`,
  `phiFactor_eq_zero_of_mem_of_eq`, `phiFactor_eq_replace_of_notMem_of_mem`,
  `phiFactor_update_of_notMem`, `phiResidueAtOne`, `phiResidueAtOne_of_mem`,
  `phiResidueAtOne_of_notMem`, `phiFactor_extract_two`, `phiResidueAtInv`,
  `phiResidueAtInv_of_mem`, `phiResidueAtInv_of_notMem_left`, `phiResidueAtInv_of_notMem_right`):
  the three rational-function specialization laws (`\label{eq:e220230}`–`\label{eq:e220241}`).
- **Lemma 2: subset-deletion identity for `Φ`** (`one_sub_upsilonProd_mul_phiFull`,
  `one_sub_upsilonProd_mul_phiFull_complex`, `one_sub_upsilonProd_mul_phiFactor`):
  `(1 - Υ_n) Φ_{λ_1 ⋯ λ_n} = ∑_{k=1}^n (-1)^{1+k} Υ_{n \setminus k} Φ_{λ \setminus λ_k}` over any
  field `K` (`\label{eq:e220227}`–`\label{eq:e220229}`), proved by polynomial interpolation on
  `0, 1, μ_1, …, μ_m` for distinct nonzero entries and signed pair cancellation for repeated
  entries.

## Main declarations

- `Papers.arxiv_2210_08480.phiFactor_extract`,
  `Papers.arxiv_2210_08480.phiFactor_eq_zero_of_mem_of_eq`,
  `Papers.arxiv_2210_08480.phiFactor_eq_replace_of_notMem_of_mem`,
  `Papers.arxiv_2210_08480.phiFactor_update_of_notMem`,
  `Papers.arxiv_2210_08480.phiResidueAtOne_of_mem`,
  `Papers.arxiv_2210_08480.phiResidueAtOne_of_notMem`,
  `Papers.arxiv_2210_08480.phiResidueAtInv_of_mem`,
  `Papers.arxiv_2210_08480.phiResidueAtInv_of_notMem_left`,
  `Papers.arxiv_2210_08480.phiResidueAtInv_of_notMem_right`: Lemma 3
  (`\label{le:L22020103}`, `\label{eq:e220230}`–`\label{eq:e220241}`).
- `Papers.arxiv_2210_08480.one_sub_upsilonProd_mul_phiFull`,
  `Papers.arxiv_2210_08480.one_sub_upsilonProd_mul_phiFull_complex`,
  `Papers.arxiv_2210_08480.one_sub_upsilonProd_mul_phiFactor`: Lemma 2.

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`).

- `\label{le:L22020102}`, `\label{eq:e220227}`–`\label{eq:e220229}`:
  `Papers.arxiv_2210_08480.one_sub_upsilonProd_mul_phiFull`,
  `Papers.arxiv_2210_08480.one_sub_upsilonProd_mul_phiFull_complex`,
  `Papers.arxiv_2210_08480.one_sub_upsilonProd_mul_phiFactor`.
- `\label{le:L22020103}`, `\label{eq:e220230}`–`\label{eq:e220241}`:
  `Papers.arxiv_2210_08480.phiFactor_extract`,
  `Papers.arxiv_2210_08480.phiFactor_eq_zero_of_mem_of_eq`,
  `Papers.arxiv_2210_08480.phiFactor_eq_replace_of_notMem_of_mem`,
  `Papers.arxiv_2210_08480.phiFactor_update_of_notMem`,
  `Papers.arxiv_2210_08480.phiResidueAtOne_of_mem`,
  `Papers.arxiv_2210_08480.phiResidueAtOne_of_notMem`,
  `Papers.arxiv_2210_08480.phiFactor_extract_two`,
  `Papers.arxiv_2210_08480.phiResidueAtInv_of_mem`,
  `Papers.arxiv_2210_08480.phiResidueAtInv_of_notMem_left`,
  `Papers.arxiv_2210_08480.phiResidueAtInv_of_notMem_right`.
-/

public section

namespace Papers.arxiv_2210_08480

open Finset

/-! ### 1. Lemma 3: Extraction, substitution, and residue identities for `phiFactor` -/

private lemma prod_filter_lt_erase {K : Type*} [Field K] {n : ℕ} (f : Fin n → Fin n → K)
    {J : Finset (Fin n)} {j : Fin n} (hj : j ∈ J) :
    ∏ i ∈ J.erase j, ∏ k ∈ J.filter (fun k ↦ i < k), f i k =
      (∏ q ∈ J.filter (fun q ↦ q < j), f q j) *
        ∏ i ∈ J.erase j, ∏ k ∈ (J.erase j).filter (fun k ↦ i < k), f i k := by
  have hinner : ∀ i ∈ J.erase j, ∏ k ∈ J.filter (fun k ↦ i < k), f i k =
      (if i < j then f i j else 1) *
        ∏ k ∈ (J.erase j).filter (fun k ↦ i < k), f i k := fun i _ ↦ by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hj_mem : j ∈ J.filter (fun k ↦ i < k) := Finset.mem_filter.mpr ⟨hj, hij⟩
      have herase : (J.filter (fun k ↦ i < k)).erase j = (J.erase j).filter (fun k ↦ i < k) := by
        ext k; simp [and_assoc]
      rw [← Finset.mul_prod_erase (J.filter (fun k ↦ i < k)) (f i) hj_mem, herase]
    · simp only [hij, ↓reduceIte, one_mul]; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hkJ, hik⟩ ↦ ⟨⟨fun hkj ↦ hij (hkj ▸ hik), hkJ⟩, hik⟩,
        fun ⟨⟨_, hkJ⟩, hik⟩ ↦ ⟨hkJ, hik⟩⟩
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]; congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext q; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hqJ⟩, hqj⟩ ↦ ⟨hqJ, hqj⟩, fun ⟨hqJ, hqj⟩ ↦ ⟨⟨ne_of_lt hqj, hqJ⟩, hqj⟩⟩

/-- Single-element extraction formula for `phiFactor`: for `j ∈ J`,
`Φ_J = (Φ_{J \setminus {j}} / (1 - λ_j)) (∏_{q ∈ J, q < j} (λ_j - λ_q)/(1 - λ_q λ_j))
  (∏_{q ∈ J, j < q} (λ_q - λ_j)/(1 - λ_j λ_q))`. -/
theorem phiFactor_extract {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {j : Fin n} (hj : j ∈ J) :
    phiFactor lam J = (phiFactor lam (J.erase j) / (1 - lam j)) *
      (∏ q ∈ J.filter (fun q ↦ q < j), (lam j - lam q) / (1 - lam q * lam j)) *
      (∏ q ∈ J.filter (fun q ↦ j < q), (lam q - lam j) / (1 - lam j * lam q)) := by
  let f : Fin n → Fin n → K := fun p q ↦ (lam q - lam p) / (1 - lam p * lam q)
  have h1 := (Finset.mul_prod_erase J (fun i ↦ 1 / (1 - lam i)) hj).symm
  have h2 := (Finset.mul_prod_erase J (fun i ↦ ∏ k ∈ J.filter (fun k ↦ i < k), f i k) hj).symm
  have h3 := prod_filter_lt_erase f hj
  rw [phiFactor_def, phiFactor_def]
  change (∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), f i k) * (∏ i ∈ J, 1 / (1 - lam i)) =
    (((∏ i ∈ J.erase j, ∏ k ∈ (J.erase j).filter (fun k ↦ i < k), f i k) *
      (∏ i ∈ J.erase j, 1 / (1 - lam i))) / (1 - lam j)) *
      (∏ q ∈ J.filter (fun q ↦ q < j), f q j) * (∏ q ∈ J.filter (fun q ↦ j < q), f j q)
  rw [h1, h2, h3]; ring

/-- Combined signed single-element extraction for `phiFactor`: for `j ∈ J`,
`Φ_J = (-1)^{|{q ∈ J | j < q}|} (Φ_{J \setminus {j}} / (1 - λ_j))
  ∏_{q ∈ J \setminus {j}} (λ_j - λ_q)/(1 - λ_q λ_j)`. -/
theorem phiFactor_eq_signed_extract {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {j : Fin n} (hj : j ∈ J) :
    phiFactor lam J = (-1 : K) ^ (J.filter (fun q ↦ j < q)).card *
      (phiFactor lam (J.erase j) / (1 - lam j)) *
      ∏ q ∈ J.erase j, (lam j - lam q) / (1 - lam q * lam j) := by
  rw [phiFactor_extract lam hj]
  have hgt : (∏ q ∈ J.filter (fun q ↦ j < q), (lam q - lam j) / (1 - lam j * lam q)) =
      (-1 : K) ^ (J.filter (fun q ↦ j < q)).card *
        ∏ q ∈ J.filter (fun q ↦ j < q), (lam j - lam q) / (1 - lam q * lam j) := by
    rw [Finset.prod_congr rfl (fun q _ ↦ show (lam q - lam j) / (1 - lam j * lam q) =
      (-1 : K) * ((lam j - lam q) / (1 - lam q * lam j)) by ring),
      Finset.prod_mul_distrib, Finset.prod_const]
  have hsplit : (∏ q ∈ J.filter (fun q ↦ q < j), (lam j - lam q) / (1 - lam q * lam j)) *
      (∏ q ∈ J.filter (fun q ↦ j < q), (lam j - lam q) / (1 - lam q * lam j)) =
      ∏ q ∈ J.erase j, (lam j - lam q) / (1 - lam q * lam j) := by
    have hlt_eq : J.filter (fun q ↦ q < j) = (J.erase j).filter (fun q ↦ q < j) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hqJ, hqj⟩ ↦ ⟨⟨ne_of_lt hqj, hqJ⟩, hqj⟩, fun ⟨⟨_, hqJ⟩, hqj⟩ ↦ ⟨hqJ, hqj⟩⟩
    have hgt_eq : J.filter (fun q ↦ j < q) = (J.erase j).filter (fun q ↦ ¬ q < j) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hqJ, hjq⟩ ↦ ⟨⟨ne_of_gt hjq, hqJ⟩, not_lt_of_gt hjq⟩,
        fun ⟨⟨hqne, hqJ⟩, hnotlt⟩ ↦ ⟨hqJ, lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hqne)⟩⟩
    rw [hlt_eq, hgt_eq, Finset.prod_filter_mul_prod_filter_not]
  rw [hgt, ← hsplit]; ring

/-- When `1 - λ_j ≠ 0` and `j ∈ J`, multiplying `phiFactor lam J` by `1 - λ_j` clears the
`1 / (1 - λ_j)` factor. -/
theorem one_sub_mul_phiFactor {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {j : Fin n} (hj : j ∈ J) (h1 : 1 - lam j ≠ 0) :
    (1 - lam j) * phiFactor lam J = (-1 : K) ^ (J.filter (fun q ↦ j < q)).card *
      phiFactor lam (J.erase j) * ∏ q ∈ J.erase j, (lam j - lam q) / (1 - lam q * lam j) := by
  rw [phiFactor_eq_signed_extract lam hj]
  calc (1 - lam j) * ((-1 : K) ^ (J.filter (fun q ↦ j < q)).card *
        (phiFactor lam (J.erase j) / (1 - lam j)) *
        ∏ q ∈ J.erase j, (lam j - lam q) / (1 - lam q * lam j))
      = (-1 : K) ^ (J.filter (fun q ↦ j < q)).card *
          ((1 - lam j) * (phiFactor lam (J.erase j) / (1 - lam j))) *
          ∏ q ∈ J.erase j, (lam j - lam q) / (1 - lam q * lam j) := by ring
    _ = (-1 : K) ^ (J.filter (fun q ↦ j < q)).card * phiFactor lam (J.erase j) *
          ∏ q ∈ J.erase j, (lam j - lam q) / (1 - lam q * lam j) := by rw [mul_div_cancel₀ _ h1]

/-- **Lemma 3(1), Case 1**:
if two distinct indices `i, j ∈ J` have equal entries `λ_j = λ_i`, then `Φ_J = 0`. -/
theorem phiFactor_eq_zero_of_mem_of_eq {K : Type*} [Field K] {n : ℕ} {lam : Fin n → K}
    {J : Finset (Fin n)} {i j : Fin n} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
    (heq : lam j = lam i) :
    phiFactor lam J = 0 := by
  rw [phiFactor_eq_signed_extract lam hj,
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, hi⟩) (by simp [heq]), mul_zero]

private lemma card_erase_filter_gt_eq {n : ℕ} (J : Finset (Fin n)) {i j : Fin n} (hij : i < j) :
    ((J.erase j).filter (fun q ↦ i < q)).card =
      (J.filter (fun q ↦ i < q ∧ q < j)).card + (J.filter (fun q ↦ j < q)).card := by
  have hpart : (J.erase j).filter (fun q ↦ i < q) =
      J.filter (fun q ↦ i < q ∧ q < j) ∪ J.filter (fun q ↦ j < q) := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨⟨hqj, hqJ⟩, hiq⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_or_gt_of_ne hqj with hlt | hgt
      · exact Or.inl ⟨hqJ, hiq, hlt⟩
      · exact Or.inr ⟨hqJ, hgt⟩
    · rcases h with ⟨hqJ, hiq, hlt⟩ | ⟨hqJ, hgt⟩
      · exact ⟨⟨ne_of_lt hlt, hqJ⟩, hiq⟩
      · exact ⟨⟨ne_of_gt hgt, hqJ⟩, lt_trans hij hgt⟩
  rw [hpart, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1.2 h2)]

/-- **Lemma 3(1), Case 2**:
if `i ∉ J`, `j ∈ J`, `i < j`, and `λ_j = λ_i`, then replacing `j` by `i` in `J` multiplies `Φ_J`
by `(-1)^{|{q ∈ J | q < j}| - |{q ∈ J | q < i}|}`. -/
theorem phiFactor_eq_replace_of_notMem_of_mem {K : Type*} [Field K] {n : ℕ} {lam : Fin n → K}
    {J : Finset (Fin n)} {i j : Fin n} (hi : i ∉ J) (hj : j ∈ J) (hij : i < j)
    (heq : lam j = lam i) :
    phiFactor lam J =
      (-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
        phiFactor lam (insert i (J.erase j)) := by
  let J' : Finset (Fin n) := insert i (J.erase j)
  have hi_not_erase : i ∉ J.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
  have hi_mem' : i ∈ J' := Finset.mem_insert_self i (J.erase j)
  have herase' : J'.erase i = J.erase j := Finset.erase_insert hi_not_erase
  rw [phiFactor_eq_signed_extract lam hj, phiFactor_eq_signed_extract lam hi_mem', herase', heq]
  have hfilter_J' : J'.filter (fun q ↦ i < q) = (J.erase j).filter (fun q ↦ i < q) := by
    ext q; simp only [J', Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hq, hiq⟩ ↦ ⟨hq.resolve_left (ne_of_gt hiq), hiq⟩,
      fun ⟨hq, hiq⟩ ↦ ⟨Or.inr hq, hiq⟩⟩
  have hpart1 : J.filter (fun q ↦ q < j) =
      J.filter (fun q ↦ q < i) ∪ J.filter (fun q ↦ i < q ∧ q < j) := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hqJ, hqj⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_or_gt_of_ne (fun h : q = i ↦ hi (h ▸ hqJ)) with hqi | hiq
      · exact Or.inl ⟨hqJ, hqi⟩
      · exact Or.inr ⟨hqJ, hiq, hqj⟩
    · rcases h with ⟨hqJ, hqi⟩ | ⟨hqJ, _, hqj⟩
      · exact ⟨hqJ, lt_trans hqi hij⟩
      · exact ⟨hqJ, hqj⟩
  have hcard1 : (J.filter (fun q ↦ q < j)).card =
      (J.filter (fun q ↦ q < i)).card + (J.filter (fun q ↦ i < q ∧ q < j)).card := by
    rw [hpart1, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2.1)]
  have hcard2 : (J'.filter (fun q ↦ i < q)).card =
      (J.filter (fun q ↦ i < q ∧ q < j)).card + (J.filter (fun q ↦ j < q)).card := by
    rw [hfilter_J', card_erase_filter_gt_eq J hij]
  have hsign : (-1 : K) ^ (J.filter (fun q ↦ j < q)).card =
      (-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
        (-1 : K) ^ (J'.filter (fun q ↦ i < q)).card := by
    rw [show (J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card =
        (J.filter (fun q ↦ i < q ∧ q < j)).card by omega, hcard2, ← pow_add,
      show (J.filter (fun q ↦ i < q ∧ q < j)).card +
          ((J.filter (fun q ↦ i < q ∧ q < j)).card + (J.filter (fun q ↦ j < q)).card) =
        2 * (J.filter (fun q ↦ i < q ∧ q < j)).card + (J.filter (fun q ↦ j < q)).card by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsign]; ring

/-- **Lemma 3(1), Case 3**:
if `j ∉ J`, then `phiFactor lam J` does not depend on the value of `lam` at `j`. -/
theorem phiFactor_update_of_notMem {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {j : Fin n} (hj : j ∉ J) (v : K) :
    phiFactor (Function.update lam j v) J = phiFactor lam J := by
  rw [phiFactor_def, phiFactor_def]
  have hmem : ∀ x ∈ J, Function.update lam j v x = lam x := fun x hx ↦
    Function.update_of_ne (fun h : x = j ↦ hj (h ▸ hx)) v lam
  congr 1
  · exact Finset.prod_congr rfl fun p hp ↦ Finset.prod_congr rfl fun q hq ↦ by
      rw [hmem p hp, hmem q (Finset.mem_filter.mp hq).1]
  · exact Finset.prod_congr rfl fun p hp ↦ by rw [hmem p hp]

/-- The `(1 - λ_i)`-cleared expression for `(1 - λ_i) Φ_J`, obtained by cancelling `1 / (1 -
λ_i)` when `i ∈ J`. -/
def phiResidueAtOne {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) (J : Finset (Fin n))
    (i : Fin n) : K :=
  if i ∈ J then
    (∏ p ∈ J, ∏ q ∈ J.filter (fun q ↦ p < q), (lam q - lam p) / (1 - lam p * lam q)) *
      (∏ p ∈ J.erase i, 1 / (1 - lam p))
  else (1 - lam i) * phiFactor lam J

/-- Definitional unfolding of `phiResidueAtOne`. -/
theorem phiResidueAtOne_def {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    (J : Finset (Fin n)) (i : Fin n) :
    phiResidueAtOne lam J i =
      if i ∈ J then
        (∏ p ∈ J, ∏ q ∈ J.filter (fun q ↦ p < q), (lam q - lam p) / (1 - lam p * lam q)) *
          (∏ p ∈ J.erase i, 1 / (1 - lam p))
      else (1 - lam i) * phiFactor lam J := by rfl

/-- When `1 - λ_i ≠ 0`, `phiResidueAtOne lam J i` equals `(1 - λ_i) * phiFactor lam J`. -/
theorem phiResidueAtOne_eq_one_sub_mul_phiFactor {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    (J : Finset (Fin n)) (i : Fin n) (hi_ne : 1 - lam i ≠ 0) :
    phiResidueAtOne lam J i = (1 - lam i) * phiFactor lam J := by
  rw [phiResidueAtOne_def]; split_ifs with hi
  · rw [phiFactor_def, ← Finset.mul_prod_erase J (fun p ↦ 1 / (1 - lam p)) hi]
    calc (∏ p ∈ J, ∏ q ∈ J.filter (fun q ↦ p < q), (lam q - lam p) / (1 - lam p * lam q)) *
          (∏ p ∈ J.erase i, 1 / (1 - lam p))
        = ((1 - lam i) * (1 / (1 - lam i))) *
            (∏ p ∈ J, ∏ q ∈ J.filter (fun q ↦ p < q), (lam q - lam p) / (1 - lam p * lam q)) *
            (∏ p ∈ J.erase i, 1 / (1 - lam p)) := by rw [mul_one_div_cancel hi_ne, one_mul]
      _ = (1 - lam i) *
            ((∏ p ∈ J, ∏ q ∈ J.filter (fun q ↦ p < q), (lam q - lam p) / (1 - lam p * lam q)) *
              (1 / (1 - lam i) * ∏ p ∈ J.erase i, 1 / (1 - lam p))) := by ring
  · rfl

/-- **Lemma 3(2), Case 1**:
for `i ∈ J`, evaluating the `(1 - λ_i)`-cleared expression `phiResidueAtOne lam J i` at `λ_i = 1`
yields `(-1)^{|{q ∈ J | i < q}|} Φ_{J \setminus {i}}`. -/
theorem phiResidueAtOne_of_mem {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) (hlam_i : lam i = 1)
    (hne : ∀ q ∈ J.erase i, 1 - lam q ≠ 0) :
    phiResidueAtOne lam J i =
      (-1 : K) ^ (J.filter (fun q ↦ i < q)).card * phiFactor lam (J.erase i) := by
  let f : Fin n → Fin n → K := fun p q ↦ (lam q - lam p) / (1 - lam p * lam q)
  rw [phiResidueAtOne_def, phiFactor_def, phiFactor_def]; simp only [hi, ↓reduceIte]
  have h2 := (Finset.mul_prod_erase J (fun p ↦ ∏ q ∈ J.filter (fun q ↦ p < q), f p q) hi).symm
  have h3 := prod_filter_lt_erase f hi
  have hlt_one : ∀ p ∈ J.filter (fun q ↦ q < i), f p i = 1 := fun p hp ↦ by
    dsimp [f]; rw [hlam_i, mul_one, div_self (hne p
      (Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hp).1⟩))]
  have hgt_neg : ∀ q ∈ J.filter (fun q ↦ i < q), f i q = -1 := fun q hq ↦ by
    dsimp [f]; rw [hlam_i, one_mul, show lam q - 1 = -(1 - lam q) by ring, neg_div,
      div_self (hne q
        (Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hq).1⟩))]
  have h4 : (∏ q ∈ J.filter (fun q ↦ i < q), f i q) =
      (-1 : K) ^ (J.filter (fun q ↦ i < q)).card := by
    rw [Finset.prod_congr rfl hgt_neg, Finset.prod_const]
  change (∏ p ∈ J, ∏ q ∈ J.filter (fun q ↦ p < q), f p q) * (∏ p ∈ J.erase i, 1 / (1 - lam p)) =
    (-1 : K) ^ (J.filter (fun q ↦ i < q)).card *
      ((∏ p ∈ J.erase i, ∏ q ∈ (J.erase i).filter (fun q ↦ p < q), f p q) *
        (∏ p ∈ J.erase i, 1 / (1 - lam p)))
  rw [h2, h3, Finset.prod_eq_one hlt_one, one_mul, h4, mul_assoc]

/-- **Lemma 3(2), Case 2**:
for `i ∉ J`, evaluating `phiResidueAtOne lam J i` at `λ_i = 1` yields `0`. -/
theorem phiResidueAtOne_of_notMem {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) (hlam_i : lam i = 1) :
    phiResidueAtOne lam J i = 0 := by rw [phiResidueAtOne_def]; simp [hi, hlam_i]

/-- Two-element extraction formula for `phiFactor`: for `i, j ∈ J` with
`i < j`,
`Φ_J = -(-1)^{|{q ∈ J | q < j}| - |{q ∈ J | q < i}|}
  ((λ_j - λ_i) / ((1 - λ_i)(1 - λ_j)(1 - λ_i λ_j))) Φ_{J \setminus {i, j}}
  (∏_{q ∈ J \setminus {i, j}} (λ_i - λ_q)/(1 - λ_q λ_i))
  (∏_{q ∈ J \setminus {i, j}} (λ_j - λ_q)/(1 - λ_q λ_j))`. -/
theorem phiFactor_extract_two {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {i j : Fin n} (hi : i ∈ J) (hj : j ∈ J) (hij : i < j) :
    phiFactor lam J =
      -(-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
        ((lam j - lam i) / ((1 - lam i) * (1 - lam j) * (1 - lam i * lam j))) *
        phiFactor lam ((J.erase i).erase j) *
        (∏ q ∈ (J.erase i).erase j, (lam i - lam q) / (1 - lam q * lam i)) *
        (∏ q ∈ (J.erase i).erase j, (lam j - lam q) / (1 - lam q * lam j)) := by
  have hi_erase : i ∈ J.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
  have herase_comm : (J.erase j).erase i = (J.erase i).erase j := Finset.erase_right_comm
  rw [phiFactor_eq_signed_extract lam hj, phiFactor_eq_signed_extract lam hi_erase,
    ← Finset.mul_prod_erase (J.erase j) (fun q ↦ (lam j - lam q) / (1 - lam q * lam j)) hi_erase,
    herase_comm]
  have hpart1 : J.filter (fun q ↦ q < j) =
      insert i (J.filter (fun q ↦ q < i) ∪ J.filter (fun q ↦ i < q ∧ q < j)) := by
    ext q; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hqJ, hqj⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy q i with hqi | rfl | hiq
      · exact Or.inr (Or.inl ⟨hqJ, hqi⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hqJ, hiq, hqj⟩)
    · rcases h with rfl | ⟨hqJ, hqi⟩ | ⟨hqJ, _, hqj⟩
      · exact ⟨hi, hij⟩
      · exact ⟨hqJ, lt_trans hqi hij⟩
      · exact ⟨hqJ, hqj⟩
  have hcard1 : (J.filter (fun q ↦ q < j)).card =
      (J.filter (fun q ↦ q < i)).card + (J.filter (fun q ↦ i < q ∧ q < j)).card + 1 := by
    rw [hpart1, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2.1)]
  have hcard2 := card_erase_filter_gt_eq J hij
  have hsign : (-1 : K) ^ (J.filter (fun q ↦ j < q)).card *
      (-1 : K) ^ ((J.erase j).filter (fun q ↦ i < q)).card =
      -(-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) := by
    rw [show (J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card =
        (J.filter (fun q ↦ i < q ∧ q < j)).card + 1 by omega, hcard2, ← pow_add,
      show (J.filter (fun q ↦ j < q)).card +
          ((J.filter (fun q ↦ i < q ∧ q < j)).card + (J.filter (fun q ↦ j < q)).card) =
        2 * (J.filter (fun q ↦ j < q)).card + (J.filter (fun q ↦ i < q ∧ q < j)).card by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ]; ring
  rw [← hsign]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- The `(1 - λ_i λ_j)`-cleared expression for `(1 - λ_i λ_j) Φ_J` (`\label{eq:e220232}`,
`\label{eq:e220239}`–`\label{eq:e220241}`), obtained by cancelling `1 / (1 - λ_i λ_j)` from the
pair `(i, j)` when `i ∈ J`, `j ∈ J`, and `i < j`. -/
def phiResidueAtInv {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) (J : Finset (Fin n))
    (i j : Fin n) : K :=
  if i ∈ J ∧ j ∈ J ∧ i < j then
    -(-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
      ((lam j - lam i) / ((1 - lam i) * (1 - lam j))) * phiFactor lam ((J.erase i).erase j) *
      (∏ q ∈ (J.erase i).erase j, (lam i - lam q) / (1 - lam q * lam i)) *
      (∏ q ∈ (J.erase i).erase j, (lam j - lam q) / (1 - lam q * lam j))
  else (1 - lam i * lam j) * phiFactor lam J

/-- Definitional unfolding of `phiResidueAtInv`. -/
theorem phiResidueAtInv_def {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    (J : Finset (Fin n)) (i j : Fin n) :
    phiResidueAtInv lam J i j =
      if i ∈ J ∧ j ∈ J ∧ i < j then
        -(-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
          ((lam j - lam i) / ((1 - lam i) * (1 - lam j))) *
          phiFactor lam ((J.erase i).erase j) *
          (∏ q ∈ (J.erase i).erase j, (lam i - lam q) / (1 - lam q * lam i)) *
          (∏ q ∈ (J.erase i).erase j, (lam j - lam q) / (1 - lam q * lam j))
      else (1 - lam i * lam j) * phiFactor lam J := by rfl

/-- When `1 - λ_i λ_j ≠ 0`, `phiResidueAtInv lam J i j` equals `(1 - λ_i λ_j) * phiFactor lam J`. -/
theorem phiResidueAtInv_eq_one_sub_mul_phiFactor {K : Type*} [Field K] {n : ℕ}
    (lam : Fin n → K) (J : Finset (Fin n)) (i j : Fin n) (hne : 1 - lam i * lam j ≠ 0) :
    phiResidueAtInv lam J i j = (1 - lam i * lam j) * phiFactor lam J := by
  rw [phiResidueAtInv_def]; split_ifs with h
  · rcases h with ⟨hi, hj, hij⟩; rw [phiFactor_extract_two lam hi hj hij]
    have hcancel : (1 - lam i * lam j) *
        ((lam j - lam i) / ((1 - lam i) * (1 - lam j) * (1 - lam i * lam j))) =
        (lam j - lam i) / ((1 - lam i) * (1 - lam j)) := by
      calc (1 - lam i * lam j) *
            ((lam j - lam i) / ((1 - lam i) * (1 - lam j) * (1 - lam i * lam j)))
          = ((lam j - lam i) / ((1 - lam i) * (1 - lam j))) *
              ((1 - lam i * lam j) / (1 - lam i * lam j)) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ = (lam j - lam i) / ((1 - lam i) * (1 - lam j)) := by rw [div_self hne, mul_one]
    linear_combination
      (-(-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
        phiFactor lam ((J.erase i).erase j) *
        (∏ q ∈ (J.erase i).erase j, (lam i - lam q) / (1 - lam q * lam i)) *
        (∏ q ∈ (J.erase i).erase j, (lam j - lam q) / (1 - lam q * lam j))) * hcancel.symm
  · rfl

/-- **Lemma 3(3), Case 1**:
for `i, j ∈ J` with `i < j`, evaluating `phiResidueAtInv lam J i j` at `λ_j = λ_i⁻¹` yields
`(-1)^{|{q ∈ J | q < j}| - |{q ∈ J | q < i}|} ((1 + λ_i) / (1 - λ_i)) Φ_{J \setminus {i, j}}`. -/
theorem phiResidueAtInv_of_mem {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {i j : Fin n} (hi : i ∈ J) (hj : j ∈ J) (hij : i < j)
    (hlam_j : lam j = (lam i)⁻¹) (hi_ne0 : lam i ≠ 0) (hi_ne1 : 1 - lam i ≠ 0)
    (hq_ne : ∀ q ∈ (J.erase i).erase j, lam i - lam q ≠ 0 ∧ 1 - lam q * lam i ≠ 0) :
    phiResidueAtInv lam J i j =
      (-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
        ((1 + lam i) / (1 - lam i)) * phiFactor lam ((J.erase i).erase j) := by
  rw [phiResidueAtInv_def]; simp only [hi, hj, hij, and_self, ↓reduceIte]
  have hprod : (∏ q ∈ (J.erase i).erase j, (lam i - lam q) / (1 - lam q * lam i)) *
      (∏ q ∈ (J.erase i).erase j, (lam j - lam q) / (1 - lam q * lam j)) = 1 := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun q hq ↦ ?_
    obtain ⟨h1, h2⟩ := hq_ne q hq; rw [hlam_j]
    have hnum : (lam i)⁻¹ - lam q = (1 - lam q * lam i) / lam i := by field_simp [hi_ne0]
    have hden : 1 - lam q * (lam i)⁻¹ = (lam i - lam q) / lam i := by field_simp [hi_ne0]
    rw [hnum, hden, div_div_div_cancel_right₀ hi_ne0, div_mul_div_cancel₀ h2, div_self h1]
  have hlead :
      -((lam j - lam i) / ((1 - lam i) * (1 - lam j))) = (1 + lam i) / (1 - lam i) := by
    rw [hlam_j]
    have h1 : (lam i)⁻¹ - lam i = (1 - lam i) * (1 + lam i) / lam i := by
      field_simp [hi_ne0]; ring
    have h2 : 1 - (lam i)⁻¹ = -(1 - lam i) / lam i := by field_simp [hi_ne0]; ring
    rw [h1, h2]; field_simp [hi_ne0, hi_ne1]
  linear_combination
    ((-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
      ((1 + lam i) / (1 - lam i)) * phiFactor lam ((J.erase i).erase j)) * hprod +
    ((-1 : K) ^ ((J.filter (fun q ↦ q < j)).card - (J.filter (fun q ↦ q < i)).card) *
      phiFactor lam ((J.erase i).erase j) *
      (∏ q ∈ (J.erase i).erase j, (lam i - lam q) / (1 - lam q * lam i)) *
      (∏ q ∈ (J.erase i).erase j, (lam j - lam q) / (1 - lam q * lam j))) * hlead

/-- **Lemma 3(3), Case 2**:
if `i ∉ J` and `λ_j = λ_i⁻¹` with `λ_i ≠ 0`, then `phiResidueAtInv lam J i j = 0`. -/
theorem phiResidueAtInv_of_notMem_left {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {i j : Fin n} (hi : i ∉ J) (hlam_j : lam j = (lam i)⁻¹)
    (hi_ne0 : lam i ≠ 0) :
    phiResidueAtInv lam J i j = 0 := by
  rw [phiResidueAtInv_def]; simp [hi, hlam_j, mul_inv_cancel₀ hi_ne0]

/-- **Lemma 3(3), Case 3**:
if `j ∉ J` and `λ_j = λ_i⁻¹` with `λ_i ≠ 0`, then `phiResidueAtInv lam J i j = 0`. -/
theorem phiResidueAtInv_of_notMem_right {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    {J : Finset (Fin n)} {i j : Fin n} (hj : j ∉ J) (hlam_j : lam j = (lam i)⁻¹)
    (hi_ne0 : lam i ≠ 0) :
    phiResidueAtInv lam J i j = 0 := by
  rw [phiResidueAtInv_def]; simp [hj, hlam_j, mul_inv_cancel₀ hi_ne0]

/-! ### 2. Lemma 2: Fundamental subset-deletion identity for `phiFull` and `phiFactor` -/

/-- Under an order embedding `e : Fin m ↪o Fin n`, `upsilonProd (lam ∘ e) S` equals
`upsilonProd lam (S.map e.toEmbedding)`. -/
theorem upsilonProd_comp_orderEmbedding {R : Type*} [CommMonoid R] {m n : ℕ} (lam : Fin n → R)
    (e : Fin m ↪o Fin n) (S : Finset (Fin m)) :
    upsilonProd (lam ∘ e) S = upsilonProd lam (S.map e.toEmbedding) := by
  simp [upsilonProd_def, Finset.prod_map]

/-- Under an order embedding `e : Fin m ↪o Fin n`, `phiFactor (lam ∘ e) S` equals
`phiFactor lam (S.map e.toEmbedding)`. -/
theorem phiFactor_comp_orderEmbedding {K : Type*} [Field K] {m n : ℕ} (lam : Fin n → K)
    (e : Fin m ↪o Fin n) (S : Finset (Fin m)) :
    phiFactor (lam ∘ e) S = phiFactor lam (S.map e.toEmbedding) := by
  rw [phiFactor_def, phiFactor_def, Finset.prod_map, Finset.prod_map]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfilt : (S.map e.toEmbedding).filter (fun k ↦ e.toEmbedding i < k) =
      (S.filter (fun k ↦ i < k)).map e.toEmbedding := by
    ext x; simp only [Finset.mem_filter, Finset.mem_map]; constructor
    · rintro ⟨⟨k, hkS, rfl⟩, hik⟩; exact ⟨k, ⟨hkS, e.lt_iff_lt.mp hik⟩, rfl⟩
    · rintro ⟨k, ⟨hkS, hik⟩, rfl⟩; exact ⟨⟨k, hkS, rfl⟩, e.lt_iff_lt.mpr hik⟩
  rw [hfilt, Finset.prod_map]; rfl

private lemma card_univ_filter_lt {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun q : Fin n ↦ q < i)).card = (i : ℕ) := by
  rw [← Fin.card_Iio i]; congr 1; ext q; simp

private lemma neg_one_pow_filter_gt_mul_erase {K : Type*} [Ring K] {k : ℕ} (i : Fin k) :
    (-1 : K) ^ (Finset.univ.filter (fun q : Fin k ↦ i < q)).card *
      (-1 : K) ^ (Finset.univ.erase i).card = (-1 : K) ^ (i : ℕ) := by
  have hpart : Finset.univ.erase i =
      Finset.univ.filter (fun q : Fin k ↦ q < i) ∪
        Finset.univ.filter (fun q : Fin k ↦ i < q) := by ext q; simp [lt_or_lt_iff_ne]
  have hcard : (Finset.univ.erase i).card =
      (i : ℕ) + (Finset.univ.filter (fun q : Fin k ↦ i < q)).card := by
    rw [hpart, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2), card_univ_filter_lt]
  rw [hcard, ← pow_add, show (Finset.univ.filter (fun q : Fin k ↦ i < q)).card +
      ((i : ℕ) + (Finset.univ.filter (fun q : Fin k ↦ i < q)).card) =
    2 * (Finset.univ.filter (fun q : Fin k ↦ i < q)).card + (i : ℕ) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma phiFactor_mul_clear_zero {K : Type*} [Field K] {m : ℕ} (lam : Fin (m + 1) → K)
    (J : Finset (Fin (m + 1))) (h0J : 0 ∈ J) (h1 : 1 - lam 0 ≠ 0)
    (h2 : ∀ q ∈ J.erase 0, 1 - lam 0 * lam q ≠ 0) :
    phiFactor lam J * ((1 - lam 0) * ∏ q ∈ J.erase 0, (1 - lam 0 * lam q)) =
      phiFactor lam (J.erase 0) * ∏ q ∈ J.erase 0, (lam q - lam 0) := by
  rw [phiFactor_extract lam h0J]
  have hlt0 : J.filter (fun q ↦ q < 0) = ∅ := by ext q; simp
  have hgt0 : J.filter (fun q ↦ 0 < q) = J.erase 0 := by
    ext q; simp [Fin.pos_iff_ne_zero, and_comm]
  rw [hlt0, Finset.prod_empty, mul_one, hgt0, Finset.prod_div_distrib]
  have hprod_ne : (∏ q ∈ J.erase 0, (1 - lam 0 * lam q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr h2
  calc (phiFactor lam (J.erase 0) / (1 - lam 0)) *
        ((∏ q ∈ J.erase 0, (lam q - lam 0)) / ∏ q ∈ J.erase 0, (1 - lam 0 * lam q)) *
        ((1 - lam 0) * ∏ q ∈ J.erase 0, (1 - lam 0 * lam q))
      = ((phiFactor lam (J.erase 0) / (1 - lam 0)) * (1 - lam 0)) *
          (((∏ q ∈ J.erase 0, (lam q - lam 0)) / ∏ q ∈ J.erase 0, (1 - lam 0 * lam q)) *
            ∏ q ∈ J.erase 0, (1 - lam 0 * lam q)) := by ring
    _ = phiFactor lam (J.erase 0) * ∏ q ∈ J.erase 0, (lam q - lam 0) := by
        rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ hprod_ne]

@[simp]
private lemma eval_finset_sum {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial K) (x : K) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := Polynomial.eval_finsetSum s f x

private lemma natDegree_C_sub_X_mul_C_le {K : Type*} [Field K] (a b : K) :
    (Polynomial.C a - Polynomial.X * Polynomial.C b).natDegree ≤ 1 :=
  le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp)
    (le_trans Polynomial.natDegree_mul_le
      (by rw [Polynomial.natDegree_C, add_zero]; exact Polynomial.natDegree_X_le)))

private lemma natDegree_one_sub_X_mul_C_le {K : Type*} [Field K] (b : K) :
    (1 - Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
  simpa using natDegree_C_sub_X_mul_C_le (1 : K) b

private lemma natDegree_C_sub_X_le {K : Type*} [Field K] (a : K) :
    (Polynomial.C a - Polynomial.X).natDegree ≤ 1 := by
  simpa using natDegree_C_sub_X_mul_C_le a 1

private lemma natDegree_one_sub_X_le {K : Type*} [Field K] :
    (1 - Polynomial.X : Polynomial K).natDegree ≤ 1 := by
  simpa using natDegree_C_sub_X_mul_C_le (1 : K) 1

private lemma natDegree_prod_le_card {K : Type*} [Field K] {ι : Type*} (S : Finset ι)
    (f : ι → Polynomial K) (hf : ∀ j ∈ S, (f j).natDegree ≤ 1) :
    (∏ j ∈ S, f j).natDegree ≤ S.card :=
  le_trans (Polynomial.natDegree_prod_le S f) (by simpa using Finset.sum_le_sum hf)

private def succShiftOrderEmb (m : ℕ) : Fin m ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono Fin.succ (fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr hij)

/-- **Lemma 2**: For any tuple `lam : Fin n → K`
over any field `K` with `1 - λ_i ≠ 0` and `1 - λ_i λ_j ≠ 0` (`i < j`),
`(1 - Υ_n) Φ_{λ_1 ⋯ λ_n} = ∑_{k=1}^n (-1)^{1+k} Υ_{n \setminus k} Φ_{λ \setminus λ_k}`. -/
theorem one_sub_upsilonProd_mul_phiFull {K : Type*} [Field K] :
    ∀ {n : ℕ} (lam : Fin n → K), (∀ i, 1 - lam i ≠ 0) →
      (∀ i j, i < j → 1 - lam i * lam j ≠ 0) →
      (1 - upsilonProd lam Finset.univ) * phiFull lam =
        ∑ k : Fin n, (-1 : K) ^ ((k : ℕ) + 2) * upsilonProd lam (Finset.univ.erase k) *
          phiFactor lam (Finset.univ.erase k)
  | 0, lam, _, _ => by simp [upsilonProd_def, phiFull_def]
  | m + 1, lam, h1, h2 => by
    by_cases hinj : Function.Injective lam
    · by_cases hzero : ∃ i : Fin (m + 1), lam i = 0
      · obtain ⟨i, hi0⟩ := hzero
        have hups_univ : upsilonProd lam Finset.univ = 0 := by
          rw [upsilonProd_def]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
        have hrhs : (∑ k : Fin (m + 1), (-1 : K) ^ ((k : ℕ) + 2) *
            upsilonProd lam (Finset.univ.erase k) * phiFactor lam (Finset.univ.erase k)) =
            (-1 : K) ^ ((i : ℕ) + 2) * upsilonProd lam (Finset.univ.erase i) *
              phiFactor lam (Finset.univ.erase i) := by
          refine Finset.sum_eq_single i (fun k _ hki ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ i)))
          have huk : upsilonProd lam (Finset.univ.erase k) = 0 := by
            rw [upsilonProd_def]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) hi0
          rw [huk, mul_zero, zero_mul]
        rw [hups_univ, sub_zero, one_mul, hrhs, phiFull_def,
          phiFactor_eq_signed_extract lam (Finset.mem_univ i), hi0, sub_zero, div_one]
        have hprod_zero : (∏ q ∈ Finset.univ.erase i, (0 - lam q) / (1 - lam q * 0)) =
            (-1 : K) ^ (Finset.univ.erase i).card * upsilonProd lam (Finset.univ.erase i) := by
          rw [Finset.prod_congr rfl (fun q _ ↦ show (0 - lam q) / (1 - lam q * 0) =
            (-1 : K) * lam q by ring), Finset.prod_mul_distrib, Finset.prod_const, upsilonProd_def]
        have hsign : (-1 : K) ^ (Finset.univ.filter (fun q : Fin (m + 1) ↦ i < q)).card *
            (-1 : K) ^ (Finset.univ.erase i).card = (-1 : K) ^ ((i : ℕ) + 2) := by
          rw [neg_one_pow_filter_gt_mul_erase i, pow_add (-1 : K) (i : ℕ) 2, neg_one_sq, mul_one]
        rw [hprod_zero]
        linear_combination
          (phiFactor lam (Finset.univ.erase i) * upsilonProd lam (Finset.univ.erase i)) * hsign
      · push Not at hzero
        let μ : Fin m → K := lam ∘ Fin.succ
        have hμ1 : ∀ j : Fin m, 1 - μ j ≠ 0 := fun j ↦ h1 j.succ
        have hμ2 : ∀ i j : Fin m, i < j → 1 - μ i * μ j ≠ 0 := fun i j hij ↦
          h2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
        have ih_μ := one_sub_upsilonProd_mul_phiFull μ hμ1 hμ2
        have hμ_inj : Function.Injective μ := hinj.comp (Fin.succ_injective m)
        have hμ_ne0 : ∀ j : Fin m, μ j ≠ 0 := fun j ↦ hzero j.succ
        have hμ_ne1 : ∀ j : Fin m, μ j ≠ 1 := fun j hj ↦ hμ1 j (by rw [hj, sub_self])
        let e_succ : Fin m ↪o Fin (m + 1) := succShiftOrderEmb m
        have he_succ_apply : ∀ j : Fin m, e_succ.toEmbedding j = j.succ := fun _ ↦ rfl
        have hmap_univ : (Finset.univ : Finset (Fin m)).map e_succ.toEmbedding =
            Finset.univ.erase (0 : Fin (m + 1)) := by
          ext x; induction x using Fin.cases with
          | zero => simp [he_succ_apply, Fin.succ_ne_zero]
          | succ j =>
            simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
              he_succ_apply]
            exact ⟨fun _ ↦ Fin.succ_ne_zero j, fun _ ↦ ⟨j, rfl⟩⟩
        have hmap_erase : ∀ r : Fin m,
            (Finset.univ.erase r).map e_succ.toEmbedding =
              (Finset.univ.erase r.succ).erase (0 : Fin (m + 1)) := fun r ↦ by
          ext x; induction x using Fin.cases with
          | zero => simp [he_succ_apply, Fin.succ_ne_zero]
          | succ j =>
            simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, he_succ_apply]
            exact ⟨fun ⟨a, ha, hja⟩ ↦ ⟨Fin.succ_ne_zero j,
                fun h ↦ ha (Fin.succ_inj.mp (hja.trans h))⟩,
              fun ⟨_, hne⟩ ↦ ⟨j, fun h ↦ hne (congrArg Fin.succ h), rfl⟩⟩
        have hups_erase0 : upsilonProd lam (Finset.univ.erase 0) = upsilonProd μ Finset.univ := by
          rw [← hmap_univ, ← upsilonProd_comp_orderEmbedding]; rfl
        have hphi_erase0 : phiFactor lam (Finset.univ.erase 0) = phiFull μ := by
          rw [phiFull_def, ← hmap_univ, ← phiFactor_comp_orderEmbedding]; rfl
        have hups_univ : upsilonProd lam Finset.univ = lam 0 * upsilonProd μ Finset.univ := by
          rw [← hups_erase0, upsilonProd_def, upsilonProd_def,
            Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ 0)]
        have hups_erase_succ : ∀ r : Fin m,
            upsilonProd lam (Finset.univ.erase r.succ) =
              lam 0 * upsilonProd μ (Finset.univ.erase r) := fun r ↦ by
          have h0_mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase r.succ :=
            Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero r).symm, Finset.mem_univ 0⟩
          rw [upsilonProd_def, ← Finset.mul_prod_erase (Finset.univ.erase r.succ) lam h0_mem,
            ← upsilonProd_def, ← hmap_erase r, ← upsilonProd_comp_orderEmbedding]; rfl
        let D : K := (1 - lam 0) * ∏ j : Fin m, (1 - lam 0 * μ j)
        have hD_ne : D ≠ 0 :=
          mul_ne_zero (h1 0) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h2 0 j.succ (Fin.succ_pos j))
        have hphi_full_D : phiFull lam * D = phiFull μ * ∏ j : Fin m, (μ j - lam 0) := by
          have h := phiFactor_mul_clear_zero lam Finset.univ (Finset.mem_univ 0) (h1 0)
            (fun q hq ↦ h2 0 q (Fin.pos_iff_ne_zero.mpr (Finset.mem_erase.mp hq).1))
          rw [← phiFull_def, hphi_erase0, ← hmap_univ, Finset.prod_map, Finset.prod_map] at h
          exact h
        have hphi_erase_succ_D : ∀ r : Fin m,
            phiFactor lam (Finset.univ.erase r.succ) * D =
              phiFactor μ (Finset.univ.erase r) * (1 - lam 0 * μ r) *
                ∏ j ∈ Finset.univ.erase r, (μ j - lam 0) := fun r ↦ by
          have h0_mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase r.succ :=
            Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero r).symm, Finset.mem_univ 0⟩
          have h := phiFactor_mul_clear_zero lam (Finset.univ.erase r.succ) h0_mem (h1 0)
            (fun q hq ↦ h2 0 q (Fin.pos_iff_ne_zero.mpr (Finset.mem_erase.mp hq).1))
          have hphi_r : phiFactor lam ((Finset.univ.erase r.succ).erase 0) =
              phiFactor μ (Finset.univ.erase r) := by
            rw [← hmap_erase r, ← phiFactor_comp_orderEmbedding]; rfl
          rw [hphi_r, ← hmap_erase r, Finset.prod_map, Finset.prod_map] at h
          change phiFactor lam (Finset.univ.erase r.succ) *
              ((1 - lam 0) * ∏ j ∈ Finset.univ.erase r, (1 - lam 0 * μ j)) =
            phiFactor μ (Finset.univ.erase r) * ∏ j ∈ Finset.univ.erase r, (μ j - lam 0) at h
          have hD_split : D = (1 - lam 0 * μ r) *
              ((1 - lam 0) * ∏ j ∈ Finset.univ.erase r, (1 - lam 0 * μ j)) := by
            dsimp [D]
            rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ 1 - lam 0 * μ j)
              (Finset.mem_univ r)]; ring
          rw [hD_split]; linear_combination (1 - lam 0 * μ r) * h
        let L : Polynomial K := Polynomial.C (phiFull μ) *
          (1 - Polynomial.X * Polynomial.C (upsilonProd μ Finset.univ)) *
          ∏ j : Fin m, (Polynomial.C (μ j) - Polynomial.X)
        let R₀ : Polynomial K := Polynomial.C (upsilonProd μ Finset.univ * phiFull μ) *
          (1 - Polynomial.X) * ∏ j : Fin m, (1 - Polynomial.X * Polynomial.C (μ j))
        let R₁ : Fin m → Polynomial K := fun r ↦
          Polynomial.C ((-1 : K) ^ ((r : ℕ) + 3) * upsilonProd μ (Finset.univ.erase r) *
            phiFactor μ (Finset.univ.erase r)) *
          Polynomial.X * (1 - Polynomial.X * Polynomial.C (μ r)) *
          ∏ j ∈ Finset.univ.erase r, (Polynomial.C (μ j) - Polynomial.X)
        let R : Polynomial K := R₀ + ∑ r : Fin m, R₁ r
        have hL_deg : L.natDegree ≤ m + 1 := by
          have h12 : (Polynomial.C (phiFull μ) *
              (1 - Polynomial.X * Polynomial.C (upsilonProd μ Finset.univ))).natDegree ≤ 1 :=
            le_trans Polynomial.natDegree_mul_le
              (by rw [Polynomial.natDegree_C, zero_add]; exact natDegree_one_sub_X_mul_C_le _)
          have h3 : (∏ j : Fin m, (Polynomial.C (μ j) - Polynomial.X)).natDegree ≤ m := by
            simpa using natDegree_prod_le_card Finset.univ _ (fun j _ ↦ natDegree_C_sub_X_le (μ j))
          exact le_trans Polynomial.natDegree_mul_le (by omega)
        have hR_deg : R.natDegree ≤ m + 1 := by
          have hR₀_deg : R₀.natDegree ≤ m + 1 := by
            have h12 : (Polynomial.C (upsilonProd μ Finset.univ * phiFull μ) *
                (1 - Polynomial.X)).natDegree ≤ 1 :=
              le_trans Polynomial.natDegree_mul_le
                (by rw [Polynomial.natDegree_C, zero_add]; exact natDegree_one_sub_X_le)
            have h3 : (∏ j : Fin m, (1 - Polynomial.X * Polynomial.C (μ j))).natDegree ≤ m := by
              simpa using natDegree_prod_le_card Finset.univ _
                (fun j _ ↦ natDegree_one_sub_X_mul_C_le (μ j))
            exact le_trans Polynomial.natDegree_mul_le (by omega)
          have hR₁_deg : ∀ r : Fin m, (R₁ r).natDegree ≤ m + 1 := fun r ↦ by
            have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) r.2
            have h12 : (Polynomial.C ((-1 : K) ^ ((r : ℕ) + 3) *
                upsilonProd μ (Finset.univ.erase r) * phiFactor μ (Finset.univ.erase r)) *
                Polynomial.X).natDegree ≤ 1 :=
              le_trans Polynomial.natDegree_mul_le
                (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
            have h123 : (Polynomial.C ((-1 : K) ^ ((r : ℕ) + 3) *
                upsilonProd μ (Finset.univ.erase r) * phiFactor μ (Finset.univ.erase r)) *
                Polynomial.X * (1 - Polynomial.X * Polynomial.C (μ r))).natDegree ≤ 2 :=
              le_trans Polynomial.natDegree_mul_le
                (Nat.add_le_add h12 (natDegree_one_sub_X_mul_C_le (μ r)))
            have h4 : (∏ j ∈ Finset.univ.erase r,
                (Polynomial.C (μ j) - Polynomial.X)).natDegree ≤ m - 1 := by
              rw [← show (Finset.univ.erase r).card = m - 1 by simp]
              exact natDegree_prod_le_card (Finset.univ.erase r) _
                (fun j _ ↦ natDegree_C_sub_X_le (μ j))
            exact le_trans Polynomial.natDegree_mul_le (by omega)
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hR₀_deg
            (le_trans (Polynomial.natDegree_sum_le Finset.univ R₁)
              (Finset.sup_le fun r _ ↦ hR₁_deg r)))
        have heval_zero : L.eval 0 = R.eval 0 := by
          simp only [L, R, R₀, R₁, Polynomial.eval_add, eval_finset_sum, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_prod, sub_zero, mul_one, mul_zero, zero_mul, Finset.prod_const_one,
            Finset.sum_const_zero, add_zero, upsilonProd_def]
          exact mul_comm _ _
        have heval_one : L.eval 1 = R.eval 1 := by
          simp only [L, R, R₀, R₁, Polynomial.eval_add, eval_finset_sum, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_prod, mul_one, one_mul, sub_self, mul_zero, zero_mul, zero_add]
          have hterm : ∀ r : Fin m, (-1 : K) ^ ((r : ℕ) + 3) *
              upsilonProd μ (Finset.univ.erase r) * phiFactor μ (Finset.univ.erase r) * (1 - μ r) *
              (∏ j ∈ Finset.univ.erase r, (μ j - 1)) =
              ((-1 : K) ^ ((r : ℕ) + 2) * upsilonProd μ (Finset.univ.erase r) *
                phiFactor μ (Finset.univ.erase r)) * ∏ j : Fin m, (μ j - 1) := fun r ↦ by
            rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ μ j - 1) (Finset.mem_univ r),
              pow_succ (-1 : K) ((r : ℕ) + 2)]; ring
          rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.sum_mul, ← ih_μ]; ring
        have heval_μ : ∀ r : Fin m, L.eval (μ r) = R.eval (μ r) := fun r ↦ by
          have hL_r : L.eval (μ r) = 0 := by
            simp only [L, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
              Polynomial.eval_C, Polynomial.eval_X]
            rw [Finset.prod_eq_zero (Finset.mem_univ r) (sub_self (μ r)), mul_zero]
          have hR_sum_r : (∑ s : Fin m, (R₁ s).eval (μ r)) = (R₁ r).eval (μ r) := by
            refine Finset.sum_eq_single r (fun s _ hsr ↦ ?_)
              (fun h ↦ False.elim (h (Finset.mem_univ r)))
            simp only [R₁, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
              Polynomial.eval_C, Polynomial.eval_X]
            rw [Finset.prod_eq_zero
              (Finset.mem_erase.mpr ⟨hsr.symm, Finset.mem_univ r⟩) (sub_self (μ r)), mul_zero]
          have hphi_μ_r : (1 - μ r) * phiFull μ * (∏ j : Fin m, (1 - μ r * μ j)) =
              (-1 : K) ^ (r : ℕ) * phiFactor μ (Finset.univ.erase r) *
                (1 - μ r * μ r) * ∏ j ∈ Finset.univ.erase r, (μ j - μ r) := by
            have h1_r := one_sub_mul_phiFactor μ (Finset.mem_univ r) (hμ1 r)
            rw [← phiFull_def] at h1_r
            have hprod_split : (∏ j : Fin m, (1 - μ r * μ j)) =
                (1 - μ r * μ r) * ∏ j ∈ Finset.univ.erase r, (1 - μ j * μ r) := by
              rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ 1 - μ r * μ j)
                (Finset.mem_univ r)]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring
            have hprod_ne : (∏ j ∈ Finset.univ.erase r, (1 - μ j * μ r)) ≠ 0 := by
              refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
              rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hjr | hrj
              · exact hμ2 j r hjr
              · rw [mul_comm]; exact hμ2 r j hrj
            have hflip : (∏ j ∈ Finset.univ.erase r, (μ r - μ j)) =
                (-1 : K) ^ (Finset.univ.erase r).card *
                  ∏ j ∈ Finset.univ.erase r, (μ j - μ r) := by
              rw [Finset.prod_congr rfl (fun j _ ↦ show μ r - μ j = (-1 : K) * (μ j - μ r) by ring),
                Finset.prod_mul_distrib, Finset.prod_const]
            have hsign_r := neg_one_pow_filter_gt_mul_erase (K := K) r
            rw [h1_r, hprod_split, Finset.prod_div_distrib]
            calc (-1 : K) ^ (Finset.univ.filter (fun q : Fin m ↦ r < q)).card *
                  phiFactor μ (Finset.univ.erase r) *
                  ((∏ q ∈ Finset.univ.erase r, (μ r - μ q)) /
                    ∏ q ∈ Finset.univ.erase r, (1 - μ q * μ r)) *
                  ((1 - μ r * μ r) * ∏ j ∈ Finset.univ.erase r, (1 - μ j * μ r))
                = (-1 : K) ^ (Finset.univ.filter (fun q : Fin m ↦ r < q)).card *
                    phiFactor μ (Finset.univ.erase r) * (1 - μ r * μ r) *
                    (((∏ q ∈ Finset.univ.erase r, (μ r - μ q)) /
                      ∏ q ∈ Finset.univ.erase r, (1 - μ q * μ r)) *
                      ∏ j ∈ Finset.univ.erase r, (1 - μ j * μ r)) := by ring
              _ = (-1 : K) ^ (Finset.univ.filter (fun q : Fin m ↦ r < q)).card *
                    phiFactor μ (Finset.univ.erase r) * (1 - μ r * μ r) *
                    (∏ q ∈ Finset.univ.erase r, (μ r - μ q)) := by rw [div_mul_cancel₀ _ hprod_ne]
              _ = (-1 : K) ^ (r : ℕ) * phiFactor μ (Finset.univ.erase r) *
                    (1 - μ r * μ r) * ∏ j ∈ Finset.univ.erase r, (μ j - μ r) := by
                    rw [hflip]
                    linear_combination (phiFactor μ (Finset.univ.erase r) * (1 - μ r * μ r) *
                      ∏ j ∈ Finset.univ.erase r, (μ j - μ r)) * hsign_r
          have hups_r : upsilonProd μ Finset.univ = μ r * upsilonProd μ (Finset.univ.erase r) := by
            rw [upsilonProd_def, upsilonProd_def,
              Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ r)]
          rw [hL_r]; simp only [R, Polynomial.eval_add, eval_finset_sum]; rw [hR_sum_r]
          simp only [R₀, R₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
          have hR₀_eval : upsilonProd μ Finset.univ * phiFull μ * (1 - μ r) *
              (∏ x : Fin m, (1 - μ r * μ x)) = upsilonProd μ Finset.univ *
              ((1 - μ r) * phiFull μ * (∏ j : Fin m, (1 - μ r * μ j))) := by ring
          rw [hR₀_eval, hphi_μ_r, hups_r, show (-1 : K) ^ ((r : ℕ) + 3) = -(-1 : K) ^ (r : ℕ) by
            rw [pow_add (-1 : K) (r : ℕ) 3]; ring]; ring
        classical
        let S : Finset K := insert 0 (insert 1 (Finset.univ.image μ))
        have h0_notMem : (0 : K) ∉ insert 1 (Finset.univ.image μ) := by
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
          exact ⟨zero_ne_one, fun ⟨r, hr⟩ ↦ hμ_ne0 r hr⟩
        have h1_notMem : (1 : K) ∉ Finset.univ.image μ := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact fun ⟨r, hr⟩ ↦ hμ_ne1 r hr
        have hcard_S : S.card = m + 2 := by
          dsimp [S]; rw [Finset.card_insert_of_notMem h0_notMem,
            Finset.card_insert_of_notMem h1_notMem, Finset.card_image_of_injective _ hμ_inj,
            Finset.card_univ, Fintype.card_fin]
        have heval_S : ∀ x ∈ S, L.eval x = R.eval x := by
          intro x hx; dsimp only [S] at hx
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
          rcases hx with rfl | rfl | ⟨r, rfl⟩
          · exact heval_zero
          · exact heval_one
          · exact heval_μ r
        have hLR_eq : L = R := Polynomial.eq_of_natDegree_lt_card_of_eval_eq' L R S heval_S
          (by rw [hcard_S]; exact max_lt (Nat.lt_succ_of_le hL_deg) (Nat.lt_succ_of_le hR_deg))
        have heval_lam0 : L.eval (lam 0) = R.eval (lam 0) :=
          congrArg (Polynomial.eval (lam 0)) hLR_eq
        have hLHS_D : ((1 - upsilonProd lam Finset.univ) * phiFull lam) * D = L.eval (lam 0) := by
          rw [mul_assoc, hphi_full_D, hups_univ]
          simp only [L, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]; ring
        have hRHS_D : (∑ k : Fin (m + 1), (-1 : K) ^ ((k : ℕ) + 2) *
            upsilonProd lam (Finset.univ.erase k) * phiFactor lam (Finset.univ.erase k)) * D =
            R.eval (lam 0) := by
          rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul]
          simp only [R, R₀, R₁, Polynomial.eval_add, eval_finset_sum, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_prod]; congr 1
          · rw [Fin.val_zero, zero_add, neg_one_sq, one_mul, hups_erase0, hphi_erase0]
            dsimp [D]; ring
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Fin.val_succ, show (r : ℕ) + 1 + 2 = (r : ℕ) + 3 by omega,
              mul_assoc ((-1 : K) ^ ((r : ℕ) + 3) * upsilonProd lam (Finset.univ.erase r.succ)),
              hphi_erase_succ_D r, hups_erase_succ r]; ring
        exact mul_right_cancel₀ hD_ne (by rw [hLHS_D, hRHS_D, heval_lam0])
    · rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨i₁, i₂, heq₁₂, hne₁₂⟩ := hinj
      obtain ⟨i, j, hij, heq⟩ : ∃ i j : Fin (m + 1), i < j ∧ lam j = lam i := by
        rcases lt_or_gt_of_ne hne₁₂ with hlt | hgt
        · exact ⟨i₁, i₂, hlt, heq₁₂.symm⟩
        · exact ⟨i₂, i₁, hgt, heq₁₂⟩
      rw [show phiFull lam = 0 by
        rw [phiFull_def]; exact phiFactor_eq_zero_of_mem_of_eq (Finset.mem_univ i)
          (Finset.mem_univ j) (ne_of_lt hij) heq, mul_zero]
      have hsum_pair : (∑ k : Fin (m + 1), (-1 : K) ^ ((k : ℕ) + 2) *
          upsilonProd lam (Finset.univ.erase k) * phiFactor lam (Finset.univ.erase k)) =
          ∑ k ∈ ({i, j} : Finset (Fin (m + 1))), (-1 : K) ^ ((k : ℕ) + 2) *
            upsilonProd lam (Finset.univ.erase k) * phiFactor lam (Finset.univ.erase k) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [phiFactor_eq_zero_of_mem_of_eq
          (Finset.mem_erase.mpr ⟨Ne.symm hk.1, Finset.mem_univ i⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm hk.2, Finset.mem_univ j⟩) (ne_of_lt hij) heq, mul_zero]
      rw [hsum_pair, Finset.sum_pair (ne_of_lt hij)]
      have hups_ij :
          upsilonProd lam (Finset.univ.erase i) = upsilonProd lam (Finset.univ.erase j) := by
        rw [upsilonProd_def, upsilonProd_def,
          ← Finset.mul_prod_erase (Finset.univ.erase i) lam
            (Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩),
          ← Finset.mul_prod_erase (Finset.univ.erase j) lam
            (Finset.mem_erase.mpr ⟨ne_of_lt hij, Finset.mem_univ i⟩), Finset.erase_right_comm, heq]
      have hinsert_ij : insert i ((Finset.univ.erase i).erase j) = Finset.univ.erase j := by
        rw [Finset.erase_right_comm,
          Finset.insert_erase (Finset.mem_erase.mpr ⟨ne_of_lt hij, Finset.mem_univ i⟩)]
      have hphi_ij : phiFactor lam (Finset.univ.erase i) =
          (-1 : K) ^ (((Finset.univ.erase i).filter (fun q ↦ q < j)).card -
            ((Finset.univ.erase i).filter (fun q ↦ q < i)).card) *
            phiFactor lam (Finset.univ.erase j) := by
        have hrep := phiFactor_eq_replace_of_notMem_of_mem (Finset.notMem_erase i Finset.univ)
          (Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩) hij heq
        rwa [hinsert_ij] at hrep
      have hcard_i : ((Finset.univ.erase i).filter (fun q ↦ q < i)).card = (i : ℕ) := by
        rw [show (Finset.univ.erase i).filter (fun q ↦ q < i) =
          Finset.univ.filter (fun q ↦ q < i) by
          ext q; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
            and_true]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_lt h, h⟩⟩, card_univ_filter_lt]
      have hcard_j : ((Finset.univ.erase i).filter (fun q ↦ q < j)).card = (j : ℕ) - 1 := by
        rw [show (Finset.univ.erase i).filter (fun q ↦ q < j) =
          (Finset.univ.filter (fun q ↦ q < j)).erase i by ext q; simp,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩),
          card_univ_filter_lt]
      have hsign_ij : (-1 : K) ^ ((i : ℕ) + 2) *
          (-1 : K) ^ (((Finset.univ.erase i).filter (fun q ↦ q < j)).card -
            ((Finset.univ.erase i).filter (fun q ↦ q < i)).card) =
          -(-1 : K) ^ ((j : ℕ) + 2) := by
        rw [hcard_i, hcard_j, ← pow_add]
        have hlt_val : (i : ℕ) < (j : ℕ) := hij
        rw [show (i : ℕ) + 2 + ((j : ℕ) - 1 - (i : ℕ)) = (j : ℕ) + 1 by omega,
          show (j : ℕ) + 2 = ((j : ℕ) + 1) + 1 by omega, pow_succ (-1 : K) ((j : ℕ) + 1)]; ring
      rw [hups_ij, hphi_ij]
      linear_combination
        -(upsilonProd lam (Finset.univ.erase j) * phiFactor lam (Finset.univ.erase j)) * hsign_ij

/-- **Lemma 2 over `ℂ`**: specialization of
`one_sub_upsilonProd_mul_phiFull` to complex variables `λ_i ∈ ℂ` (`1 - λ_i ≠ 0`,
`1 - λ_i λ_j ≠ 0` for `i < j`). -/
theorem one_sub_upsilonProd_mul_phiFull_complex {n : ℕ} (lam : Fin n → ℂ)
    (h1 : ∀ i, 1 - lam i ≠ 0) (h2 : ∀ i j, i < j → 1 - lam i * lam j ≠ 0) :
    (1 - upsilonProd lam Finset.univ) * phiFull lam =
      ∑ k : Fin n, (-1 : ℂ) ^ ((k : ℕ) + 2) * upsilonProd lam (Finset.univ.erase k) *
        phiFactor lam (Finset.univ.erase k) := by
  exact one_sub_upsilonProd_mul_phiFull lam h1 h2

/-- **Lemma 2 for arbitrary subsets `J ⊆ Fin n`**:
for any subset `J ⊆ Fin n` over any field `K` with `1 - λ_i ≠ 0` (`i ∈ J`) and
`1 - λ_i λ_j ≠ 0` (`i < j` in `J`),
`(1 - Υ_J) Φ_J = ∑_{k ∈ J} (-1)^{|{q ∈ J | q < k}|} Υ_{J \setminus {k}} Φ_{J \setminus {k}}`. -/
theorem one_sub_upsilonProd_mul_phiFactor {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    (J : Finset (Fin n)) (h1 : ∀ i ∈ J, 1 - lam i ≠ 0)
    (h2 : ∀ i ∈ J, ∀ j ∈ J, i < j → 1 - lam i * lam j ≠ 0) :
    (1 - upsilonProd lam J) * phiFactor lam J =
      ∑ k ∈ J, (-1 : K) ^ (J.filter (fun q ↦ q < k)).card *
        upsilonProd lam (J.erase k) * phiFactor lam (J.erase k) := by
  let m : ℕ := J.card
  let e : Fin m ↪o Fin n := J.orderEmbOfFin rfl
  have he_apply : ∀ i : Fin m, e.toEmbedding i = e i := fun _ ↦ rfl
  have hmap_univ : (Finset.univ : Finset (Fin m)).map e.toEmbedding = J := by
    ext x; rw [← Finset.mem_coe, Finset.coe_map, Finset.coe_univ, Set.image_univ]
    change x ∈ Set.range (J.orderEmbOfFin rfl) ↔ x ∈ J
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
  have he_mem : ∀ i : Fin m, e i ∈ J := fun i ↦ by
    rw [← hmap_univ]; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hmap_erase : ∀ k : Fin m,
      (Finset.univ.erase k).map e.toEmbedding = J.erase (e k) := fun k ↦ by
    ext x; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, he_apply]
    refine ⟨fun ⟨i, hik, hix⟩ ↦ ⟨fun h ↦ hik (e.injective (hix.trans h)), hix ▸ he_mem i⟩,
      fun ⟨hxne, hxJ⟩ ↦ ?_⟩
    rw [← hmap_univ] at hxJ; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxJ
    exact ⟨i, fun h ↦ hxne (congrArg e h), rfl⟩
  have hfilter_card : ∀ k : Fin m, (J.filter (fun q ↦ q < e k)).card = (k : ℕ) := fun k ↦ by
    have hfilt : J.filter (fun q ↦ q < e k) =
        (Finset.univ.filter (fun i : Fin m ↦ i < k)).map e.toEmbedding := by
      ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, he_apply]
      constructor
      · rintro ⟨hxJ, hlt⟩; rw [← hmap_univ] at hxJ
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxJ; exact ⟨i, e.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨i, hik, rfl⟩; exact ⟨he_mem i, e.lt_iff_lt.mpr hik⟩
    rw [hfilt, Finset.card_map, card_univ_filter_lt]
  have hfull := one_sub_upsilonProd_mul_phiFull (lam ∘ e)
    (fun i ↦ h1 (e i) (he_mem i))
    (fun i j hij ↦ h2 (e i) (he_mem i) (e j) (he_mem j) (e.lt_iff_lt.mpr hij))
  rw [upsilonProd_comp_orderEmbedding, phiFull_def, phiFactor_comp_orderEmbedding,
    hmap_univ] at hfull
  have hsum_J := (Finset.sum_map Finset.univ e.toEmbedding (fun k ↦
    (-1 : K) ^ (J.filter (fun q ↦ q < k)).card *
      upsilonProd lam (J.erase k) * phiFactor lam (J.erase k))).symm
  rw [hmap_univ] at hsum_J; rw [hfull, ← hsum_J]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [he_apply, upsilonProd_comp_orderEmbedding, phiFactor_comp_orderEmbedding, hmap_erase k,
    hfilter_card k, pow_add (-1 : K) (k : ℕ) 2, neg_one_sq, mul_one]

end Papers.arxiv_2210_08480
