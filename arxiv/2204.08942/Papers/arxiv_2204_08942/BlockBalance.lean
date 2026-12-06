/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Michal Parnas, "The Binary
   Rank of Circulant Block Matrices", arXiv:2204.08942 (v2), https://arxiv.org/abs/2204.08942v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08942.CirculantBlocks

/-!
# Residue-Class Sequences and Block-Balance Lower Bounds

Residue-class row and column sequences, block-balance predicates, linear-independence transfer
from `ℤ`-independent residue-class sequences to binary-rank lower bounds, and the resulting
block-balance lower bounds for complements of `(k₁, ..., kₘ ; n₁, ..., nₘ)` circulant block
diagonal matrices (`Papers.arxiv_2204_08942.circulantBlockDiag`).

## Main declarations

- `Papers.arxiv_2204_08942.rectRowSeq`, `Papers.arxiv_2204_08942.rectColSeq`,
  `Papers.arxiv_2204_08942.IsRowBalancedInBlock`,
  `Papers.arxiv_2204_08942.IsColBalancedInBlock`,
  `Papers.arxiv_2204_08942.sum_rectRowSeq`, `Papers.arxiv_2204_08942.sum_rectColSeq`,
  `Papers.arxiv_2204_08942.IsRowBalancedInBlock.rectRowSeq_mul_gcd`,
  `Papers.arxiv_2204_08942.IsColBalancedInBlock.rectColSeq_mul_gcd`,
  `Papers.arxiv_2204_08942.IsRowBalancedInBlock.gcd_dvd_ncard`,
  `Papers.arxiv_2204_08942.IsColBalancedInBlock.gcd_dvd_ncard`.
- `Papers.arxiv_2204_08942.rank_add_le_of_linearIndependent_rectRowSeq`,
  `Papers.arxiv_2204_08942.rank_add_le_of_linearIndependent_rectColSeq`.
- `Papers.arxiv_2204_08942.rank_add_one_le_of_not_isRowBalancedInBlock`,
  `Papers.arxiv_2204_08942.rank_add_one_le_of_not_isColBalancedInBlock`,
  `Papers.arxiv_2204_08942.rank_add_one_le_of_not_balancedInBlock`.

## Source correspondence

- `circulant_block.tex` (Section 4, `circulant_block.tex:633-705`, `arXiv:2204.08942v2`):
  - Definition 4.1 (`circulant_block.tex:641-648`): `Papers.arxiv_2204_08942.rectRowSeq`,
    `Papers.arxiv_2204_08942.rectColSeq`, `Papers.arxiv_2204_08942.IsRowBalancedInBlock`,
    `Papers.arxiv_2204_08942.IsColBalancedInBlock`, `Papers.arxiv_2204_08942.sum_rectRowSeq`,
    `Papers.arxiv_2204_08942.sum_rectColSeq`,
    `Papers.arxiv_2204_08942.IsRowBalancedInBlock.gcd_dvd_ncard`,
    `Papers.arxiv_2204_08942.IsColBalancedInBlock.gcd_dvd_ncard`.
  - Lemma 4.2 (`circulant_block.tex:653-693`):
    `Papers.arxiv_2204_08942.rank_add_le_of_linearIndependent_rectRowSeq`,
    `Papers.arxiv_2204_08942.rank_add_le_of_linearIndependent_rectColSeq`.
  - Corollary 4.3 (`circulant_block.tex:695-705`):
    `Papers.arxiv_2204_08942.rank_add_one_le_of_not_isRowBalancedInBlock`,
    `Papers.arxiv_2204_08942.rank_add_one_le_of_not_isColBalancedInBlock`,
    `Papers.arxiv_2204_08942.rank_add_one_le_of_not_balancedInBlock`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08942

open Matrix
open scoped BigOperators Fin.NatCast

/-! ### Row and column sequences and residue balance in blocks -/

section Sequences

/-- Grouping a finite sum by residue classes modulo `d > 0` expresses the sum in terms of
residue-class cardinalities. -/
theorem sum_fiberwise_mod {α M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 0 < d)
    (S : Finset α) (val : α → ℕ) (g : Fin d → M) :
    ∑ a ∈ S, g ⟨val a % d, Nat.mod_lt _ hd⟩ =
      ∑ t : Fin d, (S.filter fun a ↦ val a % d = (t : ℕ)).card • g t := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun a ↦ (⟨val a % d, Nat.mod_lt _ hd⟩ : Fin d)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show S.filter (fun a ↦ (⟨val a % d, Nat.mod_lt _ hd⟩ : Fin d) = t) =
      S.filter (fun a ↦ val a % d = (t : ℕ)) by ext a; simp [Fin.ext_iff], ← Finset.sum_const]
  exact Finset.sum_congr rfl fun a ha ↦ congrArg g (Fin.ext (Finset.mem_filter.mp ha).2)

private lemma eq_zero_of_gcd_eq_zero {a b : ℕ} (h : Nat.gcd a b = 0) : a = 0 :=
  (Nat.eq_zero_or_pos a).resolve_right fun ha ↦ (Nat.gcd_pos_of_pos_left b ha).ne' h

/-- The row sequence of `A ⊆ Σ i, Fin (n i)` in block `i`, counting `(i, j) ∈ A` with `j ≡ t`
modulo `Nat.gcd (n i) (k i)`. -/
@[nolint defsWithUnderscore]
noncomputable def rectRowSeq {m : ℕ} (k n : Fin m → ℕ) (A : Set (Σ i : Fin m, Fin (n i)))
    (i : Fin m) : Fin (Nat.gcd (n i) (k i)) → ℤ :=
  fun t ↦ ({j : Fin (n i) |
    (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A ∧ (j : ℕ) % Nat.gcd (n i) (k i) = (t : ℕ)}.ncard : ℤ)

theorem rectRowSeq_def {m : ℕ} (k n : Fin m → ℕ) (A : Set (Σ i : Fin m, Fin (n i))) (i : Fin m) :
    rectRowSeq k n A i = fun (t : Fin (Nat.gcd (n i) (k i))) ↦ ({j : Fin (n i) |
      (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A ∧ (j : ℕ) % Nat.gcd (n i) (k i) = (t : ℕ)}.ncard : ℤ) := by rfl

@[simp, grind =] theorem rectRowSeq_apply {m : ℕ} (k n : Fin m → ℕ)
    (A : Set (Σ i : Fin m, Fin (n i))) (i : Fin m) (t : Fin (Nat.gcd (n i) (k i))) :
    rectRowSeq k n A i t = ({j : Fin (n i) |
      (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A ∧ (j : ℕ) % Nat.gcd (n i) (k i) = (t : ℕ)}.ncard : ℤ) := by rfl

/-- The column sequence of `B ⊆ Σ i, Fin (n i)` in block `i`, counting `(i, j) ∈ B` with `j ≡ t`
modulo `Nat.gcd (n i) (k i)`. -/
@[nolint defsWithUnderscore]
noncomputable def rectColSeq {m : ℕ} (k n : Fin m → ℕ) (B : Set (Σ i : Fin m, Fin (n i)))
    (i : Fin m) : Fin (Nat.gcd (n i) (k i)) → ℤ :=
  fun t ↦ ({j : Fin (n i) |
    (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B ∧ (j : ℕ) % Nat.gcd (n i) (k i) = (t : ℕ)}.ncard : ℤ)

theorem rectColSeq_def {m : ℕ} (k n : Fin m → ℕ) (B : Set (Σ i : Fin m, Fin (n i))) (i : Fin m) :
    rectColSeq k n B i = fun (t : Fin (Nat.gcd (n i) (k i))) ↦ ({j : Fin (n i) |
      (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B ∧ (j : ℕ) % Nat.gcd (n i) (k i) = (t : ℕ)}.ncard : ℤ) := by rfl

@[simp, grind =] theorem rectColSeq_apply {m : ℕ} (k n : Fin m → ℕ)
    (B : Set (Σ i : Fin m, Fin (n i))) (i : Fin m) (t : Fin (Nat.gcd (n i) (k i))) :
    rectColSeq k n B i t = ({j : Fin (n i) |
      (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B ∧ (j : ℕ) % Nat.gcd (n i) (k i) = (t : ℕ)}.ncard : ℤ) := by rfl

/-- `A` is balanced in rows in block `i` if `rectRowSeq k n A i` is constant across residues. -/
@[nolint defsWithUnderscore]
def IsRowBalancedInBlock {m : ℕ} (k n : Fin m → ℕ) (A : Set (Σ i : Fin m, Fin (n i)))
    (i : Fin m) : Prop :=
  ∀ t₁ t₂ : Fin (Nat.gcd (n i) (k i)), rectRowSeq k n A i t₁ = rectRowSeq k n A i t₂

theorem isRowBalancedInBlock_def {m : ℕ} (k n : Fin m → ℕ) (A : Set (Σ i : Fin m, Fin (n i)))
    (i : Fin m) : IsRowBalancedInBlock k n A i ↔
      ∀ t₁ t₂ : Fin (Nat.gcd (n i) (k i)), rectRowSeq k n A i t₁ = rectRowSeq k n A i t₂ := Iff.rfl

@[simp, grind =] theorem isRowBalancedInBlock_iff {m : ℕ} (k n : Fin m → ℕ)
    (A : Set (Σ i : Fin m, Fin (n i))) (i : Fin m) : IsRowBalancedInBlock k n A i ↔
      ∀ t₁ t₂ : Fin (Nat.gcd (n i) (k i)), rectRowSeq k n A i t₁ = rectRowSeq k n A i t₂ := Iff.rfl

/-- `B` is balanced in columns in block `i` if `rectColSeq k n B i` is constant across residues. -/
@[nolint defsWithUnderscore]
def IsColBalancedInBlock {m : ℕ} (k n : Fin m → ℕ) (B : Set (Σ i : Fin m, Fin (n i)))
    (i : Fin m) : Prop :=
  ∀ t₁ t₂ : Fin (Nat.gcd (n i) (k i)), rectColSeq k n B i t₁ = rectColSeq k n B i t₂

theorem isColBalancedInBlock_def {m : ℕ} (k n : Fin m → ℕ) (B : Set (Σ i : Fin m, Fin (n i)))
    (i : Fin m) : IsColBalancedInBlock k n B i ↔
      ∀ t₁ t₂ : Fin (Nat.gcd (n i) (k i)), rectColSeq k n B i t₁ = rectColSeq k n B i t₂ := Iff.rfl

@[simp, grind =] theorem isColBalancedInBlock_iff {m : ℕ} (k n : Fin m → ℕ)
    (B : Set (Σ i : Fin m, Fin (n i))) (i : Fin m) : IsColBalancedInBlock k n B i ↔
      ∀ t₁ t₂ : Fin (Nat.gcd (n i) (k i)), rectColSeq k n B i t₁ = rectColSeq k n B i t₂ := Iff.rfl

/-- Summing `rectRowSeq k n A i` over all residues modulo `Nat.gcd (n i) (k i)` recovers the number
of rows of `A` lying in block `i`. -/
theorem sum_rectRowSeq {m : ℕ} (k n : Fin m → ℕ) (A : Set (Σ i : Fin m, Fin (n i))) (i : Fin m) :
    ∑ t : Fin (Nat.gcd (n i) (k i)), rectRowSeq k n A i t =
      ({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A}.ncard : ℤ) := by
  classical
  rcases Nat.eq_zero_or_pos (Nat.gcd (n i) (k i)) with hd0 | hd_pos
  · have hn0 := eq_zero_of_gcd_eq_zero hd0
    rw [show {j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A} = ∅ by
      ext j; exact False.elim (by have := j.isLt; omega), Set.ncard_empty, Nat.cast_zero]
    exact Finset.sum_eq_zero fun t _ ↦ False.elim (by have := t.isLt; omega)
  · let S := (Set.toFinite {j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A}).toFinset
    have hf := sum_fiberwise_mod hd_pos S Fin.val (fun _ ↦ (1 : ℤ))
    rw [Finset.sum_const, nsmul_one, ← Set.ncard_eq_toFinset_card _] at hf; rw [hf]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [rectRowSeq_apply, Set.ncard_eq_toFinset_card _, nsmul_one]; congr 2; ext j; simp [S]

/-- Summing `rectColSeq k n B i` over all residues modulo `Nat.gcd (n i) (k i)` recovers the number
of columns of `B` lying in block `i`. -/
theorem sum_rectColSeq {m : ℕ} (k n : Fin m → ℕ) (B : Set (Σ i : Fin m, Fin (n i))) (i : Fin m) :
    ∑ t : Fin (Nat.gcd (n i) (k i)), rectColSeq k n B i t =
      ({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B}.ncard : ℤ) := sum_rectRowSeq k n B i

/-- If `A` is balanced in rows in block `i`, each entry of `rectRowSeq k n A i` times
`Nat.gcd (n i) (k i)` equals `{j | ⟨i, j⟩ ∈ A}.ncard`. -/
theorem IsRowBalancedInBlock.rectRowSeq_mul_gcd {m : ℕ} {k n : Fin m → ℕ}
    {A : Set (Σ i : Fin m, Fin (n i))} {i : Fin m} (hbal : IsRowBalancedInBlock k n A i)
    (t : Fin (Nat.gcd (n i) (k i))) :
    rectRowSeq k n A i t * (Nat.gcd (n i) (k i) : ℤ) =
      ({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A}.ncard : ℤ) := by
  rw [← sum_rectRowSeq k n A i, Finset.sum_congr rfl fun s _ ↦ hbal s t,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- If `B` is balanced in columns in block `i`, each entry of `rectColSeq k n B i` times
`Nat.gcd (n i) (k i)` equals `{j | ⟨i, j⟩ ∈ B}.ncard`. -/
theorem IsColBalancedInBlock.rectColSeq_mul_gcd {m : ℕ} {k n : Fin m → ℕ}
    {B : Set (Σ i : Fin m, Fin (n i))} {i : Fin m} (hbal : IsColBalancedInBlock k n B i)
    (t : Fin (Nat.gcd (n i) (k i))) :
    rectColSeq k n B i t * (Nat.gcd (n i) (k i) : ℤ) =
      ({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B}.ncard : ℤ) :=
  IsRowBalancedInBlock.rectRowSeq_mul_gcd hbal t

/-- If `A` is balanced in rows in block `i`, `Nat.gcd (n i) (k i)` divides `{j | ⟨i, j⟩ ∈ A}.ncard`.
-/
theorem IsRowBalancedInBlock.gcd_dvd_ncard {m : ℕ} {k n : Fin m → ℕ}
    {A : Set (Σ i : Fin m, Fin (n i))} {i : Fin m} (hbal : IsRowBalancedInBlock k n A i) :
    Nat.gcd (n i) (k i) ∣ {j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A}.ncard := by
  rcases Nat.eq_zero_or_pos (Nat.gcd (n i) (k i)) with hd0 | hd_pos
  · have hn0 := eq_zero_of_gcd_eq_zero hd0
    rw [hd0, show {j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A} = ∅ by
      ext j; exact False.elim (by have := j.isLt; omega), Set.ncard_empty]
  · have hmul := hbal.rectRowSeq_mul_gcd ⟨0, hd_pos⟩
    rw [rectRowSeq_apply, mul_comm, ← Nat.cast_mul] at hmul
    exact ⟨_, (Nat.cast_injective hmul).symm⟩

/-- If `B` is balanced in columns in block `i`, `Nat.gcd (n i) (k i)` divides
`{j | ⟨i, j⟩ ∈ B}.ncard`. -/
theorem IsColBalancedInBlock.gcd_dvd_ncard {m : ℕ} {k n : Fin m → ℕ}
    {B : Set (Σ i : Fin m, Fin (n i))} {i : Fin m} (hbal : IsColBalancedInBlock k n B i) :
    Nat.gcd (n i) (k i) ∣ {j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B}.ncard :=
  IsRowBalancedInBlock.gcd_dvd_ncard hbal

end Sequences

/-! ### Linear independence transfer and residue-class system helpers -/

section Helpers

/-- The cardinality of a subset `S ⊆ Σ i, Fin (n i)` is the sum of its block slice cardinalities.
-/
theorem ncard_sigma_eq_sum {m : ℕ} {n : Fin m → ℕ} (S : Set (Σ i : Fin m, Fin (n i))) :
    S.ncard = ∑ i : Fin m, {j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ S}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card S, show (Set.toFinite S).toFinset.card =
      ∑ i : Fin m, (Finset.univ.filter fun j : Fin (n i) ↦ (⟨i, j⟩ : Σ h, Fin (n h)) ∈ S).card by
    rw [← Finset.card_sigma, show (Finset.univ.sigma fun i : Fin m ↦
        Finset.univ.filter fun j : Fin (n i) ↦ (⟨i, j⟩ : Σ h, Fin (n h)) ∈ S) =
        (Set.toFinite S).toFinset by ext ⟨i, j⟩; simp]]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Set.ncard_eq_toFinset_card _]; congr 1; ext j; simp

private lemma mod_eq_of_add_mod_eq {d x y z : ℕ} (hd : 0 < d) (h : (x + y) % d = (z + y) % d) :
    x % d = z % d := by
  have hlt : ∀ a b : ℕ, a < d → b < d → (a + b) % d = if a + b < d then a + b else a + b - d :=
    fun a b ha hb ↦ by
      split_ifs with hab; · exact Nat.mod_eq_of_lt hab
      conv_lhs => rw [show a + b = (a + b - d) + d by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmod : (x % d + y % d) % d = (z % d + y % d) % d := by
    rwa [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  have hx := Nat.mod_lt x hd; have hy := Nat.mod_lt y hd; have hz := Nat.mod_lt z hd
  rw [hlt _ _ hx hy, hlt _ _ hz hy] at hmod
  generalize x % d = a at hx hmod; generalize y % d = b at hy hmod; generalize z % d = c at hz hmod
  split_ifs at hmod <;> omega

/-- When `d > 0` divides `N`, each residue class modulo `d` in `Finset.range N` has size `N / d`. -/
theorem card_range_filter_mod_eq {N d : ℕ} (hd : 0 < d) (hdvd : d ∣ N) (w : Fin d) :
    ((Finset.range N).filter fun m ↦ m % d = (w : ℕ)).card = N / d := by
  have hN : N / d * d = N := Nat.div_mul_cancel hdvd
  rw [← Fintype.card_fin (N / d), ← Finset.card_univ]
  symm; refine Finset.card_bij (fun (q : Fin (N / d)) _ ↦ (q : ℕ) * d + (w : ℕ)) ?_ ?_ ?_
  · intro q _; simp only [Finset.mem_filter, Finset.mem_range]
    have hle : ((q : ℕ) + 1) * d ≤ N := (Nat.mul_le_mul_right d q.isLt).trans_eq hN
    have hw_lt : (w : ℕ) < d := w.isLt
    exact ⟨by nlinarith, by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt]⟩
  · intro q₁ _ q₂ _ h; apply Fin.ext; have hdiv := congrArg (· / d) h
    rwa [mul_comm (q₁ : ℕ) d, mul_comm (q₂ : ℕ) d, Nat.mul_add_div hd, Nat.mul_add_div hd,
      Nat.div_eq_of_lt w.isLt, add_zero, add_zero] at hdiv
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm; rcases hm with ⟨hm1, hm2⟩
    exact ⟨⟨m / d, Nat.div_lt_of_lt_mul (by rw [mul_comm, hN]; exact hm1)⟩, Finset.mem_univ _,
      by dsimp only; rw [← hm2, mul_comm, Nat.div_add_mod]⟩

private lemma card_fin_filter_mod_eq {N d : ℕ} (hd : 0 < d) (hdvd : d ∣ N) (w : Fin d) :
    (Finset.univ.filter fun r : Fin N ↦ (r : ℕ) % d = (w : ℕ)).card = N / d := by
  rw [← card_range_filter_mod_eq hd hdvd w]
  refine Finset.card_bij (fun (r : Fin N) _ ↦ (r : ℕ)) ?_ (fun _ _ _ _ ↦ Fin.ext) ?_
  · intro r hr; rw [Finset.mem_filter] at hr ⊢; exact ⟨Finset.mem_range.mpr r.isLt, hr.2⟩
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨⟨m, hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩, rfl⟩

private lemma zoComplement_circulantBlockDiag_mulVec_raw {K : Type*} [Ring K] {m : ℕ}
    {k n : Fin m → ℕ} (x : (Σ i : Fin m, Fin (n i)) → K) (i : Fin m) (r : Fin (n i)) :
    ((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨i, r⟩ =
      (∑ p, x p) - ∑ c : Fin (n i), circulantZeros K (n i) (n i - k i) r c * x ⟨i, c⟩ := by
  simp only [mulVec, dotProduct, zoComplement_apply, sub_mul, one_mul, Finset.sum_sub_distrib]
  congr 1; rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp_rw [circulantBlockDiag_apply_eq]
  · exact fun j _ hji ↦ Finset.sum_eq_zero fun c _ ↦ by
      rw [circulantBlockDiag_apply_ne r c hji.symm, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem

/-- Matrix-vector product entry formula for `(circulantBlockDiag K k n).zoComplement` in block `i`,
row `r`: the total sum of `x` minus the cyclic window sum of length `k i` starting at `r`. -/
theorem zoComplement_circulantBlockDiag_mulVec_apply {K : Type*} [Ring K] {m : ℕ}
    {k n : Fin m → ℕ} (hkn : ∀ i, k i ≤ n i) (x : (Σ i : Fin m, Fin (n i)) → K)
    (i : Fin m) [NeZero (n i)] (r : Fin (n i)) :
    ((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨i, r⟩ =
      (∑ p, x p) - ∑ s ∈ Finset.range (k i), x ⟨i, r + (s : Fin (n i))⟩ := by
  rw [zoComplement_circulantBlockDiag_mulVec_raw]; congr 1
  simp_rw [circulantZeros_sub_apply K (hkn i)]
  let emb : ℕ → Fin (n i) := fun s ↦ r + (s : Fin (n i))
  have hinj : Set.InjOn emb (Finset.range (k i)) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    have hv := congrArg Fin.val (add_left_cancel heq)
    rwa [Fin.val_natCast, Fin.val_natCast,
      Nat.mod_eq_of_lt ((Finset.mem_range.mp hs₁).trans_le (hkn i)),
      Nat.mod_eq_of_lt ((Finset.mem_range.mp hs₂).trans_le (hkn i))] at hv
  rw [show ∑ c : Fin (n i), (if ((c - r : Fin (n i)) : ℕ) < k i then (1 : K) else 0) * x ⟨i, c⟩ =
      ∑ c ∈ (Finset.range (k i)).image emb, x ⟨i, c⟩ by
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.range (k i)).image emb))]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc; have hs_lt := Finset.mem_range.mp hs
      rw [show ((emb s - r : Fin (n i)) : ℕ) = s by
        simp only [emb, add_sub_cancel_left, Fin.val_natCast]
        exact Nat.mod_eq_of_lt (hs_lt.trans_le (hkn i)), ite_eq_left hs_lt, one_mul]
    · exact fun c _ hc ↦ by rw [ite_eq_right (fun hlt ↦ hc (Finset.mem_image.mpr
        ⟨((c - r : Fin (n i)) : ℕ), Finset.mem_range.mpr hlt, by simp [emb]⟩)), zero_mul],
    Finset.sum_image hinj]

/-- Summing `((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨i, r⟩` over rows `r` in a single
residue class modulo `Nat.gcd (n i) (k i)` depends only on `∑ p, x p` and `∑ c, x ⟨i, c⟩`. -/
theorem sum_zoComplement_circulantBlockDiag_mulVec_mod_eq {K : Type*} [Ring K] {m : ℕ}
    {k n : Fin m → ℕ} (hkn : ∀ i, k i ≤ n i) (x : (Σ i : Fin m, Fin (n i)) → K) (i : Fin m)
    (hd : 0 < Nat.gcd (n i) (k i)) (t : Fin (Nat.gcd (n i) (k i))) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (n i) ↦ (r : ℕ) % Nat.gcd (n i) (k i) = (t : ℕ)),
      ((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨i, r⟩ =
    ((n i / Nat.gcd (n i) (k i) : ℕ) : K) * (∑ p, x p) -
      ((k i / Nat.gcd (n i) (k i) : ℕ) : K) * (∑ c : Fin (n i), x ⟨i, c⟩) := by
  let d := Nat.gcd (n i) (k i)
  have hn_pos : 0 < n i := (Nat.eq_zero_or_pos (n i)).resolve_left fun hn0 ↦
    hd.ne' (by simp [hn0, Nat.le_zero.mp (hn0 ▸ hkn i)])
  have : NeZero (n i) := ⟨hn_pos.ne'⟩
  simp_rw [zoComplement_circulantBlockDiag_mulVec_raw, Finset.sum_sub_distrib, Finset.sum_const,
    card_fin_filter_mod_eq hd (Nat.gcd_dvd_left (n i) (k i)) t, nsmul_eq_mul]
  congr 1; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1; simp_rw [circulantZeros_sub_apply K (hkn i)]
  rw [Finset.sum_boole]; congr 1
  let w : Fin d := ⟨(d - (t : ℕ) + (c : ℕ) % d) % d, Nat.mod_lt _ hd⟩
  have htw_mod : ((w : ℕ) + (t : ℕ)) % d = (c : ℕ) % d := by
    change ((d - (t : ℕ) + (c : ℕ) % d) % d + (t : ℕ)) % d = (c : ℕ) % d
    rw [Nat.mod_add_mod, show d - (t : ℕ) + (c : ℕ) % d + (t : ℕ) = (c : ℕ) % d + d by
      have := t.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hd)]
  rw [← card_range_filter_mod_eq hd (Nat.gcd_dvd_right _ _) w]
  refine Finset.card_bij (fun r _ ↦ ((c - r : Fin (n i)) : ℕ)) ?_
    (fun _ _ _ _ hval ↦ sub_right_injective (Fin.ext hval)) ?_
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
    refine ⟨hr.2, (mod_eq_of_add_mod_eq hd (y := (t : ℕ)) ?_).trans (Nat.mod_eq_of_lt w.isLt)⟩
    have hv := congrArg Fin.val (sub_add_cancel c r); rw [Fin.val_add] at hv
    have h1 : (((c - r : Fin (n i)) : ℕ) + (t : ℕ)) % d = (c : ℕ) % d := by
      rw [← hr.1, Nat.add_mod_mod, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (n i) (k i)), hv]
    exact h1.trans htw_mod.symm
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
    let u : Fin (n i) := ⟨m, hm.1.trans_le (hkn i)⟩
    refine ⟨c - u, ?_, by simp [u]⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(mod_eq_of_add_mod_eq hd (y := (w : ℕ)) ?_).trans (Nat.mod_eq_of_lt t.isLt),
      by simpa [u] using hm.1⟩
    have hv := congrArg Fin.val (sub_add_cancel c u); rw [Fin.val_add] at hv
    have h1 : (((c - u : Fin (n i)) : ℕ) + (w : ℕ)) % d = (c : ℕ) % d := by
      rw [← hm.2, Nat.add_mod_mod, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (n i) (k i)), hv]
    rw [h1, add_comm (t : ℕ), htw_mod]

/-- Summing `(rectMatrix A B *ᵥ x) ⟨i, r⟩` over rows `r` in residue class `t` modulo
`Nat.gcd (n i) (k i)` equals `rectRowSeq k n A i t` times `∑ q ∈ B, x q`. -/
theorem sum_rectMatrix_mulVec_mod_eq {K : Type*} [Ring K] {m : ℕ} {k n : Fin m → ℕ}
    (A B : Set (Σ i : Fin m, Fin (n i))) (x : (Σ i : Fin m, Fin (n i)) → K)
    (i : Fin m) (t : Fin (Nat.gcd (n i) (k i))) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (n i) ↦ (r : ℕ) % Nat.gcd (n i) (k i) = (t : ℕ)),
      (rectMatrix (R := K) A B *ᵥ x) ⟨i, r⟩ =
    (rectRowSeq k n A i t : K) * (∑ q ∈ (Set.toFinite B).toFinset, x q) := by
  classical
  simp_rw [show ∀ r : Fin (n i), (rectMatrix (R := K) A B *ᵥ x) ⟨i, r⟩ =
      if (⟨i, r⟩ : Σ h, Fin (n h)) ∈ A then ∑ q ∈ (Set.toFinite B).toFinset, x q else 0 from
    fun r ↦ by by_cases hr : (⟨i, r⟩ : Σ h, Fin (n h)) ∈ A <;>
      [rw [ite_eq_left hr, rectMatrix_mulVec_apply_of_mem hr];
       rw [ite_eq_right hr, rectMatrix_mulVec_apply_of_not_mem hr]],
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1; rw [rectRowSeq_apply, Set.ncard_eq_toFinset_card _, Int.cast_natCast]
  congr 1; congr 1; ext r; simp [and_comm]

private lemma linearIndependent_rat_of_int {ι κ : Type*} [Finite ι] [Finite κ]
    {v : ι → κ → ℤ} (hli : LinearIndependent ℤ v) :
    LinearIndependent ℚ (fun a t ↦ (v a t : ℚ)) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro q hq
  let D : ℕ := ∏ b : ι, (q b).den
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun b _ ↦ (q b).pos).ne'
  let z : ι → ℤ := fun a ↦ (q a).num * ((∏ b ∈ Finset.univ.erase a, (q b).den : ℕ) : ℤ)
  have hz_cast : ∀ a : ι, (z a : ℚ) = q a * (D : ℚ) := fun a ↦ by
    have hprod := Finset.mul_prod_erase Finset.univ (fun b ↦ (q b).den) (Finset.mem_univ a)
    have hza : (z a : ℚ) = ((q a).num : ℚ) * ((∏ b ∈ Finset.univ.erase a, (q b).den : ℕ) : ℚ) := by
      dsimp only [z]; push_cast; rfl
    rw [hza, ← Rat.mul_den_eq_num (q a), mul_assoc, ← Nat.cast_mul, hprod]
  have hz_rel : ∑ a : ι, z a • v a = 0 := by
    ext t; have hqt := congrFun hq t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hqt ⊢
    refine Int.cast_eq_zero.mp (show ((∑ a : ι, z a * v a t : ℤ) : ℚ) = 0 from ?_)
    push_cast; simp_rw [hz_cast]
    rw [show ∑ a : ι, q a * (D : ℚ) * (v a t : ℚ) = (D : ℚ) * ∑ a : ι, q a * (v a t : ℚ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hqt, mul_zero]
  exact fun a ↦ (mul_eq_zero.mp (by rw [← hz_cast a, hli z hz_rel a, Int.cast_zero])).resolve_right
    hD_ne

private lemma linearIndependent_field_of_int {K ι κ : Type*} [Field K] [CharZero K]
    [Finite ι] [Finite κ] {v : ι → κ → ℤ} (hli : LinearIndependent ℤ v) :
    LinearIndependent K (fun a t ↦ (v a t : K)) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  have hQ := linearIndependent_rat_of_int hli
  let W : Matrix ι κ ℚ := Matrix.of fun a t ↦ (v a t : ℚ)
  let f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) := Matrix.vecMulLinear W
  have hf_ker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc; ext a
    exact Fintype.linearIndependent_iff.mp hQ c
      (funext fun t ↦ by simpa [f, W, vecMul, dotProduct] using congrFun hc t) a
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf_ker
  let L : Matrix κ ι ℚ := Matrix.of fun t b ↦ g (Pi.single t 1) b
  have hWL_K : W.map (Rat.castHom K) * L.map (Rat.castHom K) = 1 := by
    ext a b
    have hab : (W * L) a b = (1 : Matrix ι ι ℚ) a b := by
      rw [Matrix.mul_apply, Matrix.one_apply, show ∑ t : κ, W a t * L t b =
          (g (∑ t : κ, W a t • Pi.single t 1)) b by
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl,
        show (∑ t : κ, W a t • Pi.single t (1 : ℚ)) = f (Pi.single a 1) by
          ext t; simp [f, W, vecMul, dotProduct, Pi.single_apply],
        show g (f (Pi.single a 1)) = Pi.single a 1 from LinearMap.congr_fun hg (Pi.single a 1),
        Pi.single_apply]; simp [eq_comm]
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite (Rat.castHom K)] using
      congrArg (Rat.castHom K) hab
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hvec0 : c ᵥ* W.map (Rat.castHom K) = 0 :=
    funext fun t ↦ by simpa [W, vecMul, dotProduct] using congrFun hc t
  have hc0 : c = (c ᵥ* W.map (Rat.castHom K)) ᵥ* L.map (Rat.castHom K) := by
    rw [vecMul_vecMul, hWL_K, vecMul_one]
  rw [hvec0, zero_vecMul] at hc0; exact fun a ↦ congrFun hc0 a

/-- Peeling `ℓ` rectangles from a `p`-rectangle partition of a `{0, 1}`-matrix `M` yields
`M.rank + ℓ ≤ p` whenever the peeled kernel embeds into `ker M`. -/
theorem rank_add_le_of_peel {K α β : Type*} [Field K] [Finite α] [Fintype β] {p ℓ : ℕ}
    {M : Matrix α β K} (hM : M.IsZeroOne) {A : Fin p → Set α} {B : Fin p → Set β}
    (hP : M.IsOnesRectPartition p A B) (f : Fin ℓ ↪ Fin p)
    (hker : ∀ x : β → K, M *ᵥ x = (∑ s : Fin ℓ, rectMatrix (A (f s)) (B (f s))) *ᵥ x → M *ᵥ x = 0) :
    M.rank + ℓ ≤ p := by
  classical
  cases nonempty_fintype α
  set M' := M - ∑ s : Fin ℓ, rectMatrix (A (f s)) (B (f s))
  have hM'_rank : Module.finrank K (LinearMap.range M'.mulVecLin) ≤ M'.binaryRank :=
    (hP.sub_sum_rectMatrix_isZeroOne hM f).rank_le_binaryRank
  have hbin : M'.binaryRank + ℓ ≤ p := hP.binaryRank_sub_sum_rectMatrix_add_le f
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
  have hmono : Module.finrank K (LinearMap.ker M'.mulVecLin) ≤
      Module.finrank K (LinearMap.ker M.mulVecLin) := Submodule.finrank_mono fun x hx ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [sub_mulVec, sub_eq_zero] at hx; exact hker x hx
  change Module.finrank K (LinearMap.range M.mulVecLin) + ℓ ≤ p; omega

end Helpers

/-! ### Linear independence and block-balance lower bounds -/

section BalanceBounds

/-- If `ℓ` distinct rectangles in a `p`-rectangle partition of
`(circulantBlockDiag K k n).zoComplement` have row sequences in block `h` that are `ℤ`-linearly
independent together with the all-ones vector, then `rank + ℓ ≤ p`. -/
theorem rank_add_le_of_linearIndependent_rectRowSeq
    {K : Type*} [Field K] [CharZero K] {m p ℓ : ℕ} {k n : Fin m → ℕ} (hkn : ∀ i, k i ≤ n i)
    {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K k n).zoComplement.IsOnesRectPartition p A B) (h : Fin m)
    (f : Fin ℓ ↪ Fin p) (hli : LinearIndependent ℤ
      (Fin.cons (fun _ : Fin (Nat.gcd (n h) (k h)) ↦ (1 : ℤ))
        (fun s : Fin ℓ ↦ rectRowSeq k n (A (f s)) h))) :
    (circulantBlockDiag K k n).zoComplement.rank + ℓ ≤ p := by
  classical
  let d := Nat.gcd (n h) (k h)
  have hd_pos : 0 < d := (Nat.eq_zero_or_pos _).resolve_left fun hd0 ↦ by
    have hv0 := hli.ne_zero 0; rw [Fin.cons_zero] at hv0
    exact hv0 (funext fun t ↦ False.elim (by have := t.isLt; omega))
  refine rank_add_le_of_peel (isZeroOne_circulantBlockDiag K k n).zoComplement hP f fun x hx ↦ ?_
  rw [sum_mulVec] at hx
  let y : Fin ℓ → K := fun s ↦ ∑ q ∈ (Set.toFinite (B (f s))).toFinset, x q
  let X_tilde : K := ((n h / d : ℕ) : K) * (∑ q, x q) - ((k h / d : ℕ) : K) * ∑ c, x ⟨h, c⟩
  let v : Fin (ℓ + 1) → Fin d → ℤ := Fin.cons (fun _ ↦ 1) (fun s ↦ rectRowSeq k n (A (f s)) h)
  have hli_K := linearIndependent_field_of_int (K := K) hli
  let c_vec : Fin (ℓ + 1) → K := @Fin.cons ℓ (fun _ ↦ K) (-X_tilde) y
  have hrel : ∑ a : Fin (ℓ + 1), c_vec a • (fun t ↦ (v a t : K)) = 0 := by
    ext t; simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Fin.sum_univ_succ, c_vec, v, Fin.cons_zero, Fin.cons_succ, Int.cast_one, mul_one]
    have hlhs := sum_zoComplement_circulantBlockDiag_mulVec_mod_eq hkn x h hd_pos t
    have hpt : ∀ r : Fin (n h), ((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨h, r⟩ =
        ∑ s : Fin ℓ, (rectMatrix (A (f s)) (B (f s)) *ᵥ x) ⟨h, r⟩ :=
      fun r ↦ by simpa [Finset.sum_apply] using congrFun hx ⟨h, r⟩
    have hsum_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin (n h) ↦ (r : ℕ) % d = (t : ℕ)),
        ((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨h, r⟩ =
        ∑ s : Fin ℓ, y s * (rectRowSeq k n (A (f s)) h t : K) := by
      simp_rw [hpt]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦
        (sum_rectMatrix_mulVec_mod_eq (A (f s)) (B (f s)) x h t).trans (mul_comm _ _)
    rw [← hlhs.symm.trans hsum_eq, neg_add_cancel]
  have hy_zero : ∀ s : Fin ℓ, y s = 0 := fun s ↦ by
    simpa [c_vec] using Fintype.linearIndependent_iff.mp hli_K c_vec hrel s.succ
  rw [hx]; ext p_idx; rw [Finset.sum_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hp : p_idx ∈ A (f s)
  · rw [rectMatrix_mulVec_apply_of_mem hp]; exact hy_zero s
  · exact rectMatrix_mulVec_apply_of_not_mem hp

/-- If `ℓ` distinct rectangles in a `p`-rectangle partition of
`(circulantBlockDiag K k n).zoComplement` have column sequences in block `h` that are `ℤ`-linearly
independent together with the all-ones vector, then `rank + ℓ ≤ p`. -/
theorem rank_add_le_of_linearIndependent_rectColSeq
    {K : Type*} [Field K] [CharZero K] {m p ℓ : ℕ} {k n : Fin m → ℕ} (hkn : ∀ i, k i ≤ n i)
    {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K k n).zoComplement.IsOnesRectPartition p A B) (h : Fin m)
    (f : Fin ℓ ↪ Fin p) (hli : LinearIndependent ℤ
      (Fin.cons (fun _ : Fin (Nat.gcd (n h) (k h)) ↦ (1 : ℤ))
        (fun s : Fin ℓ ↦ rectColSeq k n (B (f s)) h))) :
    (circulantBlockDiag K k n).zoComplement.rank + ℓ ≤ p := by
  let d := Nat.gcd (n h) (k h)
  have hd_pos : 0 < d := (Nat.eq_zero_or_pos _).resolve_left fun hd0 ↦ by
    have hv0 := hli.ne_zero 0; rw [Fin.cons_zero] at hv0
    exact hv0 (funext fun t ↦ False.elim (by have := t.isLt; omega))
  have hn_pos : 0 < n h := (Nat.eq_zero_or_pos (n h)).resolve_left fun hn0 ↦
    hd_pos.ne' (by simp [d, hn0, Nat.le_zero.mp (hn0 ▸ hkn h)])
  have : NeZero (n h) := ⟨hn_pos.ne'⟩
  let e := Equiv.sigmaCongrRight fun i : Fin m ↦ Equiv.neg (Fin (n i))
  have hsym : (circulantBlockDiag K k n).zoComplementᵀ.submatrix e e =
      (circulantBlockDiag K k n).zoComplement := by
    rw [← zoComplement_transpose, ← zoComplement_submatrix,
      transpose_circulantBlockDiag_submatrix_sigmaNeg]
  have hP' := hsym ▸ hP.transpose.submatrix_equiv e e
  let φ_fn : Fin d → Fin d := fun t ↦ ⟨(d - (t : ℕ)) % d, Nat.mod_lt _ hd_pos⟩
  have hφ_inv : Function.Involutive φ_fn := fun t ↦ by
    apply Fin.ext; change (d - (d - (t : ℕ)) % d) % d = (t : ℕ)
    rcases Nat.eq_zero_or_pos (t : ℕ) with ht0 | ht_pos; · simp [ht0]
    have hlt := t.isLt
    rw [Nat.mod_eq_of_lt (by omega : d - (t : ℕ) < d), show d - (d - (t : ℕ)) = (t : ℕ) by omega,
      Nat.mod_eq_of_lt hlt]
  let φ : Fin d ≃ Fin d := ⟨φ_fn, φ_fn, hφ_inv, hφ_inv⟩
  have hneg_mod : ∀ (j : Fin (n h)) (t : Fin d),
      (j : ℕ) % d = (t : ℕ) → ((-j : Fin (n h)) : ℕ) % d = (φ t : ℕ) := fun j t hj_mod ↦ by
    refine (mod_eq_of_add_mod_eq hd_pos (y := (t : ℕ)) (z := (φ t : ℕ)) ?_).trans
      (Nat.mod_eq_of_lt (φ t).isLt)
    have hv := congrArg Fin.val (neg_add_cancel j); rw [Fin.val_add, Fin.val_zero] at hv
    have h1 : (((-j : Fin (n h)) : ℕ) + (t : ℕ)) % d = 0 := by
      rw [← hj_mod, Nat.add_mod_mod, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (n h) (k h)), hv,
        Nat.zero_mod]
    have h2 : ((φ t : ℕ) + (t : ℕ)) % d = 0 := by
      change ((d - (t : ℕ)) % d + (t : ℕ)) % d = 0
      rw [Nat.mod_add_mod, Nat.sub_add_cancel t.isLt.le, Nat.mod_self]
    exact h1.trans h2.symm
  have hseq : ∀ l : Fin p,
      rectRowSeq k n (e ⁻¹' B l) h = fun t ↦ rectColSeq k n (B l) h (φ t) := fun l ↦ by
    ext t; rw [rectRowSeq_apply, rectColSeq_apply]; congr 1
    rw [show {j : Fin (n h) | (⟨h, j⟩ : Σ i, Fin (n i)) ∈ e ⁻¹' B l ∧ (j : ℕ) % d = (t : ℕ)} =
        (Equiv.neg (Fin (n h))) ''
          {j : Fin (n h) | (⟨h, j⟩ : Σ i, Fin (n i)) ∈ B l ∧ (j : ℕ) % d = (φ t : ℕ)} by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_preimage, e, Equiv.sigmaCongrRight_apply,
        Equiv.neg_apply, Set.mem_image]
      refine ⟨fun ⟨hjB, hj_mod⟩ ↦ ⟨-j, ⟨hjB, hneg_mod j t hj_mod⟩, neg_neg j⟩, ?_⟩
      rintro ⟨j', ⟨hj'B, hj'_mod⟩, rfl⟩; refine ⟨by simpa using hj'B, ?_⟩
      have h1 := hneg_mod j' (φ t) hj'_mod; rwa [show φ (φ t) = t from hφ_inv t] at h1,
      Set.ncard_image_of_injective _ (Equiv.neg (Fin (n h))).injective]
  refine rank_add_le_of_linearIndependent_rectRowSeq hkn hP' h f ?_
  let L_equiv : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ φ
  rw [show Fin.cons (fun _ : Fin d ↦ (1 : ℤ)) (fun s : Fin ℓ ↦ rectRowSeq k n (e ⁻¹' B (f s)) h) =
      L_equiv ∘ Fin.cons (fun _ ↦ 1) (fun s : Fin ℓ ↦ rectColSeq k n (B (f s)) h) by
    ext a t; refine Fin.cases rfl (fun s ↦ ?_) a
    simp only [Fin.cons_succ, Function.comp_apply, L_equiv, LinearEquiv.funCongrLeft_apply]
    exact congrFun (hseq (f s)) t]
  exact hli.map' L_equiv.toLinearMap L_equiv.ker

private lemma linearIndependent_cons_of_ne {d : ℕ} {w : Fin 1 → Fin d → ℤ} {t₁ t₂ : Fin d}
    (hne : w 0 t₁ ≠ w 0 t₂) : LinearIndependent ℤ (Fin.cons (fun _ : Fin d ↦ (1 : ℤ)) w) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have ht₁ := congrFun hc t₁; have ht₂ := congrFun hc t₂
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Pi.add_apply, Pi.smul_apply,
    Fin.cons_zero, Fin.cons_succ, smul_eq_mul, mul_one, Pi.zero_apply, add_zero] at ht₁ ht₂
  change c 0 + c 1 * w 0 t₁ = 0 at ht₁; change c 0 + c 1 * w 0 t₂ = 0 at ht₂
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by linarith : c 1 * (w 0 t₁ - w 0 t₂) = 0)).resolve_right (sub_ne_zero.mpr hne)
  have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at ht₁; exact ht₁
  intro a; fin_cases a <;> assumption

/-- If a `p`-rectangle partition of `(circulantBlockDiag K k n).zoComplement` contains a rectangle
that is not balanced in rows in some block `h`, then `rank + 1 ≤ p`. -/
theorem rank_add_one_le_of_not_isRowBalancedInBlock
    {K : Type*} [Field K] [CharZero K] {m p : ℕ} {k n : Fin m → ℕ} (hkn : ∀ i, k i ≤ n i)
    {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K k n).zoComplement.IsOnesRectPartition p A B)
    {l : Fin p} {h : Fin m} (hnb : ¬ IsRowBalancedInBlock k n (A l) h) :
    (circulantBlockDiag K k n).zoComplement.rank + 1 ≤ p := by
  rw [isRowBalancedInBlock_iff] at hnb; push Not at hnb; obtain ⟨t₁, t₂, hne⟩ := hnb
  let emb : Fin 1 ↪ Fin p := ⟨fun _ ↦ l, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  exact rank_add_le_of_linearIndependent_rectRowSeq hkn hP h emb
    (linearIndependent_cons_of_ne (w := fun s ↦ rectRowSeq k n (A (emb s)) h) hne)

/-- If a `p`-rectangle partition of `(circulantBlockDiag K k n).zoComplement` contains a rectangle
that is not balanced in columns in some block `h`, then `rank + 1 ≤ p`. -/
theorem rank_add_one_le_of_not_isColBalancedInBlock
    {K : Type*} [Field K] [CharZero K] {m p : ℕ} {k n : Fin m → ℕ} (hkn : ∀ i, k i ≤ n i)
    {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K k n).zoComplement.IsOnesRectPartition p A B)
    {l : Fin p} {h : Fin m} (hnb : ¬ IsColBalancedInBlock k n (B l) h) :
    (circulantBlockDiag K k n).zoComplement.rank + 1 ≤ p := by
  rw [isColBalancedInBlock_iff] at hnb; push Not at hnb; obtain ⟨t₁, t₂, hne⟩ := hnb
  let emb : Fin 1 ↪ Fin p := ⟨fun _ ↦ l, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  exact rank_add_le_of_linearIndependent_rectColSeq hkn hP h emb
    (linearIndependent_cons_of_ne (w := fun s ↦ rectColSeq k n (B (emb s)) h) hne)

/-- If a `p`-rectangle partition of `(circulantBlockDiag K k n).zoComplement` contains a rectangle
that fails to be balanced in rows or fails to be balanced in columns in some block `h`, then
`rank + 1 ≤ p`. -/
theorem rank_add_one_le_of_not_balancedInBlock
    {K : Type*} [Field K] [CharZero K] {m p : ℕ} {k n : Fin m → ℕ} (hkn : ∀ i, k i ≤ n i)
    {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K k n).zoComplement.IsOnesRectPartition p A B)
    {l : Fin p} {h : Fin m}
    (hnb : ¬ IsRowBalancedInBlock k n (A l) h ∨ ¬ IsColBalancedInBlock k n (B l) h) :
    (circulantBlockDiag K k n).zoComplement.rank + 1 ≤ p :=
  hnb.elim (rank_add_one_le_of_not_isRowBalancedInBlock hkn hP)
    (rank_add_one_le_of_not_isColBalancedInBlock hkn hP)

end BalanceBounds

end Papers.arxiv_2204_08942
