module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus P. Albion, "Universal characters
   twisted by roots of unity", arXiv:2212.07343, https://arxiv.org/abs/2212.07343, DOI:
   https://doi.org/10.5802/alco.320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07343.CoreLemmas

import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Block Permutations and Paired-Runner $2n \times 2n$ Minor Reduction for `arXiv:2212.07343v3`

This module formalizes the block-permutation machinery, determinant vanishing criterion, and
$2n \times 2n$ paired-runner minor evaluation used in the proofs of Theorems 3.2 and 3.4 of
Seamus P. Albion, *Universal characters twisted by roots of unity*, `arXiv:2212.07343v3`
(Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_07343.det_eq_zero_of_support_card_lt`,
  `Papers.arxiv_2212_07343.det_eq_zero_of_block_card_ne`: determinant vanishing from block
  support cardinality imbalance.
- `Papers.arxiv_2212_07343.det_eq_sign_mul_submatrix`: determinant sign formula under row and
  column permutations.
- `Papers.arxiv_2212_07343.blockSigmaEquiv`,
  `Papers.arxiv_2212_07343.blockPerm`,
  `Papers.arxiv_2212_07343.sign_blockPerm`: block-reordering permutations and their exact sign.
- `Papers.arxiv_2212_07343.pairedRunnerBlockMatrix`,
  `Papers.arxiv_2212_07343.pairedBlock_entry_fin`,
  `Papers.arxiv_2212_07343.pairedRunnerBlock_det_eq`: $2n \times 2n$ paired-runner minor
  reduction to `univRationalTuple` for arbitrary sign parameter $s \in \{\pm 1\}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.07343v3`)

- Section 5.3 (`main.tex:1322–1380`) and Section 5.5 (`main.tex:1493–1508`): block-diagonalization
  and paired-runner $2n \times 2n$ determinant evaluation.
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open TauCeti TauCeti.SymmetricFunction

/-! ### 1. Matrix Support Vanishing and Block-Reordering Permutations -/

section BlockInfrastructure

/-- If `B : Matrix (Fin N) (Fin N) α` vanishes on `S × Tᶜ` and `T.card < S.card`, then
`B.det = 0`. -/
theorem det_eq_zero_of_support_card_lt {α : Type*} [CommRing α] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) α) (S T : Finset (Fin N))
    (hcard : T.card < S.card) (hzero : ∀ i ∈ S, ∀ j ∉ T, B i j = 0) : B.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ i ∈ S, σ.symm i ∉ T := by
    by_contra! hall
    exact hcard.not_ge (Finset.card_le_card_of_injOn σ.symm (fun i hi ↦ hall i hi)
      fun _ _ _ _ h ↦ σ.symm.injective h)
  obtain ⟨i, hiS, hjT⟩ := hex
  rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)), smul_zero]
  rw [Equiv.apply_symm_apply]; exact hzero i hiS (σ.symm i) hjT

/-- If `B : Matrix (Fin N) (Fin N) α` vanishes whenever `¬ (i ∈ S ↔ j ∈ T)` and
`S.card ≠ T.card`, then `B.det = 0`. -/
theorem det_eq_zero_of_block_card_ne {α : Type*} [CommRing α] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) α) (S T : Finset (Fin N))
    (hne : S.card ≠ T.card) (hzero : ∀ i j : Fin N, ¬ (i ∈ S ↔ j ∈ T) → B i j = 0) :
    B.det = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hSc : Sᶜ.card = N - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hTc : Tᶜ.card = N - T.card := by rw [Finset.card_compl, Fintype.card_fin]
    have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
    have := (Finset.card_le_univ T).trans_eq (Fintype.card_fin N)
    exact det_eq_zero_of_support_card_lt B Sᶜ Tᶜ (by omega) fun i hi j hj ↦
      hzero i j (by simp only [Finset.mem_compl] at hi hj; simp [hi, not_not.mp hj])
  · exact det_eq_zero_of_support_card_lt B S T hgt fun i hi j hj ↦ hzero i j (by simp [hi, hj])

/-- Equivalence between `(r : Fin t) × Fin (sz r)` and `Fin N` given `∑ r : Fin t, sz r = N`. -/
def blockSigmaEquiv {t N : ℕ} (sz : Fin t → ℕ) (hsum : ∑ r : Fin t, sz r = N) :
    (r : Fin t) × Fin (sz r) ≃ Fin N :=
  finSigmaFinEquiv.trans (finCongr hsum)

theorem blockSigmaEquiv_val_eq {t N : ℕ} (sz : Fin t → ℕ) (hsum : ∑ r : Fin t, sz r = N)
    (r : Fin t) (k : Fin (sz r)) :
    (blockSigmaEquiv sz hsum ⟨r, k⟩ : ℕ) =
      (∑ i : Fin r.1, sz (Fin.castLE r.2.le i)) + k.1 := by
  simp [blockSigmaEquiv, finSigmaFinEquiv_apply]

theorem blockSigmaEquiv_nat_val {t N : ℕ} (sz : ℕ → ℕ) (hsum : ∑ r : Fin t, sz r.1 = N)
    (r : Fin t) (k : Fin (sz r.1)) :
    (blockSigmaEquiv (fun s : Fin t ↦ sz s.1) hsum ⟨r, k⟩ : ℕ) =
      (∑ s ∈ Finset.range r.1, sz s) + k.1 := by
  rw [blockSigmaEquiv_val_eq]; congr 1
  simp only [Fin.val_castLE]; exact Fin.sum_univ_eq_sum_range sz r.1

theorem blockSigmaEquiv_val_range {t N : ℕ} (sz : Fin t → ℕ) (hsum : ∑ r : Fin t, sz r = N)
    (r : Fin t) (k : Fin (sz r)) :
    (blockSigmaEquiv sz hsum ⟨r, k⟩ : ℕ) =
      (∑ s ∈ Finset.range r.1, if hs : s < t then sz ⟨s, hs⟩ else 0) + k.1 := by
  rw [blockSigmaEquiv_val_eq]; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun s ↦ if hs : s < t then sz ⟨s, hs⟩ else 0) r.1]
  exact Fintype.sum_congr _ _ fun i ↦ by
    rw [dite_eq_left (i.2.trans r.2)]; rfl

theorem blockSigmaEquiv_lt_iff {t N : ℕ} (sz : Fin t → ℕ) (hsum : ∑ r : Fin t, sz r = N)
    (p₁ p₂ : (r : Fin t) × Fin (sz r)) :
    blockSigmaEquiv sz hsum p₁ < blockSigmaEquiv sz hsum p₂ ↔
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ (p₁.2 : ℕ) < (p₂.2 : ℕ)) := by
  rcases p₁ with ⟨r₁, k₁⟩; rcases p₂ with ⟨r₂, k₂⟩
  change (blockSigmaEquiv sz hsum ⟨r₁, k₁⟩ : ℕ) < (blockSigmaEquiv sz hsum ⟨r₂, k₂⟩ : ℕ) ↔ _
  rw [blockSigmaEquiv_val_range, blockSigmaEquiv_val_range]
  let f : ℕ → ℕ := fun s ↦ if hs : s < t then sz ⟨s, hs⟩ else 0
  change (∑ s ∈ Finset.range r₁.1, f s) + k₁.1 < (∑ s ∈ Finset.range r₂.1, f s) + k₂.1 ↔ _
  have hle_sum {a b : Fin t} (hab : a < b) :
      (∑ s ∈ Finset.range a.1, f s) + sz a ≤ ∑ s ∈ Finset.range b.1, f s := by
    have ha1 : f a.1 = sz a := dite_eq_left a.2
    rw [← ha1, ← Finset.sum_range_succ f a.1]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have := hle_sum hlt; have := k₁.2; exact iff_of_true (by omega) (Or.inl hlt)
  · simp
  · have := hle_sum hgt; have := k₂.2
    exact iff_of_false (by omega) fun h ↦ by
      rcases h with h | ⟨h, _⟩
      · exact absurd h (not_lt.mpr hgt.le)
      · exact absurd h (Fin.ne_of_gt hgt)

private lemma fin_heq_of_val_eq {a b : ℕ} {x : Fin a} {y : Fin b}
    (h : a = b) (hv : (x : ℕ) = (y : ℕ)) : x ≍ y := by
  subst h; exact heq_of_eq (Fin.ext hv)

private def sigmaBlockPermEquiv {t : ℕ} (π : Equiv.Perm (Fin t)) (sz : Fin t → ℕ) :
    (a : Fin t) × Fin (sz (π a)) ≃ (r : Fin t) × Fin (sz r) where
  toFun p := ⟨π p.1, p.2⟩
  invFun q := ⟨π.symm q.1, q.2.cast (congrArg sz (π.apply_symm_apply q.1).symm)⟩
  left_inv := fun ⟨a, k⟩ ↦ Sigma.ext (π.symm_apply_apply a)
    (fin_heq_of_val_eq (by dsimp only; rw [π.symm_apply_apply]) rfl)
  right_inv := fun ⟨r, k⟩ ↦ Sigma.ext (π.apply_symm_apply r)
    (fin_heq_of_val_eq (by dsimp only; rw [π.apply_symm_apply]) rfl)

/-- Block-reordering permutation on `Fin N`: rearranges contiguous blocks of sizes
`sz 0, ..., sz (t - 1)` into order `sz (π 0), ..., sz (π (t - 1))`, preserving internal order. -/
def blockPerm {t N : ℕ} (π : Equiv.Perm (Fin t)) (sz : Fin t → ℕ)
    (hsum : ∑ r : Fin t, sz r = N) : Equiv.Perm (Fin N) :=
  (blockSigmaEquiv sz hsum).symm.trans
    ((sigmaBlockPermEquiv π sz).symm.trans
      (blockSigmaEquiv (sz ∘ π) ((Equiv.sum_comp π sz).trans hsum)))

theorem blockPerm_apply_blockSigmaEquiv {t N : ℕ} (π : Equiv.Perm (Fin t)) (sz : Fin t → ℕ)
    (hsum : ∑ r : Fin t, sz r = N) (r : Fin t) (k : Fin (sz r)) :
    blockPerm π sz hsum (blockSigmaEquiv sz hsum ⟨r, k⟩) =
      blockSigmaEquiv (sz ∘ π) ((Equiv.sum_comp π sz).trans hsum)
        ⟨π.symm r, k.cast (congrArg sz (π.apply_symm_apply r).symm)⟩ := by
  simp [blockPerm, sigmaBlockPermEquiv]

theorem blockPerm_symm_apply_blockSigmaEquiv {t N : ℕ} (π : Equiv.Perm (Fin t))
    (sz : Fin t → ℕ) (hsum : ∑ r : Fin t, sz r = N) (a : Fin t) (k : Fin (sz (π a))) :
    (blockPerm π sz hsum).symm
        (blockSigmaEquiv (sz ∘ π) ((Equiv.sum_comp π sz).trans hsum) ⟨a, k⟩) =
      blockSigmaEquiv sz hsum ⟨π a, k⟩ := by
  rw [Equiv.symm_apply_eq, blockPerm_apply_blockSigmaEquiv]
  exact congrArg (blockSigmaEquiv (sz ∘ π) ((Equiv.sum_comp π sz).trans hsum))
    (Sigma.ext (π.symm_apply_apply a).symm
      (fin_heq_of_val_eq (by dsimp only; rw [π.symm_apply_apply]) rfl))

/-- Exact sign of `blockPerm π sz hsum` as `(-1)` raised to the sum of `sz r₁ * sz r₂` over all
inverted block pairs `r₁ < r₂` with `π.symm r₂ < π.symm r₁`. -/
theorem sign_blockPerm {t N : ℕ} (π : Equiv.Perm (Fin t)) (sz : Fin t → ℕ)
    (hsum : ∑ r : Fin t, sz r = N) :
    Equiv.Perm.sign (blockPerm π sz hsum) =
      (-1 : ℤˣ) ^ (∑ r₁ : Fin t, ∑ r₂ : Fin t,
        if r₁ < r₂ ∧ π.symm r₂ < π.symm r₁ then sz r₁ * sz r₂ else 0) := by
  classical
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, Finset.inversions_univ]
  set e₀ := blockSigmaEquiv sz hsum
  set P := blockPerm π sz hsum
  let S : Finset (Fin t × Fin t) :=
    Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2 ∧ π.symm q.2 < π.symm q.1
  have hbij :
      (S.sigma fun q ↦ (Finset.univ : Finset (Fin (sz q.1) × Fin (sz q.2)))).card =
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ P p.2 < P p.1).card := by
    refine Finset.card_bij (fun q _ ↦ (e₀ ⟨q.1.1, q.2.1⟩, e₀ ⟨q.1.2, q.2.2⟩))
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, S] at hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (blockSigmaEquiv_lt_iff sz hsum _ _).mpr
          (Or.inl (show (⟨q.1.1, q.2.1⟩ : (r : Fin t) × Fin (sz r)).1 < q.1.2 from hq.1.1)), ?_⟩
      rw [blockPerm_apply_blockSigmaEquiv, blockPerm_apply_blockSigmaEquiv,
        blockSigmaEquiv_lt_iff]
      exact Or.inl hq.1.2
    · rcases q₁ with ⟨⟨a₁, b₁⟩, c₁, d₁⟩; rcases q₂ with ⟨⟨a₂, b₂⟩, c₂, d₂⟩
      have h1 := e₀.injective (Prod.ext_iff.mp h).1
      have h2 := e₀.injective (Prod.ext_iff.mp h).2
      have ha : a₁ = a₂ := congrArg Sigma.fst h1
      have hb : b₁ = b₂ := congrArg Sigma.fst h2
      subst ha; subst hb
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases h1p : e₀.symm p.1 with ⟨r₁, k₁⟩; rcases h2p : e₀.symm p.2 with ⟨r₂, k₂⟩
      have h1 : e₀ ⟨r₁, k₁⟩ < e₀ ⟨r₂, k₂⟩ := by
        simpa only [← h1p, ← h2p, Equiv.apply_symm_apply] using hp.1
      have h2 : P (e₀ ⟨r₂, k₂⟩) < P (e₀ ⟨r₁, k₁⟩) := by
        simpa only [← h1p, ← h2p, Equiv.apply_symm_apply] using hp.2
      rw [blockSigmaEquiv_lt_iff] at h1
      rw [blockPerm_apply_blockSigmaEquiv, blockPerm_apply_blockSigmaEquiv,
        blockSigmaEquiv_lt_iff] at h2
      have hcond : r₁ < r₂ ∧ π.symm r₂ < π.symm r₁ := by
        rcases h1 with hr | ⟨rfl, hk⟩
        · rcases h2 with h2' | ⟨h2', _⟩
          · exact ⟨hr, h2'⟩
          · exact absurd (π.symm.injective h2') hr.ne'
        · rcases h2 with h2' | ⟨_, hk'⟩
          · exact absurd h2' (lt_irrefl _)
          · exact absurd (hk.trans hk') (lt_irrefl _)
      refine ⟨⟨(r₁, r₂), (k₁, k₂)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩, Finset.mem_univ _⟩,
        Prod.ext (by rw [← h1p, e₀.apply_symm_apply]) (by rw [← h2p, e₀.apply_symm_apply])⟩
  rw [← hbij, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, S]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Determinant relation under independent row and column permutations `σ` and `τ`. -/
theorem det_eq_sign_mul_submatrix {α : Type*} [CommRing α] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) α) (σ τ : Equiv.Perm (Fin N)) :
    M.det =
      (((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) : α) * (M.submatrix σ τ).det := by
  have hperm : (M.submatrix σ τ).det =
      (((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) : α) * M.det := by
    change ((M.submatrix σ id).submatrix id τ).det = _
    rw [Matrix.det_permute', Matrix.det_permute, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      mul_comm (Equiv.Perm.sign τ)]
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : α) * ((u : ℤ) : α) = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have hmul := congrArg ((((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) : α) * ·) hperm
  rw [← mul_assoc, hsq, one_mul] at hmul
  exact hmul.symm

end BlockInfrastructure

/-! ### 2. Shared Sign, Parity, and `finSumFinEquiv` Helper Lemmas -/

section ParityHelpers

private lemma units_int_sq (s : ℤˣ) : (s : ℤ) * (s : ℤ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private lemma units_symm_sq {R : Type*} [CommRing R] (u : ℤˣ) :
    ((u : ℤ) : SymmetricFunction R) * ((u : ℤ) : SymmetricFunction R) = 1 := by
  rw [← Int.cast_mul, units_int_sq u, Int.cast_one]

theorem neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have h1 : (-1 : ℤˣ) ^ (a + b) = 1 := by rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [pow_add] at h1
  have hmul := congrArg (· * (-1 : ℤˣ) ^ b) h1
  rwa [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at hmul

theorem prod_units_neg_one_pow {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, ((((-1 : ℤˣ) ^ f i : ℤˣ) : ℤ) : SymmetricFunction R)) =
      ((((-1 : ℤˣ) ^ ∑ i ∈ s, f i : ℤˣ) : ℤ) : SymmetricFunction R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Int.cast_mul, ← Units.val_mul,
      ← pow_add]

theorem two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring

theorem choose_two_add_eq (n d : ℕ) :
    (n + d).choose 2 = n.choose 2 + d.choose 2 + n * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_one_right, ih,
      Nat.choose_succ_succ' d 1, Nat.choose_one_right]
    ring

theorem add_add_natAbs_sub_even (m n : ℕ) : Even (m + n + ((m : ℤ) - n).natAbs) := by
  rcases le_or_gt n m with h | h <;> [exact ⟨m, by omega⟩; exact ⟨n, by omega⟩]

private lemma finSumFinEquiv_symm_cast_inl {a b c : ℕ} (h : a + b = c) (x : Fin c)
    (hx : (x : ℕ) < a) :
    finSumFinEquiv.symm (finCongr h.symm x) = Sum.inl ⟨x.1, hx⟩ := by
  apply finSumFinEquiv.injective; apply Fin.ext; simp [finSumFinEquiv_apply_left]

private lemma finSumFinEquiv_symm_cast_inr {a b c : ℕ} (h : a + b = c) (x : Fin c)
    (hx : a ≤ (x : ℕ)) :
    finSumFinEquiv.symm (finCongr h.symm x) = Sum.inr ⟨x.1 - a, by omega⟩ := by
  apply finSumFinEquiv.injective; apply Fin.ext; simp [finSumFinEquiv_apply_right]; omega

private lemma finSumFinEquiv_symm_inl_of_lt {a b : ℕ} (y : Fin (a + b)) (hy : (y : ℕ) < a) :
    finSumFinEquiv.symm y = Sum.inl ⟨y.1, hy⟩ := by
  apply finSumFinEquiv.injective; apply Fin.ext; simp [finSumFinEquiv_apply_left]

private lemma finSumFinEquiv_symm_inr_of_le {a b : ℕ} (y : Fin (a + b)) (hy : a ≤ (y : ℕ)) :
    finSumFinEquiv.symm y = Sum.inr ⟨y.1 - a, by omega⟩ := by
  apply finSumFinEquiv.injective; apply Fin.ext; simp [finSumFinEquiv_apply_right]; omega

end ParityHelpers

/-! ### 3. Paired-Runner $2n \times 2n$ Minor Evaluation -/

/-- Paired-runner $2n \times 2n$ block matrix over `SymmetricFunction R` parameterized by
`s : ℤˣ` (`s = -1` for orthogonal/symplectic cases, `s = 1` for odd-orthogonal case). -/
noncomputable def pairedRunnerBlockMatrix (R : Type*) [CommRing R] {m_a m_b : ℕ}
    (n : ℕ) (s : ℤˣ) (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) :
    Matrix (Fin m_a ⊕ Fin m_b) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
  Matrix.fromBlocks
    (Matrix.of fun k ℓ ↦ hsymmZ R (α k - k + ℓ + m_a - n))
    (Matrix.of fun k ℓ ↦ (s : ℤ) • hsymmZ R (α k - k - ℓ + m_a - n - 1))
    (Matrix.of fun k ℓ ↦ (s : ℤ) • hsymmZ R (β k - k - ℓ + m_b - n - 1))
    (Matrix.of fun k ℓ ↦ hsymmZ R (β k - k + ℓ + m_b - n))

section PairedRunnerMinor
variable {R : Type*} [CommRing R]

@[simp] theorem pairedRunnerBlockMatrix_inl_inl {m_a m_b : ℕ} (n : ℕ) (s : ℤˣ)
    (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) (k : Fin m_a) (ℓ : Fin n) :
    pairedRunnerBlockMatrix R n s α β (Sum.inl k) (Sum.inl ℓ) =
      hsymmZ R (α k - k + ℓ + m_a - n) := (rfl)

@[simp] theorem pairedRunnerBlockMatrix_inl_inr {m_a m_b : ℕ} (n : ℕ) (s : ℤˣ)
    (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) (k : Fin m_a) (ℓ : Fin n) :
    pairedRunnerBlockMatrix R n s α β (Sum.inl k) (Sum.inr ℓ) =
      (s : ℤ) • hsymmZ R (α k - k - ℓ + m_a - n - 1) := (rfl)

@[simp] theorem pairedRunnerBlockMatrix_inr_inl {m_a m_b : ℕ} (n : ℕ) (s : ℤˣ)
    (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) (k : Fin m_b) (ℓ : Fin n) :
    pairedRunnerBlockMatrix R n s α β (Sum.inr k) (Sum.inl ℓ) =
      (s : ℤ) • hsymmZ R (β k - k - ℓ + m_b - n - 1) := (rfl)

@[simp] theorem pairedRunnerBlockMatrix_inr_inr {m_a m_b : ℕ} (n : ℕ) (s : ℤˣ)
    (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) (k : Fin m_b) (ℓ : Fin n) :
    pairedRunnerBlockMatrix R n s α β (Sum.inr k) (Sum.inr ℓ) =
      hsymmZ R (β k - k + ℓ + m_b - n) := (rfl)

/-- Explicit `(x, y)` entry formula for the flattened `Fin (n + n) × Fin (n + n)` matrix of
`pairedRunnerBlockMatrix`. -/
theorem pairedBlock_entry_fin {m_a m_b n : ℕ} (hsum : m_a + m_b = n + n) (s : ℤˣ)
    (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) (x y : Fin (n + n)) :
    (((pairedRunnerBlockMatrix R n s α β).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id) x y =
      if hx : (x : ℕ) < m_a then
        if (y : ℕ) < n then
          hsymmZ R (α ⟨x.1, hx⟩ - x.1 + y.1 + m_a - n)
        else
          (s : ℤ) • hsymmZ R (α ⟨x.1, hx⟩ - x.1 - ((y.1 - n : ℕ) : ℤ) + m_a - n - 1)
      else
        if (y : ℕ) < n then
          (s : ℤ) • hsymmZ R (β ⟨x.1 - m_a, by omega⟩ - ((x.1 - m_a : ℕ) : ℤ) - y.1 + m_b - n - 1)
        else
          hsymmZ R (β ⟨x.1 - m_a, by omega⟩ - ((x.1 - m_a : ℕ) : ℤ) + ((y.1 - n : ℕ) : ℤ) +
            m_b - n) := by
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq]
  by_cases hx : (x : ℕ) < m_a <;> by_cases hy : (y : ℕ) < n
  · rw [dite_eq_left hx, ite_eq_left hy,
      finSumFinEquiv_symm_cast_inl hsum x hx, finSumFinEquiv_symm_inl_of_lt y hy]; rfl
  · have hy' : n ≤ (y : ℕ) := Nat.not_lt.mp hy
    rw [dite_eq_left hx, ite_eq_right hy,
      finSumFinEquiv_symm_cast_inl hsum x hx, finSumFinEquiv_symm_inr_of_le y hy']; rfl
  · have hx' : m_a ≤ (x : ℕ) := Nat.not_lt.mp hx
    rw [dite_eq_right hx, ite_eq_left hy,
      finSumFinEquiv_symm_cast_inr hsum x hx', finSumFinEquiv_symm_inl_of_lt y hy]; rfl
  · have hx' : m_a ≤ (x : ℕ) := Nat.not_lt.mp hx
    have hy' : n ≤ (y : ℕ) := Nat.not_lt.mp hy
    rw [dite_eq_right hx, ite_eq_right hy,
      finSumFinEquiv_symm_cast_inr hsum x hx', finSumFinEquiv_symm_inr_of_le y hy']; rfl

private lemma pairedRunnerBlock_det_eq_of_one {m_a m_b n : ℕ} (hsum : m_a + m_b = n + n)
    (s : ℤˣ) (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) :
    (((pairedRunnerBlockMatrix R n s α β).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id).det =
      ((s ^ (m_a + n) : ℤˣ) : ℤ) •
        (((pairedRunnerBlockMatrix R n 1 α β).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id).det := by
  let eRow : Fin (n + n) ≃ Fin m_a ⊕ Fin m_b := (finCongr hsum.symm).trans finSumFinEquiv.symm
  let eCol : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let dR : Fin (n + n) → SymmetricFunction R := fun i ↦
    match eRow i with | Sum.inl _ => ((s : ℤ) : SymmetricFunction R) | Sum.inr _ => 1
  let dC : Fin (n + n) → SymmetricFunction R := fun j ↦
    match eCol j with | Sum.inl _ => ((s : ℤ) : SymmetricFunction R) | Sum.inr _ => 1
  let M_s := ((pairedRunnerBlockMatrix R n s α β).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id
  let M_1 := ((pairedRunnerBlockMatrix R n 1 α β).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id
  have hmat : M_1 = Matrix.diagonal dR * M_s * Matrix.diagonal dC := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (pairedRunnerBlockMatrix R n 1 α β) (eRow i) (eCol j) =
      dR i * (pairedRunnerBlockMatrix R n s α β) (eRow i) (eCol j) * dC j
    rcases hri : eRow i with k | k <;> rcases hcj : eCol j with ℓ | ℓ <;>
      simp only [dR, dC, hri, hcj, pairedRunnerBlockMatrix_inl_inl, pairedRunnerBlockMatrix_inl_inr,
        pairedRunnerBlockMatrix_inr_inl, pairedRunnerBlockMatrix_inr_inr, Units.val_one,
        Int.cast_one, zsmul_eq_mul, one_mul, mul_one]
    · rw [mul_right_comm, units_symm_sq s, one_mul]
    · rw [← mul_assoc, units_symm_sq s, one_mul]
    · rw [mul_right_comm, units_symm_sq s, one_mul]
  have hdR : (Matrix.diagonal dR).det = ((s ^ m_a : ℤˣ) : ℤ) := by
    rw [Matrix.det_diagonal, ← eRow.symm.prod_comp dR]
    simp [dR, Fintype.prod_sum_type, Finset.prod_const, Fintype.card_fin]
  have hdC : (Matrix.diagonal dC).det = ((s ^ n : ℤˣ) : ℤ) := by
    rw [Matrix.det_diagonal, ← eCol.symm.prod_comp dC]
    simp [dC, Fintype.prod_sum_type, Finset.prod_const, Fintype.card_fin]
  have hdet1 : M_1.det = (((s ^ (m_a + n) : ℤˣ) : ℤ) : SymmetricFunction R) * M_s.det := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, hdR, hdC, mul_right_comm, ← Int.cast_mul,
      ← Units.val_mul, pow_add]
  have hmul := congrArg ((((s ^ (m_a + n) : ℤˣ) : ℤ) : SymmetricFunction R) * ·) hdet1
  rw [← mul_assoc, units_symm_sq, one_mul] at hmul
  rw [zsmul_eq_mul, ← hmul]

private def pairedColEquiv {m_a m_b n : ℕ} (hsum : m_a + m_b = n + n) (hle : n ≤ m_a) :
    Fin m_a ⊕ Fin m_b ≃ Fin n ⊕ Fin n where
  toFun
    | Sum.inl j =>
      let d := m_a - n
      if hj : j.1 < d then Sum.inr ⟨d - 1 - j.1, by omega⟩ else Sum.inl ⟨j.1 - d, by omega⟩
    | Sum.inr j => Sum.inr ⟨(m_a - n) + j.1, by omega⟩
  invFun
    | Sum.inl j => Sum.inl ⟨(m_a - n) + j.1, by omega⟩
    | Sum.inr j =>
      let d := m_a - n
      if hj : j.1 < d then Sum.inl ⟨d - 1 - j.1, by omega⟩ else Sum.inr ⟨j.1 - d, by omega⟩
  left_inv x := by
    rcases x with j | j
    · dsimp only
      by_cases hj : j.1 < m_a - n
      · rw [dite_eq_left hj]; dsimp only; rw [dite_eq_left (by omega)]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right hj]; exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · dsimp only; rw [dite_eq_right (by omega)]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv y := by
    rcases y with j | j
    · dsimp only; rw [dite_eq_right (by omega)]
      exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · dsimp only
      by_cases hj : j.1 < m_a - n
      · rw [dite_eq_left hj]; dsimp only; rw [dite_eq_left (by omega)]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right hj]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

private lemma pairedColEquiv_inl {m_a m_b n : ℕ} (hsum : m_a + m_b = n + n) (hle : n ≤ m_a)
    (j : Fin m_a) :
    pairedColEquiv hsum hle (Sum.inl j) =
      if hj : j.1 < m_a - n then Sum.inr ⟨m_a - n - 1 - j.1, by omega⟩
      else Sum.inl ⟨j.1 - (m_a - n), by omega⟩ := rfl

private lemma pairedColEquiv_inr {m_a m_b n : ℕ} (hsum : m_a + m_b = n + n) (hle : n ≤ m_a)
    (j : Fin m_b) :
    pairedColEquiv hsum hle (Sum.inr j) = Sum.inr ⟨(m_a - n) + j.1, by omega⟩ := rfl

private lemma pairedRunnerBlock_det_eq_one_of_le {m_a m_b n : ℕ} (hsum : m_a + m_b = n + n)
    (hle : n ≤ m_a) (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) :
    (((pairedRunnerBlockMatrix R n 1 α β).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id).det =
      (((-1 : ℤˣ) ^ (m_a.choose 2 + n.choose 2) : ℤˣ) : ℤ) • univRationalTuple R α β := by
  let d := m_a - n
  let eRow : Fin m_a ⊕ Fin m_b ≃ Fin (n + n) := finSumFinEquiv.trans (finCongr hsum)
  let eCol : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let colEq := pairedColEquiv hsum hle
  let π : Equiv.Perm (Fin (n + n)) := eRow.symm.trans (colEq.trans eCol)
  let M_flat := ((pairedRunnerBlockMatrix R n 1 α β).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id
  have hentry (i j : Fin m_a ⊕ Fin m_b) :
      univRationalTupleMatrix R α β i j = pairedRunnerBlockMatrix R n 1 α β i (colEq j) := by
    have hmb : (m_b : ℤ) = (n : ℤ) - ((m_a : ℤ) - (n : ℤ)) := by omega
    have hcd : ((m_a - n : ℕ) : ℤ) = (m_a : ℤ) - (n : ℤ) := by omega
    rcases i with i | i <;> rcases j with j | j
    · rw [show colEq (Sum.inl j) = pairedColEquiv hsum hle (Sum.inl j) from rfl,
        pairedColEquiv_inl]
      by_cases hj : j.1 < m_a - n
      · rw [dite_eq_left hj, univRationalTupleMatrix_inl_inl, pairedRunnerBlockMatrix_inl_inr,
          Units.val_one, one_zsmul]
        have hsub1 : ((m_a - n - 1 - j.1 : ℕ) : ℤ) = (m_a : ℤ) - (n : ℤ) - 1 - (j.1 : ℤ) := by
          omega
        congr 1; rw [hsub1]; ring
      · rw [dite_eq_right hj, univRationalTupleMatrix_inl_inl, pairedRunnerBlockMatrix_inl_inl]
        have hsub2 : ((j.1 - (m_a - n) : ℕ) : ℤ) = (j.1 : ℤ) - ((m_a : ℤ) - (n : ℤ)) := by omega
        congr 1; rw [hsub2]; ring
    · rw [show colEq (Sum.inr j) = pairedColEquiv hsum hle (Sum.inr j) from rfl,
        pairedColEquiv_inr, univRationalTupleMatrix_inl_inr, pairedRunnerBlockMatrix_inl_inr,
        Units.val_one, one_zsmul]
      congr 1; push_cast; rw [hcd]; ring
    · rw [show colEq (Sum.inl j) = pairedColEquiv hsum hle (Sum.inl j) from rfl,
        pairedColEquiv_inl]
      by_cases hj : j.1 < m_a - n
      · rw [dite_eq_left hj, univRationalTupleMatrix_inr_inl, pairedRunnerBlockMatrix_inr_inr]
        have hsub1 : ((m_a - n - 1 - j.1 : ℕ) : ℤ) = (m_a : ℤ) - (n : ℤ) - 1 - (j.1 : ℤ) := by
          omega
        congr 1; rw [hsub1, hmb]; ring
      · rw [dite_eq_right hj, univRationalTupleMatrix_inr_inl, pairedRunnerBlockMatrix_inr_inl,
          Units.val_one, one_zsmul]
        have hsub2 : ((j.1 - (m_a - n) : ℕ) : ℤ) = (j.1 : ℤ) - ((m_a : ℤ) - (n : ℤ)) := by omega
        congr 1; rw [hsub2, hmb]; ring
    · rw [show colEq (Sum.inr j) = pairedColEquiv hsum hle (Sum.inr j) from rfl,
        pairedColEquiv_inr, univRationalTupleMatrix_inr_inr, pairedRunnerBlockMatrix_inr_inr]
      congr 1; push_cast; rw [hcd, hmb]; ring
  have hsub :
      ((univRationalTupleMatrix R α β).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm).submatrix
        (finCongr hsum.symm) (finCongr hsum.symm) = M_flat.submatrix id π := by
    refine Matrix.ext fun x y ↦ ?_
    change univRationalTupleMatrix R α β (eRow.symm x) (eRow.symm y) =
      pairedRunnerBlockMatrix R n 1 α β (eRow.symm x) (eCol.symm (π y))
    rw [hentry]; simp [π]
  have hdet_eq : univRationalTuple R α β =
      (Equiv.Perm.sign π : SymmetricFunction R) * M_flat.det := by
    rw [univRationalTuple_eq_det_fin, ← Matrix.det_submatrix_equiv_self (finCongr hsum.symm), hsub,
      Matrix.det_permute']
  have hπ_val (x : Fin (n + n)) :
      (π x : ℕ) = if (x : ℕ) < d then n + (d - 1 - (x : ℕ))
        else if (x : ℕ) < m_a then (x : ℕ) - d else (x : ℕ) := by
    change (eCol (colEq (eRow.symm x)) : ℕ) = _
    rcases hx : eRow.symm x with j | j
    · have hx' : x = eRow (Sum.inl j) := eRow.symm_apply_eq.mp hx
      have hxv : (x : ℕ) = (j : ℕ) := by
        rw [hx']; simp [eRow, finSumFinEquiv_apply_left]
      rw [hxv, show colEq (Sum.inl j) = pairedColEquiv hsum hle (Sum.inl j) from rfl,
        pairedColEquiv_inl]
      by_cases hjd : j.1 < d
      · rw [dite_eq_left hjd, ite_eq_left hjd]
        simp [eCol, finSumFinEquiv_apply_right, d]; omega
      · rw [dite_eq_right hjd, ite_eq_right hjd, ite_eq_left j.2]
        simp [eCol, finSumFinEquiv_apply_left, d]
    · have hx' : x = eRow (Sum.inr j) := eRow.symm_apply_eq.mp hx
      have hxv : (x : ℕ) = m_a + (j : ℕ) := by
        rw [hx']; simp [eRow, finSumFinEquiv_apply_right]
      rw [hxv, show colEq (Sum.inr j) = pairedColEquiv hsum hle (Sum.inr j) from rfl,
        pairedColEquiv_inr, ite_eq_right (by dsimp [d]; omega), ite_eq_right (by omega)]
      simp [eCol, finSumFinEquiv_apply_right]; omega
  have hinv : ((Finset.univ : Finset (Fin (n + n))).inversions π).card = d.choose 2 + d * n := by
    rw [Finset.inversions_univ]
    let S₁ := Finset.univ.filter fun p : Fin (n + n) × Fin (n + n) ↦ p.1 < p.2 ∧ (p.2 : ℕ) < d
    let S₂ := Finset.univ.filter fun p : Fin (n + n) × Fin (n + n) ↦
      (p.1 : ℕ) < d ∧ d ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < m_a
    have hsplit : (Finset.univ.filter fun p : Fin (n + n) × Fin (n + n) ↦
        p.1 < p.2 ∧ π p.2 < π p.1) = S₁ ∪ S₂ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂]
      change (x : ℕ) < (y : ℕ) ∧ (π y : ℕ) < (π x : ℕ) ↔ _
      rw [hπ_val x, hπ_val y]; have hxl := x.isLt; have hyl := y.isLt; split_ifs <;> omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, S₁, S₂] at hp1 hp2; omega
    have hc1 : S₁.card = d.choose 2 := by
      rw [← show ((Finset.univ : Finset (Fin d × Fin d)).filter fun q ↦ q.1 < q.2).card =
          d.choose 2 by rw [Fintype.card_product_filter_lt, Fintype.card_fin]]
      refine Finset.card_bij
        (fun p hp ↦ (⟨p.1.1, Nat.lt_trans (Finset.mem_filter.mp hp).2.1
          (Finset.mem_filter.mp hp).2.2⟩, ⟨p.2.1, (Finset.mem_filter.mp hp).2.2⟩))
        (fun p hp ↦ by simpa using (Finset.mem_filter.mp hp).2.1)
        (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq, Fin.ext_iff] at h; ext <;> simp [h])
        (fun q hq ↦ ⟨(⟨q.1.1, by have := q.1.2; dsimp [d] at this; omega⟩,
            ⟨q.2.1, by have := q.2.2; dsimp [d] at this; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2, q.2.2⟩, rfl⟩)
    have hc2 : S₂.card = d * n := by
      rw [← show (Finset.univ : Finset (Fin d × Fin n)).card = d * n by simp]
      refine Finset.card_bij (fun p hp ↦ (⟨p.1.1, (Finset.mem_filter.mp hp).2.1⟩,
          ⟨p.2.1 - d, by have := (Finset.mem_filter.mp hp).2.2.2; dsimp [d]; omega⟩))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_filter, S₂] at hp₁ hp₂
          simp only [Prod.mk.injEq, Fin.ext_iff] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega)))
        (fun q _ ↦ ⟨(⟨q.1.1, by have := q.1.2; dsimp [d] at this; omega⟩,
            ⟨d + q.2.1, by have := q.2.2; dsimp [d] at this; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2, by dsimp [d]; omega,
            by have := q.2.2; dsimp [d]; omega⟩, by ext <;> simp⟩)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  have hsign : Equiv.Perm.sign π = (-1 : ℤˣ) ^ (m_a.choose 2 + n.choose 2) := by
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion, hinv, show m_a = n + d by omega,
      choose_two_add_eq n d]
    conv_rhs =>
      rw [show n.choose 2 + d.choose 2 + n * d + n.choose 2 =
          2 * n.choose 2 + (d.choose 2 + d * n) by ring,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsign] at hdet_eq
  have hmul := congrArg (((((-1 : ℤˣ) ^ (m_a.choose 2 + n.choose 2) : ℤˣ) : ℤ) :
      SymmetricFunction R) * ·) hdet_eq
  rw [← mul_assoc, units_symm_sq, one_mul] at hmul
  rw [zsmul_eq_mul, ← hmul]

private lemma choose_two_swap_parity {m_a m_b n : ℕ} (hsum : m_a + m_b = n + n) :
    (-1 : ℤˣ) ^ (m_b.choose 2 + n.choose 2 + m_a * m_b + n * n) =
      (-1 : ℤˣ) ^ (m_a.choose 2 + n.choose 2) := by
  have hev : Even (m_b.choose 2 + n.choose 2 + m_a * m_b + n * n +
      (m_a.choose 2 + n.choose 2)) := by
    have hsum_ch : m_a.choose 2 + m_b.choose 2 + m_a * m_b = (2 * n).choose 2 := by
      rw [← choose_two_add_eq, hsum, two_mul]
    have h2n_val : (2 * n).choose 2 + n * n = n * (3 * n - 1) := by
      have h2 := two_mul_choose_two (2 * n)
      rcases n with _ | n
      · simp
      · have hmul : 2 * ((2 * (n + 1)).choose 2 + (n + 1) * (n + 1)) =
            2 * ((n + 1) * (3 * (n + 1) - 1)) := by
          rw [mul_add, h2]
          zify [show 1 ≤ 2 * (n + 1) by omega, show 1 ≤ 3 * (n + 1) by omega]; ring
        omega
    have hev_n : Even (n * (3 * n - 1)) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (3 * (k + k) - 1), by ring⟩
      · exact ⟨(2 * k + 1) * (3 * k + 1),
          by rw [show 3 * (2 * k + 1) - 1 = 2 * (3 * k + 1) by omega]; ring⟩
    rw [show m_b.choose 2 + n.choose 2 + m_a * m_b + n * n + (m_a.choose 2 + n.choose 2) =
        2 * n.choose 2 + ((2 * n).choose 2 + n * n) by linarith [hsum_ch], h2n_val]
    exact (even_two_mul _).add hev_n
  exact neg_one_pow_eq_of_even_add hev

private lemma finSumFinEquiv_sumComm_val {a b : ℕ} (p : Fin b ⊕ Fin a) :
    (finSumFinEquiv (Equiv.sumComm (Fin b) (Fin a) p) : ℕ) =
      (finAddFlip (finSumFinEquiv p) : ℕ) := by
  rcases p with k | k
  · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finAddFlip_apply_castAdd]
  · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finAddFlip_apply_natAdd]

/-- **Paired-runner $2n \times 2n$ minor reduction**: for `m_a + m_b = n + n` and `s : ℤˣ`, the
determinant of `pairedRunnerBlockMatrix R n s α β` (flattened to `Fin (n + n)`) equals
`s ^ (m_a + n) * (-1) ^ (m_a.choose 2 + n.choose 2)` times `univRationalTuple R α β`. -/
theorem pairedRunnerBlock_det_eq {m_a m_b n : ℕ} (hsum : m_a + m_b = n + n) (s : ℤˣ)
    (α : Fin m_a → ℤ) (β : Fin m_b → ℤ) :
    (((pairedRunnerBlockMatrix R n s α β).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id).det =
      ((s ^ (m_a + n) * (-1 : ℤˣ) ^ (m_a.choose 2 + n.choose 2) : ℤˣ) : ℤ) •
        univRationalTuple R α β := by
  rw [pairedRunnerBlock_det_eq_of_one hsum s α β]
  rcases le_or_gt n m_a with hle | hlt
  · rw [pairedRunnerBlock_det_eq_one_of_le hsum hle α β, smul_smul, ← Units.val_mul]
  · have hle_b : n ≤ m_b := by omega
    have hsum_ba : m_b + m_a = n + n := by omega
    let swRow : Fin m_b ⊕ Fin m_a ≃ Fin m_a ⊕ Fin m_b := Equiv.sumComm (Fin m_b) (Fin m_a)
    let swCol : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := Equiv.sumComm (Fin n) (Fin n)
    have hsub : pairedRunnerBlockMatrix R n 1 β α =
        (pairedRunnerBlockMatrix R n 1 α β).submatrix swRow swCol := by
      refine Matrix.ext fun i j ↦ ?_
      rcases i with i | i <;> rcases j with j | j <;> simp [swRow, swCol]
    let eR1 : Fin (n + n) ≃ Fin m_a ⊕ Fin m_b := (finCongr hsum.symm).trans finSumFinEquiv.symm
    let eR2 : Fin (n + n) ≃ Fin m_b ⊕ Fin m_a := (finCongr hsum_ba.symm).trans finSumFinEquiv.symm
    let eC : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
    let σR : Equiv.Perm (Fin (n + n)) := eR2.trans (swRow.trans eR1.symm)
    let σC : Equiv.Perm (Fin (n + n)) := eC.trans (swCol.trans eC.symm)
    let M_ab := ((pairedRunnerBlockMatrix R n 1 α β).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id
    let M_ba := ((pairedRunnerBlockMatrix R n 1 β α).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum_ba.symm) id
    have hflat : M_ba = (M_ab.submatrix σR id).submatrix id σC := by
      refine Matrix.ext fun x y ↦ ?_
      change pairedRunnerBlockMatrix R n 1 β α (eR2 x) (eC y) =
        pairedRunnerBlockMatrix R n 1 α β (eR1 (σR x)) (eC (σC y))
      rw [hsub]; simp [σR, σC, Matrix.submatrix_apply]
    have hdet_ba : M_ba.det =
        (((Equiv.Perm.sign σC * Equiv.Perm.sign σR : ℤˣ) : ℤ) : SymmetricFunction R) *
          M_ab.det := by
      rw [hflat, Matrix.det_permute', Matrix.det_permute, ← mul_assoc]
      congr 1; exact (Int.cast_mul (Equiv.Perm.sign σC : ℤ) (Equiv.Perm.sign σR : ℤ)).symm
    have hσR_sign : Equiv.Perm.sign σR = (-1 : ℤˣ) ^ (m_a * m_b) := by
      have hconj : σR = (finCongr hsum_ba).permCongr
          (finAddFlip.trans (finCongr (add_comm m_a m_b))) := by
        ext x; dsimp [σR, eR2, eR1, swRow]
        change (finSumFinEquiv (Equiv.sumComm (Fin m_b) (Fin m_a)
            (finSumFinEquiv.symm (Fin.cast hsum_ba.symm x))) : ℕ) =
          (finAddFlip (Fin.cast hsum_ba.symm x) : ℕ)
        exact (finSumFinEquiv_sumComm_val _).trans (by rw [finSumFinEquiv.apply_symm_apply])
      rw [hconj, Equiv.Perm.sign_permCongr, TauCeti.sign_finAddFlip_trans_finCongr, mul_comm]
    have hσC_sign : Equiv.Perm.sign σC = (-1 : ℤˣ) ^ (n * n) := by
      have hconj : σC = finAddFlip.trans (finCongr (add_comm n n)) := by
        ext x; dsimp [σC, eC, swCol]
        exact (finSumFinEquiv_sumComm_val _).trans (by rw [finSumFinEquiv.apply_symm_apply])
      rw [hconj, TauCeti.sign_finAddFlip_trans_finCongr]
    have hba_det := pairedRunnerBlock_det_eq_one_of_le (R := R) hsum_ba hle_b β α
    rw [hba_det, univRationalTuple_comm, hσR_sign, hσC_sign] at hdet_ba
    let u : ℤˣ := (-1 : ℤˣ) ^ (n * n) * (-1 : ℤˣ) ^ (m_a * m_b)
    have hmul_ba := congrArg (fun z ↦ (((u : ℤ) : SymmetricFunction R) * z)) hdet_ba
    have hdet_u : (((u : ℤ) : SymmetricFunction R) *
        (((((-1 : ℤˣ) ^ (n * n) * (-1 : ℤˣ) ^ (m_a * m_b) : ℤˣ) : ℤ) : SymmetricFunction R) *
          M_ab.det)) = M_ab.det := by
      dsimp only [u]; rw [← mul_assoc, units_symm_sq, one_mul]
    rw [hdet_u] at hmul_ba
    have hM_ab : M_ab.det =
        (((-1 : ℤˣ) ^ (m_b.choose 2 + n.choose 2 + m_a * m_b + n * n) : ℤˣ) : ℤ) •
          univRationalTuple R α β := by
      have hu : u * (-1 : ℤˣ) ^ (m_b.choose 2 + n.choose 2) =
          (-1 : ℤˣ) ^ (m_b.choose 2 + n.choose 2 + m_a * m_b + n * n) := by
        dsimp only [u]; rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hmul_ba.symm, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
        hu]
    rw [hM_ab, choose_two_swap_parity hsum, smul_smul, ← Units.val_mul]

end PairedRunnerMinor

end Papers.arxiv_2212_07343
