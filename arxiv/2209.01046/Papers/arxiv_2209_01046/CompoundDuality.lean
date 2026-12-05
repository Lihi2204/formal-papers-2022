module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2209_01046.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multiplicative Compound Duality

This module formalizes Section 3.1 of Dalin, Ofir, Bar Shalom, Ovseevich, Bullo, and Margaliot,
*Verifying $k$-Contraction without Computing $k$-Compounds* (`arXiv:2209.01046`), under standard
Lean axioms.

## Main results

* `castChooseSymm`: canonical reindexing between `Fin (n.choose (n - k))` and `Fin (n.choose k)`
  induced by `Nat.choose_symm`.
* `lexLT_complEmb_iff`, `lexEmbEquiv_compl_eq_rev`: order-reversing duality between `Q(k, n)` and
  `Q(n - k, n)` (Lemma `lemm:qknqqkn`, `eq:qnkdi`).
* `dualityMatrix_conj_multCompound_apply`: entrywise formula for `Uᵀ A^{(n - k)} U` in terms of
  complementary minors and index signatures (Lemma `prop:jacobi-compound_equivalence`, `eq:lemma1`).
* `multCompound_transpose_mul_duality_conj`: the multiplicative compound duality identity
  `(A^{(k)})ᵀ (Uᵀ A^{(n - k)} U) = det(A) I_r` over any commutative ring (Theorem `thm:dual_,ult`,
  `eq::A^(k)_A^(n-k)_alt`), proved via direct generalized Laplace expansion.
* `jacobi_complementary_minor`, `jacobi_complementary_minor_compl`: Jacobi's complementary minor
  identities for invertible matrices over any commutative ring.
* `multCompound_half_duality`: the even-dimension specialization `k = n / 2`
  (Corollary `coro:n/2`, `eq:neven`).
* Concrete examples: `example_dualityMatrix_2_4`, `example_dualityMatrix_1`,
  `example_lexEmbEquiv_3_4`, and `example_multCompound_duality_3_2`.
-/

public section

namespace Papers.arxiv_2209_01046

open scoped Matrix

/-! ### Reindexing between `Fin (n.choose (n - k))` and `Fin (n.choose k)` -/

/-- Reindex a matrix on `Fin (n.choose (n - k))` to `Fin (n.choose k)` using `Nat.choose_symm`. -/
def castChooseSymm {k n : ℕ} (hk : k ≤ n) {R : Type*}
    (M : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R) :
    Matrix (Fin (n.choose k)) (Fin (n.choose k)) R :=
  Matrix.reindex (finCongr (Nat.choose_symm hk)) (finCongr (Nat.choose_symm hk)) M

/-- Definitional equation for `castChooseSymm`. -/
theorem castChooseSymm_def {k n : ℕ} (hk : k ≤ n) {R : Type*}
    (M : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R) :
    castChooseSymm hk M =
      Matrix.reindex (finCongr (Nat.choose_symm hk)) (finCongr (Nat.choose_symm hk)) M := by
  rfl

/-- Entrywise evaluation of `castChooseSymm`. -/
@[simp]
theorem castChooseSymm_apply {k n : ℕ} (hk : k ≤ n) {R : Type*}
    (M : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R)
    (i j : Fin (n.choose k)) :
    castChooseSymm hk M i j =
      M (finCongr (Nat.choose_symm hk).symm i) (finCongr (Nat.choose_symm hk).symm j) := by
  simp [castChooseSymm_def]

/-- `castChooseSymm` preserves the identity matrix. -/
@[simp]
theorem castChooseSymm_one {k n : ℕ} (hk : k ≤ n) {R : Type*} [Zero R] [One R] :
    castChooseSymm hk (1 : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- `castChooseSymm` preserves matrix multiplication. -/
@[simp]
theorem castChooseSymm_mul {k n : ℕ} (hk : k ≤ n) {R : Type*} [Semiring R]
    (M N : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R) :
    castChooseSymm hk (M * N) = castChooseSymm hk M * castChooseSymm hk N := by
  ext i j
  simp only [castChooseSymm_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (finCongr (Nat.choose_symm hk).symm) _).symm

/-- `castChooseSymm` commutes with transposition. -/
@[simp]
theorem castChooseSymm_transpose {k n : ℕ} (hk : k ≤ n) {R : Type*}
    (M : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R) :
    castChooseSymm hk Mᵀ = (castChooseSymm hk M)ᵀ := by
  ext i j
  simp

/-- `castChooseSymm` preserves matrix addition. -/
@[simp]
theorem castChooseSymm_add {k n : ℕ} (hk : k ≤ n) {R : Type*} [Add R]
    (M N : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R) :
    castChooseSymm hk (M + N) = castChooseSymm hk M + castChooseSymm hk N := by
  ext i j
  simp

/-- `castChooseSymm` preserves scalar multiplication. -/
@[simp]
theorem castChooseSymm_smul {k n : ℕ} (hk : k ≤ n) {α R : Type*} [SMul α R]
    (c : α) (M : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R) :
    castChooseSymm hk (c • M) = c • castChooseSymm hk M := by
  ext i j
  simp

/-- `castChooseSymm` preserves negation. -/
@[simp]
theorem castChooseSymm_neg {k n : ℕ} (hk : k ≤ n) {R : Type*} [Neg R]
    (M : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) R) :
    castChooseSymm hk (-M) = -castChooseSymm hk M := by
  ext i j
  simp

/-! ### Order-reversing duality between `Q(k, n)` and `Q(n - k, n)` (Lemma `lemm:qknqqkn`) -/

private lemma strictMono_fin_le {r : ℕ} {f : Fin r → Fin r} (hf : StrictMono f) :
    ∀ i : Fin r, i.val ≤ (f i).val := by
  intro ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (⟨m, by omega⟩ : Fin r) < ⟨m + 1, hm⟩ := by simp
    have hstep : (f ⟨m, by omega⟩).val < (f ⟨m + 1, hm⟩).val := hf hlt
    have hprev : m ≤ (f ⟨m, by omega⟩).val := ih (by omega)
    dsimp only
    omega

private lemma strictMono_fin_eq_id {r : ℕ} {f : Fin r → Fin r} (hf : StrictMono f) :
    ∀ i : Fin r, f i = i := by
  have hdual : StrictMono (fun i : Fin r ↦ (f i.rev).rev) := by
    intro i j hij
    exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hij))
  intro i
  have h1 : i.val ≤ (f i).val := strictMono_fin_le hf i
  have h2 : i.rev.val ≤ ((f i.rev.rev).rev).val := strictMono_fin_le hdual i.rev
  simp only [Fin.rev_rev, Fin.val_rev] at h2
  have hi : i.val < r := i.isLt
  have hfi : (f i).val < r := (f i).isLt
  ext
  omega

private lemma lexLT_imp_exists_first_diff {k n : ℕ} {α β : Fin k ↪o Fin n} (h : lexLT α β) :
    ∃ x₀ : Fin n,
      (∀ y : Fin n, y < x₀ → (y ∈ Set.range α ↔ y ∈ Set.range β)) ∧
        x₀ ∈ Set.range α ∧ x₀ ∉ Set.range β := by
  rw [lexLT_iff] at h
  rcases h with ⟨m, hpre, hlt⟩
  refine ⟨α m, ?_, ⟨m, rfl⟩, ?_⟩
  · intro y hy
    constructor
    · rintro ⟨r, rfl⟩
      have hrm : r < m := α.lt_iff_lt.mp hy
      exact ⟨r, (hpre r hrm).symm⟩
    · rintro ⟨s, rfl⟩
      have hsm : s < m := β.lt_iff_lt.mp (lt_trans hy hlt)
      exact ⟨s, hpre s hsm⟩
  · rintro ⟨s, hs⟩
    rcases lt_trichotomy s m with hsm | rfl | hms
    · have hαs : α s = α m := (hpre s hsm).trans hs
      exact (ne_of_lt hsm) (α.injective hαs)
    · exact (ne_of_lt hlt) hs.symm
    · have hlt' : β m < β s := β.strictMono hms
      exact lt_asymm hlt (hs ▸ hlt')

private lemma lexLT_trichotomous {k n : ℕ} (α β : Fin k ↪o Fin n) :
    lexLT α β ∨ α = β ∨ lexLT β α := by
  let i := (lexEmbEquiv k n).symm α
  let j := (lexEmbEquiv k n).symm β
  have hα : lexEmbEquiv k n i = α := (lexEmbEquiv k n).apply_symm_apply α
  have hβ : lexEmbEquiv k n j = β := (lexEmbEquiv k n).apply_symm_apply β
  rcases lt_trichotomy i j with hij | hij | hji
  · left
    rw [← hα, ← hβ, ← lexEmbEquiv_lt_iff]
    exact hij
  · right; left
    rw [← hα, ← hβ, hij]
  · right; right
    rw [← hα, ← hβ, ← lexEmbEquiv_lt_iff]
    exact hji

private lemma lexLT_iff_exists_first_diff {k n : ℕ} (α β : Fin k ↪o Fin n) :
    lexLT α β ↔
      ∃ x₀ : Fin n,
        (∀ y : Fin n, y < x₀ → (y ∈ Set.range α ↔ y ∈ Set.range β)) ∧
          x₀ ∈ Set.range α ∧ x₀ ∉ Set.range β := by
  constructor
  · exact lexLT_imp_exists_first_diff
  · rintro ⟨x₀, hpre, hxα, hxβ⟩
    rcases lexLT_trichotomous α β with h | rfl | hba
    · exact h
    · exact False.elim (hxβ hxα)
    · rcases lexLT_imp_exists_first_diff hba with ⟨x₁, hpre₁, hx₁β, hx₁α⟩
      rcases lt_trichotomy x₀ x₁ with h01 | rfl | h10
      · exact False.elim (hxβ ((hpre₁ x₀ h01).mpr hxα))
      · exact False.elim (hx₁α hxα)
      · exact False.elim (hx₁α ((hpre x₁ h10).mpr hx₁β))

/-- Taking ordered complements reverses the lexicographic order on `Q(k, n)`. -/
theorem lexLT_complEmb_iff {k n : ℕ} (α β : Fin k ↪o Fin n) :
    lexLT α β ↔ lexLT (complEmb β) (complEmb α) := by
  rw [lexLT_iff_exists_first_diff α β, lexLT_iff_exists_first_diff (complEmb β) (complEmb α)]
  refine exists_congr fun x₀ ↦ ?_
  simp only [mem_range_complEmb_iff, not_not, not_iff_not, and_comm, iff_comm]

/-- **Lemma `lemm:qknqqkn` (`eq:qnkdi`)**: if `Q(k, n) = (α¹, …, αʳ)`, then
`Q(n - k, n) = (ᾱʳ, …, ᾱ¹)`, expressed via index reversal `Fin.rev`. -/
theorem lexEmbEquiv_compl_eq_rev {k n : ℕ} (hk : k ≤ n) (i : Fin (n.choose k)) :
    lexEmbEquiv (n - k) n (finCongr (Nat.choose_symm hk).symm i.rev) =
      complEmb (lexEmbEquiv k n i) := by
  let g : Fin (n.choose k) → Fin (n.choose k) := fun a ↦
    finCongr (Nat.choose_symm hk) ((lexEmbEquiv (n - k) n).symm (complEmb (lexEmbEquiv k n a)))
  have hg_anti : StrictAnti g := by
    intro a b hab
    change (finCongr (Nat.choose_symm hk)
        ((lexEmbEquiv (n - k) n).symm (complEmb (lexEmbEquiv k n b)))).val <
      (finCongr (Nat.choose_symm hk)
        ((lexEmbEquiv (n - k) n).symm (complEmb (lexEmbEquiv k n a)))).val
    simp only [finCongr_apply, Fin.val_cast]
    change (lexEmbEquiv (n - k) n).symm (complEmb (lexEmbEquiv k n b)) <
      (lexEmbEquiv (n - k) n).symm (complEmb (lexEmbEquiv k n a))
    rw [lexEmbEquiv_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← lexLT_complEmb_iff, ← lexEmbEquiv_lt_iff]
    exact hab
  have hmono : StrictMono (fun a : Fin (n.choose k) ↦ (g a).rev) := by
    intro a b hab
    exact Fin.rev_lt_rev.mpr (hg_anti hab)
  have hrev : (g i).rev = i := strictMono_fin_eq_id hmono i
  have hgi : g i = i.rev := by
    rw [← Fin.rev_rev (g i), hrev]
  have hsymm :
      (lexEmbEquiv (n - k) n).symm (complEmb (lexEmbEquiv k n i)) =
        finCongr (Nat.choose_symm hk).symm i.rev := by
    have h1 := congrArg (finCongr (Nat.choose_symm hk)).symm hgi
    simpa [g] using h1
  rw [← hsymm, Equiv.apply_symm_apply]

/-! ### Conjugation of `A^{(n - k)}` by `U(k, n)` (Lemma `prop:jacobi-compound_equivalence`) -/

/-- **Lemma `prop:jacobi-compound_equivalence` (`eq:lemma1`)**: entrywise formula for
`Uᵀ A^{(n - k)} U` in terms of complementary minors and index signatures. -/
theorem dualityMatrix_conj_multCompound_apply {k n : ℕ} (hk : k ≤ n) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin (n.choose k)) :
    ((dualityMatrix k n R)ᵀ * castChooseSymm hk (multCompound (n - k) A) *
        dualityMatrix k n R) i j =
      (idxSign (lexEmbEquiv k n i) : R) * (idxSign (lexEmbEquiv k n j) : R) *
        (A.submatrix (complEmb (lexEmbEquiv k n i)) (complEmb (lexEmbEquiv k n j))).det := by
  rw [dualityMatrix_conj_apply, castChooseSymm_apply, multCompound_apply,
    lexEmbEquiv_compl_eq_rev hk, lexEmbEquiv_compl_eq_rev hk]

/-! ### Generalized Laplace expansion and Theorem `thm:dual_,ult` -/

private def splitFin {k n : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private lemma splitFin_inl_val {k n : ℕ} (hk : k ≤ n) (r : Fin k) :
    (splitFin hk (Sum.inl r)).val = r.val := by
  simp [splitFin]

private lemma splitFin_inr_val {k n : ℕ} (hk : k ≤ n) (s : Fin (n - k)) :
    (splitFin hk (Sum.inr s)).val = k + s.val := by
  simp [splitFin]

private lemma sumElim_compl_bijective {k n : ℕ} (hk : k ≤ n) (α : Fin k ↪o Fin n) :
    Function.Bijective (Sum.elim (α : Fin k → Fin n) (complEmb α : Fin (n - k) → Fin n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    cases x with
    | inl r =>
      cases y with
      | inl r' =>
        simp only [Sum.elim_inl] at hxy
        exact congrArg Sum.inl (α.injective hxy)
      | inr s' =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hxy
        have hmem : complEmb α s' ∈ Set.range (complEmb α) := ⟨s', rfl⟩
        rw [mem_range_complEmb_iff] at hmem
        exact False.elim (hmem ⟨r, hxy⟩)
    | inr s =>
      cases y with
      | inl r' =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hxy
        have hmem : complEmb α s ∈ Set.range (complEmb α) := ⟨s, rfl⟩
        rw [mem_range_complEmb_iff] at hmem
        exact False.elim (hmem ⟨r', hxy.symm⟩)
      | inr s' =>
        simp only [Sum.elim_inr] at hxy
        exact congrArg Sum.inr ((complEmb α).injective hxy)
  · simp [Fintype.card_sum, Nat.add_sub_of_le hk]

private noncomputable def shufflePerm {k n : ℕ} (hk : k ≤ n) (α : Fin k ↪o Fin n) :
    Equiv.Perm (Fin n) :=
  (splitFin hk).symm.trans (Equiv.ofBijective _ (sumElim_compl_bijective hk α))

private lemma shufflePerm_inl {k n : ℕ} (hk : k ≤ n) (α : Fin k ↪o Fin n) (r : Fin k) :
    shufflePerm hk α (splitFin hk (Sum.inl r)) = α r := by
  simp [shufflePerm]

private lemma shufflePerm_inr {k n : ℕ} (hk : k ≤ n) (α : Fin k ↪o Fin n) (s : Fin (n - k)) :
    shufflePerm hk α (splitFin hk (Sum.inr s)) = complEmb α s := by
  simp [shufflePerm]

private lemma orderEmb_val_ge {k n : ℕ} (α : Fin k ↪o Fin n) (r : Fin k) :
    r.val ≤ (α r).val := by
  rcases r with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ := by simp
    have hstep : (α ⟨m, by omega⟩).val < (α ⟨m + 1, hm⟩).val := α.strictMono hlt
    have hprev : m ≤ (α ⟨m, by omega⟩).val := ih (by omega)
    dsimp only
    omega

private lemma card_compl_lt_eq {k n : ℕ} (α : Fin k ↪o Fin n) (r : Fin k) :
    (Finset.univ.filter (fun s : Fin (n - k) ↦ complEmb α s < α r)).card = (α r).val - r.val := by
  have himg :
      Finset.image (complEmb α)
          (Finset.univ.filter (fun s : Fin (n - k) ↦ complEmb α s < α r)) =
        Finset.Iio (α r) \ Finset.image α (Finset.Iio r) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_Iio]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨hs, ?_⟩
      rintro ⟨r', _, hr'⟩
      have hmem : complEmb α s ∈ Set.range (complEmb α) := ⟨s, rfl⟩
      rw [mem_range_complEmb_iff] at hmem
      exact hmem ⟨r', hr'⟩
    · rintro ⟨hy, hnot⟩
      have hnot_range : y ∉ Set.range α := by
        rintro ⟨r', rfl⟩
        exact hnot ⟨r', α.lt_iff_lt.mp hy, rfl⟩
      rw [← mem_range_complEmb_iff] at hnot_range
      rcases hnot_range with ⟨s, rfl⟩
      exact ⟨s, hy, rfl⟩
  have hsub : Finset.image α (Finset.Iio r) ⊆ Finset.Iio (α r) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r', hr', rfl⟩
    exact Finset.mem_Iio.mpr (α.strictMono (Finset.mem_Iio.mp hr'))
  have hcard1 := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ (complEmb α).injective, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hsub, Finset.card_image_of_injective _ α.injective,
    Fin.card_Iio, Fin.card_Iio] at hcard1
  exact hcard1

private lemma sign_shufflePerm {k n : ℕ} (hk : k ≤ n) (α : Fin k ↪o Fin n) :
    (shufflePerm hk α).sign = (-1 : ℤˣ) ^ (∑ r : Fin k, ((α r).val - r.val)) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  rw [← Fintype.prod_equiv (splitFin hk) _ _ (fun _ ↦ rfl), Fintype.prod_sum_type]
  have hright :
      ∏ s : Fin (n - k),
          ∏ j ∈ Finset.Ioi (splitFin hk (Sum.inr s)),
            (if shufflePerm hk α (splitFin hk (Sum.inr s)) < shufflePerm hk α j then
              (1 : ℤˣ) else -1) = 1 := by
    apply Finset.prod_eq_one
    intro s _
    apply Finset.prod_eq_one
    intro j hj
    have hlt : splitFin hk (Sum.inr s) < j := Finset.mem_Ioi.mp hj
    obtain ⟨y, rfl⟩ := (splitFin hk).surjective j
    cases y with
    | inl r =>
      have h1 : (splitFin hk (Sum.inr s)).val < (splitFin hk (Sum.inl r)).val := hlt
      rw [splitFin_inr_val, splitFin_inl_val] at h1
      omega
    | inr s' =>
      have h1 : (splitFin hk (Sum.inr s)).val < (splitFin hk (Sum.inr s')).val := hlt
      rw [splitFin_inr_val, splitFin_inr_val] at h1
      have hss : s < s' := Fin.mk_lt_mk.mpr (by omega)
      rw [shufflePerm_inr, shufflePerm_inr]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ((complEmb α).strictMono hss) h
  rw [hright, mul_one, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hinner :
      ∏ j ∈ Finset.Ioi (splitFin hk (Sum.inl r)),
          (if shufflePerm hk α (splitFin hk (Sum.inl r)) < shufflePerm hk α j then
            (1 : ℤˣ) else -1) =
        ∏ s : Fin (n - k), (if complEmb α s < α r then (-1 : ℤˣ) else 1) := by
    have hprod_all :
        ∏ j ∈ Finset.Ioi (splitFin hk (Sum.inl r)),
            (if shufflePerm hk α (splitFin hk (Sum.inl r)) < shufflePerm hk α j then
              (1 : ℤˣ) else -1) =
          ∏ y : Fin k ⊕ Fin (n - k),
            if splitFin hk (Sum.inl r) < splitFin hk y then
              (if shufflePerm hk α (splitFin hk (Sum.inl r)) < shufflePerm hk α (splitFin hk y)
                then (1 : ℤˣ) else -1)
            else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_bij (fun j _ ↦ (splitFin hk).symm j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact Finset.mem_Ioi.mp hj
      · intro j₁ _ j₂ _ h
        exact (splitFin hk).symm.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨splitFin hk y, Finset.mem_Ioi.mpr hy, Equiv.symm_apply_apply _ _⟩
      · intro j _
        simp
    rw [hprod_all, Fintype.prod_sum_type]
    have hleft_one :
        ∏ r' : Fin k,
            (if splitFin hk (Sum.inl r) < splitFin hk (Sum.inl r') then
              (if shufflePerm hk α (splitFin hk (Sum.inl r)) <
                  shufflePerm hk α (splitFin hk (Sum.inl r')) then (1 : ℤˣ) else -1)
            else 1) = 1 := by
      apply Finset.prod_eq_one
      intro r' _
      split_ifs with h1 h2
      · rfl
      · exfalso
        have hlt : r < r' := by
          change r.val < r'.val
          have hv : (splitFin hk (Sum.inl r)).val < (splitFin hk (Sum.inl r')).val := h1
          rwa [splitFin_inl_val, splitFin_inl_val] at hv
        rw [shufflePerm_inl, shufflePerm_inl] at h2
        exact h2 (α.strictMono hlt)
      · rfl
    rw [hleft_one, one_mul]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hlt_rs : splitFin hk (Sum.inl r) < splitFin hk (Sum.inr s) := by
      change (splitFin hk (Sum.inl r)).val < (splitFin hk (Sum.inr s)).val
      rw [splitFin_inl_val, splitFin_inr_val]
      omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_rs h, shufflePerm_inl, shufflePerm_inr]
    have hne : α r ≠ complEmb α s := by
      intro heq
      have hmem : complEmb α s ∈ Set.range (complEmb α) := ⟨s, rfl⟩
      rw [mem_range_complEmb_iff] at hmem
      exact hmem ⟨r, heq⟩
    by_cases h1 : α r < complEmb α s <;> by_cases h2 : complEmb α s < α r
    · exact False.elim (lt_asymm h1 h2)
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso
      rcases lt_trichotomy (α r) (complEmb α s) with h | h | h
      · exact h1 h
      · exact hne h
      · exact h2 h
  rw [hinner, ← Finset.prod_filter, Finset.prod_const, card_compl_lt_eq]

private lemma sign_shufflePerm_mul {k n : ℕ} (hk : k ≤ n) (α γ : Fin k ↪o Fin n) :
    (((shufflePerm hk α).sign * (shufflePerm hk γ).sign : ℤˣ) : ℤ) = idxSign α * idxSign γ := by
  rw [sign_shufflePerm, sign_shufflePerm, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_add, idxSign_def, idxSign_def,
    ← pow_add]
  have hsum :
      (∑ r : Fin k, ((α r).val + 1)) + (∑ r : Fin k, ((γ r).val + 1)) =
        ((∑ r : Fin k, ((α r).val - r.val)) + (∑ r : Fin k, ((γ r).val - r.val))) +
          2 * (∑ r : Fin k, (r.val + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hα : r.val ≤ (α r).val := orderEmb_val_ge α r
    have hγ : r.val ≤ (γ r).val := orderEmb_val_ge γ r
    omega
  rw [hsum, pow_add (-1 : ℤ) _ (2 * _), pow_mul]
  norm_num

private def blockPerm {k n : ℕ} (hk : k ≤ n)
    (π₁ : Equiv.Perm (Fin k)) (π₂ : Equiv.Perm (Fin (n - k))) : Equiv.Perm (Fin n) :=
  (splitFin hk).symm.trans ((Equiv.sumCongr π₁ π₂).trans (splitFin hk))

private lemma sign_blockPerm {k n : ℕ} (hk : k ≤ n)
    (π₁ : Equiv.Perm (Fin k)) (π₂ : Equiv.Perm (Fin (n - k))) :
    (blockPerm hk π₁ π₂).sign = π₁.sign * π₂.sign := by
  have hconj : blockPerm hk π₁ π₂ = (splitFin hk).permCongr (Equiv.sumCongr π₁ π₂) := by
    ext x
    rfl
  rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma orderEmb_eq_of_range_eq {k n : ℕ} {α β : Fin k ↪o Fin n}
    (h : Set.range α = Set.range β) : α = β := by
  have himg : Finset.image α Finset.univ = Finset.image β Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp h x
  have hcard : Set.powersetCard.ofFinEmbEquiv α = Set.powersetCard.ofFinEmbEquiv β := by
    apply Subtype.ext
    simpa [Set.powersetCard.ofFinEmbEquiv, Finset.map_eq_image] using himg
  exact Set.powersetCard.ofFinEmbEquiv.injective hcard

private noncomputable def laplacePermMap {k n : ℕ} (hk : k ≤ n) :
    (Fin k ↪o Fin n) × (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) → Equiv.Perm (Fin n) :=
  fun x ↦ shufflePerm hk x.1 * blockPerm hk x.2.1 x.2.2

private lemma laplacePermMap_bijective {k n : ℕ} (hk : k ≤ n) :
    Function.Bijective (laplacePermMap hk) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, π₁, π₂⟩ ⟨α', π₁', π₂'⟩ h
    have hrange : Set.range α = Set.range α' := by
      ext y
      constructor
      · rintro ⟨r, rfl⟩
        have heval :=
          congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (splitFin hk (Sum.inl (π₁.symm r)))) h
        simp only [laplacePermMap, Equiv.Perm.coe_mul, Function.comp_apply, blockPerm,
          Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.apply_symm_apply, shufflePerm_inl] at heval
        exact ⟨π₁' (π₁.symm r), heval.symm⟩
      · rintro ⟨r, rfl⟩
        have heval :=
          congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (splitFin hk (Sum.inl (π₁'.symm r)))) h
        simp only [laplacePermMap, Equiv.Perm.coe_mul, Function.comp_apply, blockPerm,
          Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.apply_symm_apply, shufflePerm_inl] at heval
        exact ⟨π₁ (π₁'.symm r), heval⟩
    have hα : α = α' := orderEmb_eq_of_range_eq hrange
    subst hα
    have hblk : blockPerm hk π₁ π₂ = blockPerm hk π₁' π₂' := mul_left_cancel h
    have hπ₁ : π₁ = π₁' := by
      ext r
      have heval := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (splitFin hk (Sum.inl r))) hblk
      simp only [blockPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl] at heval
      have hinj := (splitFin hk).injective heval
      exact congrArg Fin.val (Sum.inl.inj hinj)
    have hπ₂ : π₂ = π₂' := by
      ext s
      have heval := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (splitFin hk (Sum.inr s))) hblk
      simp only [blockPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr] at heval
      have hinj := (splitFin hk).injective heval
      exact congrArg Fin.val (Sum.inr.inj hinj)
    rw [hπ₁, hπ₂]
  · have hcard_emb : Fintype.card (Fin k ↪o Fin n) = n.choose k := by
      simpa using Fintype.card_congr (lexEmbEquiv k n).symm
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, hcard_emb]
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hk

private lemma det_eq_sum_laplace {k n : ℕ} (hk : k ≤ n) {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    M.det =
      ∑ α : Fin k ↪o Fin n,
        (shufflePerm hk α).sign •
          ((M.submatrix α (fun r : Fin k ↦ splitFin hk (Sum.inl r))).det *
           (M.submatrix (complEmb α) (fun s : Fin (n - k) ↦ splitFin hk (Sum.inr s))).det) := by
  rw [Matrix.det_apply]
  let e := Equiv.ofBijective (laplacePermMap hk) (laplacePermMap_bijective hk)
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hterm :
      ∀ (π₁ : Equiv.Perm (Fin k)) (π₂ : Equiv.Perm (Fin (n - k))),
        (e (α, (π₁, π₂))).sign • ∏ i : Fin n, M (e (α, (π₁, π₂)) i) i =
          (shufflePerm hk α).sign •
            ((π₁.sign • ∏ r : Fin k, M (α (π₁ r)) (splitFin hk (Sum.inl r))) *
             (π₂.sign • ∏ s : Fin (n - k), M (complEmb α (π₂ s)) (splitFin hk (Sum.inr s)))) := by
    intro π₁ π₂
    change (shufflePerm hk α * blockPerm hk π₁ π₂).sign •
        ∏ i : Fin n, M ((shufflePerm hk α * blockPerm hk π₁ π₂) i) i = _
    rw [map_mul, sign_blockPerm]
    have hprod :
        ∏ i : Fin n, M ((shufflePerm hk α * blockPerm hk π₁ π₂) i) i =
          (∏ r : Fin k, M (α (π₁ r)) (splitFin hk (Sum.inl r))) *
            (∏ s : Fin (n - k), M (complEmb α (π₂ s)) (splitFin hk (Sum.inr s))) := by
      rw [← Fintype.prod_equiv (splitFin hk) _ _ (fun _ ↦ rfl), Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [blockPerm, shufflePerm_inl]
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        simp [blockPerm, shufflePerm_inr]
    rw [hprod]
    simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    ring
  simp_rw [hterm]
  calc
    ∑ π₁ : Equiv.Perm (Fin k), ∑ π₂ : Equiv.Perm (Fin (n - k)),
        (shufflePerm hk α).sign •
          ((π₁.sign • ∏ r : Fin k, M (α (π₁ r)) (splitFin hk (Sum.inl r))) *
           (π₂.sign • ∏ s : Fin (n - k), M (complEmb α (π₂ s)) (splitFin hk (Sum.inr s))))
      = (shufflePerm hk α).sign •
          ∑ π₁ : Equiv.Perm (Fin k), ∑ π₂ : Equiv.Perm (Fin (n - k)),
            (π₁.sign • ∏ r : Fin k, M (α (π₁ r)) (splitFin hk (Sum.inl r))) *
              (π₂.sign • ∏ s : Fin (n - k), M (complEmb α (π₂ s)) (splitFin hk (Sum.inr s))) := by
        simp_rw [← Finset.smul_sum]
    _ = (shufflePerm hk α).sign •
          ((∑ π₁ : Equiv.Perm (Fin k),
              π₁.sign • ∏ r : Fin k, M (α (π₁ r)) (splitFin hk (Sum.inl r))) *
           (∑ π₂ : Equiv.Perm (Fin (n - k)),
              π₂.sign • ∏ s : Fin (n - k), M (complEmb α (π₂ s)) (splitFin hk (Sum.inr s)))) := by
        congr 1
        rw [Finset.sum_mul_sum]
    _ = _ := by
        rw [Matrix.det_apply, Matrix.det_apply]
        rfl

private lemma sum_minor_compl_eq_det_colMap {k n : ℕ} (hk : k ≤ n) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (β γ : Fin k ↪o Fin n) :
    ∑ α : Fin k ↪o Fin n,
        (A.submatrix α β).det *
          ((idxSign α : R) * (idxSign γ : R) * (A.submatrix (complEmb α) (complEmb γ)).det) =
      (shufflePerm hk γ).sign •
        (A.submatrix id (fun c ↦ Sum.elim β (complEmb γ) ((splitFin hk).symm c))).det := by
  let colMap : Fin n → Fin n := fun c ↦ Sum.elim β (complEmb γ) ((splitFin hk).symm c)
  let M : Matrix (Fin n) (Fin n) R := A.submatrix id colMap
  have hM_left : ∀ α : Fin k ↪o Fin n,
      M.submatrix α (fun r : Fin k ↦ splitFin hk (Sum.inl r)) = A.submatrix α β := by
    intro α; ext r c; simp [M, colMap]
  have hM_right : ∀ α : Fin k ↪o Fin n,
      M.submatrix (complEmb α) (fun s : Fin (n - k) ↦ splitFin hk (Sum.inr s)) =
        A.submatrix (complEmb α) (complEmb γ) := by
    intro α; ext r c; simp [M, colMap]
  have hlap := congrArg (fun x : R ↦ (shufflePerm hk γ).sign • x) (det_eq_sum_laplace hk M)
  rw [Finset.smul_sum] at hlap
  rw [hlap]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hM_left, hM_right, smul_smul, mul_comm (shufflePerm hk γ).sign, Units.smul_def,
    sign_shufflePerm_mul hk α γ, zsmul_eq_mul, Int.cast_mul]
  ring

private lemma sum_minor_compl_eq_self {k n : ℕ} (hk : k ≤ n) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (β : Fin k ↪o Fin n) :
    ∑ α : Fin k ↪o Fin n,
        (A.submatrix α β).det *
          ((idxSign α : R) * (idxSign β : R) * (A.submatrix (complEmb α) (complEmb β)).det) =
      A.det := by
  rw [sum_minor_compl_eq_det_colMap hk A β β]
  have hM_eq :
      A.submatrix id (fun c ↦ Sum.elim β (complEmb β) ((splitFin hk).symm c)) =
        A.submatrix id (shufflePerm hk β) := by
    ext r c; rfl
  rw [hM_eq, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, Units.smul_def, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

private lemma sum_minor_compl_eq_zero {k n : ℕ} (hk : k ≤ n) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {β γ : Fin k ↪o Fin n} (hβγ : β ≠ γ) :
    ∑ α : Fin k ↪o Fin n,
        (A.submatrix α β).det *
          ((idxSign α : R) * (idxSign γ : R) * (A.submatrix (complEmb α) (complEmb γ)).det) =
      0 := by
  rw [sum_minor_compl_eq_det_colMap hk A β γ]
  have hnot_sub : ¬ Set.range β ⊆ Set.range γ := by
    intro hsub
    apply hβγ
    apply orderEmb_eq_of_range_eq
    have himg : Finset.image β Finset.univ = Finset.image γ Finset.univ := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        rcases hsub ⟨r, rfl⟩ with ⟨s, hs⟩
        exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
      · rw [Finset.card_image_of_injective _ β.injective,
          Finset.card_image_of_injective _ γ.injective]
    ext x
    have := Finset.ext_iff.mp himg x
    simpa using this
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨x, ⟨r, rfl⟩, hxnot⟩
  rw [← mem_range_complEmb_iff] at hxnot
  rcases hxnot with ⟨s, hs⟩
  have hdet0 :
      (A.submatrix id (fun c ↦ Sum.elim β (complEmb γ) ((splitFin hk).symm c))).det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := splitFin hk (Sum.inl r))
      (j := splitFin hk (Sum.inr s))
    · intro heq
      exact Sum.inl_ne_inr ((splitFin hk).injective heq)
    · intro row
      simp [hs]
  rw [hdet0, smul_zero]

/-- **Theorem `thm:dual_,ult` (`eq::A^(k)_A^(n-k)_alt`)**: multiplicative compound duality
`(A^{(k)})ᵀ (Uᵀ A^{(n - k)} U) = det(A) I_r` over any commutative ring `R`. -/
theorem multCompound_transpose_mul_duality_conj {k n : ℕ} (hk : k ≤ n) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (multCompound k A)ᵀ *
        ((dualityMatrix k n R)ᵀ * castChooseSymm hk (multCompound (n - k) A) *
          dualityMatrix k n R) =
      A.det • 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have hsum :
      ∑ ℓ : Fin (n.choose k),
          (multCompound k A)ᵀ i ℓ *
            ((dualityMatrix k n R)ᵀ * castChooseSymm hk (multCompound (n - k) A) *
              dualityMatrix k n R) ℓ j =
        ∑ α : Fin k ↪o Fin n,
          (A.submatrix α (lexEmbEquiv k n i)).det *
            ((idxSign α : R) * (idxSign (lexEmbEquiv k n j) : R) *
              (A.submatrix (complEmb α) (complEmb (lexEmbEquiv k n j))).det) := by
    rw [← Fintype.sum_equiv (lexEmbEquiv k n) _ _ (fun ℓ ↦ ?_)]
    rw [Matrix.transpose_apply, multCompound_apply, dualityMatrix_conj_multCompound_apply hk A ℓ j]
  rw [hsum]
  split_ifs with hij
  · subst hij
    exact sum_minor_compl_eq_self hk A (lexEmbEquiv k n i)
  · exact sum_minor_compl_eq_zero hk A fun h ↦ hij ((lexEmbEquiv k n).injective h)

/-! ### Jacobi's complementary minor identities -/

/-- **Jacobi's Complementary Minor Identity** (complementary form): for any invertible matrix `A`
over a commutative ring `R`, `A(ᾱ | β̄) = det(A) s(α) s(β) (A⁻¹)(β | α)`. -/
theorem jacobi_complementary_minor_compl {k n : ℕ} (hk : k ≤ n) {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) (α β : Fin k ↪o Fin n) :
    (A.submatrix (complEmb α) (complEmb β)).det =
      A.det * (idxSign α : R) * (idxSign β : R) * (A⁻¹.submatrix β α).det := by
  have hdual := multCompound_transpose_mul_duality_conj hk A
  have hmul := congrArg (fun M ↦ (multCompound k A⁻¹)ᵀ * M) hdual
  have hcancel : (multCompound k A⁻¹)ᵀ * (multCompound k A)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← multCompound_mul, Matrix.mul_nonsing_inv A hA,
      multCompound_one, Matrix.transpose_one]
  rw [← Matrix.mul_assoc, hcancel, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hmul
  let i := (lexEmbEquiv k n).symm α
  let j := (lexEmbEquiv k n).symm β
  have hα : lexEmbEquiv k n i = α := (lexEmbEquiv k n).apply_symm_apply α
  have hβ : lexEmbEquiv k n j = β := (lexEmbEquiv k n).apply_symm_apply β
  have hentry := congrArg (fun M ↦ M i j) hmul
  rw [dualityMatrix_conj_multCompound_apply hk A i j, Matrix.smul_apply, Matrix.transpose_apply,
    multCompound_apply, smul_eq_mul, hα, hβ] at hentry
  have hmul_sign := congrArg (fun x : R ↦ (idxSign α : R) * (idxSign β : R) * x) hentry
  have hlhs :
      (idxSign α : R) * (idxSign β : R) *
          ((idxSign α : R) * (idxSign β : R) * (A.submatrix (complEmb α) (complEmb β)).det) =
        (A.submatrix (complEmb α) (complEmb β)).det := by
    calc
      (idxSign α : R) * (idxSign β : R) *
            ((idxSign α : R) * (idxSign β : R) * (A.submatrix (complEmb α) (complEmb β)).det)
          = ((idxSign α : R) * (idxSign α : R)) * ((idxSign β : R) * (idxSign β : R)) *
              (A.submatrix (complEmb α) (complEmb β)).det := by ring
      _ = (A.submatrix (complEmb α) (complEmb β)).det := by simp
  rw [hlhs] at hmul_sign
  rw [hmul_sign]
  ring

/-- **Jacobi's Complementary Minor Identity**: for any invertible matrix `A` over a commutative
ring `R`, `A(α | β) = det(A) s(α) s(β) (A⁻¹)(β̄ | ᾱ)`. -/
theorem jacobi_complementary_minor {k n : ℕ} (hk : k ≤ n) {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) (α β : Fin k ↪o Fin n) :
    (A.submatrix α β).det =
      A.det * (idxSign α : R) * (idxSign β : R) *
        (A⁻¹.submatrix (complEmb β) (complEmb α)).det := by
  have hAinv_det : A⁻¹.det * A.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hA, Matrix.det_one]
  have hAinv_unit : IsUnit A⁻¹.det := isUnit_iff_exists_inv.mpr ⟨A.det, hAinv_det⟩
  have hinv_inv : (A⁻¹)⁻¹ = A := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul A hA)
  have hjac := jacobi_complementary_minor_compl hk hAinv_unit β α
  rw [hinv_inv] at hjac
  have hstep := congrArg (fun x : R ↦ A.det * (idxSign α : R) * (idxSign β : R) * x) hjac
  have hrhs :
      A.det * (idxSign α : R) * (idxSign β : R) *
          (A⁻¹.det * (idxSign β : R) * (idxSign α : R) * (A.submatrix α β).det) =
        (A.submatrix α β).det := by
    calc
      A.det * (idxSign α : R) * (idxSign β : R) *
            (A⁻¹.det * (idxSign β : R) * (idxSign α : R) * (A.submatrix α β).det)
          = (A⁻¹.det * A.det) * ((idxSign α : R) * (idxSign α : R)) *
              ((idxSign β : R) * (idxSign β : R)) * (A.submatrix α β).det := by ring
      _ = (A.submatrix α β).det := by rw [hAinv_det]; simp
  rw [hrhs] at hstep
  exact hstep.symm

/-! ### Even-dimension half-order duality (Corollary `coro:n/2`) -/

private lemma multCompound_congr_order {k₁ k₂ n : ℕ} {R : Type*} [CommRing R]
    (hk : k₁ = k₂) (A : Matrix (Fin n) (Fin n) R) :
    Matrix.reindex (finCongr (by rw [hk])) (finCongr (by rw [hk])) (multCompound k₁ A) =
      multCompound k₂ A := by
  subst hk
  simp

/-- **Corollary `coro:n/2` (`eq:neven`)**: for an even-dimensional square matrix
`A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`,
`(U A^{(m)})ᵀ A^{(m)} U = det(A) I_r`. -/
theorem multCompound_half_duality {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (dualityMatrix m (2 * m) R * multCompound m A)ᵀ * multCompound m A *
        dualityMatrix m (2 * m) R =
      A.det • 1 := by
  have hm : m ≤ 2 * m := by omega
  have hsub : 2 * m - m = m := by omega
  have hcast : castChooseSymm hm (multCompound (2 * m - m) A) = multCompound m A := by
    rw [castChooseSymm_def]
    exact multCompound_congr_order hsub A
  calc
    (dualityMatrix m (2 * m) R * multCompound m A)ᵀ * multCompound m A *
        dualityMatrix m (2 * m) R
      = (multCompound m A)ᵀ *
          ((dualityMatrix m (2 * m) R)ᵀ * castChooseSymm hm (multCompound (2 * m - m) A) *
            dualityMatrix m (2 * m) R) := by
        rw [hcast, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = A.det • 1 := multCompound_transpose_mul_duality_conj hm A

/-! ### Concrete examples (`eax:n4k2`, `eq:simpleu`, `Q(3, 4)`, `eq:U3`) -/

private lemma lexEmbEquiv_eq_of_strictMono {k n : ℕ} (e : Fin (n.choose k) → (Fin k ↪o Fin n))
    (he : ∀ i j : Fin (n.choose k), i < j → lexLT (e i) (e j)) :
    ∀ i : Fin (n.choose k), lexEmbEquiv k n i = e i := by
  have hmono : StrictMono (fun i : Fin (n.choose k) ↦ (lexEmbEquiv k n).symm (e i)) := by
    intro i j hij
    rw [lexEmbEquiv_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact he i j hij
  intro i
  have hid := strictMono_fin_eq_id hmono i
  simpa using congrArg (lexEmbEquiv k n) hid.symm

/-- Explicit enumeration of `Q(1, n) = ((0), (1), …, (n - 1))`. -/
theorem lexEmbEquiv_one_apply (n : ℕ) (i : Fin (n.choose 1)) :
    lexEmbEquiv 1 n i 0 = finCongr (Nat.choose_one_right n) i := by
  let e : Fin (n.choose 1) → (Fin 1 ↪o Fin n) := fun a ↦
    OrderEmbedding.ofStrictMono (fun _ ↦ finCongr (Nat.choose_one_right n) a) (by
      intro x y hxy
      omega)
  have he : ∀ i j : Fin (n.choose 1), i < j → lexLT (e i) (e j) := by
    intro i j hij
    rw [lexLT_iff]
    refine ⟨0, fun r hr ↦ by omega, ?_⟩
    simpa [e] using hij
  have h := lexEmbEquiv_eq_of_strictMono e he i
  rw [h]
  rfl

/-- Reindexing the first-order multiplicative compound `A^{(1)}` by `Nat.choose_one_right`
recovers `A`. -/
theorem reindex_multCompound_one {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix.reindex (finCongr (Nat.choose_one_right n)) (finCongr (Nat.choose_one_right n))
        (multCompound 1 A) = A := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, multCompound_one_order_apply,
    lexEmbEquiv_one_apply, lexEmbEquiv_one_apply]
  simp

/-- **Example `eq:simpleu`**: for `k = 1`, the duality matrix `U(1, n)` has entries `(-1)^{j + 1}`
on the anti-diagonal `i + j + 1 = n` and `0` elsewhere. -/
theorem example_dualityMatrix_1 (n : ℕ) (R : Type*) [CommRing R]
    (i j : Fin (n.choose 1)) :
    dualityMatrix 1 n R i j =
      if i.val + j.val + 1 = n then (-1 : R) ^ (j.val + 1) else 0 := by
  rw [dualityMatrix_apply]
  have hc : (i.val + j.val + 1 = n.choose 1) ↔ (i.val + j.val + 1 = n) :=
    iff_of_eq (congrArg (i.val + j.val + 1 = ·) (Nat.choose_one_right n))
  simp only [hc]
  split_ifs with h
  · rw [idxSign_def, Fin.sum_univ_one, lexEmbEquiv_one_apply]
    simp
  · rfl

private def mkEmb2 {n : ℕ} (a b : Fin n) (hab : a < b) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)

private def mkEmb3 {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b, c] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lt_trans hab hbc])

/-- **Example `eax:n4k2`**: explicit `6 × 6` duality matrix `U(2, 4)`. -/
theorem example_dualityMatrix_2_4 :
    dualityMatrix 2 4 ℤ =
      Matrix.of ![![0, 0, 0, 0, 0, -1],
                  ![0, 0, 0, 0, 1, 0],
                  ![0, 0, 0, -1, 0, 0],
                  ![0, 0, -1, 0, 0, 0],
                  ![0, 1, 0, 0, 0, 0],
                  ![-1, 0, 0, 0, 0, 0]] := by
  let e : Fin 6 → (Fin 2 ↪o Fin 4) :=
    ![mkEmb2 0 1 (by decide), mkEmb2 0 2 (by decide), mkEmb2 0 3 (by decide),
      mkEmb2 1 2 (by decide), mkEmb2 1 3 (by decide), mkEmb2 2 3 (by decide)]
  have he : ∀ i j : Fin 6, i < j → lexLT (e i) (e j) := by
    intro i j hij
    rw [lexLT_iff]
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    all_goals
      first
      | exact ⟨0, fun r hr ↦ by omega, by decide⟩
      | exact ⟨1, fun r hr ↦ by fin_cases r <;> (try exact absurd hr (by decide)); rfl,
          by decide⟩
  have hlex : ∀ j : Fin 6, lexEmbEquiv 2 4 j = e j :=
    lexEmbEquiv_eq_of_strictMono (k := 2) (n := 4) e he
  ext i j
  rw [dualityMatrix_apply, hlex j, idxSign_def]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit example for `n = 4, k = 3`: `Q(3, 4)` and `Q(1, 4)` agree with the
complement-reversal duality `eq:qnkdi`. -/
theorem example_lexEmbEquiv_3_4 :
    (∀ i : Fin 4,
      (fun r : Fin 3 ↦ lexEmbEquiv 3 4 i r) =
        ![![(0 : Fin 4), 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]] i) ∧
    (∀ i : Fin 4, lexEmbEquiv 1 4 i 0 = i) ∧
    (∀ i : Fin 4, complEmb (lexEmbEquiv 3 4 i) = lexEmbEquiv 1 4 i.rev) := by
  let e : Fin 4 → (Fin 3 ↪o Fin 4) :=
    ![mkEmb3 0 1 2 (by decide) (by decide), mkEmb3 0 1 3 (by decide) (by decide),
      mkEmb3 0 2 3 (by decide) (by decide), mkEmb3 1 2 3 (by decide) (by decide)]
  have he : ∀ i j : Fin 4, i < j → lexLT (e i) (e j) := by
    intro i j hij
    rw [lexLT_iff]
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    all_goals
      first
      | exact ⟨0, fun r hr ↦ by omega, by decide⟩
      | exact ⟨1, fun r hr ↦ by fin_cases r <;> (try exact absurd hr (by decide)); rfl,
          by decide⟩
      | exact ⟨2, fun r hr ↦ by fin_cases r <;> (try exact absurd hr (by decide)) <;> rfl,
          by decide⟩
  have hlex3 : ∀ i : Fin 4, lexEmbEquiv 3 4 i = e i :=
    lexEmbEquiv_eq_of_strictMono (k := 3) (n := 4) e he
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hlex3 i]
    fin_cases i <;> rfl
  · intro i
    have h1 := lexEmbEquiv_one_apply 4 i
    exact h1.trans (Fin.ext rfl)
  · intro i
    exact (lexEmbEquiv_compl_eq_rev (by omega : 3 ≤ 4) i).symm

/-- **Example `eq:U3`, `eq:a1a2a3`**: for `n = 3, k = 2`,
`U(2, 3) = ![![0, 0, -1], ![0, 1, 0], ![-1, 0, 0]]`, and for `A = diag(a₁, a₂, a₃)`,
`A^{(2)} = diag(a₁ a₂, a₁ a₃, a₂ a₃)`, `A^{(1)} = A`, `Uᵀ A U = diag(a₃, a₂, a₁)`, and
`(A^{(2)})ᵀ (Uᵀ A U) = (a₁ a₂ a₃) I₃`. -/
theorem example_multCompound_duality_3_2 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    let U : Matrix (Fin 3) (Fin 3) R := dualityMatrix 2 3 R
    let A : Matrix (Fin 3) (Fin 3) R := Matrix.diagonal ![a₁, a₂, a₃]
    let A2 : Matrix (Fin 3) (Fin 3) R := multCompound 2 A
    let A1 : Matrix (Fin 3) (Fin 3) R := castChooseSymm (by omega : 2 ≤ 3) (multCompound (3 - 2) A)
    U = Matrix.of ![![0, 0, -1], ![0, 1, 0], ![-1, 0, 0]] ∧
    A2 = Matrix.diagonal ![a₁ * a₂, a₁ * a₃, a₂ * a₃] ∧
    A1 = A ∧
    Uᵀ * A * U = Matrix.diagonal ![a₃, a₂, a₁] ∧
    A2ᵀ * (Uᵀ * A * U) = (a₁ * a₂ * a₃) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  intro U A A2 A1
  let e : Fin 3 → (Fin 2 ↪o Fin 3) :=
    ![mkEmb2 0 1 (by decide), mkEmb2 0 2 (by decide), mkEmb2 1 2 (by decide)]
  have he : ∀ i j : Fin 3, i < j → lexLT (e i) (e j) := by
    intro i j hij
    rw [lexLT_iff]
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    all_goals
      first
      | exact ⟨0, fun r hr ↦ by omega, by decide⟩
      | exact ⟨1, fun r hr ↦ by fin_cases r <;> (try exact absurd hr (by decide)); rfl,
          by decide⟩
  have hlex : ∀ i : Fin 3, lexEmbEquiv 2 3 i = e i :=
    lexEmbEquiv_eq_of_strictMono (k := 2) (n := 3) e he
  have hU_int : dualityMatrix 2 3 ℤ =
      Matrix.of ![![0, 0, -1], ![0, 1, 0], ![-1, 0, 0]] := by
    ext i j
    rw [dualityMatrix_apply, hlex j, idxSign_def]
    fin_cases i <;> fin_cases j <;> decide
  have hU : U = Matrix.of ![![0, 0, -1], ![0, 1, 0], ![-1, 0, 0]] := by
    have hmap : dualityMatrix 2 3 R = (dualityMatrix 2 3 ℤ).map (Int.castRingHom R) := by
      ext i j
      rw [Matrix.map_apply, dualityMatrix_apply, dualityMatrix_apply]
      split_ifs <;> simp
    have hU' : U = (Matrix.of ![![(0 : ℤ), 0, -1], ![0, 1, 0], ![-1, 0, 0]]).map
        (Int.castRingHom R) := by
      change dualityMatrix 2 3 R = _
      rw [hmap, hU_int]
      rfl
    rw [hU']
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.map]
        norm_num
  have hA2 : A2 = Matrix.diagonal ![a₁ * a₂, a₁ * a₃, a₂ * a₃] := by
    change multCompound 2 (Matrix.diagonal ![a₁, a₂, a₃]) = _
    rw [multCompound_diagonal]
    congr 1
    ext i
    rw [hlex i, Fin.prod_univ_two]
    fin_cases i <;> rfl
  have hA1 : A1 = A := by
    change castChooseSymm (by omega : 2 ≤ 3) (multCompound 1 A) = A
    rw [castChooseSymm_def]
    exact reindex_multCompound_one A
  have hUAU : Uᵀ * A * U = Matrix.diagonal ![a₃, a₂, a₁] := by
    rw [hU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hU, hA2, hA1, hUAU, ?_⟩
  rw [hA2, hUAU, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end Papers.arxiv_2209_01046
