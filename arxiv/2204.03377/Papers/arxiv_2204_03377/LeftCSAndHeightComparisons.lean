module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Miller, "The $\mathcal{R}$-height of
   semigroups and their bi-ideals", arXiv:2204.03377, https://arxiv.org/abs/2204.03377v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03377.LeftCSSemigroup
public import PaperLib.GroupTheory.Semigroup.FiniteStructure
import Mathlib.Data.Fintype.Card

/-!
# Left-Ideal Completely Simple Kernel Witness and Height Comparisons (Sections 4–5)

This module formalizes the remaining results of Section 4 (`sec:attainbounds`) and all of
Section 5 (`sec:conclusion`) of Craig Miller, *"The $\mathcal{R}$-height of semigroups and their
bi-ideals"* (`arXiv:2204.03377v2`, `main.tex:418, 658-755`), establishing:
- Question (5) and Theorem `\label{thm:leftideal,CS}` (`leftCSZeroIdeal`, `leftCSIdeal_eq_sdiff`,
  `greenRLE_leftCSElem_iff`, `fig_leftCS_rClasses`, `fig_leftCS_poset_order`,
  `rHeight_leftCSSemigroup`, `thm_leftIdeal_cs`,
  `exists_finite_leftIdeal_cs_rHeight_eq_two_mul_sub_one`);
- Figure `\label{fig:leftideal,CS,n=2}` (`fig_leftCS_n2`);
- Section 5 comparisons (`stable_rHeight_le_jHeight`, `fullTrans_fin_heights`,
  `greenJLE_leftCSElem_iff`, `leftCSSemigroup_jClasses_chain`, `leftCSSemigroup_stable_jHeight`,
  `bicyclicMonoid_jHeight_one_rHeight_top`, `JHeightUpperBoundInTermsOfRHeightProblem`,
  `BiIdealFiniteJHeightProblem`, `inverseSemigroup_heights_eq_idempotentHeight`).

All results depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03377

open Semigroup

/-! ### 1. Zero Kernel and Presentation Multiplication Helpers -/

section LeftCSHelpers

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma enat_two_mul_sub_one (n : ℕ) : ((2 * n - 1 : ℕ) : ℕ∞) = 2 * (n : ℕ∞) - 1 := by
  rw [ENat.natCast_sub]; simp [Nat.cast_mul]

private lemma chain_greenRLT_of_step {T : Type*} [Semigroup T] {m : ℕ} (f : Fin m → T)
    (hstep : ∀ i : ℕ, (hi : i + 1 < m) → GreenRLE (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) ∧
      ¬ GreenRLE (f ⟨i + 1, hi⟩) (f ⟨i, by omega⟩)) :
    ∀ ⦃i j : Fin m⦄, i < j → GreenRLE (f i) (f j) ∧ ¬ GreenRLE (f j) (f i) := by
  have aux : ∀ d (i j : Fin m), j.1 = i.1 + 1 + d →
      GreenRLE (f i) (f j) ∧ ¬ GreenRLE (f j) (f i) := by
    intro d; induction d with
    | zero =>
      intro i j hd; have hi1 : i.1 + 1 < m := by have := j.isLt; omega
      simpa [show j = ⟨i.1 + 1, hi1⟩ from Fin.ext (by omega)] using hstep i.1 hi1
    | succ d ih =>
      intro i j hd; have hi1 : i.1 + 1 < m := by have := j.isLt; omega
      exact greenRLT_trans (hstep i.1 hi1) (ih ⟨i.1 + 1, hi1⟩ j (by dsimp; omega))
  intro i j hij; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  exact aux d i j (by omega)

private lemma mul_right_preserves {n : ℕ} (P : LeftCSSemigroup n → Prop) (h0 : P 0)
    (hstep : ∀ x, P x → ∀ g : LeftCSGen, P (x * leftCSOf n g)) {a : LeftCSSemigroup n}
    (ha : P a) (s : LeftCSSemigroup n) : P (a * s) := by
  induction s using PresentedSemigroupWithZero.inductionOn with | h w =>
  cases w with
  | zero => rw [PresentedSemigroupWithZero.mk_zero, mul_zero]; exact h0
  | coe fw =>
    induction fw using FreeSemigroup.recOnMul generalizing a with
    | ih1 g => exact hstep a ha g
    | ih2 _ _ ih₁ ih₂ => rw [WithZero.coe_mul, map_mul, ← mul_assoc]; exact ih₂ (ih₁ ha)

private lemma mul_left_preserves {n : ℕ} (P : LeftCSSemigroup n → Prop) (h0 : P 0)
    (hstep : ∀ x, P x → ∀ g : LeftCSGen, P (leftCSOf n g * x)) (s : LeftCSSemigroup n)
    {a : LeftCSSemigroup n} (ha : P a) : P (s * a) := by
  induction s using PresentedSemigroupWithZero.inductionOn with | h w =>
  cases w with
  | zero => rw [PresentedSemigroupWithZero.mk_zero, zero_mul]; exact h0
  | coe fw =>
    induction fw using FreeSemigroup.recOnMul generalizing a with
    | ih1 g => exact hstep a ha g
    | ih2 _ _ ih₁ ih₂ => rw [WithZero.coe_mul, map_mul, mul_assoc]; exact ih₁ (ih₂ ha)

/-- The singleton zero ideal `{0}` of `LeftCSSemigroup n`. -/
def leftCSZeroIdeal (n : ℕ) : TwoSidedIdeal (LeftCSSemigroup n) where
  carrier := {0}
  mul_mem' := by rintro a b rfl _; simp
  mul_left_mem' := by rintro s a rfl; simp
  mul_right_mem' := by rintro a s rfl; simp

/-- Membership characterization for `leftCSZeroIdeal n`. -/
@[simp] theorem mem_leftCSZeroIdeal_iff {n : ℕ} {s : LeftCSSemigroup n} :
    s ∈ leftCSZeroIdeal n ↔ s = 0 := Iff.rfl

/-- The zero ideal `{0}` of `LeftCSSemigroup n` is completely simple. -/
theorem isCompletelySimple_leftCSZeroIdeal (n : ℕ) : IsCompletelySimple (leftCSZeroIdeal n) :=
  ⟨⟨⟨0, rfl⟩⟩, isSimple_iff_forall_exists_mul_mul.mpr fun a b ↦
      ⟨a, a, Subtype.ext (by simp [show a.1 = 0 from a.2, show b.1 = 0 from b.2])⟩,
    ⟨0, rfl⟩, Subtype.ext (zero_mul 0), fun f _ _ _ ↦ Subtype.ext f.2⟩

/-- The zero ideal `{0}` is the kernel of `LeftCSSemigroup n`. -/
theorem isKernel_leftCSZeroIdeal (n : ℕ) : IsKernel (LeftCSSemigroup n) (leftCSZeroIdeal n) :=
  twoSidedIdeal_isKernel_of_isCompletelySimple (isCompletelySimple_leftCSZeroIdeal n)

/-- Zero is below every element of `LeftCSSemigroup n` in Green's $\le_{\mathcal{R}}$ order. -/
theorem greenRLE_zero_leftCS (n : ℕ) (a : LeftCSSemigroup n) : GreenRLE 0 a :=
  greenRLE_iff.mpr ⟨(0 : LeftCSSemigroup n), by rw [← WithOne.coe_mul, mul_zero]⟩

/-- Only `0` satisfies `a ≤_R 0` in `LeftCSSemigroup n`. -/
theorem greenRLE_zero_iff_leftCS {n : ℕ} {a : LeftCSSemigroup n} : GreenRLE a 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact GreenRLE.refl 0⟩
  obtain ⟨u, hu⟩ := greenRLE_iff.mp h
  cases u with
  | one => rw [mul_one, WithOne.coe_inj] at hu; exact hu.symm
  | coe _ => rw [← WithOne.coe_mul, zero_mul, WithOne.coe_inj] at hu; exact hu.symm

/-- Zero is below every element of `LeftCSSemigroup n` in Green's $\le_{\mathcal{J}}$ order. -/
theorem greenJLE_zero_leftCS (n : ℕ) (a : LeftCSSemigroup n) : GreenJLE 0 a :=
  (greenRLE_zero_leftCS n a).greenJLE

/-- Only `0` satisfies `a ≤_J 0` in `LeftCSSemigroup n`. -/
theorem greenJLE_zero_iff_leftCS {n : ℕ} {a : LeftCSSemigroup n} : GreenJLE a 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact GreenJLE.refl 0⟩
  obtain ⟨u, v, huv⟩ := greenJLE_iff.mp h
  cases u <;> cases v <;> simp [← WithOne.coe_mul] at huv <;> exact huv.symm

private lemma leftCSOf_y_mul_y (n : ℕ) : leftCSOf n .y * leftCSOf n .y = 0 := by
  have hmem : (↑(FreeSemigroup.of LeftCSGen.y * FreeSemigroup.of LeftCSGen.y),
      (0 : WithZero (FreeSemigroup LeftCSGen))) ∈ leftCSRels n := by simp [leftCSRels_def]
  have hm := (PresentedSemigroupWithZero.mk_eq_mk_of_mem hmem).trans
    (PresentedSemigroupWithZero.mk_zero (R := leftCSRels n))
  simpa only [leftCSOf_def, PresentedSemigroupWithZero.of_def, WithZero.coe_mul, map_mul] using hm

/-- Zero belongs to `leftCSIdeal n` (via $y^2 = 0$). -/
theorem zero_mem_leftCSIdeal (n : ℕ) : (0 : LeftCSSemigroup n) ∈ leftCSIdeal n := by
  have hy : leftCSOf n .y ∈ leftCSIdeal n := LeftIdeal.subset_span _ (Or.inr rfl)
  simpa only [leftCSOf_y_mul_y] using (leftCSIdeal n).mul_left_mem (leftCSOf n .y) hy

end LeftCSHelpers

/-! ### 2. Characterization of `leftCSIdeal n`, $\mathcal{R}$-Order, and `thm:leftideal,CS` -/

section LeftIdealAndROrder

private lemma leftCSElem_zero_mem_ideal {n : ℕ} :
    ∀ (m : ℕ) (hm : m < n - 1) (c : Fin 2), leftCSElem n 0 ⟨m, hm⟩ c ∈ leftCSIdeal n := by
  have hx : leftCSOf n .x ∈ leftCSIdeal n := LeftIdeal.subset_span _ (Or.inl rfl)
  have hy : leftCSOf n .y ∈ leftCSIdeal n := LeftIdeal.subset_span _ (Or.inr rfl)
  intro m hm c; induction m with
  | zero =>
    rcases fin2_cases c with rfl | rfl
    · simpa only [(leftCSElem_k0_eq hm).1] using hx
    · simpa only [(leftCSElem_k0_eq hm).2.1] using (leftCSIdeal n).mul_left_mem _ hy
  | succ m ih =>
    have hm' : m < n - 1 := by omega
    have hmul := leftCSOf_mul_leftCSElem n .x 0 ⟨m, hm'⟩ c
    simp only [Fin.val_zero, ↓reduceIte, hm, ↓reduceDIte] at hmul
    rw [← hmul]; exact (leftCSIdeal n).mul_left_mem (leftCSOf n .x) (ih hm')

private lemma leftCSElem_ne_forbidden {n : ℕ} (hn : 2 ≤ n) (h0n : 0 < n - 1)
    {r : Fin 3} {k : Fin (n - 1)} {c : Fin 2}
    (hr1 : ¬ (r.1 = 2 ∧ k.1 = 0 ∧ c.1 = 0)) (hr2 : ¬ (r.1 = 1 ∧ k.1 = 0 ∧ c.1 = 1)) :
    leftCSElem n r k c ≠ leftCSElem n 2 ⟨0, h0n⟩ 0 ∧
      leftCSElem n r k c ≠ leftCSElem n 1 ⟨0, h0n⟩ 1 :=
  ⟨fun h ↦ let ⟨hr, hk, hc⟩ := (leftCSElem_inj hn).mp h
     hr1 ⟨by simp [hr], by simp [hk], by simp [hc]⟩,
   fun h ↦ let ⟨hr, hk, hc⟩ := (leftCSElem_inj hn).mp h
     hr2 ⟨by simp [hr], by simp [hk], by simp [hc]⟩⟩

/-- Exact characterization of $A = S^1 \{x, y\} = S \setminus \{z, yz\}$ for $n \ge 2$. -/
theorem leftCSIdeal_eq_sdiff {n : ℕ} (hn : 2 ≤ n) :
    (leftCSIdeal n : Set (LeftCSSemigroup n)) =
      ({leftCSOf n .z, leftCSOf n .y * leftCSOf n .z} : Set (LeftCSSemigroup n))ᶜ := by
  have h0n : 0 < n - 1 := by omega
  have hkeq := leftCSElem_k0_eq h0n
  let P : LeftCSSemigroup n → Prop := fun s ↦
    s ≠ leftCSElem n 2 ⟨0, h0n⟩ 0 ∧ s ≠ leftCSElem n 1 ⟨0, h0n⟩ 1
  have hP0 : P 0 :=
    ⟨(leftCSElem_ne_zero hn 2 ⟨0, h0n⟩ 0).symm, (leftCSElem_ne_zero hn 1 ⟨0, h0n⟩ 1).symm⟩
  have hPstep : ∀ s, P s → ∀ g : LeftCSGen, P (leftCSOf n g * s) := by
    intro s hs g
    rcases exists_leftCSElem_or_zero hn s with rfl | ⟨r, k, c, rfl⟩
    · simpa only [mul_zero] using hP0
    · rw [leftCSOf_mul_leftCSElem]
      cases g <;> rcases fin3_cases r with rfl | rfl | rfl <;>
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      all_goals try exact hP0
      all_goals try (split_ifs <;> first
        | exact hP0
        | (refine leftCSElem_ne_forbidden hn h0n ?_ ?_ <;> (simp; done)))
      · by_cases hk0 : k.1 = 0
        · simp only [hk0, ↓reduceIte]; refine leftCSElem_ne_forbidden hn h0n (by simp) ?_
          rintro ⟨_, _, hc⟩; obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
          obtain rfl : c = 0 := Fin.ext (by dsimp at hc; omega); exact hs.1 rfl
        · simp only [hk0,
          ↓reduceIte]; exact leftCSElem_ne_forbidden hn h0n (by simp) (by simp [hk0])
      · by_cases hk0 : k.1 = 0
        · simp only [hk0, ↓reduceIte]; refine leftCSElem_ne_forbidden hn h0n ?_ (by simp)
          rintro ⟨_, _, hc⟩; obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
          obtain rfl : c = 1 := Fin.ext (by dsimp at hc; omega); exact hs.2 rfl
        · simp only [hk0,
          ↓reduceIte]; exact leftCSElem_ne_forbidden hn h0n (by simp [hk0]) (by simp)
  ext s
  simp only [SetLike.mem_coe, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hs; rw [leftCSIdeal_def, LeftIdeal.mem_span_iff] at hs
    rcases hs with ⟨gen, hgen, u, hu⟩
    have hPgen : P gen := by
      rcases hgen with rfl | rfl
      · rw [← hkeq.1]; exact leftCSElem_ne_forbidden hn h0n (by simp) (by simp)
      · rw [← hkeq.2.2.1]; exact leftCSElem_ne_forbidden hn h0n (by simp) (by simp)
    have hPs : P s := by
      cases u with
      | one => rw [one_mul, WithOne.coe_inj] at hu; rwa [← hu]
      | coe w =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; rw [← hu]
        exact mul_left_preserves P hP0 hPstep w hPgen
    rw [← hkeq.2.2.2.1, ← hkeq.2.2.2.2.1]; rintro (rfl | rfl); exacts [hPs.1 rfl, hPs.2 rfl]
  · intro hnot
    rcases exists_leftCSElem_or_zero hn s with rfl | ⟨r, k, c, rfl⟩
    · exact zero_mem_leftCSIdeal n
    · have hy : leftCSOf n .y ∈ leftCSIdeal n := LeftIdeal.subset_span _ (Or.inr rfl)
      have hz_pos : ∀ k' : Fin (n - 1), k'.1 ≠ 0 → leftCSElem n 2 k' c ∈ leftCSIdeal n := by
        intro k' hk0; have hkm : k'.1 - 1 < n - 1 := by omega
        have hz := leftCSOf_mul_leftCSElem n .z 0 ⟨k'.1 - 1, hkm⟩ c
        simp only [Fin.val_zero, ↓reduceIte, show k'.1 - 1 + 1 < n - 1 by omega, ↓reduceDIte] at hz
        rw [show k' = ⟨k'.1 - 1 + 1, by omega⟩ from Fin.ext (by dsimp; omega), ← hz]
        exact (leftCSIdeal n).mul_left_mem _ (leftCSElem_zero_mem_ideal _ hkm c)
      rcases fin3_cases r with rfl | rfl | rfl
      · exact leftCSElem_zero_mem_ideal k.1 k.isLt c
      · by_cases hk0 : k.1 = 0
        · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
          rcases fin2_cases c with rfl | rfl
          · simpa only [hkeq.2.2.1] using hy
          · exact False.elim (hnot (Or.inr hkeq.2.2.2.1))
        · have hmul := leftCSOf_mul_leftCSElem n .y 2 k c
          simp only [Fin.val_two, ↓reduceIte, hk0] at hmul
          rw [← hmul]; exact (leftCSIdeal n).mul_left_mem _ (hz_pos k hk0)
      · by_cases hk0 : k.1 = 0
        · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
          rcases fin2_cases c with rfl | rfl
          · exact False.elim (hnot (Or.inl hkeq.2.2.2.2.1))
          · simpa only [hkeq.2.2.2.2.2] using (leftCSIdeal n).mul_left_mem (leftCSOf n .z) hy
        · exact hz_pos k hk0

private def RMonotone {n : ℕ} (r₀ : Fin 3) (k₀ : Fin (n - 1)) (x : LeftCSSemigroup n) : Prop :=
  x = 0 ∨ ∃ k c, x = leftCSElem n r₀ k c ∧ k₀.1 ≤ k.1

private lemma greenRLE_leftCSElem_same_k {n : ℕ} (r : Fin 3) (k : Fin (n - 1)) (c₁ c₂ : Fin 2) :
    GreenRLE (leftCSElem n r k c₁) (leftCSElem n r k c₂) := by
  have h01 : GreenRLE (leftCSElem n r k 0) (leftCSElem n r k 1) ∧
      GreenRLE (leftCSElem n r k 1) (leftCSElem n r k 0) := by
    by_cases h10 : r.1 = 1 ∧ k.1 = 0
    · obtain rfl : r = 1 := Fin.ext h10.1
      exact ⟨(by simpa [h10.2] using leftCSElem_mul_y n 1 k 1) ▸ greenRLE_mul_right _ _,
        (by simpa [h10.2] using leftCSElem_mul_z n 1 k 0) ▸ greenRLE_mul_right _ _⟩
    · exact ⟨(by simpa [h10] using leftCSElem_mul_z n r k 1) ▸ greenRLE_mul_right _ _,
        (by simpa [h10] using leftCSElem_mul_y n r k 0) ▸ greenRLE_mul_right _ _⟩
  rcases fin2_cases c₁ with rfl | rfl <;> rcases fin2_cases c₂ with rfl | rfl
  exacts [GreenRLE.refl _, h01.1, h01.2, GreenRLE.refl _]

private lemma greenRLE_leftCSElem_step {n : ℕ} (r : Fin 3) (k : Fin (n - 1))
    (hk : k.1 + 1 < n - 1) : GreenRLE (leftCSElem n r ⟨k.1 + 1, hk⟩ 0) (leftCSElem n r k 0) := by
  by_cases h10 : r.1 = 1 ∧ k.1 = 0
  · obtain rfl : r = 1 := Fin.ext h10.1
    have hstep : leftCSElem n 1 k 1 * leftCSOf n .x = leftCSElem n 1 ⟨k.1 + 1, hk⟩ 0 := by
      have hmul := leftCSElem_mul_x n 1 k 1
      simp only [Fin.val_one, h10.2, and_self, ↓reduceIte, show 1 < n - 1 by omega,
        ↓reduceDIte] at hmul
      rw [hmul]; congr 1; exact Fin.ext (by simp [h10.2])
    exact (hstep ▸ greenRLE_mul_right _ _).trans (greenRLE_leftCSElem_same_k 1 k 1 0)
  · have hstep : leftCSElem n r k 0 * leftCSOf n .x = leftCSElem n r ⟨k.1 + 1, hk⟩ 0 := by
      simpa [h10, hk] using leftCSElem_mul_x n r k 0
    rw [← hstep]; exact greenRLE_mul_right _ _

/-- Characterization of Green's $\le_{\mathcal{R}}$ preorder on nonzero normal forms in
`LeftCSSemigroup n`. -/
theorem greenRLE_leftCSElem_iff {n : ℕ} (hn : 2 ≤ n) {r₁ r₂ : Fin 3} {k₁ k₂ : Fin (n - 1)}
    {c₁ c₂ : Fin 2} :
    GreenRLE (leftCSElem n r₁ k₁ c₁) (leftCSElem n r₂ k₂ c₂) ↔ r₁ = r₂ ∧ k₂.1 ≤ k₁.1 := by
  constructor
  · intro h; obtain ⟨u, hu⟩ := greenRLE_iff.mp h
    cases u with
    | one =>
      rw [mul_one, WithOne.coe_inj] at hu
      obtain ⟨rfl, hk, _⟩ := (leftCSElem_inj hn).mp hu; exact ⟨rfl, hk ▸ le_rfl⟩
    | coe s =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have hstep : ∀ x, RMonotone r₂ k₂ x →
          ∀ g : LeftCSGen, RMonotone r₂ k₂ (x * leftCSOf n g) := by
        rintro x (rfl | ⟨k, c, rfl, hk⟩) g
        · rw [zero_mul]; exact Or.inl rfl
        · (cases g <;> [rw [leftCSElem_mul_x]; rw [leftCSElem_mul_y]; rw [leftCSElem_mul_z]]) <;>
            split_ifs with h10
          all_goals first
            | exact Or.inl rfl
            | exact Or.inr ⟨_, _, rfl, by (try dsimp); omega⟩
            | (obtain rfl : r₂ = 1 := Fin.ext h10.1
               exact Or.inr ⟨_, _, rfl, by (try dsimp); omega⟩)
      have hmon := mul_right_preserves (RMonotone r₂ k₂) (Or.inl rfl) hstep
        (Or.inr ⟨k₂, c₂, rfl, le_rfl⟩) s
      rw [hu] at hmon
      rcases hmon with h0 | ⟨k, c, hEq, hk⟩
      · exact absurd h0 (leftCSElem_ne_zero hn _ _ _)
      · obtain ⟨rfl, rfl, _⟩ := (leftCSElem_inj hn).mp hEq; exact ⟨rfl, hk⟩
  · rintro ⟨rfl, hk⟩; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have h0 : ∀ (d : ℕ) (k₁ : Fin (n - 1)), k₁.1 = k₂.1 + d →
        GreenRLE (leftCSElem n r₁ k₁ 0) (leftCSElem n r₁ k₂ 0) := by
      intro d; induction d with
      | zero => intro k₁ hk₁; obtain rfl : k₁ = k₂ := Fin.ext (by omega); exact GreenRLE.refl _
      | succ d ih =>
        intro k₁ hk₁; let km : Fin (n - 1) := ⟨k₂.1 + d, by have := k₁.isLt; omega⟩
        have hkm1 : km.1 + 1 < n - 1 := by have := k₁.isLt; dsimp [km]; omega
        rw [show k₁ = ⟨km.1 + 1, hkm1⟩ from Fin.ext (by dsimp [km]; omega)]
        exact (greenRLE_leftCSElem_step r₁ km hkm1).trans (ih km rfl)
    exact (greenRLE_leftCSElem_same_k r₁ k₁ c₁ 0).trans
      ((h0 d k₁ hd).trans (greenRLE_leftCSElem_same_k r₁ k₂ 0 c₂))

/-- Each $\mathcal{R}_S$-class $R_{k+1}, S_{k+1}, T_{k+1}$ ($r = 0, 1, 2$) in
Figure `\label{fig:leftideal,CS}`. -/
@[expose] def leftCSRClassSet (n : ℕ) (r : Fin 3) (k : Fin (n - 1)) : Set (LeftCSSemigroup n) :=
  {leftCSElem n r k 0, leftCSElem n r k 1}

/-- Definitional unfolding of `leftCSRClassSet`. -/
lemma leftCSRClassSet_def (n : ℕ) (r : Fin 3) (k : Fin (n - 1)) :
    leftCSRClassSet n r k = {leftCSElem n r k 0, leftCSElem n r k 1} := rfl

/-- Each block `leftCSRClassSet n r k` is an $\mathcal{R}_S$-class, and `{0}` is a singleton
$\mathcal{R}_S$-class (`fig:leftideal,CS`). -/
theorem fig_leftCS_rClasses {n : ℕ} (hn : 2 ≤ n) :
    (∀ (r : Fin 3) (k : Fin (n - 1)),
      leftCSRClassSet n r k = greenRClass (leftCSElem n r k 0)) ∧
    ({0} : Set (LeftCSSemigroup n)) = greenRClass 0 := by
  refine ⟨fun r k ↦ Set.ext fun s ↦ ?_, Set.ext fun s ↦ ?_⟩
  · rw [leftCSRClassSet_def]; constructor
    · rintro (rfl | rfl)
      · exact GreenR.refl _
      · exact ⟨greenRLE_leftCSElem_same_k r k 1 0, greenRLE_leftCSElem_same_k r k 0 1⟩
    · intro hs; rcases exists_leftCSElem_or_zero hn s with rfl | ⟨r', k', c', rfl⟩
      · exact absurd (greenRLE_zero_iff_leftCS.mp hs.2) (leftCSElem_ne_zero hn r k 0)
      · have h1 := (greenRLE_leftCSElem_iff hn).mp hs.1
        have h2 := (greenRLE_leftCSElem_iff hn).mp hs.2
        obtain rfl : r' = r := h1.1; obtain rfl : k' = k := Fin.ext (le_antisymm h2.2 h1.2)
        rcases fin2_cases c' with rfl | rfl <;> simp
  · rw [mem_greenRClass_iff, Set.mem_singleton_iff]
    exact ⟨by rintro rfl; exact GreenR.refl 0, fun h ↦ greenRLE_zero_iff_leftCS.mp h.1⟩

/-- Vertical chains and inter-row incomparability in Figure `\label{fig:leftideal,CS}`. -/
theorem fig_leftCS_poset_order {n : ℕ} (hn : 2 ≤ n) :
    (∀ (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2),
      GreenRLE (0 : LeftCSSemigroup n) (leftCSElem n r k c) ∧
        ¬ GreenRLE (leftCSElem n r k c) 0) ∧
    (∀ (r : Fin 3) {k₁ k₂ : Fin (n - 1)} (c₁ c₂ : Fin 2), k₁.1 < k₂.1 →
      GreenRLE (leftCSElem n r k₂ c₂) (leftCSElem n r k₁ c₁) ∧
        ¬ GreenRLE (leftCSElem n r k₁ c₁) (leftCSElem n r k₂ c₂)) ∧
    (∀ {r₁ r₂ : Fin 3} (k₁ k₂ : Fin (n - 1)) (c₁ c₂ : Fin 2), r₁ ≠ r₂ →
      ¬ GreenRLE (leftCSElem n r₁ k₁ c₁) (leftCSElem n r₂ k₂ c₂)) :=
  ⟨fun r k c ↦ ⟨greenRLE_zero_leftCS n _, fun h ↦
      leftCSElem_ne_zero hn r k c (greenRLE_zero_iff_leftCS.mp h)⟩,
   fun r k₁ k₂ c₁ c₂ hk ↦ ⟨(greenRLE_leftCSElem_iff hn).mpr ⟨rfl, hk.le⟩, fun h ↦
      absurd ((greenRLE_leftCSElem_iff hn).mp h).2 (by omega)⟩,
   fun k₁ k₂ c₁ c₂ hne h ↦ hne ((greenRLE_leftCSElem_iff hn).mp h).1⟩

/-- For $n \ge 2$, the semigroup `LeftCSSemigroup n` has $\mathcal{R}$-height $n$. -/
theorem rHeight_leftCSSemigroup {n : ℕ} (hn : 2 ≤ n) : rHeight (LeftCSSemigroup n) = n := by
  refine le_antisymm ?_ ?_
  · have hnot : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ rHeight (LeftCSSemigroup n) := by
      intro hle; obtain ⟨f, hf⟩ := le_rHeight_iff.mp hle
      have hf_ne : ∀ i : Fin n, f i.succ ≠ 0 := fun i h0 ↦
        (hf (Fin.succ_pos i)).2 (by rw [h0]; exact greenRLE_zero_leftCS n _)
      choose r k c hmk using fun i : Fin n ↦
        (exists_leftCSElem_or_zero hn (f i.succ)).resolve_left (hf_ne i)
      have hk_anti : StrictAnti k := fun i j hij ↦ by
        have hlt := hf (Fin.succ_lt_succ_iff.mpr hij)
        rw [hmk i, hmk j, greenRLE_leftCSElem_iff hn, greenRLE_leftCSElem_iff hn] at hlt
        exact Fin.lt_def.mpr (by omega)
      have hcard := Fintype.card_le_of_injective k hk_anti.injective
      simp only [Fintype.card_fin] at hcard; omega
    exact Order.le_of_lt_add_one (lt_of_not_ge hnot)
  · let f : Fin n → LeftCSSemigroup n := fun i ↦
      if hi : i.1 = 0 then 0 else leftCSElem n 0 ⟨(n - 1) - i.1, by omega⟩ 0
    refine le_rHeight_iff.mpr ⟨f, fun i j hij ↦ ?_⟩
    have hj : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
    by_cases hi : i.1 = 0
    · simp only [f, hi, ↓reduceDIte, hj]; exact (fig_leftCS_poset_order hn).1 0 _ 0
    · simp only [f, hi, ↓reduceDIte, hj]
      exact (fig_leftCS_poset_order hn).2.1 0 0 0 (by
        change (n - 1) - j.1 < (n - 1) - i.1; have : i.1 < j.1 := hij; omega)

private lemma leftCSElem_zero_mul_one {n : ℕ} (k k' : Fin (n - 1)) (c' : Fin 2) (hk' : 1 ≤ k'.1) :
    leftCSElem n 0 k 0 * leftCSElem n 1 k' c' =
      if h : k.1 + k'.1 < n - 1 then leftCSElem n 0 ⟨k.1 + k'.1, h⟩ c' else 0 := by
  obtain ⟨m, hm⟩ : ∃ m, k.1 = m := ⟨k.1, rfl⟩
  induction m generalizing k with
  | zero =>
    have h0n : 0 < n - 1 := by omega
    obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hm
    rw [(leftCSElem_k0_eq h0n).1, leftCSOf_mul_leftCSElem]; simp [show k'.1 ≠ 0 by omega, k'.isLt]
  | succ m ih =>
    have hm_lt : m < n - 1 := by have := k.isLt; omega
    have hstep : leftCSOf n .x * leftCSElem n 0 ⟨m, hm_lt⟩ 0 = leftCSElem n 0 k 0 := by
      have hmul := leftCSOf_mul_leftCSElem n .x 0 ⟨m, hm_lt⟩ 0
      simp only [Fin.val_zero, ↓reduceIte, show m + 1 < n - 1 by omega, ↓reduceDIte] at hmul
      rw [hmul]; exact congrArg (leftCSElem n 0 · 0) (Fin.ext (by dsimp; omega))
    rw [← hstep, mul_assoc, ih ⟨m, hm_lt⟩ rfl]; dsimp only
    by_cases hmk : m + k'.1 < n - 1
    · have hmul := leftCSOf_mul_leftCSElem n .x 0 ⟨m + k'.1, hmk⟩ c'
      simp only [Fin.val_zero, ↓reduceIte] at hmul
      simp only [hmk, ↓reduceDIte, hmul, show m + k'.1 + 1 = k.1 + k'.1 by omega]
    · simp only [hmk, ↓reduceDIte, mul_zero, show ¬ (k.1 + k'.1 < n - 1) by omega]

private lemma leftCSElem_zero_one_mul_mem_ideal_ne {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    {a : LeftCSSemigroup n} (ha : a ∈ leftCSIdeal n) :
    leftCSElem n 0 k 1 * a ≠ leftCSElem n 0 k 0 := by
  have h0n : 0 < n - 1 := by omega
  have h01 : leftCSElem n 0 k 0 * leftCSOf n .y = leftCSElem n 0 k 1 := by
    simpa using leftCSElem_mul_y n 0 k 0
  rw [← h01, mul_assoc]
  rcases exists_leftCSElem_or_zero hn a with rfl | ⟨r', k', c', rfl⟩
  · rw [mul_zero, mul_zero]; exact (leftCSElem_ne_zero hn 0 k 0).symm
  · rcases fin3_cases r' with rfl | rfl | rfl
    · have hmul : leftCSOf n .y * leftCSElem n 0 k' c' = 0 := by
        simpa using leftCSOf_mul_leftCSElem n .y 0 k' c'
      rw [hmul, mul_zero]; exact (leftCSElem_ne_zero hn 0 k 0).symm
    · have hmul : leftCSOf n .y * leftCSElem n 1 k' c' = 0 := by
        simpa using leftCSOf_mul_leftCSElem n .y 1 k' c'
      rw [hmul, mul_zero]; exact (leftCSElem_ne_zero hn 0 k 0).symm
    · by_cases hk0 : k'.1 = 0
      · obtain rfl : k' = ⟨0, h0n⟩ := Fin.ext hk0
        rcases fin2_cases c' with rfl | rfl
        · have ha' : leftCSElem n 2 ⟨0, h0n⟩ 0 ∈ (leftCSIdeal n : Set (LeftCSSemigroup n)) := ha
          rw [leftCSIdeal_eq_sdiff hn] at ha'
          exact absurd (leftCSElem_k0_eq h0n).2.2.2.2.1 (fun h ↦ ha' (Or.inl h))
        · have hmul := leftCSOf_mul_leftCSElem n .y 2 ⟨0, h0n⟩ 1
          simp only [Fin.val_two, ↓reduceIte, Fin.val_one, Nat.sub_self] at hmul
          change leftCSOf n .y * leftCSElem n 2 ⟨0, h0n⟩ 1 = leftCSElem n 1 ⟨0, h0n⟩ 0 at hmul
          rw [hmul, (leftCSElem_k0_eq h0n).2.2.1, h01]
          intro h; exact absurd ((leftCSElem_inj hn).mp h).2.2 (by decide)
      · have hmul := leftCSOf_mul_leftCSElem n .y 2 k' c'
        simp only [Fin.val_two, ↓reduceIte, hk0] at hmul
        rw [hmul, leftCSElem_zero_mul_one k k' c' (by omega)]
        split_ifs
        · intro h; have := congrArg Fin.val ((leftCSElem_inj hn).mp h).2.1; dsimp at this; omega
        · exact (leftCSElem_ne_zero hn 0 k 0).symm

/-- **Theorem**: For $n \ge 2$, `LeftCSSemigroup n` has
$\mathcal{R}$-height $n$ and its left ideal $A = S^1 \{x, y\}$ has $\mathcal{R}$-height $2n - 1$. -/
theorem thm_leftIdeal_cs {n : ℕ} (hn : 2 ≤ n) :
    rHeight (LeftCSSemigroup n) = n ∧ rHeight (leftCSIdeal n) = 2 * n - 1 := by
  have hS : rHeight (LeftCSSemigroup n) = n := rHeight_leftCSSemigroup hn
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · let _ : Nonempty (leftCSIdeal n) := ⟨⟨0, zero_mem_leftCSIdeal n⟩⟩
    have hfin : rHeight (LeftCSSemigroup n) ≠ ⊤ := by rw [hS]; simp
    have hbound := (leftIdeal_rHeight_le_two_mul_rHeight_sub_one_of_isCompletelySimple
      hfin (isCompletelySimple_leftCSZeroIdeal n) (leftCSIdeal n)).1
    rwa [hS] at hbound
  · rw [← enat_two_mul_sub_one]; let A := leftCSIdeal n
    let chain : Fin (2 * n - 1) → A := fun i ↦
      if hi0 : i.1 = 0 then ⟨0, zero_mem_leftCSIdeal n⟩
      else ⟨leftCSElem n 0 ⟨(n - 2) - (i.1 - 1) / 2, by omega⟩
        (if i.1 % 2 = 1 then 1 else 0), leftCSElem_zero_mem_ideal _ (by omega) _⟩
    have hstep : ∀ i : ℕ, (hi : i + 1 < 2 * n - 1) →
        GreenRLE (chain ⟨i, by omega⟩) (chain ⟨i + 1, hi⟩) ∧
          ¬ GreenRLE (chain ⟨i + 1, hi⟩) (chain ⟨i, by omega⟩) := by
      intro i hi; by_cases hi0 : i = 0
      · subst hi0; simp only [chain, ↓reduceDIte, Nat.zero_add, Nat.one_ne_zero]
        refine ⟨greenRLE_iff.mpr ⟨chain ⟨0, by omega⟩, by
            rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext (mul_zero _)⟩, fun h ↦ ?_⟩
        obtain ⟨u, hu⟩ := greenRLE_iff.mp h
        cases u with
        | one =>
          exact leftCSElem_ne_zero hn _ _ _
            (congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu))).symm
        | coe b =>
          have hv := congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu))
          change (0 : LeftCSSemigroup n) * b.1 = _ at hv; rw [zero_mul] at hv
          exact leftCSElem_ne_zero hn _ _ _ hv.symm
      · have hne0 : i + 1 ≠ 0 := by omega
        by_cases himod : i % 2 = 1
        · have himod1 : (i + 1) % 2 ≠ 1 := by omega
          let k : Fin (n - 1) := ⟨(n - 2) - (i + 1 - 1) / 2, by omega⟩
          have hc0 : chain ⟨i, by omega⟩ =
              ⟨leftCSElem n 0 k 1, leftCSElem_zero_mem_ideal k.1 k.isLt 1⟩ := by
            simp only [chain, hi0, ↓reduceDIte, himod, ↓reduceIte]
            exact Subtype.ext (congrArg (leftCSElem n 0 · 1) (Fin.ext (by dsimp [k]; omega)))
          have hc1 : chain ⟨i + 1, hi⟩ =
              ⟨leftCSElem n 0 k 0, leftCSElem_zero_mem_ideal k.1 k.isLt 0⟩ := by
            simp only [chain, hne0, ↓reduceDIte, himod1, ↓reduceIte]; rfl
          rw [hc0, hc1]
          refine ⟨greenRLE_iff.mpr ⟨(⟨leftCSOf n .y, LeftIdeal.subset_span _ (Or.inr rfl)⟩ : A),
              by rw [← WithOne.coe_mul, WithOne.coe_inj]
                 exact Subtype.ext (by simpa using leftCSElem_mul_y n 0 k 0)⟩, fun hle ↦ ?_⟩
          obtain ⟨u, hu⟩ := greenRLE_iff.mp hle
          cases u with
          | one => exact absurd ((leftCSElem_inj hn).mp (congrArg Subtype.val
              (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)))).2.2 (by decide)
          | coe a =>
            exact leftCSElem_zero_one_mul_mem_ideal_ne hn k a.2
              (congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu)))
        · have himod1 : (i + 1) % 2 = 1 := by omega
          let k₁ : Fin (n - 1) := ⟨(n - 2) - (i - 1) / 2, by omega⟩
          let k₂ : Fin (n - 1) := ⟨(n - 2) - (i + 1 - 1) / 2, by omega⟩
          have hk2_lt : k₂.1 + 1 < n - 1 := by dsimp [k₁, k₂]; omega
          have hc0 : chain ⟨i, by omega⟩ =
              ⟨leftCSElem n 0 k₁ 0, leftCSElem_zero_mem_ideal k₁.1 k₁.isLt 0⟩ := by
            simp only [chain, hi0, ↓reduceDIte, himod, ↓reduceIte]; rfl
          have hc1 : chain ⟨i + 1, hi⟩ =
              ⟨leftCSElem n 0 k₂ 1, leftCSElem_zero_mem_ideal k₂.1 k₂.isLt 1⟩ := by
            simp only [chain, hne0, ↓reduceDIte, himod1, ↓reduceIte]; rfl
          rw [hc0, hc1]; constructor
          · have hxA : leftCSOf n .x ∈ A := LeftIdeal.subset_span _ (Or.inl rfl)
            refine greenRLE_iff.mpr ⟨(⟨leftCSOf n .z * leftCSOf n .x,
              A.mul_left_mem _ hxA⟩ : A), ?_⟩
            rw [← WithOne.coe_mul, WithOne.coe_inj]; apply Subtype.ext
            change leftCSElem n 0 k₂ 1 * (leftCSOf n .z * leftCSOf n .x) = leftCSElem n 0 k₁ 0
            have hz : leftCSElem n 0 k₂ 1 * leftCSOf n .z = leftCSElem n 0 k₂ 0 := by
              simpa using leftCSElem_mul_z n 0 k₂ 1
            have hx := leftCSElem_mul_x n 0 k₂ 0
            simp only [Fin.val_zero, zero_ne_one, false_and, ↓reduceIte, hk2_lt, ↓reduceDIte] at hx
            rw [← mul_assoc, hz, hx]
            exact congrArg (leftCSElem n 0 · 0) (Fin.ext (by dsimp [k₁, k₂]; omega))
          · intro hle
            have hS_le : GreenRLE (leftCSElem n 0 k₂ 1) (leftCSElem n 0 k₁ 0) :=
              hle.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } :
                A →ₙ* LeftCSSemigroup n)
            have hk_le := ((greenRLE_leftCSElem_iff hn).mp hS_le).2; dsimp [k₁, k₂] at hk_le; omega
    exact le_rHeight_iff.mpr ⟨chain, chain_greenRLT_of_step chain hstep⟩

/-- **Question (5) (`main.tex:418, 658`)**: For every $n \ge 1$, there exists a finite semigroup $S$
with a completely simple kernel $K$ and a left ideal $A$ such that $\HR(S) = n$ and
$\HR(A) = 2n - 1$. -/
theorem exists_finite_leftIdeal_cs_rHeight_eq_two_mul_sub_one :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (S : Type) (_ : Semigroup S) (_ : Finite S) (K : TwoSidedIdeal S) (A : LeftIdeal S),
        IsKernel S K ∧ IsCompletelySimple K ∧ rHeight S = n ∧ rHeight A = 2 * (n : ℕ∞) - 1 := by
  intro n hn; by_cases hn1 : n = 1
  · subst hn1; let K := TwoSidedIdeal.top Unit; let A := K.toLeftIdeal
    have hCS : IsCompletelySimple K :=
      ⟨⟨⟨(), trivial⟩⟩, isSimple_iff_forall_exists_mul_mul.mpr fun a _ ↦ ⟨a, a, Subtype.ext rfl⟩,
        ⟨(), trivial⟩, Subtype.ext rfl, fun f _ _ _ ↦ Subtype.ext rfl⟩
    have : Nonempty A := ⟨⟨(), trivial⟩⟩
    have hS1 : rHeight Unit = 1 :=
      (isRightSimple_iff_forall_exists_mul.mpr fun _ _ ↦ ⟨(), rfl⟩).rHeight_eq_one
    have hA1 : rHeight A = 1 := (isRightSimple_iff_forall_exists_mul.mpr fun _ _ ↦
      ⟨⟨(), trivial⟩, Subtype.ext rfl⟩).rHeight_eq_one
    refine ⟨Unit, inferInstance, inferInstance, K, A,
      twoSidedIdeal_isKernel_of_isCompletelySimple hCS, hCS, hS1, by rw [hA1]; decide⟩
  · have hn2 : 2 ≤ n := by omega
    let _ := fintypeLeftCSSemigroup hn2; have hthm := thm_leftIdeal_cs hn2
    exact ⟨LeftCSSemigroup n, inferInstance, inferInstance, leftCSZeroIdeal n, leftCSIdeal n,
      isKernel_leftCSZeroIdeal n, isCompletelySimple_leftCSZeroIdeal n, hthm.1, hthm.2⟩

end LeftIdealAndROrder

/-! ### 3. Explicit Structure for $n = 2$ -/

section FigLeftCSN2

private lemma leftCS2_mul_table :
    let x := leftCSOf 2 .x; let y := leftCSOf 2 .y; let z := leftCSOf 2 .z
    (x * x = 0 ∧ x * (x * y) = 0 ∧ x * (z * y) = 0) ∧
    ((x * y) * x = 0 ∧ (x * y) * (x * y) = 0 ∧ (x * y) * y = 0 ∧ (x * y) * (z * y) = x * y) ∧
    (y * x = 0 ∧ y * (x * y) = 0 ∧ y * y = 0 ∧ y * (z * y) = y) ∧
    ((z * y) * x = 0 ∧ (z * y) * (x * y) = 0 ∧ (z * y) * y = 0 ∧ (z * y) * (z * y) = z * y) := by
  have hk := leftCSElem_k0_eq (n := 2) (by decide)
  have hxx : leftCSOf 2 .x * leftCSOf 2 .x = 0 := by nth_rw 1 [← hk.1]; rw [leftCSElem_mul_x]; simp
  have hxy_y : (leftCSOf 2 .x * leftCSOf 2 .y) * leftCSOf 2 .y = 0 := by
    rw [← hk.2.1, leftCSElem_mul_y]; simp
  have hyx : leftCSOf 2 .y * leftCSOf 2 .x = 0 := by rw [← hk.2.2.1, leftCSElem_mul_x]; simp
  have hyzy : leftCSOf 2 .y * (leftCSOf 2 .z * leftCSOf 2 .y) = leftCSOf 2 .y := by
    rw [← hk.2.2.2.2.2, leftCSOf_mul_leftCSElem]; simpa [Nat.sub_self] using hk.2.2.1
  have hxz : leftCSOf 2 .x * leftCSOf 2 .z = 0 := by rw [← hk.1, leftCSElem_mul_z]; simp
  refine ⟨⟨hxx, by rw [← mul_assoc, hxx, zero_mul], by rw [← mul_assoc, hxz, zero_mul]⟩,
    ⟨by rw [mul_assoc, hyx, mul_zero],
     by rw [mul_assoc, ← mul_assoc (leftCSOf 2 .y), hyx, zero_mul, mul_zero],
     hxy_y, by rw [mul_assoc, hyzy]⟩,
    ⟨hyx, by rw [← mul_assoc, hyx, zero_mul], leftCSOf_y_mul_y 2, hyzy⟩,
    ⟨by rw [mul_assoc, hyx, mul_zero],
     by rw [mul_assoc, ← mul_assoc (leftCSOf 2 .y), hyx, zero_mul, mul_zero],
     by rw [mul_assoc, leftCSOf_y_mul_y 2, mul_zero], by rw [mul_assoc, hyzy]⟩⟩

/-- **Figure `\label{fig:leftideal,CS,n=2}` (`main.tex:714-733`)**: For $n = 2$,
`A = leftCSIdeal 2` consists of the five distinct elements `{0, x, xy, y, zy}`; the poset of
$\mathcal{R}_S$-classes has `{x, xy}`, `{y, yz}`, `{z, zy}` mutually incomparable above `{0}`; and
the poset of $\mathcal{R}_A$-classes consists of five singletons with `{x} >_A {xy} >_A {0}`,
`{y} >_A {0}`, `{zy} >_A {0}`, and no edges across the three branches `{x, xy}`, `{y}`, `{zy}`. -/
theorem fig_leftCS_n2 :
    let S := LeftCSSemigroup 2; let A := leftCSIdeal 2
    let x := leftCSOf 2 .x; let y := leftCSOf 2 .y; let z := leftCSOf 2 .z
    (∀ s : S, s ∈ A ↔ s = 0 ∨ s = x ∨ s = x * y ∨ s = y ∨ s = z * y) ∧
    [0, x, x * y, y, z * y].Pairwise (· ≠ ·) ∧ Nat.card A = 5 ∧
    ((greenRClass x = {x, x * y} ∧ greenRClass y = {y, y * z} ∧
        greenRClass z = {z, z * y} ∧ greenRClass (0 : S) = {0}) ∧
      ((GreenRLE 0 x ∧ ¬ GreenRLE x 0) ∧ (GreenRLE 0 y ∧ ¬ GreenRLE y 0) ∧
        (GreenRLE 0 z ∧ ¬ GreenRLE z 0)) ∧
      (¬ GreenRLE x y ∧ ¬ GreenRLE y x ∧ ¬ GreenRLE x z ∧ ¬ GreenRLE z x ∧
        ¬ GreenRLE y z ∧ ¬ GreenRLE z y)) ∧
    ∃ (zA0 xA xyA yA zyA : A),
      zA0.1 = 0 ∧ xA.1 = x ∧ xyA.1 = x * y ∧ yA.1 = y ∧ zyA.1 = z * y ∧
      (∀ a b : A, GreenR a b → a = b) ∧
      ((GreenRLE zA0 xyA ∧ ¬ GreenRLE xyA zA0) ∧ (GreenRLE xyA xA ∧ ¬ GreenRLE xA xyA) ∧
        (GreenRLE zA0 yA ∧ ¬ GreenRLE yA zA0) ∧ (GreenRLE zA0 zyA ∧ ¬ GreenRLE zyA zA0)) ∧
      (¬ GreenRLE xA yA ∧ ¬ GreenRLE yA xA ∧ ¬ GreenRLE xyA yA ∧ ¬ GreenRLE yA xyA ∧
        ¬ GreenRLE xA zyA ∧ ¬ GreenRLE zyA xA ∧ ¬ GreenRLE xyA zyA ∧ ¬ GreenRLE zyA xyA ∧
        ¬ GreenRLE yA zyA ∧ ¬ GreenRLE zyA yA) := by
  intro S A x y z
  have hn : 2 ≤ 2 := le_rfl; have h01 : (0 : ℕ) < 2 - 1 := by decide
  have hk := leftCSElem_k0_eq h01
  have hAmem : ∀ s : S, s ∈ A ↔ s = 0 ∨ s = x ∨ s = x * y ∨ s = y ∨ s = z * y := by
    intro s
    rw [show s ∈ A ↔ s ∈ (A : Set S) from Iff.rfl, leftCSIdeal_eq_sdiff hn, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases exists_leftCSElem_or_zero hn s with rfl | ⟨r, k, c, rfl⟩
    · simp only [true_or, iff_true]; rintro (h | h)
      · exact leftCSElem_ne_zero hn 2 ⟨0, h01⟩ 0 (hk.2.2.2.2.1.trans h.symm)
      · exact leftCSElem_ne_zero hn 1 ⟨0, h01⟩ 1 (hk.2.2.2.1.trans h.symm)
    · have := k.isLt; obtain rfl : k = ⟨0, h01⟩ := Fin.ext (by omega)
      dsimp only [x, y, z]
      rw [← hk.2.1, ← hk.2.2.2.1, ← hk.2.2.2.2.2, ← hk.1, ← hk.2.2.1, ← hk.2.2.2.2.1]
      rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;>
        simp [leftCSElem_inj hn, leftCSElem_ne_zero hn]
  have hpair : [0, x, x * y, y, z * y].Pairwise (· ≠ ·) := by
    have h0_ne : ∀ r k c, (0 : S) ≠ leftCSElem 2 r k c := fun r k c ↦
      (leftCSElem_ne_zero hn r k c).symm
    dsimp only [x, y, z]; rw [← hk.2.1, ← hk.2.2.2.2.2, ← hk.1, ← hk.2.2.1]
    simp [h0_ne, leftCSElem_inj hn]
  have hps := hpair
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hps
  obtain ⟨⟨h0x, h0xy, h0y, h0zy⟩, ⟨hxxy, hxy, hxzy⟩, ⟨hxyy, hxyzy⟩, hyzy, _⟩ := hps
  have hcard : Nat.card A = 5 := by
    classical
    have hAS : (A : Set S) = ({0, x, x * y, y, z * y} : Finset S) :=
      Set.ext fun s ↦ by simp [SetLike.mem_coe, hAmem]
    rw [show Nat.card A = (A : Set S).ncard from (Set.ncard_def _).symm, hAS, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simp [h0x, h0xy, h0y, h0zy]),
      Finset.card_insert_of_notMem (by simp [hxxy, hxy, hxzy]),
      Finset.card_insert_of_notMem (by simp [hxyy, hxyzy]),
      Finset.card_insert_of_notMem (by simp [hyzy]), Finset.card_singleton]
  have hS_cls : (greenRClass x = {x, x * y} ∧ greenRClass y = {y, y * z} ∧
      greenRClass z = {z, z * y} ∧ greenRClass (0 : S) = {0}) ∧
      ((GreenRLE 0 x ∧ ¬ GreenRLE x 0) ∧ (GreenRLE 0 y ∧ ¬ GreenRLE y 0) ∧
        (GreenRLE 0 z ∧ ¬ GreenRLE z 0)) ∧
      (¬ GreenRLE x y ∧ ¬ GreenRLE y x ∧ ¬ GreenRLE x z ∧ ¬ GreenRLE z x ∧
        ¬ GreenRLE y z ∧ ¬ GreenRLE z y) := by
    have hR := fig_leftCS_rClasses hn; have hO := fig_leftCS_poset_order hn
    have hnoR : ∀ {r₁ r₂ : Fin 3}, r₁ ≠ r₂ →
        ¬ GreenRLE (leftCSElem 2 r₁ ⟨0, h01⟩ 0) (leftCSElem 2 r₂ ⟨0, h01⟩ 0) :=
      fun hne h ↦ hne ((greenRLE_leftCSElem_iff hn).mp h).1
    dsimp only [x, y, z]; rw [← hk.2.1, ← hk.2.2.2.1, ← hk.2.2.2.2.2, ← hk.1, ← hk.2.2.1,
      ← hk.2.2.2.2.1]
    exact ⟨⟨by rw [← hR.1 0 ⟨0, h01⟩, leftCSRClassSet_def],
        by rw [← hR.1 1 ⟨0, h01⟩, leftCSRClassSet_def],
        by rw [← hR.1 2 ⟨0, h01⟩, leftCSRClassSet_def], hR.2.symm⟩,
      ⟨hO.1 0 ⟨0, h01⟩ 0, hO.1 1 ⟨0, h01⟩ 0, hO.1 2 ⟨0, h01⟩ 0⟩,
      ⟨hnoR (by decide), hnoR (by decide), hnoR (by decide),
       hnoR (by decide), hnoR (by decide), hnoR (by decide)⟩⟩
  let zA0 : A := ⟨0, (hAmem 0).mpr (Or.inl rfl)⟩
  let xA : A := ⟨x, (hAmem x).mpr (Or.inr (Or.inl rfl))⟩
  let xyA : A := ⟨x * y, (hAmem _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let yA : A := ⟨y, (hAmem y).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  let zyA : A := ⟨z * y, (hAmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  have htbl := leftCS2_mul_table; dsimp only at htbl
  have hle_iff : ∀ a b : A, GreenRLE a b ↔ a = b ∨ ∃ c : A, b.1 * c.1 = a.1 := fun a b ↦ by
    rw [greenRLE_iff]; constructor
    · rintro ⟨u, hu⟩; cases u with
      | one => exact Or.inl (Subtype.ext (congrArg Subtype.val
          (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)))).symm
      | coe c => exact Or.inr ⟨c, congrArg Subtype.val
          (WithOne.coe_inj.mp ((WithOne.coe_mul b c).trans hu))⟩
    · rintro (rfl | ⟨c, hc⟩)
      · exact GreenRLE.refl _
      · exact ⟨c, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext hc⟩
  have hA_reach : ∀ a b : A, GreenRLE a b → a = b ∨ a.1 = 0 ∨ (b.1 = x ∧ a.1 = x * y) := by
    intro a b hab
    rcases (hle_iff a b).mp hab with rfl | ⟨c, hc⟩
    · exact Or.inl rfl
    · rcases (hAmem b.1).mp b.2 with hb | hb | hb | hb | hb
      · rw [hb, zero_mul] at hc; exact Or.inr (Or.inl hc.symm)
      all_goals
        rcases (hAmem c.1).mp c.2 with hc' | hc' | hc' | hc' | hc' <;>
          rw [hb, hc'] at hc <;> dsimp only [x, y, z] at hc <;>
          try simp only [mul_zero, htbl] at hc
        all_goals first
          | exact Or.inr (Or.inl hc.symm)
          | exact Or.inr (Or.inr ⟨hb, hc.symm⟩)
          | exact Or.inl (Subtype.ext (hc.symm.trans hb.symm))
  have hsing : ∀ a b : A, GreenR a b → a = b := fun a b hab ↦ by
    rcases hA_reach a b hab.1 with rfl | ha0 | ⟨hbx, haxy⟩
    · rfl
    · rcases hA_reach b a hab.2 with rfl | hb0 | ⟨hax, _⟩
      exacts [rfl, Subtype.ext (ha0.trans hb0.symm), absurd (ha0.symm.trans hax) h0x]
    · rcases hA_reach b a hab.2 with rfl | hb0 | ⟨hax, _⟩
      exacts [rfl, absurd (hb0.symm.trans hbx) h0x, absurd (hax.symm.trans haxy) hxxy]
  have hno : ∀ {a b : A}, a.1 ≠ b.1 → a.1 ≠ 0 → ¬ (b.1 = x ∧ a.1 = x * y) → ¬ GreenRLE a b := by
    intro a b hne ha0 hxy h
    rcases hA_reach _ _ h with rfl | h0 | h'
    exacts [hne rfl, ha0 h0, hxy h']
  have h0_le : ∀ b : A, GreenRLE zA0 b := fun b ↦ (hle_iff zA0 b).mpr (Or.inr ⟨zA0, mul_zero b.1⟩)
  refine ⟨hAmem, hpair, hcard, hS_cls, zA0, xA, xyA, yA, zyA, rfl, rfl, rfl, rfl, rfl, hsing, ?_,
    ?_⟩
  · refine ⟨⟨h0_le xyA, hno h0xy.symm h0xy.symm fun h ↦ h0x h.1⟩,
      ⟨(hle_iff xyA xA).mpr (Or.inr ⟨yA, rfl⟩), hno hxxy h0x.symm fun h ↦ hxxy h.1.symm⟩,
      ⟨h0_le yA, hno h0y.symm h0y.symm fun h ↦ h0x h.1⟩,
      ⟨h0_le zyA, hno h0zy.symm h0zy.symm fun h ↦ h0x h.1⟩⟩
  · refine ⟨hno hxy h0x.symm fun h ↦ hxy h.1.symm, hno hxy.symm h0y.symm fun h ↦ hxyy h.2.symm,
      hno hxyy h0xy.symm fun h ↦ hxy h.1.symm, hno hxyy.symm h0y.symm fun h ↦ hxxy h.1.symm,
      hno hxzy h0x.symm fun h ↦ hxzy h.1.symm, hno hxzy.symm h0zy.symm fun h ↦ hxyzy h.2.symm,
      hno hxyzy h0xy.symm fun h ↦ hxzy h.1.symm, hno hxyzy.symm h0zy.symm fun h ↦ hxxy h.1.symm,
      hno hyzy h0y.symm fun h ↦ hxzy h.1.symm, hno hyzy.symm h0zy.symm fun h ↦ hxy h.1.symm⟩

end FigLeftCSN2

/-! ### 4. Section 5: Height Comparisons and Open Problems (`main.tex:735-755`) -/

section HeightComparisons

/-- On any stable semigroup $S$, $\HR(S) \le \HJ(S)$ (`main.tex:738`). -/
theorem stable_rHeight_le_jHeight {S : Type*} [Semigroup S] (hS : IsStable S) :
    rHeight S ≤ jHeight S := hS.rHeight_le_jHeight

/-- For every $n \ge 1$, the finite full transformation semigroup $\mathcal{T}_n$ satisfies
$\HR(\mathcal{T}_n) = \HL(\mathcal{T}_n) = \HH(\mathcal{T}_n) = \HJ(\mathcal{T}_n) = n$. -/
theorem fullTrans_fin_heights {n : ℕ} (hn : 1 ≤ n) :
    rHeight (EndRight (Fin n)) = n ∧ lHeight (EndRight (Fin n)) = n ∧
      hHeight (EndRight (Fin n)) = n ∧ jHeight (EndRight (Fin n)) = n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin] using endOp_heights_eq_card (Fin n)

/-- The $\mathcal{J}$-level index `jLevel r k = 2k + (if r = 0 then 1 else 0)` ordering the
nonzero $\mathcal{J}$-classes of `LeftCSSemigroup n` from $0$ (`J_1`) down to $2n - 3$ (`K_{n-1}`).
-/
@[expose] def jLevel {n : ℕ} (r : Fin 3) (k : Fin (n - 1)) : ℕ :=
  2 * k.1 + (if r.1 = 0 then 1 else 0)

/-- Definitional unfolding of `jLevel`. -/
lemma jLevel_def {n : ℕ} (r : Fin 3) (k : Fin (n - 1)) :
    jLevel r k = 2 * k.1 + (if r.1 = 0 then 1 else 0) := rfl

private def JGe {n : ℕ} (L : ℕ) (x : LeftCSSemigroup n) : Prop :=
  x = 0 ∨ ∃ r k c, x = leftCSElem n r k c ∧ L ≤ jLevel r k

private lemma jLevel_lt {n : ℕ} (r : Fin 3) (k : Fin (n - 1)) : jLevel r k < 2 * n - 2 := by
  have := k.isLt; simp only [jLevel]; split_ifs <;> omega

private lemma greenJ_one_two_same_k {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (c₁ c₂ : Fin 2) :
    GreenJ (leftCSElem n 1 k c₁) (leftCSElem n 2 k c₂) := by
  have hR : ∀ r k c₁ c₂, GreenJLE (leftCSElem n r k c₁) (leftCSElem n r k c₂) := fun r k c₁ c₂ ↦
    ((greenRLE_leftCSElem_iff hn).mpr ⟨rfl, le_rfl⟩).greenJLE
  have h12 : GreenJLE (leftCSElem n 2 k 0) (leftCSElem n 1 k 0) := by
    have hmul := leftCSOf_mul_leftCSElem n .z 1 k 0
    by_cases hk0 : k.1 = 0
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hk0, Fin.val_zero, Nat.sub_zero] at hmul
      exact (hR 2 k 0 _).trans (hmul ▸ greenJLE_mul_left (leftCSOf n .z) _)
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hk0] at hmul
      exact hmul ▸ greenJLE_mul_left (leftCSOf n .z) _
  have h21 : GreenJLE (leftCSElem n 1 k 0) (leftCSElem n 2 k 0) := by
    have hmul := leftCSOf_mul_leftCSElem n .y 2 k 0
    by_cases hk0 : k.1 = 0
    · simp only [Fin.val_two, ↓reduceIte, hk0, Fin.val_zero, Nat.sub_zero] at hmul
      exact (hR 1 k 0 _).trans (hmul ▸ greenJLE_mul_left (leftCSOf n .y) _)
    · simp only [Fin.val_two, ↓reduceIte, hk0] at hmul
      exact hmul ▸ greenJLE_mul_left (leftCSOf n .y) _
  exact ⟨(hR 1 k c₁ 0).trans (h21.trans (hR 2 k 0 c₂)),
    (hR 2 k c₂ 0).trans (h12.trans (hR 1 k 0 c₁))⟩

private def jRep (n : ℕ) (L : ℕ) (hL : L < 2 * n - 2) : LeftCSSemigroup n :=
  if L % 2 = 0 then leftCSElem n 1 ⟨L / 2, by omega⟩ 0 else leftCSElem n 0 ⟨L / 2, by omega⟩ 0

private lemma greenJ_leftCSElem_jRep {n : ℕ} (hn : 2 ≤ n) (r : Fin 3) (k : Fin (n - 1))
    (c : Fin 2) : GreenJ (leftCSElem n r k c) (jRep n (jLevel r k) (jLevel_lt r k)) := by
  have hR : ∀ r c₁ c₂, GreenJ (leftCSElem n r k c₁) (leftCSElem n r k c₂) := fun r c₁ c₂ ↦
    ⟨((greenRLE_leftCSElem_iff hn).mpr ⟨rfl, le_rfl⟩).greenJLE,
      ((greenRLE_leftCSElem_iff hn).mpr ⟨rfl, le_rfl⟩).greenJLE⟩
  rcases fin3_cases r with rfl | rfl | rfl
  · have hj : jLevel (0 : Fin 3) k = 2 * k.1 + 1 := by simp [jLevel]
    simp only [jRep, show jLevel (0 : Fin 3) k % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
      show (⟨jLevel (0 : Fin 3) k / 2, by have := jLevel_lt 0 k; omega⟩ : Fin (n - 1)) = k from
        Fin.ext (by dsimp; omega)]
    exact hR 0 c 0
  · have hj : jLevel (1 : Fin 3) k = 2 * k.1 := by simp [jLevel]
    simp only [jRep, show jLevel (1 : Fin 3) k % 2 = 0 by omega, ↓reduceIte,
      show (⟨jLevel (1 : Fin 3) k / 2, by have := jLevel_lt 1 k; omega⟩ : Fin (n - 1)) = k from
        Fin.ext (by dsimp; omega)]
    exact hR 1 c 0
  · have hj : jLevel (2 : Fin 3) k = 2 * k.1 := by simp [jLevel]
    simp only [jRep, show jLevel (2 : Fin 3) k % 2 = 0 by omega, ↓reduceIte,
      show (⟨jLevel (2 : Fin 3) k / 2, by have := jLevel_lt 2 k; omega⟩ : Fin (n - 1)) = k from
        Fin.ext (by dsimp; omega)]
    exact (greenJ_one_two_same_k hn k 0 c).symm

private lemma greenJLE_jRep_step {n : ℕ} (hn : 2 ≤ n) (L : ℕ) (hL : L + 1 < 2 * n - 2) :
    GreenJLE (jRep n (L + 1) hL) (jRep n L (by omega)) := by
  by_cases hmod : L % 2 = 0
  · have hmod1 : (L + 1) % 2 = 1 := by omega
    let k : Fin (n - 1) := ⟨L / 2, by omega⟩
    have hdiv1 : (⟨(L + 1) / 2, by omega⟩ : Fin (n - 1)) = k := Fin.ext (by dsimp [k]; omega)
    simp only [jRep, hmod, hmod1, one_ne_zero, ↓reduceIte, hdiv1]
    have hmul := leftCSOf_mul_leftCSElem n .x 1 k 0
    by_cases hk0 : k.1 = 0
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hk0] at hmul
      exact ((greenRLE_leftCSElem_iff hn).mpr ⟨rfl, le_rfl⟩ :
          GreenRLE (leftCSElem n 0 k 0) (leftCSElem n 0 k _)).greenJLE.trans
        (hmul ▸ greenJLE_mul_left (leftCSOf n .x) _)
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hk0] at hmul
      exact hmul ▸ greenJLE_mul_left (leftCSOf n .x) _
  · have hmod1 : (L + 1) % 2 = 0 := by omega
    let k : Fin (n - 1) := ⟨L / 2, by omega⟩
    let k1 : Fin (n - 1) := ⟨(L + 1) / 2, by omega⟩
    have hk_succ : k.1 + 1 = k1.1 := by dsimp [k, k1]; omega
    simp only [jRep, hmod, hmod1, ↓reduceIte]
    have hmul := leftCSOf_mul_leftCSElem n .z 0 k 0
    simp only [Fin.val_zero, ↓reduceIte,
      show k.1 + 1 < n - 1 by dsimp [k]; omega, ↓reduceDIte] at hmul
    have h2 : GreenJLE (leftCSElem n 2 k1 0) (leftCSElem n 0 k 0) := by
      rw [show k1 = ⟨k.1 + 1, by dsimp [k]; omega⟩ from Fin.ext hk_succ.symm, ← hmul]
      exact greenJLE_mul_left (leftCSOf n .z) _
    exact (greenJ_one_two_same_k hn k1 0 0).1.trans h2

/-- Characterization of Green's $\le_{\mathcal{J}}$ preorder on nonzero normal forms in
`LeftCSSemigroup n`: $a \le_{\mathcal{J}} b \iff \mathrm{jLevel}(b) \le \mathrm{jLevel}(a)$. -/
theorem greenJLE_leftCSElem_iff {n : ℕ} (hn : 2 ≤ n) {r₁ r₂ : Fin 3} {k₁ k₂ : Fin (n - 1)}
    {c₁ c₂ : Fin 2} :
    GreenJLE (leftCSElem n r₁ k₁ c₁) (leftCSElem n r₂ k₂ c₂) ↔ jLevel r₂ k₂ ≤ jLevel r₁ k₁ := by
  constructor
  · intro h; let L := jLevel r₂ k₂
    have hL0 : JGe L (0 : LeftCSSemigroup n) := Or.inl rfl
    have hLleft : ∀ x, JGe L x → ∀ g : LeftCSGen, JGe L (leftCSOf n g * x) := by
      rintro x (rfl | ⟨r, k, c, rfl, hk⟩) g
      · rw [mul_zero]; exact Or.inl rfl
      · rw [leftCSOf_mul_leftCSElem]; cases g <;> dsimp only <;> split_ifs
        all_goals first
          | exact Or.inl rfl
          | (refine Or.inr ⟨_, _, _, rfl, ?_⟩; simp only [jLevel] at hk ⊢
             split_ifs at hk ⊢ <;> omega)
    have hLright : ∀ x, JGe L x → ∀ g : LeftCSGen, JGe L (x * leftCSOf n g) := by
      rintro x (rfl | ⟨r, k, c, rfl, hk⟩) g
      · rw [zero_mul]; exact Or.inl rfl
      · (cases g <;> [rw [leftCSElem_mul_x]; rw [leftCSElem_mul_y]; rw [leftCSElem_mul_z]]) <;>
          split_ifs
        all_goals first
          | exact Or.inl rfl
          | (refine Or.inr ⟨_, _, _, rfl, ?_⟩; simp only [jLevel] at hk ⊢
             split_ifs at hk ⊢ <;> omega)
    have hb : JGe L (leftCSElem n r₂ k₂ c₂) := Or.inr ⟨r₂, k₂, c₂, rfl, le_rfl⟩
    obtain ⟨u, v, huv⟩ := greenJLE_iff.mp h
    have hJ : JGe L (leftCSElem n r₁ k₁ c₁) := by
      cases u with
      | one =>
        rw [one_mul] at huv; cases v with
        | one => rw [mul_one, WithOne.coe_inj] at huv; rwa [← huv]
        | coe t =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at huv
          simpa only [huv] using mul_right_preserves (JGe L) hL0 hLright hb t
      | coe s =>
        have hs := mul_left_preserves (JGe L) hL0 hLleft s hb; cases v with
        | one => rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv; rwa [← huv]
        | coe t =>
          rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at huv
          simpa only [huv] using mul_right_preserves (JGe L) hL0 hLright hs t
    rcases hJ with h0 | ⟨r, k, c, hEq, hk⟩
    · exact absurd h0 (leftCSElem_ne_zero hn _ _ _)
    · obtain ⟨rfl, rfl, _⟩ := (leftCSElem_inj hn).mp hEq; exact hk
  · intro hle; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hrep : ∀ (d L₁ : ℕ) (hL₁ : L₁ < 2 * n - 2), L₁ = jLevel r₂ k₂ + d →
        GreenJLE (jRep n L₁ hL₁) (jRep n (jLevel r₂ k₂) (jLevel_lt r₂ k₂)) := by
      intro d; induction d with
      | zero =>
        intro L₁ hL₁ hEq; have hL' : L₁ = jLevel r₂ k₂ := by omega
        subst hL'; exact GreenJLE.refl _
      | succ d ih =>
        intro L₁ hL₁ hEq; let Lm := jLevel r₂ k₂ + d
        have hL1 : Lm + 1 < 2 * n - 2 := by omega
        have hL' : L₁ = Lm + 1 := by omega
        subst hL'; exact (greenJLE_jRep_step hn Lm hL1).trans (ih Lm (by omega) rfl)
    exact (greenJ_leftCSElem_jRep hn r₁ k₁ c₁).1.trans
      ((hrep d (jLevel r₁ k₁) (jLevel_lt r₁ k₁) hd).trans
        (greenJ_leftCSElem_jRep hn r₂ k₂ c₂).2)

/-- The $\mathcal{J}$-class $J_{k+1} = \{yzx^k, yzx^ky, zx^k, zx^ky\}$ (`main.tex:740`). -/
@[expose] def leftCSJClassSetJ (n : ℕ) (k : Fin (n - 1)) : Set (LeftCSSemigroup n) :=
  {leftCSElem n 1 k 0, leftCSElem n 1 k 1, leftCSElem n 2 k 0, leftCSElem n 2 k 1}

/-- Definitional unfolding of `leftCSJClassSetJ`. -/
lemma leftCSJClassSetJ_def (n : ℕ) (k : Fin (n - 1)) : leftCSJClassSetJ n k =
    {leftCSElem n 1 k 0, leftCSElem n 1 k 1, leftCSElem n 2 k 0, leftCSElem n 2 k 1} := rfl

/-- The $\mathcal{J}$-class $K_{k+1} = \{x^{k+1}, x^{k+1}y\}$ (`main.tex:740`). -/
@[expose] def leftCSJClassSetK (n : ℕ) (k : Fin (n - 1)) : Set (LeftCSSemigroup n) :=
  {leftCSElem n 0 k 0, leftCSElem n 0 k 1}

/-- Definitional unfolding of `leftCSJClassSetK`. -/
lemma leftCSJClassSetK_def (n : ℕ) (k : Fin (n - 1)) :
    leftCSJClassSetK n k = {leftCSElem n 0 k 0, leftCSElem n 0 k 1} := rfl

/-- The $\mathcal{J}$-classes of `LeftCSSemigroup n` ($n \ge 2$) form the linear chain
$J_1 > K_1 > \dots > J_{n-1} > K_{n-1} > \{0\}$ (`main.tex:738-740`). -/
theorem leftCSSemigroup_jClasses_chain {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : Fin (n - 1), leftCSJClassSetJ n k = greenJClass (leftCSElem n 1 k 0)) ∧
    (∀ k : Fin (n - 1), leftCSJClassSetK n k = greenJClass (leftCSElem n 0 k 0)) ∧
    ({0} : Set (LeftCSSemigroup n)) = greenJClass 0 ∧
    (∀ (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2),
      GreenJLE (0 : LeftCSSemigroup n) (leftCSElem n r k c) ∧
        ¬ GreenJLE (leftCSElem n r k c) 0) ∧
    (∀ (k : Fin (n - 1)) (c₁ c₂ : Fin 2),
      GreenJLE (leftCSElem n 0 k c₁) (leftCSElem n 1 k c₂) ∧
        ¬ GreenJLE (leftCSElem n 1 k c₂) (leftCSElem n 0 k c₁)) ∧
    (∀ (k : Fin (n - 1)) (hk : k.1 + 1 < n - 1) (c₁ c₂ : Fin 2),
      GreenJLE (leftCSElem n 1 ⟨k.1 + 1, hk⟩ c₁) (leftCSElem n 0 k c₂) ∧
        ¬ GreenJLE (leftCSElem n 0 k c₂) (leftCSElem n 1 ⟨k.1 + 1, hk⟩ c₁)) := by
  refine ⟨fun k ↦ Set.ext fun s ↦ ?_, fun k ↦ Set.ext fun s ↦ ?_, Set.ext fun s ↦ ?_,
    fun r k c ↦ ⟨greenJLE_zero_leftCS n _, fun h ↦
      leftCSElem_ne_zero hn r k c (greenJLE_zero_iff_leftCS.mp h)⟩,
    fun k c₁ c₂ ↦ ?_, fun k hk c₁ c₂ ↦ ?_⟩
  · rw [leftCSJClassSetJ_def]; constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact GreenJ.refl _
      · exact ⟨((greenRLE_leftCSElem_iff hn).mpr ⟨rfl, le_rfl⟩).greenJLE,
          ((greenRLE_leftCSElem_iff hn).mpr ⟨rfl, le_rfl⟩).greenJLE⟩
      · exact (greenJ_one_two_same_k hn k 0 0).symm
      · exact (greenJ_one_two_same_k hn k 0 1).symm
    · intro hs; rcases exists_leftCSElem_or_zero hn s with rfl | ⟨r', k', c', rfl⟩
      · exact absurd (greenJLE_zero_iff_leftCS.mp hs.2) (leftCSElem_ne_zero hn 1 k 0)
      · have hj : jLevel r' k' = jLevel (1 : Fin 3) k :=
          le_antisymm ((greenJLE_leftCSElem_iff hn).mp hs.2) ((greenJLE_leftCSElem_iff hn).mp hs.1)
        simp only [jLevel, Fin.val_one, one_ne_zero, ↓reduceIte, Nat.add_zero] at hj
        rcases fin3_cases r' with rfl | rfl | rfl
        · simp at hj; omega
        · obtain rfl : k' = k := Fin.ext (by simp at hj; omega)
          rcases fin2_cases c' with rfl | rfl <;> simp
        · obtain rfl : k' = k := Fin.ext (by simp at hj; omega)
          rcases fin2_cases c' with rfl | rfl <;> simp
  · rw [leftCSJClassSetK_def]; constructor
    · rintro (rfl | rfl)
      · exact GreenJ.refl _
      · exact ⟨((greenRLE_leftCSElem_iff hn).mpr ⟨rfl, le_rfl⟩).greenJLE,
          ((greenRLE_leftCSElem_iff hn).mpr ⟨rfl, le_rfl⟩).greenJLE⟩
    · intro hs; rcases exists_leftCSElem_or_zero hn s with rfl | ⟨r', k', c', rfl⟩
      · exact absurd (greenJLE_zero_iff_leftCS.mp hs.2) (leftCSElem_ne_zero hn 0 k 0)
      · have hj : jLevel r' k' = jLevel (0 : Fin 3) k :=
          le_antisymm ((greenJLE_leftCSElem_iff hn).mp hs.2) ((greenJLE_leftCSElem_iff hn).mp hs.1)
        simp only [jLevel, Fin.val_zero, ↓reduceIte] at hj
        rcases fin3_cases r' with rfl | rfl | rfl
        · obtain rfl : k' = k := Fin.ext (by simp at hj; omega)
          rcases fin2_cases c' with rfl | rfl <;> simp
        · simp at hj; omega
        · simp at hj; omega
  · rw [mem_greenJClass_iff, Set.mem_singleton_iff]
    exact ⟨by rintro rfl; exact GreenJ.refl 0, fun h ↦ greenJLE_zero_iff_leftCS.mp h.1⟩
  · simp only [greenJLE_leftCSElem_iff hn, jLevel, Fin.val_zero, Fin.val_one, one_ne_zero,
      ↓reduceIte, Nat.add_zero]; omega
  · simp only [greenJLE_leftCSElem_iff hn, jLevel, Fin.val_zero, Fin.val_one, one_ne_zero,
      ↓reduceIte, Nat.add_zero]; omega

/-- For $n \ge 2$, `LeftCSSemigroup n` is stable with $\HR(S) = n$ and $\HJ(S) = 2n - 1$
(`main.tex:738-740`). -/
theorem leftCSSemigroup_stable_jHeight {n : ℕ} (hn : 2 ≤ n) :
    IsStable (LeftCSSemigroup n) ∧ rHeight (LeftCSSemigroup n) = n ∧
      jHeight (LeftCSSemigroup n) = 2 * n - 1 := by
  let _ := fintypeLeftCSSemigroup hn
  refine ⟨isStable_of_finite, rHeight_leftCSSemigroup hn, le_antisymm ?_ ?_⟩
  · have hnot : ¬ ((2 * n : ℕ) : ℕ∞) ≤ jHeight (LeftCSSemigroup n) := by
      intro hle; rw [jHeight_def] at hle
      obtain ⟨f, _, hf_mono⟩ := Set.le_chainHeight_iff_exists_strictMono_fin.mp hle
      have hex : ∀ i : Fin (2 * n), ∃ m : Fin (2 * n - 1),
          (f i = GreenJPoset.mk 0 ∧ m.1 = 0) ∨
          (∃ r k c, f i = GreenJPoset.mk (leftCSElem n r k c) ∧
            m.1 = (2 * n - 2) - jLevel r k) := by
        intro i; induction hfi : f i using GreenJPoset.inductionOn with | h s =>
        rcases exists_leftCSElem_or_zero hn s with rfl | ⟨r, k, c, rfl⟩
        · exact ⟨⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨(2 * n - 2) - jLevel r k, by have := jLevel_lt r k; omega⟩,
            Or.inr ⟨r, k, c, rfl, rfl⟩⟩
      choose φ hφ using hex
      have hφ_mono : StrictMono φ := fun i j hij ↦ by
        have hlt := hf_mono hij
        rcases hφ i with ⟨hi0, hmi⟩ | ⟨r₁, k₁, c₁, hi1, hmi⟩ <;>
          rcases hφ j with ⟨hj0, hmj⟩ | ⟨r₂, k₂, c₂, hj2, hmj⟩
        · rw [hi0, hj0] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [hi0, hj2, GreenJPoset.lt_iff] at hlt
          change (φ i).1 < (φ j).1; have := jLevel_lt r₂ k₂; omega
        · rw [hi1, hj0, GreenJPoset.lt_iff] at hlt
          exact absurd (greenJLE_zero_iff_leftCS.mp hlt.1) (leftCSElem_ne_zero hn r₁ k₁ c₁)
        · rw [hi1, hj2, GreenJPoset.lt_iff, greenJLE_leftCSElem_iff hn,
            greenJLE_leftCSElem_iff hn] at hlt
          change (φ i).1 < (φ j).1; have := jLevel_lt r₁ k₁; omega
      have hcard := Fintype.card_le_of_injective φ hφ_mono.injective
      simp only [Fintype.card_fin] at hcard; omega
    have hnot' : ¬ (((2 * n - 1 : ℕ) : ℕ∞) + 1) ≤ jHeight (LeftCSSemigroup n) := by
      rwa [show (((2 * n - 1 : ℕ) : ℕ∞) + 1) = ((2 * n : ℕ) : ℕ∞) by norm_cast; omega]
    exact (Order.le_of_lt_add_one (lt_of_not_ge hnot')).trans_eq (enat_two_mul_sub_one n)
  · rw [← enat_two_mul_sub_one n, jHeight_def]
    let chain : Fin (2 * n - 1) → GreenJPoset (LeftCSSemigroup n) := fun i ↦
      if hi : i.1 = 0 then GreenJPoset.mk 0
      else GreenJPoset.mk (jRep n ((2 * n - 3) - (i.1 - 1)) (by omega))
    refine Set.le_chainHeight_iff_exists_strictMono_fin.mpr
      ⟨chain, fun _ ↦ trivial, fun i j hij ↦ ?_⟩
    have hj : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
    by_cases hi : i.1 = 0
    · simp only [chain, hi, ↓reduceDIte, hj, GreenJPoset.lt_iff]; dsimp only [jRep]
      split_ifs <;> exact ⟨greenJLE_zero_leftCS n _, fun h ↦
        leftCSElem_ne_zero hn _ _ _ (greenJLE_zero_iff_leftCS.mp h)⟩
    · simp only [chain, hi, ↓reduceDIte, hj, GreenJPoset.lt_iff]; dsimp only [jRep]
      by_cases hmod₁ : ((2 * n - 3) - (i.1 - 1)) % 2 = 0 <;>
        by_cases hmod₂ : ((2 * n - 3) - (j.1 - 1)) % 2 = 0 <;>
        simp only [hmod₁, hmod₂, ↓reduceIte, greenJLE_leftCSElem_iff hn, jLevel,
          Fin.val_zero, Fin.val_one, one_ne_zero] <;>
        have : i.1 < j.1 := hij <;> omega

/-- The bicyclic monoid satisfies $\HJ(B) = 1$ and $\HR(B) = \infty$ (`main.tex:741`). -/
theorem bicyclicMonoid_jHeight_one_rHeight_top :
    jHeight BicyclicMonoid = 1 ∧ rHeight BicyclicMonoid = ⊤ :=
  ⟨BicyclicMonoid.jHeight_eq_one, BicyclicMonoid.rHeight_eq_top⟩

/-- **Open Problem (2) (`main.tex:743-745`)**: Is there a general upper bound for $\HJ(S)$ in terms
of $\HR(S)$? -/
@[expose] def JHeightUpperBoundInTermsOfRHeightProblem : Prop :=
  ∃ f : ℕ → ℕ, ∀ (S : Type) [Semigroup S] (n : ℕ), rHeight S = n → jHeight S ≤ f n

/-- Definitional unfolding of `JHeightUpperBoundInTermsOfRHeightProblem`. -/
lemma jHeightUpperBoundInTermsOfRHeightProblem_def :
    JHeightUpperBoundInTermsOfRHeightProblem =
      (∃ f : ℕ → ℕ, ∀ (S : Type) [Semigroup S] (n : ℕ), rHeight S = n → jHeight S ≤ f n) := rfl

/-- **Open Problem (3) (`main.tex:750-752`)**: Is the property of having finite $\mathcal{J}$-height
inherited by bi-ideals? -/
@[expose] def BiIdealFiniteJHeightProblem : Prop :=
  ∀ (S : Type) [Semigroup S] (B : BiIdeal S), jHeight S ≠ ⊤ → jHeight B ≠ ⊤

/-- Definitional unfolding of `BiIdealFiniteJHeightProblem`. -/
lemma biIdealFiniteJHeightProblem_def :
    BiIdealFiniteJHeightProblem =
      (∀ (S : Type) [Semigroup S] (B : BiIdeal S), jHeight S ≠ ⊤ → jHeight B ≠ ⊤) := rfl

/-- For every inverse semigroup $S$, $\HR(S) = \HL(S) = \HH(S) = H(E(S))$ (`main.tex:754`). -/
theorem inverseSemigroup_heights_eq_idempotentHeight (S : Type*) [InverseSemigroup S] :
    rHeight S = idempotentHeight S ∧ lHeight S = idempotentHeight S ∧
      hHeight S = idempotentHeight S :=
  InverseSemigroup.rHeight_eq_lHeight_eq_hHeight S

end HeightComparisons

end Papers.arxiv_2204_03377
