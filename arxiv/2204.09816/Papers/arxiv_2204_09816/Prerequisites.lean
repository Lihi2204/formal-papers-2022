module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bollobas, Imre Leader, Marius Tiba, "A
   strengthening of Freiman's 3k-4 theorem", arXiv:2204.09816, https://arxiv.org/abs/2204.09816.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntProgression
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1–2 Prerequisites for Bollobás–Leader–Tiba (`arXiv:2204.09816v1`)

This module formalizes Theorem 1 and all Section 2 prerequisite results from Bollobás, Leader,
and Tiba, *A Strengthening of Freiman's `3k - 4` Theorem* (`arXiv:2204.09816v1`), on canonical
`Finset ℤ` and `ZMod m` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2204_09816.projZMod`, `Papers.arxiv_2204_09816.fibre`: modular projection and
  residue-class fibres.
- `Papers.arxiv_2204_09816.card_add_pair_zero_ge`: equation .
- `Papers.arxiv_2204_09816.lem8_2`: Lemma 5.
- `Papers.arxiv_2204_09816.technical_three_translates_Z`: Theorem 4.
- `Papers.arxiv_2204_09816.residue_vs2`: Lemma 6.
- `Papers.arxiv_2204_09816.intro_three_translates_Z_expectation`: equation .
- `Papers.arxiv_2204_09816.intro_three_translates_Z`: Theorem 1.
- `Papers.arxiv_2204_09816.strengthening_of_three_translates`: Theorem 7.
- `Papers.arxiv_2204_09816.equality_four_translates_expectation`,
  `Papers.arxiv_2204_09816.equality_four_translates`: Theorem 3.
-/

public section

open scoped Pointwise Finset

namespace Papers.arxiv_2204_09816

/-! ### 1. Modular projections and residue-class fibres -/

/-- Image of a finite set `S : Finset ℤ` under the canonical projection `ℤ → ZMod m`. -/
def projZMod (m : ℕ) (S : Finset ℤ) : Finset (ZMod m) :=
  S.image (↑· : ℤ → ZMod m)

/-- Definitional unfolding of `projZMod`. -/
theorem projZMod_def (m : ℕ) (S : Finset ℤ) :
    projZMod m S = S.image (↑· : ℤ → ZMod m) := by
  simp only [projZMod]

@[simp, grind =]
theorem mem_projZMod_iff {m : ℕ} {S : Finset ℤ} {x : ZMod m} :
    x ∈ projZMod m S ↔ ∃ y ∈ S, (y : ZMod m) = x := by
  simp [projZMod_def]

@[simp, grind =]
theorem projZMod_empty (m : ℕ) : projZMod m ∅ = ∅ := by
  simp [projZMod_def]

@[simp, grind =]
theorem projZMod_singleton (m : ℕ) (a : ℤ) : projZMod m {a} = {(a : ZMod m)} := by
  simp [projZMod_def]

@[simp, grind =]
theorem projZMod_nonempty_iff {m : ℕ} {S : Finset ℤ} :
    (projZMod m S).Nonempty ↔ S.Nonempty := by
  simp [projZMod_def]

/-- Nonemptiness of `projZMod m S` when `S` is nonempty. -/
theorem projZMod_nonempty (m : ℕ) {S : Finset ℤ} (hS : S.Nonempty) :
    (projZMod m S).Nonempty :=
  projZMod_nonempty_iff.mpr hS

/-- Monotonicity of `projZMod m`. -/
theorem projZMod_mono (m : ℕ) {S T : Finset ℤ} (hST : S ⊆ T) :
    projZMod m S ⊆ projZMod m T := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_projZMod_iff.mp hx
  exact mem_projZMod_iff.mpr ⟨y, hST hy, rfl⟩

/-- `projZMod` distributes over binary union. -/
theorem projZMod_union (m : ℕ) (S T : Finset ℤ) :
    projZMod m (S ∪ T) = projZMod m S ∪ projZMod m T := by
  ext x
  simp only [Finset.mem_union, mem_projZMod_iff]
  aesop

/-- `projZMod` commutes with translation `b +ᵥ ·`. -/
theorem projZMod_vadd (m : ℕ) (b : ℤ) (S : Finset ℤ) :
    projZMod m (b +ᵥ S) = (b : ZMod m) +ᵥ projZMod m S := by
  ext x
  simp only [mem_projZMod_iff, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨(a : ZMod m), ⟨a, ha, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨b + a, ⟨a, ha, rfl⟩, by push_cast; rfl⟩

/-- Cardinality of `projZMod m S` is at most `#S`. -/
theorem card_projZMod_le (m : ℕ) (S : Finset ℤ) : #(projZMod m S) ≤ #S := by
  rw [projZMod_def]
  exact Finset.card_image_le

/-- The residue-class fibre `{y ∈ S | (y : ZMod m) = x}` of `S : Finset ℤ` over `x : ZMod m`. -/
def fibre (m : ℕ) (S : Finset ℤ) (x : ZMod m) : Finset ℤ :=
  S.filter fun y : ℤ ↦ (y : ZMod m) = x

/-- Definitional unfolding of `fibre`. -/
theorem fibre_def (m : ℕ) (S : Finset ℤ) (x : ZMod m) :
    fibre m S x = S.filter fun y : ℤ ↦ (y : ZMod m) = x := by
  simp only [fibre]

@[simp, grind =]
theorem mem_fibre_iff {m : ℕ} {S : Finset ℤ} {x : ZMod m} {y : ℤ} :
    y ∈ fibre m S x ↔ y ∈ S ∧ (y : ZMod m) = x := by
  simp [fibre_def]

/-- Each fibre is a subset of `S`. -/
theorem fibre_subset (m : ℕ) (S : Finset ℤ) (x : ZMod m) : fibre m S x ⊆ S :=
  fun _ hy ↦ (mem_fibre_iff.mp hy).1

@[simp, grind =]
theorem fibre_nonempty_iff {m : ℕ} {S : Finset ℤ} {x : ZMod m} :
    (fibre m S x).Nonempty ↔ x ∈ projZMod m S := by
  simp [Finset.Nonempty, mem_fibre_iff, mem_projZMod_iff]

/-- Fibres over distinct elements of `ZMod m` are disjoint. -/
theorem pairwiseDisjoint_fibre (m : ℕ) (S : Finset ℤ) (U : Finset (ZMod m)) :
    Set.PairwiseDisjoint (U : Set (ZMod m)) (fibre m S) := by
  intro x₁ _ x₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne ((mem_fibre_iff.mp hy₁).2.symm.trans (mem_fibre_iff.mp hy₂).2)

/-- The sum of fibre cardinalities over any `U : Finset (ZMod m)` is at most `#S`. -/
theorem sum_card_fibre_le_card (m : ℕ) (S : Finset ℤ) (U : Finset (ZMod m)) :
    ∑ x ∈ U, #(fibre m S x) ≤ #S := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_fibre m S U)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun x _ ↦ fibre_subset m S x)

/-- Partitioning `S` into its nonempty fibres yields `∑ x ∈ projZMod m S, #(fibre m S x) = #S`. -/
theorem sum_card_fibre_eq_card (m : ℕ) (S : Finset ℤ) :
    ∑ x ∈ projZMod m S, #(fibre m S x) = #S := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_fibre m S (projZMod m S))]
  congr 1
  ext y
  simp only [Finset.mem_biUnion, mem_projZMod_iff, mem_fibre_iff]
  exact ⟨fun ⟨_, _, hy, _⟩ ↦ hy, fun hy ↦ ⟨(y : ZMod m), ⟨y, hy, rfl⟩, hy, rfl⟩⟩

private lemma vadd_eq_add_singleton (b : ℤ) (A : Finset ℤ) :
    b +ᵥ A = A + {b} := by
  ext x
  simp only [Finset.mem_vadd_finset, Finset.mem_add, Finset.mem_singleton, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, b, rfl, add_comm a b⟩
  · rintro ⟨a, ha, c, hc, rfl⟩
    rw [hc]
    exact ⟨a, ha, add_comm b a⟩

private lemma add_pair_eq_union (A : Finset ℤ) (b₁ b₂ : ℤ) :
    A + ({b₁, b₂} : Finset ℤ) = (b₁ +ᵥ A) ∪ (b₂ +ᵥ A) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, c, hc, rfl⟩
    rcases hc with hc₁ | hc₂
    · exact Or.inl ⟨a, ha, by rw [hc₁, add_comm]⟩
    · exact Or.inr ⟨a, ha, by rw [hc₂, add_comm]⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, b₁, Or.inl rfl, add_comm a b₁⟩
    · exact ⟨a, ha, b₂, Or.inr rfl, add_comm a b₂⟩

private lemma add_triple_eq_union (A : Finset ℤ) (b₁ b₂ b₃ : ℤ) :
    A + ({b₁, b₂, b₃} : Finset ℤ) = (A + ({b₁, b₃} : Finset ℤ)) ∪ (b₂ +ᵥ A) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, c, hc, rfl⟩
    rcases hc with hc₁ | hc₂ | hc₃
    · exact Or.inl ⟨a, ha, b₁, Or.inl rfl, by rw [hc₁]⟩
    · exact Or.inr ⟨a, ha, by rw [hc₂, add_comm]⟩
    · exact Or.inl ⟨a, ha, b₃, Or.inr rfl, by rw [hc₃]⟩
  · rintro (⟨a, ha, c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
    · rcases hc with hc₁ | hc₃
      · exact ⟨a, ha, b₁, Or.inl rfl, by rw [hc₁]⟩
      · exact ⟨a, ha, b₃, Or.inr (Or.inr rfl), by rw [hc₃]⟩
    · exact ⟨a, ha, b₂, Or.inr (Or.inl rfl), add_comm a b₂⟩

/-! ### 2. Equation  -/

private lemma add_pair_zero_eq (A : Finset ℤ) (m : ℕ) :
    A + ({0, (m : ℤ)} : Finset ℤ) = A ∪ ((m : ℤ) +ᵥ A) := by
  rw [add_pair_eq_union, zero_vadd]

/-- The projection of `A + {0, m}` modulo `m` equals `projZMod m A` (`main.tex:235`). -/
theorem projZMod_add_pair_zero (A : Finset ℤ) (m : ℕ) :
    projZMod m (A + ({0, (m : ℤ)} : Finset ℤ)) = projZMod m A := by
  rw [add_pair_zero_eq, projZMod_union, projZMod_vadd, Int.cast_natCast, ZMod.natCast_self,
    zero_vadd, Finset.union_self]

/-- Equation  (`main.tex:236-249`): for `A : Finset ℤ` and `0 < m`,
`#A + #(projZMod m A) ≤ #(A + {0, m})`. -/
theorem card_add_pair_zero_ge (A : Finset ℤ) {m : ℕ} (hm : 0 < m) :
    #A + #(projZMod m A) ≤ #(A + ({0, (m : ℤ)} : Finset ℤ)) := by
  rw [add_pair_zero_eq]
  set U := projZMod m A
  have hfibre_add : ∀ x ∈ U, #(fibre m A x) + 1 ≤ #(fibre m (A ∪ ((m : ℤ) +ᵥ A)) x) := by
    intro x hx
    have hfx_ne : (fibre m A x).Nonempty := fibre_nonempty_iff.mpr hx
    set amax : ℤ := (fibre m A x).max' hfx_ne
    have hamax_mem : amax ∈ fibre m A x := Finset.max'_mem _ hfx_ne
    have hamaxA : amax ∈ A := (mem_fibre_iff.mp hamax_mem).1
    have hamax_mod : (amax : ZMod m) = x := (mem_fibre_iff.mp hamax_mem).2
    have hshift_mem : (m : ℤ) + amax ∈ fibre m (A ∪ ((m : ℤ) +ᵥ A)) x := by
      refine mem_fibre_iff.mpr ⟨Finset.mem_union_right _ ?_, ?_⟩
      · exact Finset.mem_vadd_finset.mpr ⟨amax, hamaxA, rfl⟩
      · push_cast; simp [hamax_mod]
    have hshift_notMem : (m : ℤ) + amax ∉ fibre m A x := by
      intro hmem
      have hle : (m : ℤ) + amax ≤ amax := Finset.le_max' _ _ hmem
      omega
    have hsub : insert ((m : ℤ) + amax) (fibre m A x) ⊆ fibre m (A ∪ ((m : ℤ) +ᵥ A)) x := by
      refine Finset.insert_subset hshift_mem fun y hy ↦ mem_fibre_iff.mpr ?_
      exact ⟨Finset.mem_union_left _ (mem_fibre_iff.mp hy).1, (mem_fibre_iff.mp hy).2⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hshift_notMem] at hcard
  have hsum :
      ∑ x ∈ U, (#(fibre m A x) + 1) ≤ ∑ x ∈ U, #(fibre m (A ∪ ((m : ℤ) +ᵥ A)) x) :=
    Finset.sum_le_sum hfibre_add
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    sum_card_fibre_eq_card m A] at hsum
  exact hsum.trans (sum_card_fibre_le_card m (A ∪ ((m : ℤ) +ᵥ A)) U)

/-! ### 3. Normalized `B` helpers and Lemma 5 -/

private lemma pos_of_min'_zero_max' {B : Finset ℤ} {hB : B.Nonempty} (hB2 : 2 ≤ #B)
    {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    0 < m := by
  by_contra hm0
  have hm_eq : (m : ℤ) = 0 := by omega
  have hsub : B ⊆ {0} := fun b hb ↦ by
    have h0 : 0 ≤ b := hmin ▸ Finset.min'_le B b hb
    have hm : b ≤ 0 := hm_eq ▸ hmax ▸ Finset.le_max' B b hb
    exact Finset.mem_singleton.mpr (le_antisymm hm h0)
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  omega

private lemma card_erase_max_eq {B : Finset ℤ} {hB : B.Nonempty} {m : ℕ}
    (hmax : B.max' hB = (m : ℤ)) :
    #(B.erase (m : ℤ)) = #B - 1 :=
  Finset.card_erase_of_mem (hmax ▸ Finset.max'_mem B hB)

private lemma injOn_zmod_erase_max {B : Finset ℤ} {hB : B.Nonempty} {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    Set.InjOn (↑· : ℤ → ZMod m) (B.erase (m : ℤ)) := by
  intro b₁ hb₁ b₂ hb₂ heq
  obtain ⟨hb₁_ne, hb₁B⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hb₁)
  obtain ⟨hb₂_ne, hb₂B⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hb₂)
  have h1_ge : 0 ≤ b₁ := hmin ▸ Finset.min'_le B b₁ hb₁B
  have h1_lt : b₁ < (m : ℤ) :=
    lt_of_le_of_ne (hmax ▸ Finset.le_max' B b₁ hb₁B) hb₁_ne
  have h2_ge : 0 ≤ b₂ := hmin ▸ Finset.min'_le B b₂ hb₂B
  have h2_lt : b₂ < (m : ℤ) :=
    lt_of_le_of_ne (hmax ▸ Finset.le_max' B b₂ hb₂B) hb₂_ne
  have hdvd : (m : ℤ) ∣ b₁ - b₂ := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact heq.symm
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · have hle : (m : ℤ) * k ≤ -(m : ℤ) := by nlinarith
      omega
    · have hge : (m : ℤ) ≤ (m : ℤ) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk
  omega

/-- For `B` with `2 ≤ #B`, `min(B) = 0`, and `max(B) = m`, deleting `m` preserves `projZMod m B`. -/
theorem projZMod_erase_max {B : Finset ℤ} {hB : B.Nonempty} (hB2 : 2 ≤ #B) {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    projZMod m (B.erase (m : ℤ)) = projZMod m B := by
  have hm_pos := pos_of_min'_zero_max' hB2 hmin hmax
  ext x
  simp only [mem_projZMod_iff, Finset.mem_erase]
  constructor
  · rintro ⟨y, ⟨_, hy⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    by_cases hym : y = (m : ℤ)
    · refine ⟨0, ⟨by omega, hmin ▸ Finset.min'_mem B hB⟩, ?_⟩
      subst hym
      simp
    · exact ⟨y, ⟨hym, hy⟩, rfl⟩

/-- For `B` with `2 ≤ #B`, `min(B) = 0`, and `max(B) = m`, `#(projZMod m B) = #B - 1`. -/
theorem card_projZMod_eq_card_sub_one {B : Finset ℤ} {hB : B.Nonempty} (hB2 : 2 ≤ #B)
    {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    #(projZMod m B) = #B - 1 := by
  rw [← projZMod_erase_max hB2 hmin hmax, projZMod_def,
    Finset.card_image_of_injOn (injOn_zmod_erase_max hmin hmax),
    card_erase_max_eq hmax]

/-- Lemma 5 (, `main.tex:296-300`): lower bound on the expected number of new
residues in `b +ᵥ A₁` outside `projZMod m A` as `b` ranges uniformly over `B \ {m}`. -/
theorem lem8_2 (A : Finset ℤ) {B : Finset ℤ} (A₁ : Finset ℤ)
    (hB : B.Nonempty) (hB2 : 2 ≤ #B) {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b ∈ B.erase (m : ℤ),
        (#((b +ᵥ A₁).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) ≥
      (#A₁ : ℝ) * max 0 (((#(projZMod m B) : ℝ) - #(projZMod m A)) / #(projZMod m B)) := by
  have hcardE : #(B.erase (m : ℤ)) = #B - 1 := card_erase_max_eq hmax
  have hcardB : #(projZMod m B) = #B - 1 := card_projZMod_eq_card_sub_one hB2 hmin hmax
  have hinj : Set.InjOn (↑· : ℤ → ZMod m) (B.erase (m : ℤ)) :=
    injOn_zmod_erase_max hmin hmax
  by_cases hle : #(projZMod m B) ≤ #(projZMod m A)
  · have hmax_zero :
        max 0 (((#(projZMod m B) : ℝ) - #(projZMod m A)) / #(projZMod m B)) = 0 := by
      refine max_eq_left (div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _))
      have : (#(projZMod m B) : ℝ) ≤ (#(projZMod m A) : ℝ) := by exact_mod_cast hle
      linarith
    rw [hmax_zero, mul_zero]
    positivity
  · have hlt : #(projZMod m A) < #(projZMod m B) := lt_of_not_ge hle
    have hcardE_pos : (0 : ℝ) < (#(B.erase (m : ℤ)) : ℝ) := by
      rw [hcardE]
      have : 1 ≤ #B - 1 := by omega
      exact_mod_cast this
    have hnat_sum :
        #A₁ * (#(projZMod m B) - #(projZMod m A)) ≤
          ∑ b ∈ B.erase (m : ℤ),
            #((b +ᵥ A₁).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) := by
      have hrewrite : ∀ b : ℤ,
          #((b +ᵥ A₁).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) =
            ∑ a ∈ A₁, if ((b + a : ℤ) : ZMod m) ∉ projZMod m A then 1 else 0 := by
        intro b
        have hmap :
            (b +ᵥ A₁).filter (fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) =
              (A₁.filter fun a : ℤ ↦ ((b + a : ℤ) : ZMod m) ∉ projZMod m A).image (b + ·) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, hx⟩
            exact ⟨a, ⟨ha, hx⟩, rfl⟩
          · rintro ⟨a, ⟨ha, hx⟩, rfl⟩
            exact ⟨⟨a, ha, rfl⟩, hx⟩
        rw [hmap, Finset.card_image_of_injective _ (fun _ _ hxy ↦ add_left_cancel hxy),
          Finset.card_filter]
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      have hterm : ∀ a ∈ A₁,
          #(projZMod m B) - #(projZMod m A) ≤
            ∑ b ∈ B.erase (m : ℤ),
              if ((b + a : ℤ) : ZMod m) ∉ projZMod m A then 1 else 0 := by
        intro a _
        let g : ℤ → ZMod m := fun b ↦ ((b + a : ℤ) : ZMod m)
        have hginj : Set.InjOn g (B.erase (m : ℤ)) := by
          intro b₁ hb₁ b₂ hb₂ hgb
          apply hinj hb₁ hb₂
          dsimp only [g] at hgb
          push_cast at hgb
          exact add_right_cancel hgb
        have hfilt_eq :
            ((B.erase (m : ℤ)).filter fun b ↦ g b ∉ projZMod m A).image g =
              ((B.erase (m : ℤ)).image g) \ projZMod m A := by
          ext z
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨b, ⟨hb, hgb⟩, rfl⟩
            exact ⟨⟨b, hb, rfl⟩, hgb⟩
          · rintro ⟨⟨b, hb, rfl⟩, hgb⟩
            exact ⟨b, ⟨hb, hgb⟩, rfl⟩
        rw [← Finset.card_filter,
          ← Finset.card_image_of_injOn (hginj.mono (Finset.filter_subset _ _)),
          hfilt_eq]
        have hcard_img : #((B.erase (m : ℤ)).image g) = #(projZMod m B) := by
          rw [Finset.card_image_of_injOn hginj, hcardE, hcardB]
        have hsdiff := Finset.card_sdiff_add_card_inter ((B.erase (m : ℤ)).image g) (projZMod m A)
        have hinter : #(((B.erase (m : ℤ)).image g) ∩ projZMod m A) ≤ #(projZMod m A) :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      calc #A₁ * (#(projZMod m B) - #(projZMod m A))
          = ∑ _a ∈ A₁, (#(projZMod m B) - #(projZMod m A)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ A₁, ∑ b ∈ B.erase (m : ℤ),
              if ((b + a : ℤ) : ZMod m) ∉ projZMod m A then 1 else 0 :=
            Finset.sum_le_sum hterm
    have hreal_sum :
        (#A₁ : ℝ) * ((#(projZMod m B) : ℝ) - #(projZMod m A)) ≤
          ∑ b ∈ B.erase (m : ℤ),
            (#((b +ᵥ A₁).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) := by
      have hcast :
          ((#A₁ * (#(projZMod m B) - #(projZMod m A)) : ℕ) : ℝ) ≤
            ((∑ b ∈ B.erase (m : ℤ),
              #((b +ᵥ A₁).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℕ) : ℝ) := by
        exact_mod_cast hnat_sum
      rw [Nat.cast_mul, Nat.cast_sub hlt.le] at hcast
      push_cast at hcast
      exact hcast
    have hmax_pos :
        max 0 (((#(projZMod m B) : ℝ) - #(projZMod m A)) / #(projZMod m B)) =
          ((#(projZMod m B) : ℝ) - #(projZMod m A)) / #(projZMod m B) := by
      refine max_eq_right (div_nonneg ?_ (Nat.cast_nonneg _))
      have : (#(projZMod m A) : ℝ) ≤ (#(projZMod m B) : ℝ) := by exact_mod_cast hlt.le
      linarith
    rw [ge_iff_le, hmax_pos]
    have hden : (#(B.erase (m : ℤ)) : ℝ) = (#(projZMod m B) : ℝ) := by
      exact_mod_cast hcardE.trans hcardB.symm
    calc (#A₁ : ℝ) * (((#(projZMod m B) : ℝ) - #(projZMod m A)) / (#(projZMod m B) : ℝ))
        = (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
            ((#A₁ : ℝ) * ((#(projZMod m B) : ℝ) - #(projZMod m A))) := by
          rw [hden]; ring
      _ ≤ (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
            ∑ b ∈ B.erase (m : ℤ),
              (#((b +ᵥ A₁).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) :=
          mul_le_mul_of_nonneg_left hreal_sum (inv_nonneg.mpr hcardE_pos.le)

/-! ### 4. Theorem 4 and Lemma 6 -/

private lemma card_add_union_filter_le {A S : Finset ℤ} {m : ℕ} (b : ℤ)
    (hproj : projZMod m S = projZMod m A) :
    #S + #((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) ≤
      #(S ∪ (b +ᵥ A)) := by
  have hdisj :
      Disjoint S ((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) := by
    rw [Finset.disjoint_left]
    intro x hxS hxF
    have hmem : (x : ZMod m) ∈ projZMod m A := by
      rw [← hproj]
      exact mem_projZMod_iff.mpr ⟨x, hxS, rfl⟩
    exact (Finset.mem_filter.mp hxF).2 hmem
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset Finset.subset_union_left
    (Finset.filter_subset _ _ |>.trans Finset.subset_union_right))

/-- Theorem 4 (, `main.tex:289-292`). -/
theorem technical_three_translates_Z (A : Finset ℤ) {B : Finset ℤ}
    (hB : B.Nonempty) (hB2 : 2 ≤ #B) {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) ≥
      (#A : ℝ) + #(projZMod m A) +
        (#A : ℝ) * max 0 (((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1)) := by
  have hm_pos := pos_of_min'_zero_max' hB2 hmin hmax
  have hcardE : #(B.erase (m : ℤ)) = #B - 1 := card_erase_max_eq hmax
  have hcardB : #(projZMod m B) = #B - 1 := card_projZMod_eq_card_sub_one hB2 hmin hmax
  have hcardE_pos : (0 : ℝ) < (#(B.erase (m : ℤ)) : ℝ) := by
    rw [hcardE]
    have : 1 ≤ #B - 1 := by omega
    exact_mod_cast this
  have hpair_ge := card_add_pair_zero_ge A hm_pos
  have hpt : ∀ b ∈ B.erase (m : ℤ),
      (#A : ℝ) + (#(projZMod m A) : ℝ) +
        (#((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) ≤
        (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    intro b _
    have hnat :
        #A + #(projZMod m A) +
          #((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) ≤
          #(A + ({0, b, (m : ℤ)} : Finset ℤ)) := by
      rw [add_triple_eq_union]
      have h1 := card_add_union_filter_le b (projZMod_add_pair_zero A m)
      omega
    exact_mod_cast hnat
  have hsum_le :
      (#(B.erase (m : ℤ)) : ℝ) * ((#A : ℝ) + #(projZMod m A)) +
        ∑ b ∈ B.erase (m : ℤ),
          (#((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) ≤
        ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    calc (#(B.erase (m : ℤ)) : ℝ) * ((#A : ℝ) + #(projZMod m A)) +
          ∑ b ∈ B.erase (m : ℤ),
            (#((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ)
        = ∑ b ∈ B.erase (m : ℤ),
            ((#A : ℝ) + #(projZMod m A) +
              (#((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) :=
          Finset.sum_le_sum hpt
  have havg :
      (#A : ℝ) + #(projZMod m A) +
        (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
          ∑ b ∈ B.erase (m : ℤ),
            (#((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) ≤
        (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
          ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcardE_pos.le)
    rwa [mul_add, inv_mul_cancel_left₀ hcardE_pos.ne'] at hmul
  have hlem := lem8_2 A A hB hB2 hmin hmax
  have hB_cast : (#(projZMod m B) : ℝ) = (#B : ℝ) - 1 := by
    rw [hcardB, Nat.cast_sub (by omega)]
    simp
  rw [hB_cast] at hlem
  linarith

/-- Lemma 6 (, `main.tex:307-312`). -/
theorem residue_vs2 {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    (hcardB : #B - 1 = #(projZMod m B))
    (h8 : 8 * #(projZMod m A) ≤ #(projZMod m B)) :
    ((#(B.erase (m : ℤ)) : ℝ) ^ 2)⁻¹ *
      ∑ b₂ ∈ B.erase (m : ℤ), ∑ b₃ ∈ B.erase (m : ℤ),
        (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ) ≥
      (2.5 : ℝ) * (#A : ℝ) := by
  have ht_pos : 1 ≤ #(projZMod m A) := (projZMod_nonempty m hA).card_pos
  have hB2 : 2 ≤ #B := by omega
  have hcardE : #(B.erase (m : ℤ)) = #B - 1 := card_erase_max_eq hmax
  have hcardE_pos : (0 : ℝ) < (#(B.erase (m : ℤ)) : ℝ) := by
    rw [hcardE]; exact_mod_cast (by omega : 1 ≤ #B - 1)
  have hs_pos : (0 : ℝ) < (#(projZMod m B) : ℝ) := by
    exact_mod_cast (by omega : 0 < #(projZMod m B))
  have h8_real : 8 * (#(projZMod m A) : ℝ) ≤ (#(projZMod m B) : ℝ) := by exact_mod_cast h8
  have hinner : ∀ b₂ ∈ B.erase (m : ℤ),
      (#(A + ({0, b₂} : Finset ℤ)) : ℝ) + (3 / 4 : ℝ) * (#A : ℝ) ≤
        (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
          ∑ b₃ ∈ B.erase (m : ℤ), (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ) := by
    intro b₂ _
    set A' : Finset ℤ := A + ({0, b₂} : Finset ℤ)
    have hprojA' : #(projZMod m A') ≤ 2 * #(projZMod m A) := by
      have heq : A' = A ∪ (b₂ +ᵥ A) := by
        dsimp only [A']
        rw [add_pair_eq_union, zero_vadd]
      rw [heq, projZMod_union, projZMod_vadd]
      calc #(projZMod m A ∪ ((b₂ : ZMod m) +ᵥ projZMod m A))
          ≤ #(projZMod m A) + #((b₂ : ZMod m) +ᵥ projZMod m A) := Finset.card_union_le _ _
        _ = 2 * #(projZMod m A) := by rw [Finset.card_vadd_finset, two_mul]
    have hpt3 : ∀ b₃ ∈ B.erase (m : ℤ),
        (#A' : ℝ) +
          (#((b₃ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A') : ℝ) ≤
          (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ) := by
      intro b₃ _
      have hsub_union :
          A' ∪ (b₃ +ᵥ A) ⊆ A + ({0, b₂, b₃} : Finset ℤ) := by
        have htri :
            A + ({0, b₂, b₃} : Finset ℤ) = (A + ({0, b₂} : Finset ℤ)) ∪ (b₃ +ᵥ A) := by
          have hs : ({0, b₂, b₃} : Finset ℤ) = ({0, b₃, b₂} : Finset ℤ) := by
            ext z; simp [or_comm, or_assoc]
          rw [hs, add_triple_eq_union, show ({0, b₂} : Finset ℤ) = {0, b₂} from rfl]
        rw [htri]
      have hdisj :
          Disjoint A' ((b₃ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A') := by
        rw [Finset.disjoint_left]
        intro x hxA' hxF
        exact (Finset.mem_filter.mp hxF).2 (mem_projZMod_iff.mpr ⟨x, hxA', rfl⟩)
      have hnat :
          #A' + #((b₃ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A') ≤
            #(A + ({0, b₂, b₃} : Finset ℤ)) := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card ((Finset.union_subset Finset.subset_union_left
          (Finset.filter_subset _ _ |>.trans Finset.subset_union_right)).trans hsub_union)
      exact_mod_cast hnat
    have hsum3 :
        (#(B.erase (m : ℤ)) : ℝ) * (#A' : ℝ) +
          ∑ b₃ ∈ B.erase (m : ℤ),
            (#((b₃ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A') : ℝ) ≤
          ∑ b₃ ∈ B.erase (m : ℤ), (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ) := by
      calc (#(B.erase (m : ℤ)) : ℝ) * (#A' : ℝ) +
            ∑ b₃ ∈ B.erase (m : ℤ),
              (#((b₃ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A') : ℝ)
          = ∑ b₃ ∈ B.erase (m : ℤ), ((#A' : ℝ) +
              (#((b₃ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A') : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b₃ ∈ B.erase (m : ℤ), (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ) :=
            Finset.sum_le_sum hpt3
    have havg3 :
        (#A' : ℝ) + (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
          ∑ b₃ ∈ B.erase (m : ℤ),
            (#((b₃ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A') : ℝ) ≤
          (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
            ∑ b₃ ∈ B.erase (m : ℤ), (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsum3 (inv_nonneg.mpr hcardE_pos.le)
      rwa [mul_add, inv_mul_cancel_left₀ hcardE_pos.ne'] at hmul
    have hlem3 := lem8_2 A' A hB hB2 hmin hmax
    have hfrac3 : (3 / 4 : ℝ) ≤
        max 0 (((#(projZMod m B) : ℝ) - #(projZMod m A')) / #(projZMod m B)) := by
      refine le_trans ?_ (le_max_right _ _)
      have hle' : (#(projZMod m A') : ℝ) ≤ 2 * (#(projZMod m A) : ℝ) := by exact_mod_cast hprojA'
      rw [le_div_iff₀ hs_pos]
      linarith
    have hmul3 : (3 / 4 : ℝ) * (#A : ℝ) ≤
        (#A : ℝ) * max 0 (((#(projZMod m B) : ℝ) - #(projZMod m A')) / #(projZMod m B)) := by
      rw [mul_comm (3 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left hfrac3 (Nat.cast_nonneg _)
    linarith
  have houter_pt : ∀ b₂ ∈ B.erase (m : ℤ),
      (#A : ℝ) + (#((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) ≤
        (#(A + ({0, b₂} : Finset ℤ)) : ℝ) := by
    intro b₂ _
    have hnat :
        #A + #((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) ≤
          #(A + ({0, b₂} : Finset ℤ)) := by
      rw [add_pair_eq_union, zero_vadd]
      exact card_add_union_filter_le b₂ rfl
    exact_mod_cast hnat
  have hsum2 :
      (#(B.erase (m : ℤ)) : ℝ) * ((1 + 3 / 4 : ℝ) * (#A : ℝ)) +
        ∑ b₂ ∈ B.erase (m : ℤ),
          (#((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) ≤
        ∑ b₂ ∈ B.erase (m : ℤ),
          ((#(B.erase (m : ℤ)) : ℝ)⁻¹ *
            ∑ b₃ ∈ B.erase (m : ℤ), (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ)) := by
    calc (#(B.erase (m : ℤ)) : ℝ) * ((1 + 3 / 4 : ℝ) * (#A : ℝ)) +
          ∑ b₂ ∈ B.erase (m : ℤ),
            (#((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ)
        = ∑ b₂ ∈ B.erase (m : ℤ),
            ((#A : ℝ) + (#((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) +
              (3 / 4 : ℝ) * (#A : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ b₂ ∈ B.erase (m : ℤ),
            ((#(A + ({0, b₂} : Finset ℤ)) : ℝ) + (3 / 4 : ℝ) * (#A : ℝ)) :=
          Finset.sum_le_sum fun b₂ hb₂ ↦ add_le_add_left (houter_pt b₂ hb₂) _
      _ ≤ ∑ b₂ ∈ B.erase (m : ℤ),
            ((#(B.erase (m : ℤ)) : ℝ)⁻¹ *
              ∑ b₃ ∈ B.erase (m : ℤ), (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ)) :=
          Finset.sum_le_sum hinner
  have havg2 :
      (1 + 3 / 4 : ℝ) * (#A : ℝ) + (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
          ∑ b₂ ∈ B.erase (m : ℤ),
            (#((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) ≤
        ((#(B.erase (m : ℤ)) : ℝ) ^ 2)⁻¹ *
          ∑ b₂ ∈ B.erase (m : ℤ), ∑ b₃ ∈ B.erase (m : ℤ),
            (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum2 (inv_nonneg.mpr hcardE_pos.le)
    rw [mul_add, inv_mul_cancel_left₀ hcardE_pos.ne'] at hmul
    have hrhs :
        (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
          ∑ b₂ ∈ B.erase (m : ℤ),
            ((#(B.erase (m : ℤ)) : ℝ)⁻¹ *
              ∑ b₃ ∈ B.erase (m : ℤ), (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ)) =
          ((#(B.erase (m : ℤ)) : ℝ) ^ 2)⁻¹ *
            ∑ b₂ ∈ B.erase (m : ℤ), ∑ b₃ ∈ B.erase (m : ℤ),
              (#(A + ({0, b₂, b₃} : Finset ℤ)) : ℝ) := by
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← sq]
    rwa [← hrhs]
  have hlem2 := lem8_2 A A hB hB2 hmin hmax
  have hfrac2 : (7 / 8 : ℝ) ≤
      max 0 (((#(projZMod m B) : ℝ) - #(projZMod m A)) / #(projZMod m B)) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hs_pos]
    linarith
  have hmul2 : (7 / 8 : ℝ) * (#A : ℝ) ≤
      (#A : ℝ) * max 0 (((#(projZMod m B) : ℝ) - #(projZMod m A)) / #(projZMod m B)) := by
    rw [mul_comm (7 / 8 : ℝ)]
    exact mul_le_mul_of_nonneg_left hfrac2 (Nat.cast_nonneg _)
  linarith

/-! ### 5. Equation  and Theorem 1 -/

/-- Equation  (`main.tex:259-262`): expectation form of Theorem 1 for
normalized `B` with `min(B) = 0`, `max(B) = m`, `2 ≤ #B`, and `#B ≤ #A`. -/
theorem intro_three_translates_Z_expectation {A B : Finset ℤ}
    (hB : B.Nonempty) (hB2 : 2 ≤ #B) (hAB : #B ≤ #A) {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) ≥
      (#A : ℝ) + #B - 1 := by
  have htech := technical_three_translates_Z A hB hB2 hmin hmax
  have hB_pos : (0 : ℝ) < (#B : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB2
    linarith
  by_cases hle : #B - 1 ≤ #(projZMod m A)
  · have hmax_nonneg :
        0 ≤ max 0 (((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1)) := le_max_left _ _
    have hmul_nonneg :
        0 ≤ (#A : ℝ) * max 0 (((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1)) :=
      mul_nonneg (Nat.cast_nonneg _) hmax_nonneg
    have hle_real : (#B : ℝ) - 1 ≤ (#(projZMod m A) : ℝ) := by
      have h1 : #B ≤ #(projZMod m A) + 1 := by omega
      have : (#B : ℝ) ≤ (#(projZMod m A) : ℝ) + 1 := by exact_mod_cast h1
      linarith
    linarith
  · have hlt : #(projZMod m A) < #B - 1 := lt_of_not_ge hle
    have hfrac_nonneg : 0 ≤ ((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1) := by
      refine div_nonneg ?_ hB_pos.le
      have h1 : #(projZMod m A) + 1 ≤ #B := by omega
      have : (#(projZMod m A) : ℝ) + 1 ≤ (#B : ℝ) := by exact_mod_cast h1
      linarith
    have hmax_eq :
        max 0 (((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1)) =
          ((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1) :=
      max_eq_right hfrac_nonneg
    have hAB_real : (#B : ℝ) - 1 ≤ (#A : ℝ) := by
      have : (#B : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hAB
      linarith
    have hmul_ge :
        (#B : ℝ) - 1 - #(projZMod m A) ≤
          (#A : ℝ) * (((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1)) := by
      calc (#B : ℝ) - 1 - #(projZMod m A)
          = ((#B : ℝ) - 1) * (((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1)) := by
            rw [mul_div_cancel₀ _ hB_pos.ne']
        _ ≤ (#A : ℝ) * (((#B : ℝ) - 1 - #(projZMod m A)) / ((#B : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hAB_real hfrac_nonneg
    rw [hmax_eq] at htech
    linarith

private lemma vadd_triple_shift (A : Finset ℤ) (b₀ b' b₁ : ℤ) :
    A + ({b₀, b' + b₀, b₁} : Finset ℤ) = b₀ +ᵥ (A + ({0, b', b₁ - b₀} : Finset ℤ)) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_vadd_finset,
    vadd_eq_add]
  constructor
  · rintro ⟨a, ha, c, hc, rfl⟩
    rcases hc with hc₀ | hc' | hc₁
    · exact ⟨a + 0, ⟨a, ha, 0, Or.inl rfl, rfl⟩, by rw [hc₀]; ring⟩
    · exact ⟨a + b', ⟨a, ha, b', Or.inr (Or.inl rfl), rfl⟩, by rw [hc']; ring⟩
    · exact ⟨a + (b₁ - b₀), ⟨a, ha, b₁ - b₀, Or.inr (Or.inr rfl), rfl⟩, by rw [hc₁]; ring⟩
  · rintro ⟨y, ⟨a, ha, c, hc, rfl⟩, rfl⟩
    rcases hc with hc₀ | hc' | hc₁
    · exact ⟨a, ha, b₀, Or.inl rfl, by rw [hc₀]; ring⟩
    · exact ⟨a, ha, b' + b₀, Or.inr (Or.inl rfl), by rw [hc']; ring⟩
    · exact ⟨a, ha, b₁, Or.inr (Or.inr rfl), by rw [hc₁]; ring⟩

/-- Theorem 1 (, `main.tex:102-106`): for finite nonempty
`A, B : Finset ℤ` with `#B ≤ #A`, there exist `b₁, b₂, b₃ ∈ B` such that
`#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
theorem intro_three_translates_Z {A B : Finset ℤ} (hB : B.Nonempty) (hAB : #B ≤ #A) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + ({b₁, b₂, b₃} : Finset ℤ)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hB.card_pos) with hB1 | hB2
  · obtain ⟨b, hb⟩ := hB
    have htriple : ({b, b, b} : Finset ℤ) = {b} := by ext z; simp
    refine ⟨b, hb, b, hb, b, hb, ?_⟩
    rw [htriple, ← vadd_eq_add_singleton, Finset.card_vadd_finset]
    omega
  · set b₀ : ℤ := B.min' hB
    set b₁ : ℤ := B.max' hB
    set B' : Finset ℤ := (-b₀) +ᵥ B
    set m : ℕ := (b₁ - b₀).toNat
    have hb₀_mem : b₀ ∈ B := Finset.min'_mem B hB
    have hb₁_mem : b₁ ∈ B := Finset.max'_mem B hB
    have hb₀_le_b₁ : b₀ ≤ b₁ := Finset.min'_le B b₁ hb₁_mem
    have hm_cast : (m : ℤ) = b₁ - b₀ := Int.toNat_of_nonneg (by omega)
    have hB' : B'.Nonempty := hB.vadd_finset
    have hcardB' : #B' = #B := Finset.card_vadd_finset _ _
    have hmin' : B'.min' hB' = 0 := by
      refine le_antisymm (Finset.min'_le B' 0 ?_) (Finset.le_min' B' hB' 0 fun x hx ↦ ?_)
      · exact Finset.mem_vadd_finset.mpr ⟨b₀, hb₀_mem, by simp [b₀]⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
        have hle := Finset.min'_le B b hb
        simp only [vadd_eq_add]; omega
    have hmax' : B'.max' hB' = (m : ℤ) := by
      refine le_antisymm (Finset.max'_le B' hB' (m : ℤ) fun x hx ↦ ?_)
        (Finset.le_max' B' (m : ℤ) ?_)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
        have hle := Finset.le_max' B b hb
        simp only [vadd_eq_add]; omega
      · exact Finset.mem_vadd_finset.mpr ⟨b₁, hb₁_mem, by simp only [vadd_eq_add]; omega⟩
    have hexp := intro_three_translates_Z_expectation (A := A) hB'
      (by rw [hcardB']; omega) (by rw [hcardB']; exact hAB) hmin' hmax'
    have hE_ne : (B'.erase (m : ℤ)).Nonempty := by
      rw [← Finset.card_pos, card_erase_max_eq hmax', hcardB']
      omega
    have hcardE_pos : (0 : ℝ) < (#(B'.erase (m : ℤ)) : ℝ) := by
      exact_mod_cast hE_ne.card_pos
    have hsum_ge :
        (#(B'.erase (m : ℤ)) : ℝ) * ((#A : ℝ) + #B' - 1) ≤
          ∑ b' ∈ B'.erase (m : ℤ), (#(A + ({0, b', (m : ℤ)} : Finset ℤ)) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (ge_iff_le.mp hexp) hcardE_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcardE_pos.ne', one_mul] at hmul
    have hex_b' : ∃ b' ∈ B'.erase (m : ℤ),
        #A + #B - 1 ≤ #(A + ({0, b', (m : ℤ)} : Finset ℤ)) := by
      by_contra hlt_all
      push Not at hlt_all
      have hlt_real : ∀ b' ∈ B'.erase (m : ℤ),
          (#(A + ({0, b', (m : ℤ)} : Finset ℤ)) : ℝ) < (#A : ℝ) + #B' - 1 := by
        intro b' hb'
        have h1 : #(A + ({0, b', (m : ℤ)} : Finset ℤ)) + 2 ≤ #A + #B' := by
          have := hlt_all b' hb'
          omega
        have h2 : (#(A + ({0, b', (m : ℤ)} : Finset ℤ)) : ℝ) + 2 ≤ (#A : ℝ) + #B' := by
          exact_mod_cast h1
        linarith
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hE_ne hlt_real
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      linarith
    obtain ⟨b', hb'E, hcard_ge⟩ := hex_b'
    obtain ⟨b₂, hb₂, hb'eq⟩ := Finset.mem_vadd_finset.mp (Finset.erase_subset _ _ hb'E)
    have hb₂_eq : b' + b₀ = b₂ := by simp only [vadd_eq_add] at hb'eq; omega
    refine ⟨b₀, hb₀_mem, b' + b₀, hb₂_eq ▸ hb₂, b₁, hb₁_mem, ?_⟩
    rw [vadd_triple_shift, ← hm_cast, Finset.card_vadd_finset]
    exact hcard_ge

/-! ### 6. Theorem 7 -/

private lemma card_sdiff_vadd_ge {m : ℕ} (tA tB : Finset (ZMod m)) (x : ZMod m) :
    (#tB : ℤ) - #tA ≤ (#((x +ᵥ tB) \ tA) : ℤ) := by
  have hs := Finset.card_sdiff_add_card_inter (x +ᵥ tB) tA
  have hinter : #((x +ᵥ tB) ∩ tA) ≤ #tA := Finset.card_le_card Finset.inter_subset_right
  rw [Finset.card_vadd_finset] at hs
  omega

/-- Theorem 7 (, `main.tex:317-321`). -/
theorem strengthening_of_three_translates {A B : Finset ℤ}
    (hB : B.Nonempty) (hAB : #A = #B) (hB2 : 2 ≤ #B) {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) ≥
      (#A : ℝ) + #B - 1 +
        max 0 (((2 * (#(projZMod m A) : ℝ) - m) * ((m : ℝ) - (#B - 1)) - 1) / (#B - 1)) := by
  have hbase := intro_three_translates_Z_expectation hB hB2 (le_of_eq hAB.symm) hmin hmax
  by_cases hnonpos :
      ((2 * (#(projZMod m A) : ℝ) - m) * ((m : ℝ) - (#B - 1)) - 1) / (#B - 1) ≤ 0
  · rw [max_eq_left hnonpos, add_zero]
    exact hbase
  have hm_pos := pos_of_min'_zero_max' hB2 hmin hmax
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcardE : #(B.erase (m : ℤ)) = #B - 1 := card_erase_max_eq hmax
  have hcardB : #(projZMod m B) = #B - 1 := card_projZMod_eq_card_sub_one hB2 hmin hmax
  have hinj : Set.InjOn (↑· : ℤ → ZMod m) (B.erase (m : ℤ)) :=
    injOn_zmod_erase_max hmin hmax
  set tA : Finset (ZMod m) := projZMod m A
  set tB : Finset (ZMod m) := projZMod m B
  set s : ℕ := #B - 1
  set n : ℕ := #B
  set t : ℕ := #tA
  have ht_le_n : t ≤ n := by
    rw [← hAB]
    exact card_projZMod_le m A
  have ht_le_m : t ≤ m := by
    calc t ≤ #(Finset.univ : Finset (ZMod m)) := Finset.card_le_univ tA
      _ = m := ZMod.card m
  have hs_eq_tB : s = #tB := hcardB.symm
  have hs_le_m : s ≤ m := by
    rw [hs_eq_tB]
    calc #tB ≤ #(Finset.univ : Finset (ZMod m)) := Finset.card_le_univ tB
      _ = m := ZMod.card m
  have hpair := card_add_pair_zero_ge A hm_pos
  have hpt : ∀ b ∈ B.erase (m : ℤ),
      #A + t + #((b +ᵥ A).filter fun y : ℤ ↦ (y : ZMod m) ∉ tA) ≤
        #(A + ({0, b, (m : ℤ)} : Finset ℤ)) := by
    intro b _
    rw [add_triple_eq_union]
    have h1 := card_add_union_filter_le b (projZMod_add_pair_zero A m)
    dsimp only [t, tA] at h1 ⊢
    omega
  have hsum_pt :
      s * (#A + t) +
        ∑ b ∈ B.erase (m : ℤ), #((b +ᵥ A).filter fun y : ℤ ↦ (y : ZMod m) ∉ tA) ≤
        ∑ b ∈ B.erase (m : ℤ), #(A + ({0, b, (m : ℤ)} : Finset ℤ)) := by
    calc s * (#A + t) +
          ∑ b ∈ B.erase (m : ℤ), #((b +ᵥ A).filter fun y : ℤ ↦ (y : ZMod m) ∉ tA)
        = ∑ b ∈ B.erase (m : ℤ),
            (#A + t + #((b +ᵥ A).filter fun y : ℤ ↦ (y : ZMod m) ∉ tA)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcardE]
      _ ≤ ∑ b ∈ B.erase (m : ℤ), #(A + ({0, b, (m : ℤ)} : Finset ℤ)) :=
          Finset.sum_le_sum hpt
  let c : ZMod m → ℕ := fun x ↦ #((x +ᵥ tB) \ tA)
  have hdouble_count :
      ∑ b ∈ B.erase (m : ℤ), #((b +ᵥ A).filter fun y : ℤ ↦ (y : ZMod m) ∉ tA) =
        ∑ x ∈ tA, #(fibre m A x) * c x := by
    have hrewrite : ∀ b : ℤ,
        #((b +ᵥ A).filter fun y : ℤ ↦ (y : ZMod m) ∉ tA) =
          ∑ a ∈ A, if (b : ZMod m) + (a : ZMod m) ∉ tA then 1 else 0 := by
      intro b
      have hmap :
          (b +ᵥ A).filter (fun y : ℤ ↦ (y : ZMod m) ∉ tA) =
            (A.filter fun a : ℤ ↦ (b : ZMod m) + (a : ZMod m) ∉ tA).image (b + ·) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hy⟩
          exact ⟨a, ⟨ha, by push_cast at hy; exact hy⟩, rfl⟩
        · rintro ⟨a, ⟨ha, ha_mod⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, by push_cast; exact ha_mod⟩
      rw [hmap, Finset.card_image_of_injective _ (fun _ _ hxy ↦ add_left_cancel hxy),
        Finset.card_filter]
    simp_rw [hrewrite]
    have hfib : ∀ b : ℤ,
        ∑ a ∈ A, (if (b : ZMod m) + (a : ZMod m) ∉ tA then 1 else 0) =
          ∑ x ∈ tA, #(fibre m A x) * (if (b : ZMod m) + x ∉ tA then 1 else 0) := by
      intro b
      have hpart : A = tA.biUnion (fibre m A) := by
        ext y
        simp only [Finset.mem_biUnion, tA, mem_projZMod_iff, mem_fibre_iff]
        exact ⟨fun hy ↦ ⟨(y : ZMod m), ⟨y, hy, rfl⟩, hy, rfl⟩, fun ⟨_, _, hy, _⟩ ↦ hy⟩
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion (pairwiseDisjoint_fibre m A tA)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcon : ∀ a ∈ fibre m A x,
          (if (b : ZMod m) + (a : ZMod m) ∉ tA then (1 : ℕ) else 0) =
            if (b : ZMod m) + x ∉ tA then 1 else 0 := by
        intro a ha
        rw [(mem_fibre_iff.mp ha).2]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
    simp_rw [hfib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have himg : (B.erase (m : ℤ)).image (↑· : ℤ → ZMod m) = tB := by
      rw [← projZMod_def, projZMod_erase_max hB2 hmin hmax]
    have hsum_img :
        ∑ b ∈ B.erase (m : ℤ), (if (b : ZMod m) + x ∉ tA then 1 else 0) =
          ∑ u ∈ tB, (if u + x ∉ tA then 1 else 0) := by
      rw [← himg, Finset.sum_image (fun b₁ hb₁ b₂ hb₂ h ↦ hinj hb₁ hb₂ h)]
    rw [hsum_img, ← Finset.card_filter]
    have hmap2 :
        (tB.filter fun u : ZMod m ↦ u + x ∉ tA).image (x + ·) = (x +ᵥ tB) \ tA := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨u, ⟨hu, hux⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by rwa [add_comm]⟩
      · rintro ⟨⟨u, hu, rfl⟩, hzx⟩
        exact ⟨u, ⟨hu, by rwa [add_comm]⟩, rfl⟩
    dsimp only [c]
    rw [← hmap2, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
  set W : Finset (ZMod m) := Finset.univ \ tA
  have hW_card : #W = m - t := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ tA)
    rw [Finset.card_univ, ZMod.card m] at hs
    dsimp only [W, t]
    omega
  have hsum_c :
      ((m : ℤ) - t) * ((t : ℤ) + s - m) ≤ ∑ x ∈ tA, (c x : ℤ) := by
    have hsplit_c : ∀ x : ZMod m,
        c x = ∑ w ∈ W, if w ∈ x +ᵥ tB then 1 else 0 := by
      intro x
      have hinter_eq : (x +ᵥ tB) \ tA = W.filter (· ∈ x +ᵥ tB) := by
        ext w
        simp only [W, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      dsimp only [c]
      rw [hinter_eq, Finset.card_filter]
    have hnat_swap :
        ∑ x ∈ tA, c x = ∑ w ∈ W, #(tA.filter fun x : ZMod m ↦ w ∈ x +ᵥ tB) := by
      simp_rw [hsplit_c]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.card_filter]
    have hW_term : ∀ w ∈ W,
        (t : ℤ) + s - m ≤ (#(tA.filter fun x : ZMod m ↦ w ∈ x +ᵥ tB) : ℤ) := by
      intro w _
      let Bw : Finset (ZMod m) := tB.image (w - ·)
      have hBw_card : #Bw = s := by
        dsimp only [Bw]
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by linear_combination -h), hs_eq_tB]
      have hfilt_eq : (tA.filter fun x : ZMod m ↦ w ∈ x +ᵥ tB) = tA ∩ Bw := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, Bw, Finset.mem_image,
          Finset.mem_vadd_finset, vadd_eq_add]
        refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
        · rintro ⟨u, hu, hxu⟩
          exact ⟨u, hu, by linear_combination -hxu⟩
        · rintro ⟨u, hu, hwu⟩
          exact ⟨u, hu, by linear_combination -hwu⟩
      rw [hfilt_eq]
      have hunion_add := Finset.card_union_add_card_inter tA Bw
      have hunion_le : #(tA ∪ Bw) ≤ m := by
        calc #(tA ∪ Bw) ≤ #(Finset.univ : Finset (ZMod m)) := Finset.card_le_univ _
          _ = m := ZMod.card m
      omega
    have hsum_int :
        ∑ _w ∈ W, ((t : ℤ) + s - m) ≤
          ∑ w ∈ W, (#(tA.filter fun x : ZMod m ↦ w ∈ x +ᵥ tB) : ℤ) :=
      Finset.sum_le_sum hW_term
    rw [Finset.sum_const, nsmul_eq_mul, hW_card, Nat.cast_sub ht_le_m] at hsum_int
    have hcast_swap :
        (∑ x ∈ tA, (c x : ℤ)) =
          ∑ w ∈ W, (#(tA.filter fun x : ZMod m ↦ w ∈ x +ᵥ tB) : ℤ) := by
      exact_mod_cast hnat_swap
    linarith
  have hsum_mult :
      ((n : ℤ) - t) * ((n : ℤ) - t - 1) ≤
        ∑ x ∈ tA, ((#(fibre m A x) : ℤ) - 1) * (c x : ℤ) := by
    by_cases htn : t = n
    · have hfib_one : ∀ x ∈ tA, #(fibre m A x) = 1 := by
        have hpos_all : ∀ x ∈ tA, 1 ≤ #(fibre m A x) := fun x hx ↦
          (fibre_nonempty_iff.mpr hx).card_pos
        have hsum_eq : ∑ x ∈ tA, #(fibre m A x) = ∑ _x ∈ tA, 1 := by
          rw [sum_card_fibre_eq_card m A, hAB, Finset.sum_const, smul_eq_mul, mul_one]
          exact htn.symm
        exact fun x hx ↦ (Finset.sum_eq_sum_iff_of_le hpos_all).mp hsum_eq.symm x hx |>.symm
      have hzero : ∑ x ∈ tA, ((#(fibre m A x) : ℤ) - 1) * (c x : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hfib_one x hx]
        simp
      rw [hzero, htn]
      simp
    · have ht_le_s : t ≤ s := by omega
      have hsum_fib_diff :
          ∑ x ∈ tA, ((#(fibre m A x) : ℤ) - 1) = (n : ℤ) - t := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h1 : (∑ x ∈ tA, (#(fibre m A x) : ℤ)) = (n : ℤ) := by
          exact_mod_cast (sum_card_fibre_eq_card m A).trans hAB
        rw [h1]
      have hterm_ge : ∀ x ∈ tA,
          ((#(fibre m A x) : ℤ) - 1) * ((n : ℤ) - t - 1) ≤
            ((#(fibre m A x) : ℤ) - 1) * (c x : ℤ) := by
        intro x hx
        have hfx_ge : (0 : ℤ) ≤ (#(fibre m A x) : ℤ) - 1 := by
          have := (fibre_nonempty_iff.mpr hx).card_pos
          omega
        have hc_ge : (n : ℤ) - t - 1 ≤ (c x : ℤ) := by
          have := card_sdiff_vadd_ge tA tB x
          dsimp only [c, t]
          rw [← hs_eq_tB] at this
          omega
        exact mul_le_mul_of_nonneg_left hc_ge hfx_ge
      calc ((n : ℤ) - t) * ((n : ℤ) - t - 1)
          = ∑ x ∈ tA, ((#(fibre m A x) : ℤ) - 1) * ((n : ℤ) - t - 1) := by
            rw [← Finset.sum_mul, hsum_fib_diff]
        _ ≤ ∑ x ∈ tA, ((#(fibre m A x) : ℤ) - 1) * (c x : ℤ) :=
            Finset.sum_le_sum hterm_ge
  have hsplit_tot :
      (∑ x ∈ tA, (#(fibre m A x) : ℤ) * (c x : ℤ)) =
        (∑ x ∈ tA, (c x : ℤ)) + ∑ x ∈ tA, ((#(fibre m A x) : ℤ) - 1) * (c x : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have htot_int :
      (s : ℤ) * ((n : ℤ) + n - 1) + (2 * (t : ℤ) - m) * ((m : ℤ) - s) - 1 ≤
        ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℤ) := by
    have h1 :
        (s : ℤ) * ((n : ℤ) + t) +
          ∑ x ∈ tA, (#(fibre m A x) : ℤ) * (c x : ℤ) ≤
          ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℤ) := by
      have hcast :
          ((s * (#A + t) +
            ∑ b ∈ B.erase (m : ℤ), #((b +ᵥ A).filter fun y : ℤ ↦ (y : ZMod m) ∉ tA) : ℕ) : ℤ) ≤
            ((∑ b ∈ B.erase (m : ℤ), #(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℕ) : ℤ) := by
        exact_mod_cast hsum_pt
      rw [hdouble_count] at hcast
      push_cast [hAB] at hcast
      exact hcast
    have hn_eq : (n : ℤ) = (s : ℤ) + 1 := by omega
    have halg :
        (s : ℤ) * ((n : ℤ) + t) + ((m : ℤ) - t) * ((t : ℤ) + s - m) +
            ((n : ℤ) - t) * ((n : ℤ) - t - 1) =
          (s : ℤ) * ((n : ℤ) + n - 1) + (2 * (t : ℤ) - m) * ((m : ℤ) - s) + ((s : ℤ) - t) := by
      rw [hn_eq]
      ring
    have hst : (-1 : ℤ) ≤ (s : ℤ) - t := by omega
    linarith
  have htot_real :
      (#B - 1 : ℝ) * ((#A : ℝ) + #B - 1) +
        ((2 * (#(projZMod m A) : ℝ) - m) * ((m : ℝ) - (#B - 1)) - 1) ≤
        ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    have hcast :
        (((s : ℤ) * ((n : ℤ) + n - 1) + (2 * (t : ℤ) - m) * ((m : ℤ) - s) - 1 : ℤ) : ℝ) ≤
          ((∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast htot_int
    have hs_real : (s : ℝ) = (#B : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hn_real : (n : ℝ) = (#A : ℝ) := by exact_mod_cast hAB.symm
    push_cast at hcast
    dsimp only [t, tA] at hcast
    rw [hs_real, hn_real] at hcast
    have hAB_real : (#A : ℝ) = (#B : ℝ) := by exact_mod_cast hAB
    rw [hAB_real] at hcast ⊢
    linarith
  have hs_pos : (0 : ℝ) < (#B : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB2
    linarith
  have hE_real : (#(B.erase (m : ℤ)) : ℝ) = (#B : ℝ) - 1 := by
    rw [hcardE, Nat.cast_sub (by omega)]; simp
  have hpos_part :
      0 < ((2 * (#(projZMod m A) : ℝ) - m) * ((m : ℝ) - (#B - 1)) - 1) / (#B - 1) :=
    lt_of_not_ge hnonpos
  rw [ge_iff_le, max_eq_right hpos_part.le, hE_real]
  have hmul := mul_le_mul_of_nonneg_left htot_real (inv_nonneg.mpr hs_pos.le)
  calc (#A : ℝ) + #B - 1 +
        ((2 * (#(projZMod m A) : ℝ) - m) * ((m : ℝ) - (#B - 1)) - 1) / (#B - 1)
      = ((#B : ℝ) - 1)⁻¹ *
          (((#B : ℝ) - 1) * ((#A : ℝ) + #B - 1) +
            ((2 * (#(projZMod m A) : ℝ) - m) * ((m : ℝ) - (#B - 1)) - 1)) := by
        field_simp [hs_pos.ne']
    _ ≤ ((#B : ℝ) - 1)⁻¹ *
          ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := hmul

/-! ### 7. Theorem 3 -/

/-- Theorem 3, Part 1 (, `main.tex:270-276`): if `#A = #B ≥ 3`,
`min(B) = 0`, `max(B) = m`, and `E_{b ∈ B \ {0, m}} |A + {0, b, m}| ≤ |A| + |B| - 1`, then `A`
and `B` are arithmetic progressions with the same positive common difference `d > 0`. -/
theorem equality_four_translates_expectation {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B) (hB3 : 3 ≤ #B) {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    (h_le : (#((B.erase 0).erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b ∈ (B.erase 0).erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) ≤
      (#A : ℝ) + #B - 1) :
    ∃ d > (0 : ℤ), A.IsIntArithProgWith d ∧ B.IsIntArithProgWith d := by
  have hm_pos := pos_of_min'_zero_max' (by omega : 2 ≤ #B) hmin hmax
  have h0_mem : (0 : ℤ) ∈ B := hmin ▸ Finset.min'_mem B hB
  have hm_mem : (m : ℤ) ∈ B := hmax ▸ Finset.max'_mem B hB
  have hm_ne0 : (m : ℤ) ≠ 0 := by omega
  set E₀ : Finset ℤ := (B.erase 0).erase (m : ℤ)
  have hm_er0 : (m : ℤ) ∈ B.erase 0 := Finset.mem_erase.mpr ⟨hm_ne0, hm_mem⟩
  have hcardE₀ : #E₀ = #B - 2 := by
    rw [Finset.card_erase_of_mem hm_er0, Finset.card_erase_of_mem h0_mem]
    omega
  have hE₀_pos : (0 : ℝ) < (#E₀ : ℝ) := by
    rw [hcardE₀]; exact_mod_cast (by omega : 1 ≤ #B - 2)
  have h0_not_E₀ : (0 : ℤ) ∉ E₀ := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hEm_eq : B.erase (m : ℤ) = insert 0 E₀ := by
    ext x
    simp only [E₀, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxm, hxB⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨hxm, hx0, hxB⟩
    · rintro (rfl | ⟨hxm, _, hxB⟩)
      · exact ⟨hm_ne0.symm, h0_mem⟩
      · exact ⟨hxm, hxB⟩
  set S : Finset ℤ := A + ({0, (m : ℤ)} : Finset ℤ)
  have hS_sub : ∀ b : ℤ, S ⊆ A + ({0, b, (m : ℤ)} : Finset ℤ) := by
    intro b
    refine Finset.add_subset_add_left fun c hc ↦ ?_
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hc']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hS_le_term : ∀ b : ℤ, #S ≤ #(A + ({0, b, (m : ℤ)} : Finset ℤ)) :=
    fun b ↦ Finset.card_le_card (hS_sub b)
  have h00m : ({0, 0, (m : ℤ)} : Finset ℤ) = {0, (m : ℤ)} := by
    ext x; simp [Finset.mem_insert, Finset.mem_singleton]
  have hsumE₀_le :
      ∑ b ∈ E₀, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) ≤
        (#E₀ : ℝ) * ((#A : ℝ) + #B - 1) := by
    have hmul := mul_le_mul_of_nonneg_left h_le hE₀_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hE₀_pos.ne', one_mul] at hmul
  have hsumE₀_ge :
      (#E₀ : ℝ) * (#S : ℝ) ≤ ∑ b ∈ E₀, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    calc (#E₀ : ℝ) * (#S : ℝ)
        = ∑ _b ∈ E₀, (#S : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ E₀, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ by exact_mod_cast hS_le_term b
  have hS_le_real : (#S : ℝ) ≤ (#A : ℝ) + #B - 1 := by
    have hmul : (#E₀ : ℝ) * (#S : ℝ) ≤ (#E₀ : ℝ) * ((#A : ℝ) + #B - 1) :=
      hsumE₀_ge.trans hsumE₀_le
    exact le_of_mul_le_mul_left hmul hE₀_pos
  have hexp := intro_three_translates_Z_expectation hB (by omega) (le_of_eq hAB.symm) hmin hmax
  have hcardEm : #(B.erase (m : ℤ)) = #B - 1 := card_erase_max_eq hmax
  have hEm_pos : (0 : ℝ) < (#(B.erase (m : ℤ)) : ℝ) := by
    rw [hcardEm]; exact_mod_cast (by omega : 1 ≤ #B - 1)
  have hsumEm_ge :
      (#(B.erase (m : ℤ)) : ℝ) * ((#A : ℝ) + #B - 1) ≤
        ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (ge_iff_le.mp hexp) hEm_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hEm_pos.ne', one_mul] at hmul
  have hsumEm_split :
      ∑ b ∈ B.erase (m : ℤ), (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) =
        (#S : ℝ) + ∑ b ∈ E₀, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    rw [hEm_eq, Finset.sum_insert h0_not_E₀, h00m]
  have hcard_rel : (#(B.erase (m : ℤ)) : ℝ) = 1 + (#E₀ : ℝ) := by
    rw [hcardEm, hcardE₀, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  rw [hcard_rel, add_mul, one_mul] at hsumEm_ge
  have hS_eq_real : (#S : ℝ) = (#A : ℝ) + #B - 1 := by linarith
  have hsumE₀_eq_real :
      ∑ b ∈ E₀, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) = (#E₀ : ℝ) * (#S : ℝ) := by
    rw [← hS_eq_real] at hsumE₀_le
    linarith
  have hsumE₀_eq_nat :
      ∑ b ∈ E₀, #(A + ({0, b, (m : ℤ)} : Finset ℤ)) = ∑ _b ∈ E₀, #S := by
    have h1 :
        ((∑ b ∈ E₀, #(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℕ) : ℝ) =
          ((∑ _b ∈ E₀, #S : ℕ) : ℝ) := by
      push_cast
      rw [hsumE₀_eq_real, Finset.sum_const, nsmul_eq_mul]
    exact_mod_cast h1
  have hcard_eq_E₀ : ∀ b ∈ E₀, A + ({0, b, (m : ℤ)} : Finset ℤ) = S := by
    intro b hb
    have hle_all : ∀ b' ∈ E₀, #S ≤ #(A + ({0, b', (m : ℤ)} : Finset ℤ)) :=
      fun b' _ ↦ hS_le_term b'
    have hcard_eq := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsumE₀_eq_nat.symm b hb
    exact (Finset.eq_of_subset_of_card_le (hS_sub b) (le_of_eq hcard_eq.symm)).symm
  have hAB_sub_S : A + B ⊆ S := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    by_cases hb0 : b = 0
    · rw [hb0]
      exact Finset.add_mem_add ha (Finset.mem_insert_self _ _)
    · by_cases hbm : b = (m : ℤ)
      · rw [hbm]
        exact Finset.add_mem_add ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hbE₀ : b ∈ E₀ := Finset.mem_erase.mpr ⟨hbm, Finset.mem_erase.mpr ⟨hb0, hb⟩⟩
        rw [← hcard_eq_E₀ b hbE₀]
        exact Finset.add_mem_add ha (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hS_eq_nat : #S = #A + #B - 1 := by
    have h1 : (#S : ℝ) = ((#A + #B - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      exact hS_eq_real
    exact_mod_cast h1
  have hAB_le : #(A + B) ≤ #A + #B - 1 := (Finset.card_le_card hAB_sub_S).trans (le_of_eq hS_eq_nat)
  exact Finset.exists_pos_isIntArithProgWith_of_card_eq_of_card_add_le hA hB hAB hAB_le

/-- Theorem 3, Part 2 (, `main.tex:279-283`): if finite nonempty
`A, B : Finset ℤ` satisfy `#A = #B` and `#(A + {b₁, b₂, b₃}) ≤ #A + #B - 1` for all
`b₁, b₂, b₃ ∈ B`, then `A` and `B` are arithmetic progressions with the same positive common
difference `d > 0`. -/
theorem equality_four_translates {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    (h_le : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, #(A + ({b₁, b₂, b₃} : Finset ℤ)) ≤ #A + #B - 1) :
    ∃ d > (0 : ℤ), A.IsIntArithProgWith d ∧ B.IsIntArithProgWith d := by
  rcases lt_trichotomy #B 2 with hB1 | hB2 | hB3
  · have hB_eq1 : #B = 1 := by have := hB.card_pos; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hAB.trans hB_eq1)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB_eq1
    subst ha hb
    exact ⟨1, zero_lt_one, Finset.isIntArithProgWith_singleton one_ne_zero a,
      Finset.isIntArithProgWith_singleton one_ne_zero b⟩
  · obtain ⟨b₁, b₂, _, hB_eq⟩ := Finset.card_eq_two.mp hB2
    have hb₁B : b₁ ∈ B := by rw [hB_eq]; exact Finset.mem_insert_self _ _
    have hb₂B : b₂ ∈ B := by
      rw [hB_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have htriple : ({b₁, b₂, b₂} : Finset ℤ) = B := by
      rw [hB_eq]
      ext z; simp [Finset.mem_insert, Finset.mem_singleton]
    have hAB_le : #(A + B) ≤ #A + #B - 1 := by
      conv_lhs => rw [← htriple]
      exact h_le b₁ hb₁B b₂ hb₂B b₂ hb₂B
    exact Finset.exists_pos_isIntArithProgWith_of_card_eq_of_card_add_le hA hB hAB hAB_le
  · set b₀ : ℤ := B.min' hB
    set b₁ : ℤ := B.max' hB
    set B' : Finset ℤ := (-b₀) +ᵥ B
    set m : ℕ := (b₁ - b₀).toNat
    have hb₀_mem : b₀ ∈ B := Finset.min'_mem B hB
    have hb₁_mem : b₁ ∈ B := Finset.max'_mem B hB
    have hb₀_le_b₁ : b₀ ≤ b₁ := Finset.min'_le B b₁ hb₁_mem
    have hm_cast : (m : ℤ) = b₁ - b₀ := Int.toNat_of_nonneg (by omega)
    have hB' : B'.Nonempty := hB.vadd_finset
    have hcardB' : #B' = #B := Finset.card_vadd_finset _ _
    have hmin' : B'.min' hB' = 0 := by
      refine le_antisymm (Finset.min'_le B' 0 ?_) (Finset.le_min' B' hB' 0 fun x hx ↦ ?_)
      · exact Finset.mem_vadd_finset.mpr ⟨b₀, hb₀_mem, by simp [b₀]⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
        have hle := Finset.min'_le B b hb
        simp only [vadd_eq_add]; omega
    have hmax' : B'.max' hB' = (m : ℤ) := by
      refine le_antisymm (Finset.max'_le B' hB' (m : ℤ) fun x hx ↦ ?_)
        (Finset.le_max' B' (m : ℤ) ?_)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
        have hle := Finset.le_max' B b hb
        simp only [vadd_eq_add]; omega
      · exact Finset.mem_vadd_finset.mpr ⟨b₁, hb₁_mem, by simp only [vadd_eq_add]; omega⟩
    set E₀' : Finset ℤ := (B'.erase 0).erase (m : ℤ)
    have hE₀'_pos : (0 : ℝ) < (#E₀' : ℝ) := by
      have hm_pos := pos_of_min'_zero_max' (by rw [hcardB']; omega) hmin' hmax'
      have h0' : (0 : ℤ) ∈ B' := hmin' ▸ Finset.min'_mem B' hB'
      have hm' : (m : ℤ) ∈ B'.erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, hmax' ▸ Finset.max'_mem B' hB'⟩
      have hcardE₀' : #E₀' = #B' - 2 := by
        rw [Finset.card_erase_of_mem hm', Finset.card_erase_of_mem h0']
        omega
      rw [hcardE₀', hcardB']
      exact_mod_cast (by omega : 1 ≤ #B - 2)
    have hpt : ∀ b' ∈ E₀',
        (#(A + ({0, b', (m : ℤ)} : Finset ℤ)) : ℝ) ≤ (#A : ℝ) + #B' - 1 := by
      intro b' hb'
      obtain ⟨b₂, hb₂, hb'eq⟩ :=
        Finset.mem_vadd_finset.mp (Finset.erase_subset _ _ (Finset.erase_subset _ _ hb'))
      have hb₂_eq : b' + b₀ = b₂ := by simp only [vadd_eq_add] at hb'eq; omega
      have hle_nat : #(A + ({0, b', (m : ℤ)} : Finset ℤ)) ≤ #A + #B' - 1 := by
        rw [hm_cast, ← Finset.card_vadd_finset b₀ (A + ({0, b', b₁ - b₀} : Finset ℤ)),
          ← vadd_triple_shift, hcardB']
        exact h_le b₀ hb₀_mem (b' + b₀) (hb₂_eq ▸ hb₂) b₁ hb₁_mem
      have h1 : (#(A + ({0, b', (m : ℤ)} : Finset ℤ)) : ℝ) ≤ ((#A + #B' - 1 : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      rw [Nat.cast_sub (by rw [hcardB']; omega), Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have h_exp_le :
        (#E₀' : ℝ)⁻¹ * ∑ b' ∈ E₀', (#(A + ({0, b', (m : ℤ)} : Finset ℤ)) : ℝ) ≤
          (#A : ℝ) + #B' - 1 := by
      have hsum_le :
          ∑ b' ∈ E₀', (#(A + ({0, b', (m : ℤ)} : Finset ℤ)) : ℝ) ≤
            (#E₀' : ℝ) * ((#A : ℝ) + #B' - 1) := by
        calc ∑ b' ∈ E₀', (#(A + ({0, b', (m : ℤ)} : Finset ℤ)) : ℝ)
            ≤ ∑ _b' ∈ E₀', ((#A : ℝ) + #B' - 1) := Finset.sum_le_sum hpt
          _ = (#E₀' : ℝ) * ((#A : ℝ) + #B' - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hE₀'_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hE₀'_pos.ne', one_mul] at hmul
    obtain ⟨d, hd, hAd, hB'd⟩ := equality_four_translates_expectation hA hB'
      (by rw [hcardB']; exact hAB) (by rw [hcardB']; omega) hmin' hmax' h_exp_le
    exact ⟨d, hd, hAd, (Finset.isIntArithProgWith_vadd_iff (-b₀) d B).mp hB'd⟩

end Papers.arxiv_2204_09816
