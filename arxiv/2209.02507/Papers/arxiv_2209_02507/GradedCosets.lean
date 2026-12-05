module

public import Papers.arxiv_2209_02507.UnitSubBreadth
public import Papers.arxiv_2209_02507.SmallBreadth
public import Papers.arxiv_2209_02507.CentralizerReduction
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graded Linear Independence and Homogeneous Coset Bases

Linear-algebraic, homogeneous coset-basis, and sub-superbreadth decomposition helpers used in the
classification of finite-dimensional nilpotent Lie superalgebras of superbreadth two in Section 4
of A. Shamsaki, P. Niroomand, and M. Ladra, *On the nilpotent Lie superalgebras of small
superbreadth* (`arXiv:2209.02507`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2209.02507».LinIndep2`, `Papers.«arxiv-2209.02507».LinIndep3`:
  Two- and three-vector linear independence predicates with `.mk` and `.elim` API lemmas.
- `Papers.«arxiv-2209.02507».exists_homogeneous_coset_basis`:
  Existence of homogeneous coset representatives modulo a submodule of quotient superdimension
  `(p, q)`.
- `Papers.«arxiv-2209.02507».bracket_odd_comm`:
  Graded super-symmetry `[y, x] = [x, y]` for two odd elements `x, y ∈ ℒ 1`.
- `Papers.«arxiv-2209.02507».bracket_coset_decomp`:
  Bilinear expansion of `[x, y]` in homogeneous coset coordinates modulo `Z(L)`.
- `Papers.«arxiv-2209.02507».two_le_totalBreadth_of_two_le_finrank_derived`:
  Lower bound `2 ≤ b(L)` whenever `dim [L, L] ≥ 2`.
- `Papers.«arxiv-2209.02507».hasSubSuperbreadth_zero_zero_of_subTotalBreadth_eq_zero`,
  `Papers.«arxiv-2209.02507».hasSubSuperbreadth_right_zero_of_inf_one_eq_bot`,
  `Papers.«arxiv-2209.02507».hasSubSuperbreadth_left_zero_of_inf_zero_eq_bot`,
  `Papers.«arxiv-2209.02507».exists_hasSubSuperbreadth_of_subTotalBreadth_eq_two`:
  Decomposition of total relative breadth `b_A(L) ∈ {0, 1, 2}` into graded sub-superbreadth.

## Source correspondence

- `main.tex` (`arXiv:2209.02507`, Section 4, lines 762–880):
  Supporting linear-algebraic and homogeneous coset-basis lemmas for Theorems 4.1–4.3.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

section GradedCosetsAux

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- Two vectors `z₁, z₂ : L` are `K`-linearly independent. -/
def LinIndep2 (z₁ z₂ : L) : Prop :=
  ∀ a b : K, a • z₁ + b • z₂ = 0 → a = 0 ∧ b = 0

/-- Unfolding equivalence for `LinIndep2`. -/
theorem linIndep2_iff {z₁ z₂ : L} :
    LinIndep2 (K := K) z₁ z₂ ↔ ∀ a b : K, a • z₁ + b • z₂ = 0 → a = 0 ∧ b = 0 :=
  Iff.rfl

/-- Constructor for `LinIndep2` from vanishing of linear combinations. -/
theorem LinIndep2.mk {z₁ z₂ : L}
    (h : ∀ a b : K, a • z₁ + b • z₂ = 0 → a = 0 ∧ b = 0) :
    LinIndep2 (K := K) z₁ z₂ :=
  h

/-- Eliminator for `LinIndep2` on a vanishing linear combination `a • z₁ + b • z₂ = 0`. -/
theorem LinIndep2.elim {z₁ z₂ : L} (h : LinIndep2 (K := K) z₁ z₂)
    {a b : K} (hab : a • z₁ + b • z₂ = 0) : a = 0 ∧ b = 0 :=
  h a b hab

/-- Three vectors `z₁, z₂, z₃ : L` are `K`-linearly independent. -/
def LinIndep3 (z₁ z₂ z₃ : L) : Prop :=
  ∀ a b c : K, a • z₁ + b • z₂ + c • z₃ = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- Unfolding equivalence for `LinIndep3`. -/
theorem linIndep3_iff {z₁ z₂ z₃ : L} :
    LinIndep3 (K := K) z₁ z₂ z₃ ↔
      ∀ a b c : K, a • z₁ + b • z₂ + c • z₃ = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
  Iff.rfl

/-- Constructor for `LinIndep3` from vanishing of linear combinations. -/
theorem LinIndep3.mk {z₁ z₂ z₃ : L}
    (h : ∀ a b c : K, a • z₁ + b • z₂ + c • z₃ = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    LinIndep3 (K := K) z₁ z₂ z₃ :=
  h

/-- Eliminator for `LinIndep3` on a vanishing linear combination
`a • z₁ + b • z₂ + c • z₃ = 0`. -/
theorem LinIndep3.elim {z₁ z₂ z₃ : L} (h : LinIndep3 (K := K) z₁ z₂ z₃)
    {a b c : K} (habc : a • z₁ + b • z₂ + c • z₃ = 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  h a b c habc

/-- A nonzero vector `z₁` and a vector `z₂ ∉ K ∙ z₁` are `K`-linearly independent. -/
theorem linIndep2_of_ne_zero_not_mem_span {z₁ z₂ : L} (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ∉ (K ∙ z₁)) : LinIndep2 (K := K) z₁ z₂ := by
  intro a b hab
  by_cases hb : b = 0
  · subst hb; rw [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hz₁, rfl⟩
  · exfalso; apply hz₂
    have h1 := congrArg (b⁻¹ • ·) hab
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at h1
    rw [eq_neg_of_add_eq_zero_right h1, ← neg_smul]
    exact Submodule.mem_span_singleton.mpr ⟨-(b⁻¹ * a), rfl⟩

/-- Extending a linearly independent pair `(z₁, z₂)` by `z₃ ∉ span {z₁, z₂}` yields
`LinIndep3 z₁ z₂ z₃`. -/
theorem linIndep3_of_linIndep2_not_mem_span {z₁ z₂ z₃ : L} (h12 : LinIndep2 (K := K) z₁ z₂)
    (hz₃ : z₃ ∉ Submodule.span K ({z₁, z₂} : Set L)) : LinIndep3 (K := K) z₁ z₂ z₃ := by
  intro a b c habc
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, add_zero] at habc
    rcases h12 a b habc with ⟨ha, hb⟩; exact ⟨ha, hb, rfl⟩
  · exfalso; apply hz₃
    have h1 := congrArg (c⁻¹ • ·) habc
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h1
    rw [eq_neg_of_add_eq_zero_right h1, neg_add, ← neg_smul, ← neg_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma finrank_span_range_le {n : ℕ} (v : Fin n → L) :
    Module.finrank K ↥(Submodule.span K (Set.range v)) ≤ n := by
  classical
  refine (finrank_span_le_card (Set.range v)).trans ?_
  rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)

/-- The span of two vectors has `finrank ≤ 2`. -/
theorem finrank_span_pair_le (z₁ z₂ : L) :
    Module.finrank K ↥(Submodule.span K ({z₁, z₂} : Set L)) ≤ 2 := by
  have hrg : ({z₁, z₂} : Set L) = Set.range (fun i : Fin 2 ↦ if i = 0 then z₁ else z₂) := by
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩],
      fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
  rw [hrg]; exact finrank_span_range_le _

/-- The span of three vectors has `finrank ≤ 3`. -/
theorem finrank_span_triple_le (z₁ z₂ z₃ : L) :
    Module.finrank K ↥(Submodule.span K ({z₁, z₂, z₃} : Set L)) ≤ 3 := by
  have hrg : ({z₁, z₂, z₃} : Set L) =
      Set.range (fun i : Fin 3 ↦ match i with | 0 => z₁ | 1 => z₂ | 2 => z₃) := by
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩],
      fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
  rw [hrg]; exact finrank_span_range_le _

/-- A submodule containing two linearly independent vectors has `finrank ≥ 2`. -/
theorem two_le_finrank_of_linIndep2 [Module.Finite K L] {R : Submodule K L} {z₁ z₂ : L}
    (hz₁ : z₁ ∈ R) (hz₂ : z₂ ∈ R) (hli : LinIndep2 (K := K) z₁ z₂) :
    2 ≤ Module.finrank K R := by
  let u : Fin 2 → R := fun i ↦ if i = 0 then ⟨z₁, hz₁⟩ else ⟨z₂, hz₂⟩
  have hli_u : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : g 0 • z₁ + g 1 • z₂ = 0 := by
      simpa [Fin.sum_univ_two, u] using congrArg Subtype.val hg
    rcases hli (g 0) (g 1) hg0 with ⟨h0, h1⟩
    intro i; fin_cases i <;> assumption
  simpa using hli_u.fintype_card_le_finrank

/-- A submodule containing three linearly independent vectors has `finrank ≥ 3`. -/
theorem three_le_finrank_of_linIndep3 [Module.Finite K L] {R : Submodule K L}
    {z₁ z₂ z₃ : L} (hz₁ : z₁ ∈ R) (hz₂ : z₂ ∈ R) (hz₃ : z₃ ∈ R)
    (hli : LinIndep3 (K := K) z₁ z₂ z₃) :
    3 ≤ Module.finrank K R := by
  let u : Fin 3 → R := fun i ↦ match i with | 0 => ⟨z₁, hz₁⟩ | 1 => ⟨z₂, hz₂⟩ | 2 => ⟨z₃, hz₃⟩
  have hli_u : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : g 0 • z₁ + g 1 • z₂ + g 2 • z₃ = 0 := by
      simpa [Fin.sum_univ_three, u, add_assoc] using congrArg Subtype.val hg
    rcases hli (g 0) (g 1) (g 2) hg0 with ⟨h0, h1, h2⟩
    intro i; fin_cases i <;> assumption
  simpa using hli_u.fintype_card_le_finrank

/-- When `totalBreadth ℒ = 2`, any two linearly independent elements in `range (ad ℒ x)` span
all of `range (ad ℒ x)`. -/
theorem span_pair_eq_range_ad [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (htot2 : totalBreadth ℒ = 2) {x a b : L} (ha : a ∈ LinearMap.range (ad ℒ x))
    (hb : b ∈ LinearMap.range (ad ℒ x)) (hab : LinIndep2 (K := K) a b) :
    Submodule.span K ({a, b} : Set L) = LinearMap.range (ad ℒ x) := by
  have hsub : Submodule.span K ({a, b} : Set L) ≤ LinearMap.range (ad ℒ x) :=
    Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)
  have hge2_sp := two_le_finrank_of_linIndep2
    (Submodule.subset_span (by simp) : a ∈ Submodule.span K ({a, b} : Set L))
    (Submodule.subset_span (by simp) : b ∈ Submodule.span K ({a, b} : Set L)) hab
  have hle2_sp := finrank_span_pair_le (K := K) a b
  have hge2_rg := two_le_finrank_of_linIndep2 ha hb hab
  have hle2 : elemBreadth ℒ x ≤ 2 := htot2 ▸ elemBreadth_le_totalBreadth ℒ x
  rw [elemBreadth_def] at hle2
  exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)

/-- In characteristic `≠ 2`, `[x, x] = 0` for every even element `x ∈ ℒ 0`. -/
theorem bracket_self_eq_zero_of_mem_zero' [NeZero (2 : K)]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {x : L} (hx : x ∈ ℒ 0) : bracket ℒ x x = 0 := by
  have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  exact bracket_self_eq_zero_of_mem_zero ℒ hx

/-- Graded super-symmetry `[y, x] = [x, y]` for two odd elements `x, y ∈ ℒ 1`. -/
theorem bracket_odd_comm (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1) :
    bracket ℒ y x = bracket ℒ x y := by
  rw [bracket_skew hy hx, koszulSign_one_one]; simp

/-- If `subTotalBreadth ℒ A = 1` for a graded submodule `A`, then either `[L, A]` vanishes in
degree `0` or `1`, or `dim (L / C_L(A)) ≥ 2`. -/
theorem bracketSubmodule_top_inf_or_two_le_quot_centralizer_of_subTotalBreadth_eq_one
    [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    {A : Submodule K L} [LieSuperalgebra K ℒ] (hA : IsGradedSubmodule ℒ A)
    (h1 : subTotalBreadth ℒ A = 1) :
    bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥ ∨ bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥ ∨
      2 ≤ Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)) := by
  have hle1 (u : L) : Module.finrank K (LinearMap.range ((ad ℒ u).domRestrict A)) ≤ 1 := by
    rw [← subBreadthElem_def]; exact h1 ▸ subBreadthElem_le_subTotalBreadth ℒ A u
  by_cases h0 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥
  · exact Or.inl h0
  · by_cases h1b : bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥
    · exact Or.inr (Or.inl h1b)
    · right; right
      have hnot_le (k : ZMod 2) (hk : bracketSubmodule ℒ ⊤ A ⊓ ℒ k ≠ ⊥) :
          ∃ (i j : ZMod 2) (x b : L), x ∈ ℒ i ∧ (b ∈ A ∧ b ∈ ℒ j) ∧
            bracket ℒ x b ≠ 0 ∧ i + j = k := by
        by_contra hall; push Not at hall
        have hle : bracketSubmodule ℒ ⊤ A ≤ LinearMap.ker (proj ℒ k) := by
          rw [bracketSubmodule_le_iff]; intro x _ b hb
          rw [LinearMap.mem_ker, ← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ b]
          simp only [map_add, LinearMap.add_apply]
          have hcell (i j : ZMod 2) : proj ℒ k (bracket ℒ (proj ℒ i x) (proj ℒ j b)) = 0 := by
            by_cases hijk : i + j = k
            · by_cases hbr0 : bracket ℒ (proj ℒ i x) (proj ℒ j b) = 0
              · rw [hbr0, map_zero]
              · exact False.elim (hall i j (proj ℒ i x) (proj ℒ j b) (proj_mem ℒ i x)
                  ⟨hA j b hb, proj_mem ℒ j b⟩ hbr0 hijk)
            · exact proj_of_mem_ne ℒ (bracket_mem_grading (proj_mem ℒ i x) (proj_mem ℒ j b)) hijk
          rw [hcell 0 0, hcell 0 1, hcell 1 0, hcell 1 1]; simp
        apply hk; rw [eq_bot_iff]; intro v ⟨hvB, hvk⟩
        have h0v : proj ℒ k v = 0 := LinearMap.mem_ker.mp (hle hvB)
        rw [proj_of_mem_same ℒ hvk] at h0v; rwa [Submodule.mem_bot]
      rcases hnot_le 0 h0 with ⟨i₀, j₀, x₀, b₀, hx₀, ⟨hb₀A, hb₀⟩, hbr0_ne, hs0⟩
      rcases hnot_le 1 h1b with ⟨i₁, j₁, x₁, b₁, hx₁, ⟨hb₁A, hb₁⟩, hbr1_ne, hs1⟩
      have hbr0 : bracket ℒ x₀ b₀ ∈ ℒ 0 := hs0 ▸ bracket_mem_grading hx₀ hb₀
      have hbr1 : bracket ℒ x₁ b₁ ∈ ℒ 1 := hs1 ▸ bracket_mem_grading hx₁ hb₁
      have hli_01 {y₀ y₁ : L} (hy₀ : y₀ ∈ ℒ 0) (hy₀ne : y₀ ≠ 0)
          (hy₁ : y₁ ∈ ℒ 1) (hy₁ne : y₁ ≠ 0) : LinIndep2 (K := K) y₀ y₁ := fun c₀ c₁ hc ↦ by
        have h0' := congrArg (proj ℒ 0) hc
        have h1' := congrArg (proj ℒ 1) hc
        simp only [map_add, map_smul, map_zero, proj_of_mem_same ℒ hy₀,
          proj_of_mem_ne ℒ hy₀ (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_ne ℒ hy₁ (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_same ℒ hy₁, smul_zero, add_zero, zero_add] at h0' h1'
        exact ⟨(smul_eq_zero.mp h0').resolve_right hy₀ne, (smul_eq_zero.mp h1').resolve_right hy₁ne⟩
      have h2le (u y₀ y₁ : L) (hy₀ : y₀ ∈ ℒ 0) (hy₀ne : y₀ ≠ 0) (hy₁ : y₁ ∈ ℒ 1) (hy₁ne : y₁ ≠ 0)
          (hm0 : y₀ ∈ LinearMap.range ((ad ℒ u).domRestrict A))
          (hm1 : y₁ ∈ LinearMap.range ((ad ℒ u).domRestrict A)) : False := by
        have hge2 := two_le_finrank_of_linIndep2 hm0 hm1 (hli_01 hy₀ hy₀ne hy₁ hy₁ne)
        have hu1 := hle1 u; omega
      by_cases h01 : i₀ + j₁ = 1
      · by_cases h01_z : bracket ℒ x₀ b₁ = 0
        · by_cases h10 : i₁ + j₀ = 0
          · by_cases h10_z : bracket ℒ x₁ b₀ = 0
            · exact False.elim (h2le (x₀ + x₁) (bracket ℒ x₀ b₀) (bracket ℒ x₁ b₁)
                hbr0 hbr0_ne hbr1 hbr1_ne
                ⟨⟨b₀, hb₀A⟩, by simp only [LinearMap.domRestrict_apply, ad_apply, map_add,
                  LinearMap.add_apply, h10_z, add_zero]⟩
                ⟨⟨b₁, hb₁A⟩, by simp only [LinearMap.domRestrict_apply, ad_apply, map_add,
                  LinearMap.add_apply, h01_z, zero_add]⟩)
            · exact False.elim (h2le x₁ (bracket ℒ x₁ b₀) (bracket ℒ x₁ b₁)
                (h10 ▸ bracket_mem_grading hx₁ hb₀) h10_z hbr1 hbr1_ne
                ⟨⟨b₀, hb₀A⟩, rfl⟩ ⟨⟨b₁, hb₁A⟩, rfl⟩)
          · have h10_1 : i₁ + j₀ = 1 := by
              rcases eq_zero_or_eq_one (i₁ + j₀) with h | h <;> simp_all
            have hli : LinIndep2 (K := K) (bracket ℒ (x₀ + x₁) b₀) (bracket ℒ (x₀ + x₁) b₁) := by
              intro c₀ c₁ hc
              have h0' := congrArg (proj ℒ 0) hc
              simp only [map_add, LinearMap.add_apply] at h0'
              simp only [map_add, map_smul, map_zero, h01_z, zero_add,
                proj_of_mem_same ℒ hbr0,
                proj_of_mem_ne ℒ (h10_1 ▸ bracket_mem_grading hx₁ hb₀)
                  (by decide : (1 : ZMod 2) ≠ 0),
                proj_of_mem_ne ℒ hbr1 (by decide : (1 : ZMod 2) ≠ 0), smul_zero, add_zero] at h0'
              have hc0 : c₀ = 0 := (smul_eq_zero.mp h0').resolve_right hbr0_ne
              rw [hc0, zero_smul, zero_add] at hc
              have h1' := congrArg (proj ℒ 1) hc
              simp only [map_add, LinearMap.add_apply] at h1'
              simp only [map_smul, map_zero, h01_z, zero_add, proj_of_mem_same ℒ hbr1] at h1'
              exact ⟨hc0, (smul_eq_zero.mp h1').resolve_right hbr1_ne⟩
            have hge2 := two_le_finrank_of_linIndep2
              (R := LinearMap.range ((ad ℒ (x₀ + x₁)).domRestrict A))
              ⟨⟨b₀, hb₀A⟩, rfl⟩ ⟨⟨b₁, hb₁A⟩, rfl⟩ hli
            have hu1 := hle1 (x₀ + x₁); omega
        · exact False.elim (h2le x₀ (bracket ℒ x₀ b₀) (bracket ℒ x₀ b₁) hbr0 hbr0_ne
            (h01 ▸ bracket_mem_grading hx₀ hb₁) h01_z ⟨⟨b₀, hb₀A⟩, rfl⟩ ⟨⟨b₁, hb₁A⟩, rfl⟩)
      · have h01_0 : i₀ + j₁ = 0 :=
          (eq_zero_or_eq_one (i₀ + j₁)).resolve_right h01
        have h10_1 : i₁ + j₀ = 1 :=
          calc i₁ + j₀ = (i₀ + j₀) + (i₁ + j₁) - (i₀ + j₁) := by ring
            _ = 1 := by rw [hs0, hs1, h01_0]; decide
        by_cases h10_z : bracket ℒ x₁ b₀ = 0
        · have hli : LinIndep2 (K := K) (bracket ℒ (x₀ + x₁) b₀) (bracket ℒ (x₀ + x₁) b₁) := by
            intro c₀ c₁ hc
            have h1' := congrArg (proj ℒ 1) hc
            simp only [map_add, LinearMap.add_apply] at h1'
            simp only [map_add, map_smul, map_zero, h10_z, add_zero,
              proj_of_mem_ne ℒ hbr0 (by decide : (0 : ZMod 2) ≠ 1),
              proj_of_mem_ne ℒ (h01_0 ▸ bracket_mem_grading hx₀ hb₁) (by decide : (0 : ZMod 2) ≠ 1),
              proj_of_mem_same ℒ hbr1, smul_zero, zero_add] at h1'
            have hc1 : c₁ = 0 := (smul_eq_zero.mp h1').resolve_right hbr1_ne
            rw [hc1, zero_smul, add_zero] at hc
            have h0' := congrArg (proj ℒ 0) hc
            simp only [map_add, LinearMap.add_apply] at h0'
            simp only [map_smul, map_zero, h10_z, add_zero, proj_of_mem_same ℒ hbr0] at h0'
            exact ⟨(smul_eq_zero.mp h0').resolve_right hbr0_ne, hc1⟩
          have hge2 := two_le_finrank_of_linIndep2
            (R := LinearMap.range ((ad ℒ (x₀ + x₁)).domRestrict A))
            ⟨⟨b₀, hb₀A⟩, rfl⟩ ⟨⟨b₁, hb₁A⟩, rfl⟩ hli
          have hu1 := hle1 (x₀ + x₁); omega
        · let C := centralizerSubmodule ℒ (A : Set L)
          have hli_mk : LinIndep2 (K := K) (C.mkQ x₀) (C.mkQ x₁) := fun c₀ c₁ hc ↦ by
            have hc' : C.mkQ (c₀ • x₀ + c₁ • x₁) = 0 := by
              simpa [map_add, map_smul] using hc
            have hmemC : c₀ • x₀ + c₁ • x₁ ∈ C := (Submodule.Quotient.mk_eq_zero C).mp hc'
            have hbr_zero := (mem_centralizerSubmodule_iff ℒ).mp hmemC b₀ hb₀A
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at hbr_zero
            exact hli_01 hbr0 hbr0_ne (h10_1 ▸ bracket_mem_grading hx₁ hb₀) h10_z c₀ c₁ hbr_zero
          have hge2 := two_le_finrank_of_linIndep2
            (Submodule.mem_top : C.mkQ x₀ ∈ (⊤ : Submodule K (L ⧸ C)))
            (Submodule.mem_top : C.mkQ x₁ ∈ (⊤ : Submodule K (L ⧸ C))) hli_mk
          rwa [finrank_top] at hge2

/-- If `dim [L, L] ≥ 2`, then the total breadth `b(L)` is at least `2`. -/
theorem two_le_totalBreadth_of_two_le_finrank_derived [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hD2 : 2 ≤ Module.finrank K (derivedSubmodule ℒ)) :
    2 ≤ totalBreadth ℒ := by
  have hD_ne : derivedSubmodule ℒ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD2; omega
  have htot_ne0 : totalBreadth ℒ ≠ 0 := fun h0 ↦ hD_ne <| eq_bot_iff.mpr <|
    (derivedSubmodule_le_iff ℒ).mpr fun x y ↦ (Submodule.mem_bot K).mpr <|
      (mem_centerSubmodule_iff ℒ).mp
        ((elemBreadth_eq_zero_iff_mem_center ℒ).mp
          (Nat.eq_zero_of_le_zero (h0 ▸ elemBreadth_le_totalBreadth ℒ x))) y
  have htot_ne1 : totalBreadth ℒ ≠ 1 := by
    intro h1
    let S : Set L := {z | ∃ (i j : ZMod 2) (a b : L), a ∈ ℒ i ∧ b ∈ ℒ j ∧ bracket ℒ a b = z}
    have hspan : Submodule.span K S = derivedSubmodule ℒ := by
      apply le_antisymm
      · exact Submodule.span_le.mpr fun z ⟨_, _, a, b, _, _, h⟩ ↦
          h ▸ bracket_mem_derivedSubmodule ℒ a b
      · rw [derivedSubmodule_le_iff]; intro x y
        rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
        simp only [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.subset_span
            ⟨0, 0, proj ℒ 0 x, proj ℒ 0 y, proj_mem ℒ 0 x, proj_mem ℒ 0 y, rfl⟩)
          (Submodule.subset_span
            ⟨1, 0, proj ℒ 1 x, proj ℒ 0 y, proj_mem ℒ 1 x, proj_mem ℒ 0 y, rfl⟩))
          (Submodule.add_mem _
            (Submodule.subset_span
              ⟨0, 1, proj ℒ 0 x, proj ℒ 1 y, proj_mem ℒ 0 x, proj_mem ℒ 1 y, rfl⟩)
            (Submodule.subset_span
              ⟨1, 1, proj ℒ 1 x, proj ℒ 1 y, proj_mem ℒ 1 x, proj_mem ℒ 1 y, rfl⟩))
    have hex1 : ∃ z₁ ∈ S, z₁ ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : Submodule.span K S = ⊥ := Submodule.span_eq_bot.mpr fun z hz ↦ hall z hz
      rw [hspan] at hbot; exact hD_ne hbot
    rcases hex1 with ⟨_, ⟨p, q, u₁, v₁, hu₁, hv₁, rfl⟩, hz₁⟩
    set z₁ := bracket ℒ u₁ v₁
    have hex2 : ∃ z₂ ∈ S, z₂ ∉ (K ∙ z₁) := by
      by_contra hall; push Not at hall
      have hfin := Submodule.finrank_mono (Submodule.span_le.mpr hall)
      rw [hspan, finrank_span_singleton hz₁] at hfin; omega
    rcases hex2 with ⟨_, ⟨r, s, u₂, v₂, hu₂, hv₂, rfl⟩, hz₂_not⟩
    set z₂ := bracket ℒ u₂ v₂
    have hz₂ : z₂ ≠ 0 := fun h0 ↦ hz₂_not (h0 ▸ Submodule.zero_mem _)
    have hrange_eq {x w : L} (hw : w ≠ 0) (hm : w ∈ LinearMap.range (ad ℒ x)) :
        K ∙ w = LinearMap.range (ad ℒ x) := by
      have hle : K ∙ w ≤ LinearMap.range (ad ℒ x) :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr hm
      have hle1 : elemBreadth ℒ x ≤ 1 := h1 ▸ elemBreadth_le_totalBreadth ℒ x
      rw [elemBreadth_def] at hle1
      have hfin_le := Submodule.finrank_mono hle
      rw [finrank_span_singleton hw] at hfin_le
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hw]; omega)
    have hskew_mem {x y w : L} {i j : ZMod 2} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j)
        (hm : bracket ℒ x y ∈ (K ∙ w)) : bracket ℒ y x ∈ (K ∙ w) := by
      rw [bracket_skew hy hx]
      rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
        simp only [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
          Units.neg_smul, one_smul, Submodule.neg_mem_iff]
      all_goals exact hm
    have had_u₁ := hrange_eq hz₁ ⟨v₁, rfl⟩
    have had_u₂ := hrange_eq hz₂ ⟨v₂, rfl⟩
    have had_v₁ := hrange_eq hz₁ (by
      have hm : bracket ℒ u₁ v₁ ∈ LinearMap.range (ad ℒ v₁) := by
        have hm' : bracket ℒ v₁ u₁ ∈ LinearMap.range (ad ℒ v₁) := ⟨u₁, rfl⟩
        have heq := hrange_eq (by
          intro h0; apply hz₁
          have h0' := hskew_mem hv₁ hu₁ (by simp [h0] : bracket ℒ v₁ u₁ ∈ (K ∙ (0 : L)))
          simpa using h0') hm'
        rw [← heq]; exact hskew_mem hv₁ hu₁ (Submodule.mem_span_singleton_self (bracket ℒ v₁ u₁))
      exact hm)
    have had_v₂ := hrange_eq hz₂ (by
      have hm : bracket ℒ u₂ v₂ ∈ LinearMap.range (ad ℒ v₂) := by
        have hm' : bracket ℒ v₂ u₂ ∈ LinearMap.range (ad ℒ v₂) := ⟨u₂, rfl⟩
        have heq := hrange_eq (by
          intro h0; apply hz₂
          have h0' := hskew_mem hv₂ hu₂ (by simp [h0] : bracket ℒ v₂ u₂ ∈ (K ∙ (0 : L)))
          simpa using h0') hm'
        rw [← heq]; exact hskew_mem hv₂ hu₂ (Submodule.mem_span_singleton_self (bracket ℒ v₂ u₂))
      exact hm)
    have hinf_bot : (K ∙ z₁) ⊓ (K ∙ z₂) = ⊥ := by
      rw [eq_bot_iff]; intro w ⟨hw1, hw2⟩
      rw [Submodule.mem_bot]; by_contra hw_ne
      rcases Submodule.mem_span_singleton.mp hw2 with ⟨c, rfl⟩
      have hc : c ≠ 0 := fun h0 ↦ hw_ne (by simp [h0])
      apply hz₂_not
      simpa [smul_smul, inv_mul_cancel₀ hc] using (K ∙ z₁).smul_mem c⁻¹ hw1
    have hu₁v₂ : bracket ℒ u₁ v₂ = 0 := by
      have hm1 : bracket ℒ u₁ v₂ ∈ (K ∙ z₁) := had_u₁ ▸ ⟨v₂, rfl⟩
      have hm2 : bracket ℒ u₁ v₂ ∈ (K ∙ z₂) :=
        hskew_mem hv₂ hu₁ (had_v₂ ▸ ⟨u₁, rfl⟩)
      have hmem : bracket ℒ u₁ v₂ ∈ (K ∙ z₁) ⊓ (K ∙ z₂) := ⟨hm1, hm2⟩
      rwa [hinf_bot, Submodule.mem_bot] at hmem
    have hu₂v₁ : bracket ℒ u₂ v₁ = 0 := by
      have hm1 : bracket ℒ u₂ v₁ ∈ (K ∙ z₂) := had_u₂ ▸ ⟨v₁, rfl⟩
      have hm2 : bracket ℒ u₂ v₁ ∈ (K ∙ z₁) :=
        hskew_mem hv₁ hu₂ (had_v₁ ▸ ⟨u₂, rfl⟩)
      have hmem : bracket ℒ u₂ v₁ ∈ (K ∙ z₁) ⊓ (K ∙ z₂) := ⟨hm2, hm1⟩
      rwa [hinf_bot, Submodule.mem_bot] at hmem
    have hge2 := two_le_finrank_of_linIndep2 (R := LinearMap.range (ad ℒ (u₁ + u₂)))
      ⟨v₁, by simp only [ad_apply, map_add, LinearMap.add_apply, z₁, hu₂v₁, add_zero]⟩
      ⟨v₂, by simp only [ad_apply, map_add, LinearMap.add_apply, z₂, hu₁v₂, zero_add]⟩
      (linIndep2_of_ne_zero_not_mem_span hz₁ hz₂_not)
    have hle1 : elemBreadth ℒ (u₁ + u₂) ≤ 1 := h1 ▸ elemBreadth_le_totalBreadth ℒ (u₁ + u₂)
    rw [elemBreadth_def] at hle1; omega
  omega

/-- Contradiction from three linearly independent elements in `range (ad ℒ x)` when
`totalBreadth ℒ = 2`. -/
theorem three_le_totalBreadth_of_mem_range [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (htot2 : totalBreadth ℒ = 2) {x a b c : L}
    (ha : a ∈ LinearMap.range (ad ℒ x)) (hb : b ∈ LinearMap.range (ad ℒ x))
    (hc : c ∈ LinearMap.range (ad ℒ x)) (hli : LinIndep3 (K := K) a b c) : False := by
  have hge3 := three_le_finrank_of_linIndep3 ha hb hc hli
  have hle2 : elemBreadth ℒ x ≤ 2 := htot2 ▸ elemBreadth_le_totalBreadth ℒ x
  rw [elemBreadth_def] at hle2; omega

/-- If `D ≤ S₀ ⊔ S₁` with `S₀ ≤ ℒ 0` and `S₁ ≤ ℒ 1`, then `D ⊓ ℒ 0 ≤ S₀` and `D ⊓ ℒ 1 ≤ S₁`. -/
theorem graded_inf_le_of_le_sup (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    {D S₀ S₁ : Submodule K L} (hS₀ : S₀ ≤ ℒ 0) (hS₁ : S₁ ≤ ℒ 1) (hD : D ≤ S₀ ⊔ S₁) :
    D ⊓ ℒ 0 ≤ S₀ ∧ D ⊓ ℒ 1 ≤ S₁ := by
  refine ⟨fun x ⟨hxD, hx0⟩ ↦ ?_, fun x ⟨hxD, hx1⟩ ↦ ?_⟩
  · rcases Submodule.mem_sup.mp (hD hxD) with ⟨y₀, hy₀, y₁, hy₁, rfl⟩
    have hy₁0 : y₁ ∈ ℒ 0 := by
      simpa using (ℒ 0).sub_mem hx0 (hS₀ hy₀)
    have hy₁_z : y₁ = 0 := eq_zero_of_mem_of_mem_add_one ℒ hy₁0 (hS₁ hy₁)
    simpa [hy₁_z] using hy₀
  · rcases Submodule.mem_sup.mp (hD hxD) with ⟨y₀, hy₀, y₁, hy₁, rfl⟩
    have hy₀1 : y₀ ∈ ℒ 1 := by
      simpa using (ℒ 1).sub_mem hx1 (hS₁ hy₁)
    have hy₀_z : y₀ = 0 := eq_zero_of_mem_of_mem_add_one ℒ (hS₀ hy₀) hy₀1
    simpa [hy₀_z] using hy₁

/-- Linear independence of `w₁, w₀, u₁ + u₀` when `w₁, u₁ ∈ ℒ 1` are linearly independent
and `w₀, u₀ ∈ ℒ 0` with `w₀ ≠ 0`. -/
theorem linIndep3_mixed (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    {w₁ w₀ u₁ u₀ : L} (hw₁ : w₁ ∈ ℒ 1) (hw₀ : w₀ ∈ ℒ 0) (hu₁ : u₁ ∈ ℒ 1) (hu₀ : u₀ ∈ ℒ 0)
    (h12 : LinIndep2 (K := K) w₁ u₁) (hw₀_ne : w₀ ≠ 0) :
    LinIndep3 (K := K) w₁ w₀ (u₁ + u₀) := fun a b c habc ↦ by
  have hp1 := congrArg (proj ℒ 1) habc
  simp only [map_add, map_smul, map_zero, proj_of_mem_same ℒ hw₁,
    proj_of_mem_ne ℒ hw₀ (by decide : (0 : ZMod 2) ≠ 1),
    proj_of_mem_same ℒ hu₁,
    proj_of_mem_ne ℒ hu₀ (by decide : (0 : ZMod 2) ≠ 1), smul_zero, add_zero] at hp1
  rcases h12 a c hp1 with ⟨ha0, hc0⟩
  rw [ha0, hc0, zero_smul, zero_add, zero_smul, add_zero] at habc
  exact ⟨ha0, (smul_eq_zero.mp habc).resolve_right hw₀_ne, hc0⟩

private lemma mem_span_pair_lin (a b : K) (x y : L) :
    a • x + b • y ∈ Submodule.span K ({x, y} : Set L) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_span_triple_lin (a b c : K) (x y z : L) :
    a • x + b • y + c • z ∈ Submodule.span K ({x, y, z} : Set L) :=
  Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_span_quad_lin (a b c d : K) (x y z w : L) :
    a • x + b • y + c • z + d • w ∈ Submodule.span K ({x, y, z, w} : Set L) :=
  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_span_quint_lin (a b c d e : K) (x y z w u : L) :
    a • x + b • y + c • z + d • w + e • u ∈ Submodule.span K ({x, y, z, w, u} : Set L) :=
  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Given a submodule `I ≤ L` with `quotSuperdim ℒ I = (p, q)`, constructs homogeneous coset
representatives `u : Fin p → L` in `ℒ 0` and `v : Fin q → L` in `ℒ 1` spanning `L / I`. -/
theorem exists_homogeneous_coset_basis [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    (I : Submodule K L) {p q : ℕ} (hq : quotSuperdim ℒ I = (p, q)) :
    ∃ (u : Fin p → L) (v : Fin q → L),
      (∀ i, u i ∈ ℒ 0) ∧ (∀ j, v j ∈ ℒ 1) ∧
      (∀ x ∈ ℒ 0, ∃ (z : L) (a : Fin p → K), z ∈ I ∧ x = z + ∑ i : Fin p, a i • u i) ∧
      (∀ x ∈ ℒ 1, ∃ (z : L) (b : Fin q → K), z ∈ I ∧ x = z + ∑ j : Fin q, b j • v j) ∧
      ∀ x : L, ∃ (z : L) (a : Fin p → K) (b : Fin q → K),
        z ∈ I ∧ x = z + (∑ i : Fin p, a i • u i) + (∑ j : Fin q, b j • v j) := by
  classical
  have hp : Module.finrank K ↥((ℒ 0).map I.mkQ) = p := congrArg Prod.fst hq
  have hq' : Module.finrank K ↥((ℒ 1).map I.mkQ) = q := congrArg Prod.snd hq
  let b₀ := (Module.Free.chooseBasis K ↥((ℒ 0).map I.mkQ)).reindex
    (Fintype.equivFinOfCardEq (n := p) (by rw [← Module.finrank_eq_card_chooseBasisIndex, hp]))
  let b₁ := (Module.Free.chooseBasis K ↥((ℒ 1).map I.mkQ)).reindex
    (Fintype.equivFinOfCardEq (n := q) (by rw [← Module.finrank_eq_card_chooseBasisIndex, hq']))
  have hu_ex : ∀ i : Fin p, ∃ x ∈ ℒ 0, I.mkQ x = (b₀ i : L ⧸ I) := fun i ↦ (b₀ i).2
  have hv_ex : ∀ j : Fin q, ∃ y ∈ ℒ 1, I.mkQ y = (b₁ j : L ⧸ I) := fun j ↦ (b₁ j).2
  choose u hu0 hu_mk using hu_ex
  choose v hv1 hv_mk using hv_ex
  have hrep0 : ∀ x ∈ ℒ 0, ∃ (z : L) (a : Fin p → K), z ∈ I ∧ x = z + ∑ i : Fin p, a i • u i := by
    intro x hx0
    let x₀ : ↥((ℒ 0).map I.mkQ) := ⟨I.mkQ x, ⟨x, hx0, rfl⟩⟩
    let a : Fin p → K := fun i ↦ b₀.repr x₀ i
    have hx₀_eq : I.mkQ x = I.mkQ (∑ i : Fin p, a i • u i) := by
      have hsum := congrArg Subtype.val (b₀.sum_repr x₀)
      dsimp only [a, x₀] at hsum
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
      simp only [map_sum, map_smul, hu_mk]
      exact hsum.symm
    let z : L := x - ∑ i : Fin p, a i • u i
    have hzI : z ∈ I := by
      rw [← Submodule.Quotient.mk_eq_zero I]; change I.mkQ z = 0; simp [z, map_sub, hx₀_eq]
    exact ⟨z, a, hzI, by simp [z]⟩
  have hrep1 : ∀ x ∈ ℒ 1, ∃ (z : L) (b : Fin q → K), z ∈ I ∧ x = z + ∑ j : Fin q, b j • v j := by
    intro x hx1
    let x₁ : ↥((ℒ 1).map I.mkQ) := ⟨I.mkQ x, ⟨x, hx1, rfl⟩⟩
    let b : Fin q → K := fun j ↦ b₁.repr x₁ j
    have hx₁_eq : I.mkQ x = I.mkQ (∑ j : Fin q, b j • v j) := by
      have hsum := congrArg Subtype.val (b₁.sum_repr x₁)
      dsimp only [b, x₁] at hsum
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
      simp only [map_sum, map_smul, hv_mk]
      exact hsum.symm
    let z : L := x - ∑ j : Fin q, b j • v j
    have hzI : z ∈ I := by
      rw [← Submodule.Quotient.mk_eq_zero I]; change I.mkQ z = 0; simp [z, map_sub, hx₁_eq]
    exact ⟨z, b, hzI, by simp [z]⟩
  refine ⟨u, v, hu0, hv1, hrep0, hrep1, fun x ↦ ?_⟩
  rcases hrep0 (proj ℒ 0 x) (proj_mem ℒ 0 x) with ⟨z₀, a, hz₀, hx₀⟩
  rcases hrep1 (proj ℒ 1 x) (proj_mem ℒ 1 x) with ⟨z₁, b, hz₁, hx₁⟩
  refine ⟨z₀ + z₁, a, b, I.add_mem hz₀ hz₁, ?_⟩
  calc x = proj ℒ 0 x + proj ℒ 1 x := (proj_zero_add_proj_one ℒ x).symm
    _ = (z₀ + ∑ i : Fin p, a i • u i) + (z₁ + ∑ j : Fin q, b j • v j) := by rw [← hx₀, ← hx₁]
    _ = z₀ + z₁ + (∑ i : Fin p, a i • u i) + (∑ j : Fin q, b j • v j) := by abel

/-- Bilinear expansion of `bracket ℒ` on elements written in coset coordinates modulo `Z(L)`. -/
theorem bracket_coset_decomp (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {p q : ℕ} (u : Fin p → L) (v : Fin q → L)
    {z₁ z₂ : L} (hz₁ : z₁ ∈ centerSubmodule ℒ) (hz₂ : z₂ ∈ centerSubmodule ℒ)
    (a₁ a₂ : Fin p → K) (b₁ b₂ : Fin q → K) :
    bracket ℒ (z₁ + (∑ i : Fin p, a₁ i • u i) + (∑ j : Fin q, b₁ j • v j))
      (z₂ + (∑ i : Fin p, a₂ i • u i) + (∑ j : Fin q, b₂ j • v j)) =
      (∑ i : Fin p, ∑ i' : Fin p, (a₁ i * a₂ i') • bracket ℒ (u i) (u i')) +
      (∑ i : Fin p, ∑ j' : Fin q, (a₁ i * b₂ j') • bracket ℒ (u i) (v j')) +
      (∑ j : Fin q, ∑ i' : Fin p, (b₁ j * a₂ i') • bracket ℒ (v j) (u i')) +
      (∑ j : Fin q, ∑ j' : Fin q, (b₁ j * b₂ j') • bracket ℒ (v j) (v j')) := by
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, (mem_centerSubmodule_iff ℒ).mp hz₁,
    bracket_eq_zero_of_mem_center_right ℒ _ hz₂, smul_zero, Finset.sum_const_zero,
    zero_add, add_zero]
  simp only [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  have h1 : (∑ i' : Fin p, ∑ i : Fin p, (a₂ i' * a₁ i) • bracket ℒ (u i) (u i')) =
      ∑ i : Fin p, ∑ i' : Fin p, (a₁ i * a₂ i') • bracket ℒ (u i) (u i') := by
    rw [Finset.sum_comm]; simp only [mul_comm]
  have h2 : (∑ j' : Fin q, ∑ i : Fin p, (b₂ j' * a₁ i) • bracket ℒ (u i) (v j')) =
      ∑ i : Fin p, ∑ j' : Fin q, (a₁ i * b₂ j') • bracket ℒ (u i) (v j') := by
    rw [Finset.sum_comm]; simp only [mul_comm]
  have h3 : (∑ i' : Fin p, ∑ j : Fin q, (a₂ i' * b₁ j) • bracket ℒ (v j) (u i')) =
      ∑ j : Fin q, ∑ i' : Fin p, (b₁ j * a₂ i') • bracket ℒ (v j) (u i') := by
    rw [Finset.sum_comm]; simp only [mul_comm]
  have h4 : (∑ j' : Fin q, ∑ j : Fin q, (b₂ j' * b₁ j) • bracket ℒ (v j) (v j')) =
      ∑ j : Fin q, ∑ j' : Fin q, (b₁ j * b₂ j') • bracket ℒ (v j) (v j') := by
    rw [Finset.sum_comm]; simp only [mul_comm]
  rw [h1, h2, h3, h4]; abel

/-- Over a field of characteristic `≠ 2`, if `quotSuperdim ℒ (centerSubmodule ℒ) = (1, 2)` and
`bracket ℒ w w = 0` for all `w : L`, then `(superdim ℒ (derivedSubmodule ℒ)).1 = 0`. -/
theorem superdim_derived_fst_eq_zero_of_quotSuperdim_one_two_of_bracket_self_eq_zero
    [Module.Finite K L] [NeZero (2 : K)] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hq : quotSuperdim ℒ (centerSubmodule ℒ) = (1, 2))
    (hself : ∀ w : L, bracket ℒ w w = 0) :
    (superdim ℒ (derivedSubmodule ℒ)).1 = 0 := by
  rw [← derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero,
    bracket_even_odd_self_eq_zero_of_derived_inf_zero_eq_bot]
  rcases exists_homogeneous_coset_basis ℒ (centerSubmodule ℒ) hq with ⟨u, _, hu0, _, hrep0, _, _⟩
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rcases hrep0 x hx with ⟨zx, ax, hzx, rfl⟩
    rcases hrep0 y hy with ⟨zy, ay, hzy, rfl⟩
    simp only [Fin.sum_univ_one, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      (mem_centerSubmodule_iff ℒ).mp hzx, bracket_eq_zero_of_mem_center_right ℒ _ hzy,
      bracket_self_eq_zero_of_mem_zero' ℒ (hu0 0), smul_zero, add_zero]
  · have hsum := hself (x + y)
    simp only [map_add, LinearMap.add_apply, hself x, hself y, bracket_odd_comm ℒ hx hy,
      zero_add, add_zero, ← two_smul K] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left (NeZero.ne (2 : K))

private lemma bracketSubmodule_top_ne_bot_of_subTotalBreadth_pos [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {A : Submodule K L} (hpos : 0 < subTotalBreadth ℒ A) :
    bracketSubmodule ℒ ⊤ A ≠ ⊥ := by
  rcases exists_subBreadthElem_eq_subTotalBreadth ℒ A with ⟨x, hx⟩
  rw [subBreadthElem_def] at hx
  have hle : LinearMap.range ((ad ℒ x).domRestrict A) ≤ bracketSubmodule ℒ ⊤ A := by
    rintro _ ⟨⟨a, haA⟩, rfl⟩; exact bracket_mem_bracketSubmodule ℒ trivial haA
  intro hbot; have hm := Submodule.finrank_mono hle; rw [hbot, finrank_bot] at hm; omega

private lemma bracketSubmodule_top_eq_bot_of_inf_eq_bot
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {A : Submodule K L} (hA : IsGradedSubmodule ℒ A)
    (h0 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥) (h1 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥) :
    bracketSubmodule ℒ ⊤ A = ⊥ := by
  have hg := isGradedSubmodule_bracketSubmodule ℒ (fun _ _ _ ↦ Submodule.mem_top) hA
  rw [eq_bot_iff]; intro v hv; rw [← proj_zero_add_proj_one ℒ v]
  have hv0 : proj ℒ 0 v ∈ (⊥ : Submodule K L) := h0 ▸ ⟨hg 0 v hv, proj_mem ℒ 0 v⟩
  have hv1 : proj ℒ 1 v ∈ (⊥ : Submodule K L) := h1 ▸ ⟨hg 1 v hv, proj_mem ℒ 1 v⟩
  rw [Submodule.mem_bot] at hv0 hv1 ⊢; rw [hv0, hv1, add_zero]

/-- If `subTotalBreadth ℒ A = 0`, then `HasSubSuperbreadth ℒ A 0 0`. -/
theorem hasSubSuperbreadth_zero_zero_of_subTotalBreadth_eq_zero [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {A : Submodule K L} (h0 : subTotalBreadth ℒ A = 0) :
    HasSubSuperbreadth ℒ A 0 0 := by
  have hbot : bracketSubmodule ℒ ⊤ A = ⊥ := by
    rw [bracketSubmodule_eq_bot_iff]; intro x _ a ha
    have hbx : subBreadthElem ℒ A x = 0 := by
      have hle := subBreadthElem_le_subTotalBreadth ℒ A x; omega
    rw [subBreadthElem_eq_zero_iff_mem_centralizer, mem_centralizerSubmodule_iff] at hbx
    exact hbx a ha
  exact ⟨h0, ⟨fun _ ↦ by simp [hbot], fun _ ↦ rfl⟩, ⟨fun _ ↦ by simp [hbot], fun _ ↦ rfl⟩⟩

/-- If `subTotalBreadth ℒ A = r > 0` and `[L, A] ⊓ ℒ 1 = ⊥`, then `HasSubSuperbreadth ℒ A r 0`. -/
theorem hasSubSuperbreadth_right_zero_of_inf_one_eq_bot [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {A : Submodule K L} (hA : IsGradedSubmodule ℒ A) {r : ℕ}
    (hr : subTotalBreadth ℒ A = r) (hrpos : 0 < r)
    (h1 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥) :
    HasSubSuperbreadth ℒ A r 0 :=
  ⟨hr, ⟨fun h ↦ by omega, fun h0 ↦ absurd (bracketSubmodule_top_eq_bot_of_inf_eq_bot ℒ hA h0 h1)
    (bracketSubmodule_top_ne_bot_of_subTotalBreadth_pos ℒ (by omega))⟩, ⟨fun _ ↦ h1, fun _ ↦ rfl⟩⟩

/-- If `subTotalBreadth ℒ A = s > 0` and `[L, A] ⊓ ℒ 0 = ⊥`, then `HasSubSuperbreadth ℒ A 0 s`. -/
theorem hasSubSuperbreadth_left_zero_of_inf_zero_eq_bot [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {A : Submodule K L} (hA : IsGradedSubmodule ℒ A) {s : ℕ}
    (hs : subTotalBreadth ℒ A = s) (hspos : 0 < s)
    (h0 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥) :
    HasSubSuperbreadth ℒ A 0 s :=
  ⟨by simpa using hs, ⟨fun _ ↦ h0, fun _ ↦ rfl⟩, ⟨fun h ↦ by omega, fun h1 ↦ absurd
    (bracketSubmodule_top_eq_bot_of_inf_eq_bot ℒ hA h0 h1)
    (bracketSubmodule_top_ne_bot_of_subTotalBreadth_pos ℒ (by omega))⟩⟩

/-- Any graded submodule `A` with `subTotalBreadth ℒ A = 2` admits a graded sub-superbreadth pair
`(r, s)` with `r + s = 2`. -/
theorem exists_hasSubSuperbreadth_of_subTotalBreadth_eq_two [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {A : Submodule K L} (hA : IsGradedSubmodule ℒ A) (h2 : subTotalBreadth ℒ A = 2) :
    ∃ r s : ℕ, r + s = 2 ∧ HasSubSuperbreadth ℒ A r s := by
  by_cases h0 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥
  · exact ⟨0, 2, rfl, hasSubSuperbreadth_left_zero_of_inf_zero_eq_bot ℒ hA h2 (by omega) h0⟩
  · by_cases h1 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥
    · exact ⟨2, 0, rfl, hasSubSuperbreadth_right_zero_of_inf_one_eq_bot ℒ hA h2 (by omega) h1⟩
    · exact ⟨1, 1, rfl, h2, ⟨fun h ↦ by omega, fun h' ↦ absurd h' h0⟩,
        ⟨fun h ↦ by omega, fun h' ↦ absurd h' h1⟩⟩

end GradedCosetsAux

end Papers.arxiv_2209_02507
