module

public import Papers.arxiv_2209_02507.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Classification of Nilpotent Lie Superalgebras of Superbreadth at Most One

This module formalizes Section 2 of Shamsaki, Niroomand, and Ladra (`arXiv:2209.02507`),
establishing the characterization of abelian Lie superalgebras by superbreadth `(0, 0)`, the
equivalence between superbreadth `(r, s)` with `r + s = 1` and derived superdimension `(n, m)`
with `n + m = 1`, the lower bound on `dim (L / Z(L))` in terms of `b(L)`, and the classification
of finite-dimensional nilpotent Lie superalgebras of total breadth `1` into the canonical
Heisenberg Lie superalgebras `H_e` and `H_o` over fields with `2 ≠ 0` and square roots, together
with a 3-dimensional counterexample over `ℝ` showing necessity of square roots.

## Main declarations

- `Papers.arxiv_2209_02507.isAbelianSubalgebra_top_iff_hasSuperbreadth_zero`: Lemma 2.2,
  characterizing abelian Lie superalgebras by `HasSuperbreadth ℒ 0 0`.
- `Papers.arxiv_2209_02507.hasSuperbreadth_one_zero_iff`,
  `Papers.arxiv_2209_02507.hasSuperbreadth_zero_one_iff`,
  `Papers.arxiv_2209_02507.exists_hasSuperbreadth_add_eq_one_iff_superdim_derived_add_eq_one`:
  Proposition 2.3, relating superbreadth `r + s = 1` to derived superdimension `n + m = 1`.
- `Papers.arxiv_2209_02507.exists_elemBreadth_eq_finrank_quot_center_ge`: Theorem 2.5, lower
  bounding `dim (L / Z(L))` by `n` or `n + 1` when `b(L) = (r, s)` with `r + s = n > 0`.
- `Papers.arxiv_2209_02507.HeisenbergEvenCarrier`,
  `Papers.arxiv_2209_02507.heisenbergEvenGrading`,
  `Papers.arxiv_2209_02507.heisenbergEvenLieSuperalgebra`,
  `Papers.arxiv_2209_02507.isNilpotent_heisenbergEven`,
  `Papers.arxiv_2209_02507.hasSuperbreadth_heisenbergEven`: canonical even-center Heisenberg Lie
  superalgebras `H_e`.
- `Papers.arxiv_2209_02507.HeisenbergOddCarrier`,
  `Papers.arxiv_2209_02507.heisenbergOddGrading`,
  `Papers.arxiv_2209_02507.heisenbergOddLieSuperalgebra`,
  `Papers.arxiv_2209_02507.isNilpotent_heisenbergOdd`,
  `Papers.arxiv_2209_02507.hasSuperbreadth_heisenbergOdd`: canonical odd-center Heisenberg Lie
  superalgebras `H_o`.
- `Papers.arxiv_2209_02507.exists_add_eq_one_hasSuperbreadth_iff_iso_heisenberg`: Theorem 2.4,
  classifying finite-dimensional nilpotent Lie superalgebras of total breadth `1`.
- `Papers.arxiv_2209_02507.not_thm2_3_over_real`: 3-dimensional real counterexample showing the
  square-root hypothesis cannot be omitted in Theorem 2.4.

## Source correspondence

- `main.tex` (`arXiv:2209.02507`):
  Section 2: Lemma 2.2 (`main.tex:108–113`), Proposition 2.3 (`main.tex:114–126`), Theorem 2.4
  (lines 135–147), and Theorem 2.5 (`main.tex:155–175`).

## Formalization notes

Theorem 2.4 (`main.tex:135–147`) omits the ground-field requirements (`char K ≠ 2` and existence
of square roots); `not_thm2_3_over_real` refutes the unrestricted statement over `ℝ`,
`not_thm2_3_char_two` (`Realizations.lean`) refutes it over `ZMod 2` (where square roots exist),
and `exists_add_eq_one_hasSuperbreadth_iff_iso_heisenberg` proves the sharp equivalence.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

/-! ### Lemma 2.2, Proposition 2.3, and Theorem 2.5 -/

section SmallBreadthGeneral
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- **Lemma 2.2** (`main.tex:108`): A finite-dimensional Lie superalgebra `(L, ℒ)` is abelian if
and only if its superbreadth is `(0, 0)`. -/
theorem isAbelianSubalgebra_top_iff_hasSuperbreadth_zero :
    IsAbelianSubalgebra ℒ ⊤ ↔ HasSuperbreadth ℒ 0 0 := by
  refine ⟨fun hab ↦ ?_, fun hb ↦ fun x _ y _ ↦ ?_⟩
  · have htot : totalBreadth ℒ = 0 :=
      Nat.eq_zero_of_le_zero <| (totalBreadth_le_iff ℒ).mpr fun x ↦ by
        have hrg : LinearMap.range (ad ℒ x) = ⊥ :=
          eq_bot_iff.mpr fun _ ⟨y, hy⟩ ↦ hy ▸ hab x trivial y trivial
        rw [elemBreadth_def, hrg, finrank_bot]
    have hder : derivedSubmodule ℒ = ⊥ :=
      eq_bot_iff.mpr ((derivedSubmodule_le_iff ℒ).mpr fun x y ↦ hab x trivial y trivial)
    exact ⟨htot, by simp [hder], by simp [hder]⟩
  · have hbr0 : elemBreadth ℒ x = 0 :=
      Nat.eq_zero_of_le_zero (by have := hb.1; have := elemBreadth_le_totalBreadth ℒ x; omega)
    exact (mem_centerSubmodule_iff ℒ).mp ((elemBreadth_eq_zero_iff_mem_center ℒ).mp hbr0) y

omit [Module.Finite K L] in
private lemma derivedSubmodule_eq_span_homogeneous :
    derivedSubmodule ℒ =
      Submodule.span K {z | ∃ (i j : ZMod 2) (a : L) (b : L),
        a ∈ ℒ i ∧ b ∈ ℒ j ∧ bracket ℒ a b = z} := by
  refine le_antisymm ((derivedSubmodule_le_iff ℒ).mpr fun x y ↦ ?_)
    (Submodule.span_le.mpr fun _ ⟨_, _, a, b, _, _, hz⟩ ↦ hz ▸ bracket_mem_derivedSubmodule ℒ a b)
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
    exact Submodule.subset_span ⟨_, _, _, _, proj_mem ℒ _ _, proj_mem ℒ _ _, rfl⟩

private lemma span_singleton_eq_range_ad_of_totalBreadth_eq_one
    (hb : totalBreadth ℒ = 1) {u v : L} (hne : bracket ℒ u v ≠ 0) :
    Submodule.span K ({bracket ℒ u v} : Set L) = LinearMap.range (ad ℒ u) := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨v, rfl⟩)) ?_
  rw [finrank_span_singleton hne]
  have hle1 : Module.finrank K (LinearMap.range (ad ℒ u)) ≤ 1 :=
    hb ▸ elemBreadth_le_totalBreadth ℒ u
  have hpos : 0 < Module.finrank K (LinearMap.range (ad ℒ u)) :=
    Nat.pos_of_ne_zero fun h0 ↦ hne <| by
      have hbot := (Submodule.finrank_eq_zero (S := LinearMap.range (ad ℒ u))).mp h0
      have hmem : bracket ℒ u v ∈ (⊥ : Submodule K L) := hbot ▸ ⟨v, rfl⟩
      rwa [Submodule.mem_bot] at hmem
  omega

private lemma totalBreadth_eq_one_iff_finrank_derivedSubmodule_eq_one :
    totalBreadth ℒ = 1 ↔ Module.finrank K (derivedSubmodule ℒ) = 1 := by
  refine ⟨fun hb ↦ ?_, fun hd ↦ ?_⟩
  · have hge1 : 1 ≤ Module.finrank K (derivedSubmodule ℒ) :=
      hb ▸ totalBreadth_le_finrank_derivedSubmodule ℒ
    by_contra hne1
    have hge2 : 2 ≤ Module.finrank K (derivedSubmodule ℒ) := by omega
    let S : Set L := {z | ∃ (i j : ZMod 2) (a : L) (b : L),
      a ∈ ℒ i ∧ b ∈ ℒ j ∧ bracket ℒ a b = z}
    have hspan : Submodule.span K S = derivedSubmodule ℒ :=
      (derivedSubmodule_eq_span_homogeneous ℒ).symm
    have hex1 : ∃ z₁ ∈ S, z₁ ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : Submodule.span K S = ⊥ := Submodule.span_eq_bot.mpr fun z hz ↦ hall z hz
      rw [← hspan, hbot, finrank_bot] at hge2; omega
    rcases hex1 with ⟨_, ⟨i₁, j₁, u₁, v₁, hu₁, hv₁, rfl⟩, hz₁⟩
    set z₁ := bracket ℒ u₁ v₁
    have hex2 : ∃ z₂ ∈ S, z₂ ∉ Submodule.span K ({z₁} : Set L) := by
      by_contra hall; push Not at hall
      have hfin := Submodule.finrank_mono (hspan ▸ Submodule.span_le.mpr hall)
      rw [finrank_span_singleton hz₁] at hfin; omega
    rcases hex2 with ⟨_, ⟨i₂, j₂, u₂, v₂, hu₂, hv₂, rfl⟩, hz₂_not_mem⟩
    set z₂ := bracket ℒ u₂ v₂
    have hz₂ : z₂ ≠ 0 := fun h0 ↦ hz₂_not_mem (h0 ▸ zero_mem _)
    have had_u₁ := span_singleton_eq_range_ad_of_totalBreadth_eq_one ℒ hb hz₁
    have had_u₂ := span_singleton_eq_range_ad_of_totalBreadth_eq_one ℒ hb hz₂
    have had_v₂ := span_singleton_eq_range_ad_of_totalBreadth_eq_one ℒ hb
      (fun h0 ↦ hz₂ ((bracket_eq_zero_comm_of_mem ℒ hu₂ hv₂).mpr h0))
    have had_v₁ := span_singleton_eq_range_ad_of_totalBreadth_eq_one ℒ hb
      (fun h0 ↦ hz₁ ((bracket_eq_zero_comm_of_mem ℒ hu₁ hv₁).mpr h0))
    have hdisj : Disjoint (Submodule.span K ({z₁} : Set L)) (Submodule.span K ({z₂} : Set L)) :=
      Submodule.disjoint_span_singleton_of_notMem hz₂_not_mem
    have hmem_span_of_skew : ∀ {p q r s : ZMod 2} {a b c d : L},
        a ∈ ℒ p → b ∈ ℒ q → c ∈ ℒ r → d ∈ ℒ s →
        bracket ℒ b a ∈ Submodule.span K ({bracket ℒ d c} : Set L) →
        bracket ℒ a b ∈ Submodule.span K ({bracket ℒ c d} : Set L) := by
      intro p q r s a b c d ha hb hc hd hmem
      rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
      have hdc : bracket ℒ d c ∈ Submodule.span K ({bracket ℒ c d} : Set L) := by
        rw [bracket_skew hd hc, Submodule.neg_mem_iff]
        rcases eq_zero_or_eq_one r with rfl | rfl <;> rcases eq_zero_or_eq_one s with rfl | rfl <;>
          simp only [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
            Units.neg_smul, one_smul]
        all_goals first
          | exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
          | exact Submodule.subset_span (Set.mem_singleton _)
      rw [bracket_skew ha hb, ← hα, Submodule.neg_mem_iff]
      rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
        simp only [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
          Units.neg_smul, one_smul, Submodule.neg_mem_iff]
      all_goals exact Submodule.smul_mem _ α hdc
    have hu₁v₂ : bracket ℒ u₁ v₂ = 0 :=
      Submodule.disjoint_def.mp hdisj _ (had_u₁ ▸ ⟨v₂, rfl⟩)
        (hmem_span_of_skew hu₁ hv₂ hu₂ hv₂ (had_v₂ ▸ ⟨u₁, rfl⟩))
    have hu₂v₁ : bracket ℒ u₂ v₁ = 0 :=
      Submodule.disjoint_def.mp hdisj.symm _ (had_u₂ ▸ ⟨v₁, rfl⟩)
        (hmem_span_of_skew hu₂ hv₁ hu₁ hv₁ (had_v₁ ▸ ⟨u₂, rfl⟩))
    have hsp2 : Submodule.span K ({z₁} : Set L) ⊔ Submodule.span K ({z₂} : Set L) ≤
        LinearMap.range (ad ℒ (u₁ + u₂)) :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨v₁, by simp [z₁, hu₂v₁]⟩))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨v₂, by simp [z₂, hu₁v₂]⟩))
    have hfin2 : Module.finrank K
        (Submodule.span K ({z₁} : Set L) ⊔ Submodule.span K ({z₂} : Set L) :
          Submodule K L) = 2 := by
      rw [Submodule.finrank_sup_span_singleton hz₂_not_mem, finrank_span_singleton hz₁]
    have hle1 : Module.finrank K (LinearMap.range (ad ℒ (u₁ + u₂))) ≤ 1 :=
      hb ▸ elemBreadth_le_totalBreadth ℒ (u₁ + u₂)
    have hmono := Submodule.finrank_mono hsp2
    omega
  · have hle1 : totalBreadth ℒ ≤ 1 := hd ▸ totalBreadth_le_finrank_derivedSubmodule ℒ
    have hne0 : totalBreadth ℒ ≠ 0 := by
      intro h0
      have hbr0 : ∀ x : L, elemBreadth ℒ x = 0 := fun x ↦
        Nat.eq_zero_of_le_zero (h0 ▸ elemBreadth_le_totalBreadth ℒ x)
      have hbot : derivedSubmodule ℒ = ⊥ := eq_bot_iff.mpr ((derivedSubmodule_le_iff ℒ).mpr
        fun x y ↦ (mem_centerSubmodule_iff ℒ).mp
          ((elemBreadth_eq_zero_iff_mem_center ℒ).mp (hbr0 x)) y)
      rw [hbot, finrank_bot] at hd; omega
    omega

/-- **Proposition 2.3** (`main.tex:114`, even case): `b(L) = (1, 0)` if and only if
`superdim [L, L] = (1, 0)`. -/
theorem hasSuperbreadth_one_zero_iff :
    HasSuperbreadth ℒ 1 0 ↔ superdim ℒ (derivedSubmodule ℒ) = (1, 0) := by
  have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  rw [hasSuperbreadth_iff, totalBreadth_eq_one_iff_finrank_derivedSubmodule_eq_one ℒ,
    derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero,
    derived_inf_one_eq_bot_iff_superdim_snd_eq_zero, Prod.ext_iff]
  simp only [one_ne_zero, false_iff, true_iff]
  omega

/-- **Proposition 2.3** (`main.tex:114`, odd case): `b(L) = (0, 1)` if and only if
`superdim [L, L] = (0, 1)`. -/
theorem hasSuperbreadth_zero_one_iff :
    HasSuperbreadth ℒ 0 1 ↔ superdim ℒ (derivedSubmodule ℒ) = (0, 1) := by
  have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  rw [hasSuperbreadth_iff, totalBreadth_eq_one_iff_finrank_derivedSubmodule_eq_one ℒ,
    derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero,
    derived_inf_one_eq_bot_iff_superdim_snd_eq_zero, Prod.ext_iff]
  simp only [one_ne_zero, false_iff, true_iff]
  omega

/-- **Proposition 2.3** (`main.tex:114`): `b(L) = (r, s)` with `r + s = 1` if and only if
`dim [L, L] = (n, m)` with `n + m = 1`. -/
theorem exists_hasSuperbreadth_add_eq_one_iff_superdim_derived_add_eq_one :
    (∃ r s : ℕ, r + s = 1 ∧ HasSuperbreadth ℒ r s) ↔
      (superdim ℒ (derivedSubmodule ℒ)).1 + (superdim ℒ (derivedSubmodule ℒ)).2 = 1 := by
  refine ⟨fun ⟨r, s, hrs, hb⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · rcases (by omega : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [(hasSuperbreadth_one_zero_iff ℒ).mp hb]; rfl
    · rw [(hasSuperbreadth_zero_one_iff ℒ).mp hb]; rfl
  · rcases hsd : superdim ℒ (derivedSubmodule ℒ) with ⟨a, b⟩; rw [hsd] at hsum
    rcases (by omega : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, 0, rfl, (hasSuperbreadth_one_zero_iff ℒ).mpr hsd⟩
    · exact ⟨0, 1, rfl, (hasSuperbreadth_zero_one_iff ℒ).mpr hsd⟩

/-- **Theorem 2.5** (`main.tex:155`): If `b(L) = (r, s)` with `r + s = n > 0`, there exists
`x ∈ L` with `b(x) = n`, and `dim (L / Z(L)) ≥ n` (or `≥ n + 1` when `[x, x] = 0`). -/
theorem exists_elemBreadth_eq_finrank_quot_center_ge {r s : ℕ}
    (hb : HasSuperbreadth ℒ r s) (hn : 0 < r + s) :
    ∃ x : L, elemBreadth ℒ x = r + s ∧
      (bracket ℒ x x ≠ 0 → r + s ≤ Module.finrank K (L ⧸ centerSubmodule ℒ)) ∧
      (bracket ℒ x x = 0 → r + s + 1 ≤ Module.finrank K (L ⧸ centerSubmodule ℒ)) := by
  rcases exists_elemBreadth_eq_totalBreadth ℒ with ⟨x, hx⟩; rw [hb.1] at hx
  let f : (L ⧸ centerSubmodule ℒ) →ₗ[K] L :=
    (centerSubmodule ℒ).liftQ (ad ℒ x) fun y hy ↦ by
      rw [LinearMap.mem_ker, ad_apply, bracket_eq_zero_of_mem_center_right ℒ x hy]
  have hrange : LinearMap.range f = LinearMap.range (ad ℒ x) := by
    ext z; simp only [LinearMap.mem_range, f]
    exact ⟨fun ⟨q, hq⟩ ↦ Submodule.Quotient.induction_on _ q (fun y h ↦ ⟨y, h⟩) hq,
      fun ⟨y, hy⟩ ↦ ⟨(centerSubmodule ℒ).mkQ y, hy⟩⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, ← elemBreadth_def, hx] at hrk
  refine ⟨x, hx, fun _ ↦ by omega, fun hxx ↦ ?_⟩
  have hpos : 0 < Module.finrank K (LinearMap.ker f) :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      have hbot := (Submodule.finrank_eq_zero (S := LinearMap.ker f)).mp h0
      have hmem : (centerSubmodule ℒ).mkQ x ∈ (⊥ : Submodule K (L ⧸ centerSubmodule ℒ)) :=
        hbot ▸ hxx
      have hxZ : x ∈ centerSubmodule ℒ :=
        (Submodule.Quotient.mk_eq_zero _).mp ((Submodule.mem_bot _).mp hmem)
      have hb0 := (elemBreadth_eq_zero_iff_mem_center ℒ).mpr hxZ
      omega
  omega

end SmallBreadthGeneral

/-! ### Canonical Heisenberg Lie superalgebras `H_e` and `H_o` -/

section HeisenbergModels

/-- Underlying vector space `(K^(2m + 1 + k₀)) × (K^(n + k₁))` of the even-center Heisenberg Lie
superalgebra `H_e(m, n, k₀, k₁)`. -/
abbrev HeisenbergEvenCarrier (K : Type*) (m n k₀ k₁ : ℕ) : Type _ :=
  (Fin (2 * m + 1 + k₀) → K) × (Fin (n + k₁) → K)

private abbrev ezEven (m k₀ : ℕ) : Fin (2 * m + 1 + k₀) := ⟨2 * m, by omega⟩

/-- The `ZMod 2`-grading on `HeisenbergEvenCarrier K m n k₀ k₁` (`0 ↦ ker snd`, `1 ↦ ker fst`). -/
@[expose] def heisenbergEvenGrading (K : Type*) [Semiring K] (m n k₀ k₁ : ℕ) :
    ZMod 2 → Submodule K (HeisenbergEvenCarrier K m n k₀ k₁) :=
  prodGrading K (Fin (2 * m + 1 + k₀) → K) (Fin (n + k₁) → K)

theorem heisenbergEvenGrading_def (K : Type*) [Semiring K] (m n k₀ k₁ : ℕ) (i : ZMod 2) :
    heisenbergEvenGrading K m n k₀ k₁ i =
      prodGrading K (Fin (2 * m + 1 + k₀) → K) (Fin (n + k₁) → K) i := rfl

@[simp] theorem heisenbergEvenGrading_zero (K : Type*) [Semiring K] (m n k₀ k₁ : ℕ) :
    heisenbergEvenGrading K m n k₀ k₁ 0 =
      prodGrading K (Fin (2 * m + 1 + k₀) → K) (Fin (n + k₁) → K) 0 := rfl

@[simp] theorem heisenbergEvenGrading_one (K : Type*) [Semiring K] (m n k₀ k₁ : ℕ) :
    heisenbergEvenGrading K m n k₀ k₁ 1 =
      prodGrading K (Fin (2 * m + 1 + k₀) → K) (Fin (n + k₁) → K) 1 := rfl

/-- Internal `ZMod 2`-decomposition of `heisenbergEvenGrading`. -/
instance instDecompositionHeisenbergEvenGrading (K : Type*) [Semiring K] (m n k₀ k₁ : ℕ) :
    DirectSum.Decomposition (heisenbergEvenGrading K m n k₀ k₁) :=
  instDecompositionProdGrading K (Fin (2 * m + 1 + k₀) → K) (Fin (n + k₁) → K)

/-- Scalar pairing defining the central bracket of `H_e(m, n, k₀, k₁)`. -/
@[expose] def heisenbergEvenPairing {K : Type*} [CommRing K] {m n k₀ k₁ : ℕ}
    (u v : HeisenbergEvenCarrier K m n k₀ k₁) : K :=
  (∑ i : Fin m, (u.1 ⟨i.1, by omega⟩ * v.1 ⟨i.1 + m, by omega⟩ -
      u.1 ⟨i.1 + m, by omega⟩ * v.1 ⟨i.1, by omega⟩)) +
    ∑ j : Fin n, u.2 ⟨j.1, by omega⟩ * v.2 ⟨j.1, by omega⟩

theorem heisenbergEvenPairing_def {K : Type*} [CommRing K] {m n k₀ k₁ : ℕ}
    (u v : HeisenbergEvenCarrier K m n k₀ k₁) :
    heisenbergEvenPairing u v =
      (∑ i : Fin m, (u.1 ⟨i.1, by omega⟩ * v.1 ⟨i.1 + m, by omega⟩ -
          u.1 ⟨i.1 + m, by omega⟩ * v.1 ⟨i.1, by omega⟩)) +
        ∑ j : Fin n, u.2 ⟨j.1, by omega⟩ * v.2 ⟨j.1, by omega⟩ := rfl

private lemma heisenbergEvenPairing_skew_even {K : Type*} [CommRing K] {m n k₀ k₁ : ℕ}
    {u v : HeisenbergEvenCarrier K m n k₀ k₁} (hu : u.2 = 0) (hv : v.2 = 0) :
    heisenbergEvenPairing u v = -heisenbergEvenPairing v u := by
  simp only [heisenbergEvenPairing_def, hu, hv, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, ← Finset.sum_neg_distrib]; congr 1; ext i; ring

private lemma heisenbergEvenPairing_symm_odd {K : Type*} [CommRing K] {m n k₀ k₁ : ℕ}
    {u v : HeisenbergEvenCarrier K m n k₀ k₁} (hu : u.1 = 0) (hv : v.1 = 0) :
    heisenbergEvenPairing u v = heisenbergEvenPairing v u := by
  simp only [heisenbergEvenPairing_def, hu, hv, Pi.zero_apply, zero_mul, sub_self,
    Finset.sum_const_zero, zero_add]; congr 1; ext j; ring

private lemma heisenbergEvenPairing_mixed {K : Type*} [CommRing K] {m n k₀ k₁ : ℕ}
    {u v : HeisenbergEvenCarrier K m n k₀ k₁} (h1 : u.1 = 0 ∨ v.1 = 0) (h2 : u.2 = 0 ∨ v.2 = 0) :
    heisenbergEvenPairing u v = 0 := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [heisenbergEvenPairing_def, h1, h2]

private lemma heisenbergEvenPairing_z_left {K : Type*} [CommRing K] {m n k₀ k₁ : ℕ}
    (c : K) (w : HeisenbergEvenCarrier K m n k₀ k₁) :
    heisenbergEvenPairing ((c • Pi.single (ezEven m k₀) 1, 0) :
      HeisenbergEvenCarrier K m n k₀ k₁) w = 0 := by
  simp only [heisenbergEvenPairing_def, ezEven, Pi.smul_apply, Pi.single_apply, Fin.mk.injEq,
    smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : i.1 ≠ 2 * m := by omega
  have h2 : i.1 + m ≠ 2 * m := by omega
  simp [h1, h2]

private lemma heisenbergEvenPairing_z_right {K : Type*} [CommRing K] {m n k₀ k₁ : ℕ}
    (w : HeisenbergEvenCarrier K m n k₀ k₁) (c : K) :
    heisenbergEvenPairing w ((c • Pi.single (ezEven m k₀) 1, 0) :
      HeisenbergEvenCarrier K m n k₀ k₁) = 0 := by
  simp only [heisenbergEvenPairing_def, ezEven, Pi.smul_apply, Pi.single_apply, Fin.mk.injEq,
    smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : i.1 ≠ 2 * m := (by omega); have h2 : i.1 + m ≠ 2 * m := (by omega); simp [h1, h2]

/-- The canonical even-center Heisenberg Lie superalgebra `H_e(m, n, k₀, k₁)`. -/
instance heisenbergEvenLieSuperalgebra (K : Type*) [CommRing K] (m n k₀ k₁ : ℕ) :
    LieSuperalgebra K (heisenbergEvenGrading K m n k₀ k₁) where
  bracket :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            (heisenbergEvenPairing u v • Pi.single (⟨2 * m, by omega⟩ : Fin (2 * m + 1 + k₀)) 1, 0)
          map_add' := fun v₁ v₂ ↦ by
            have hp : heisenbergEvenPairing u (v₁ + v₂) =
                heisenbergEvenPairing u v₁ + heisenbergEvenPairing u v₂ := by
              simp only [heisenbergEvenPairing_def, Prod.fst_add, Prod.snd_add, Pi.add_apply,
                mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
            rw [hp, add_smul, Prod.mk_add_mk, add_zero]
          map_smul' := fun r v ↦ by
            have hp : heisenbergEvenPairing u (r • v) = r * heisenbergEvenPairing u v := by
              simp only [heisenbergEvenPairing_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
                smul_eq_mul, mul_add, Finset.mul_sum]; congr 1 <;> (congr 1; ext i; ring)
            rw [hp, mul_smul, RingHom.id_apply, Prod.smul_mk, smul_zero] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        have hp : heisenbergEvenPairing (u₁ + u₂) v =
            heisenbergEvenPairing u₁ v + heisenbergEvenPairing u₂ v := by
          simp only [heisenbergEvenPairing_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
            Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hp, add_smul,
          Prod.mk_add_mk, add_zero]
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        have hp : heisenbergEvenPairing (r • u) v = r * heisenbergEvenPairing u v := by
          simp only [heisenbergEvenPairing_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            smul_eq_mul, mul_add, Finset.mul_sum]; congr 1 <;> (congr 1; ext i; ring)
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hp, mul_smul,
          RingHom.id_apply, Prod.smul_mk, smul_zero] }
  bracket_mem_grading {i j u v} hu hv := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [add_zero, heisenbergEvenGrading_def, mem_prodGrading_zero_iff]; rfl
    · rw [heisenbergEvenGrading_def, mem_prodGrading_zero_iff] at hu
      rw [heisenbergEvenGrading_def, mem_prodGrading_one_iff] at hv
      rw [zero_add, heisenbergEvenGrading_def, mem_prodGrading_one_iff]
      simp only [LinearMap.coe_mk, AddHom.coe_mk,
        heisenbergEvenPairing_mixed (Or.inr hv) (Or.inl hu), zero_smul]
    · rw [heisenbergEvenGrading_def, mem_prodGrading_one_iff] at hu
      rw [heisenbergEvenGrading_def, mem_prodGrading_zero_iff] at hv
      rw [add_zero, heisenbergEvenGrading_def, mem_prodGrading_one_iff]
      simp only [LinearMap.coe_mk, AddHom.coe_mk,
        heisenbergEvenPairing_mixed (Or.inl hu) (Or.inr hv), zero_smul]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, heisenbergEvenGrading_def, mem_prodGrading_zero_iff]
      rfl
  bracket_skew {i j u v} hu hv := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [heisenbergEvenGrading_def, mem_prodGrading_zero_iff] at hu hv
      simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_zero_left, one_smul,
        heisenbergEvenPairing_skew_even hu hv, neg_smul, Prod.neg_mk, neg_zero]
    · rw [heisenbergEvenGrading_def, mem_prodGrading_zero_iff] at hu
      rw [heisenbergEvenGrading_def, mem_prodGrading_one_iff] at hv
      simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_zero_left, one_smul,
        heisenbergEvenPairing_mixed (Or.inr hv) (Or.inl hu),
        heisenbergEvenPairing_mixed (Or.inl hv) (Or.inr hu), zero_smul, Prod.neg_mk, neg_zero]
    · rw [heisenbergEvenGrading_def, mem_prodGrading_one_iff] at hu
      rw [heisenbergEvenGrading_def, mem_prodGrading_zero_iff] at hv
      simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_zero_right, one_smul,
        heisenbergEvenPairing_mixed (Or.inl hu) (Or.inr hv),
        heisenbergEvenPairing_mixed (Or.inr hu) (Or.inl hv), zero_smul, Prod.neg_mk, neg_zero]
    · rw [heisenbergEvenGrading_def, mem_prodGrading_one_iff] at hu hv
      simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_one_one, Units.neg_smul, one_smul,
        neg_neg, heisenbergEvenPairing_symm_odd hu hv]
  bracket_jacobi _ _ z _ _ _ _ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, heisenbergEvenPairing_z_right,
      heisenbergEvenPairing_z_left, zero_smul, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]

@[simp] theorem heisenbergEvenLieSuperalgebra_bracket_apply (K : Type*) [CommRing K]
    (m n k₀ k₁ : ℕ) (u v : HeisenbergEvenCarrier K m n k₀ k₁) :
    bracket (heisenbergEvenGrading K m n k₀ k₁) u v =
      (heisenbergEvenPairing u v • Pi.single ⟨2 * m, by omega⟩ 1, 0) := rfl

/-- Every even-center Heisenberg Lie superalgebra `H_e(m, n, k₀, k₁)` is nilpotent of class at
most `2`. -/
theorem isNilpotent_heisenbergEven (K : Type*) [CommRing K] (m n k₀ k₁ : ℕ) :
    IsNilpotent (heisenbergEvenGrading K m n k₀ k₁) := by
  refine ⟨2, eq_bot_iff.mpr ?_⟩
  rw [lowerCentralSeries_succ, lowerCentralSeries_one_eq_derivedSubmodule, bracketSubmodule_le_iff]
  intro x _ z hz; rw [Submodule.mem_bot]
  let ez : HeisenbergEvenCarrier K m n k₀ k₁ := (Pi.single (ezEven m k₀) 1, 0)
  have hle : derivedSubmodule (heisenbergEvenGrading K m n k₀ k₁) ≤
      Submodule.span K ({ez} : Set _) :=
    (derivedSubmodule_le_iff _).mpr fun u v ↦ Submodule.mem_span_singleton.mpr
      ⟨heisenbergEvenPairing u v, by simp [heisenbergEvenLieSuperalgebra_bracket_apply, ez, ezEven]⟩
  rcases Submodule.mem_span_singleton.mp (hle hz) with ⟨c, rfl⟩
  have hzr : heisenbergEvenPairing x ez = 0 := by
    simpa only [ez, one_smul] using heisenbergEvenPairing_z_right x (1 : K)
  rw [map_smul, heisenbergEvenLieSuperalgebra_bracket_apply, hzr]; simp

/-- When `m + n ≥ 1`, `H_e(m, n, k₀, k₁)` has superbreadth `(1, 0)`. -/
theorem hasSuperbreadth_heisenbergEven (K : Type*) [Field K] (m n k₀ k₁ : ℕ) (hmn : 1 ≤ m + n) :
    HasSuperbreadth (heisenbergEvenGrading K m n k₀ k₁) 1 0 := by
  rw [hasSuperbreadth_one_zero_iff]
  let ez : HeisenbergEvenCarrier K m n k₀ k₁ := (Pi.single (ezEven m k₀) 1, 0)
  have hez_ne : ez ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_arg Prod.fst h0) (ezEven m k₀); simp [ez] at this
  have hder : derivedSubmodule (heisenbergEvenGrading K m n k₀ k₁) =
      Submodule.span K ({ez} : Set _) := by
    refine le_antisymm ((derivedSubmodule_le_iff _).mpr fun u v ↦
      Submodule.mem_span_singleton.mpr ⟨heisenbergEvenPairing u v,
        by simp [heisenbergEvenLieSuperalgebra_bracket_apply, ez, ezEven]⟩)
      ((Submodule.span_le (s := ({ez} : Set _))).mpr (Set.singleton_subset_iff.mpr ?_))
    by_cases hm : 1 ≤ m
    · let u : HeisenbergEvenCarrier K m n k₀ k₁ := (Pi.single ⟨0, by omega⟩ 1, 0)
      let v : HeisenbergEvenCarrier K m n k₀ k₁ := (Pi.single ⟨m, by omega⟩ 1, 0)
      have huv : bracket (heisenbergEvenGrading K m n k₀ k₁) u v = ez := by
        ext <;> simp only [heisenbergEvenLieSuperalgebra_bracket_apply, heisenbergEvenPairing_def,
          u, v, Pi.single_apply, Fin.mk.injEq, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero, ez, ezEven]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have h0m : (0 : ℕ) ≠ m := (by omega); have hm0 : m ≠ 0 := (by omega)
          simp [h0m, hm0, Pi.single_apply]
        · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact huv ▸ bracket_mem_derivedSubmodule _ u v
    · have hn : 1 ≤ n := by omega
      let y : HeisenbergEvenCarrier K m n k₀ k₁ := (0, Pi.single ⟨0, by omega⟩ 1)
      have hyy : bracket (heisenbergEvenGrading K m n k₀ k₁) y y = ez := by
        ext <;> simp only [heisenbergEvenLieSuperalgebra_bracket_apply, heisenbergEvenPairing_def,
          y, Pi.zero_apply, zero_mul, sub_self, Finset.sum_const_zero, zero_add, Pi.single_apply,
          Fin.mk.injEq, ez, ezEven]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [Pi.single_apply]
        · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [hj0]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hyy ▸ bracket_mem_derivedSubmodule _ y y
  have hez0 : ez ∈ heisenbergEvenGrading K m n k₀ k₁ 0 := by
    rw [heisenbergEvenGrading_def, mem_prodGrading_zero_iff]
  have hinf0 : derivedSubmodule (heisenbergEvenGrading K m n k₀ k₁) ⊓
      heisenbergEvenGrading K m n k₀ k₁ 0 = Submodule.span K ({ez} : Set _) := by
    rw [hder]
    exact inf_of_le_left ((Submodule.span_le (s := ({ez} : Set _))).mpr
      (Set.singleton_subset_iff.mpr hez0))
  have hinf1 : derivedSubmodule (heisenbergEvenGrading K m n k₀ k₁) ⊓
      heisenbergEvenGrading K m n k₀ k₁ 1 = ⊥ := by
    rw [hder]
    refine eq_bot_iff.mpr fun x ⟨hx_sp, hx1⟩ ↦ ?_
    have hx0 : x ∈ heisenbergEvenGrading K m n k₀ k₁ 0 :=
      ((Submodule.span_le (s := ({ez} : Set _))).mpr (Set.singleton_subset_iff.mpr hez0)) hx_sp
    have h01 : x ∈ heisenbergEvenGrading K m n k₀ k₁ 0 ⊓
        heisenbergEvenGrading K m n k₀ k₁ 1 := ⟨hx0, hx1⟩
    rwa [Superalgebra.inf_eq_bot] at h01
  ext
  · rw [superdim_fst, hinf0]; exact finrank_span_singleton hez_ne
  · rw [superdim_snd, hinf1, finrank_bot]

/-- Underlying vector space `(K^(m + k₀)) × (K^(m + 1 + k₁))` of the odd-center Heisenberg Lie
superalgebra `H_o(m, k₀, k₁)`. -/
abbrev HeisenbergOddCarrier (K : Type*) (m k₀ k₁ : ℕ) : Type _ :=
  (Fin (m + k₀) → K) × (Fin (m + 1 + k₁) → K)

private abbrev ezOdd (m k₁ : ℕ) : Fin (m + 1 + k₁) := ⟨m, by omega⟩

/-- The `ZMod 2`-grading on `HeisenbergOddCarrier K m k₀ k₁` (`0 ↦ ker snd`, `1 ↦ ker fst`). -/
@[expose] def heisenbergOddGrading (K : Type*) [Semiring K] (m k₀ k₁ : ℕ) :
    ZMod 2 → Submodule K (HeisenbergOddCarrier K m k₀ k₁) :=
  prodGrading K (Fin (m + k₀) → K) (Fin (m + 1 + k₁) → K)

theorem heisenbergOddGrading_def (K : Type*) [Semiring K] (m k₀ k₁ : ℕ) (i : ZMod 2) :
    heisenbergOddGrading K m k₀ k₁ i =
      prodGrading K (Fin (m + k₀) → K) (Fin (m + 1 + k₁) → K) i := rfl

@[simp] theorem heisenbergOddGrading_zero (K : Type*) [Semiring K] (m k₀ k₁ : ℕ) :
    heisenbergOddGrading K m k₀ k₁ 0 =
      prodGrading K (Fin (m + k₀) → K) (Fin (m + 1 + k₁) → K) 0 := rfl

@[simp] theorem heisenbergOddGrading_one (K : Type*) [Semiring K] (m k₀ k₁ : ℕ) :
    heisenbergOddGrading K m k₀ k₁ 1 =
      prodGrading K (Fin (m + k₀) → K) (Fin (m + 1 + k₁) → K) 1 := rfl

/-- Internal `ZMod 2`-decomposition of `heisenbergOddGrading`. -/
instance instDecompositionHeisenbergOddGrading (K : Type*) [Semiring K] (m k₀ k₁ : ℕ) :
    DirectSum.Decomposition (heisenbergOddGrading K m k₀ k₁) :=
  instDecompositionProdGrading K (Fin (m + k₀) → K) (Fin (m + 1 + k₁) → K)

/-- Scalar pairing defining the central bracket of `H_o(m, k₀, k₁)`. -/
@[expose] def heisenbergOddPairing {K : Type*} [CommRing K] {m k₀ k₁ : ℕ}
    (u v : HeisenbergOddCarrier K m k₀ k₁) : K :=
  ∑ i : Fin m, (u.1 ⟨i.1, by omega⟩ * v.2 ⟨i.1, by omega⟩ -
    u.2 ⟨i.1, by omega⟩ * v.1 ⟨i.1, by omega⟩)

theorem heisenbergOddPairing_def {K : Type*} [CommRing K] {m k₀ k₁ : ℕ}
    (u v : HeisenbergOddCarrier K m k₀ k₁) :
    heisenbergOddPairing u v =
      ∑ i : Fin m, (u.1 ⟨i.1, by omega⟩ * v.2 ⟨i.1, by omega⟩ -
        u.2 ⟨i.1, by omega⟩ * v.1 ⟨i.1, by omega⟩) := rfl

private lemma heisenbergOddPairing_skew {K : Type*} [CommRing K] {m k₀ k₁ : ℕ}
    (u v : HeisenbergOddCarrier K m k₀ k₁) :
    heisenbergOddPairing u v = -heisenbergOddPairing v u := by
  simp only [heisenbergOddPairing_def, ← Finset.sum_neg_distrib]; congr 1; ext i; ring

private lemma heisenbergOddPairing_same_parity {K : Type*} [CommRing K] {m k₀ k₁ : ℕ}
    {u v : HeisenbergOddCarrier K m k₀ k₁} (h : (u.2 = 0 ∧ v.2 = 0) ∨ (u.1 = 0 ∧ v.1 = 0)) :
    heisenbergOddPairing u v = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [heisenbergOddPairing_def, h1, h2]

private lemma heisenbergOddPairing_z_left {K : Type*} [CommRing K] {m k₀ k₁ : ℕ}
    (c : K) (w : HeisenbergOddCarrier K m k₀ k₁) :
    heisenbergOddPairing ((0, c • Pi.single (ezOdd m k₁) 1) :
      HeisenbergOddCarrier K m k₀ k₁) w = 0 := by
  simp only [heisenbergOddPairing_def, ezOdd, Pi.zero_apply, zero_mul, Pi.smul_apply,
    Pi.single_apply, Fin.mk.injEq, smul_eq_mul, zero_sub]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have him : i.1 ≠ m := by omega
  simp [him]

private lemma heisenbergOddPairing_z_right {K : Type*} [CommRing K] {m k₀ k₁ : ℕ}
    (w : HeisenbergOddCarrier K m k₀ k₁) (c : K) :
    heisenbergOddPairing w ((0, c • Pi.single (ezOdd m k₁) 1) :
      HeisenbergOddCarrier K m k₀ k₁) = 0 := by
  rw [heisenbergOddPairing_skew, heisenbergOddPairing_z_left, neg_zero]

/-- The canonical odd-center Heisenberg Lie superalgebra `H_o(m, k₀, k₁)`. -/
instance heisenbergOddLieSuperalgebra (K : Type*) [CommRing K] (m k₀ k₁ : ℕ) :
    LieSuperalgebra K (heisenbergOddGrading K m k₀ k₁) where
  bracket :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            (0, heisenbergOddPairing u v • Pi.single (⟨m, by omega⟩ : Fin (m + 1 + k₁)) 1)
          map_add' := fun v₁ v₂ ↦ by
            have hp : heisenbergOddPairing u (v₁ + v₂) =
                heisenbergOddPairing u v₁ + heisenbergOddPairing u v₂ := by
              simp only [heisenbergOddPairing_def, Prod.fst_add, Prod.snd_add, Pi.add_apply,
                mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
            rw [hp, add_smul, Prod.mk_add_mk, add_zero]
          map_smul' := fun r v ↦ by
            have hp : heisenbergOddPairing u (r • v) = r * heisenbergOddPairing u v := by
              simp only [heisenbergOddPairing_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
                smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring
            rw [hp, mul_smul, RingHom.id_apply, Prod.smul_mk, smul_zero] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        have hp : heisenbergOddPairing (u₁ + u₂) v =
            heisenbergOddPairing u₁ v + heisenbergOddPairing u₂ v := by
          simp only [heisenbergOddPairing_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
            Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hp, add_smul,
          Prod.mk_add_mk, add_zero]
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        have hp : heisenbergOddPairing (r • u) v = r * heisenbergOddPairing u v := by
          simp only [heisenbergOddPairing_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hp, mul_smul,
          RingHom.id_apply, Prod.smul_mk, smul_zero] }
  bracket_mem_grading {i j u v} hu hv := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [heisenbergOddGrading_def, mem_prodGrading_zero_iff] at hu hv
      rw [add_zero, heisenbergOddGrading_def, mem_prodGrading_zero_iff]
      simp only [LinearMap.coe_mk, AddHom.coe_mk,
        heisenbergOddPairing_same_parity (Or.inl ⟨hu, hv⟩), zero_smul]
    · rw [zero_add, heisenbergOddGrading_def, mem_prodGrading_one_iff]; rfl
    · rw [add_zero, heisenbergOddGrading_def, mem_prodGrading_one_iff]; rfl
    · rw [heisenbergOddGrading_def, mem_prodGrading_one_iff] at hu hv
      rw [show (1 : ZMod 2) + 1 = 0 by decide, heisenbergOddGrading_def, mem_prodGrading_zero_iff]
      simp only [LinearMap.coe_mk, AddHom.coe_mk,
        heisenbergOddPairing_same_parity (Or.inr ⟨hu, hv⟩), zero_smul]
  bracket_skew {i j u v} hu hv := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_zero_left, one_smul,
        heisenbergOddPairing_skew u v, neg_smul, Prod.neg_mk, neg_zero]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_zero_left, one_smul,
        heisenbergOddPairing_skew u v, neg_smul, Prod.neg_mk, neg_zero]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_zero_right, one_smul,
        heisenbergOddPairing_skew u v, neg_smul, Prod.neg_mk, neg_zero]
    · rw [heisenbergOddGrading_def, mem_prodGrading_one_iff] at hu hv
      simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_one_one, Units.neg_smul, one_smul,
        neg_neg, heisenbergOddPairing_same_parity (Or.inr ⟨hu, hv⟩),
        heisenbergOddPairing_same_parity (Or.inr ⟨hv, hu⟩)]
  bracket_jacobi _ _ z _ _ _ _ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, heisenbergOddPairing_z_right,
      heisenbergOddPairing_z_left, zero_smul, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]

@[simp] theorem heisenbergOddLieSuperalgebra_bracket_apply (K : Type*) [CommRing K]
    (m k₀ k₁ : ℕ) (u v : HeisenbergOddCarrier K m k₀ k₁) :
    bracket (heisenbergOddGrading K m k₀ k₁) u v =
      (0, heisenbergOddPairing u v • Pi.single (⟨m, by omega⟩ : Fin (m + 1 + k₁)) 1) := rfl

/-- Every odd-center Heisenberg Lie superalgebra `H_o(m, k₀, k₁)` is nilpotent of class at
most `2`. -/
theorem isNilpotent_heisenbergOdd (K : Type*) [CommRing K] (m k₀ k₁ : ℕ) :
    IsNilpotent (heisenbergOddGrading K m k₀ k₁) := by
  refine ⟨2, eq_bot_iff.mpr ?_⟩
  rw [lowerCentralSeries_succ, lowerCentralSeries_one_eq_derivedSubmodule, bracketSubmodule_le_iff]
  intro x _ z hz; rw [Submodule.mem_bot]
  let ez : HeisenbergOddCarrier K m k₀ k₁ := (0, Pi.single (ezOdd m k₁) 1)
  have hle : derivedSubmodule (heisenbergOddGrading K m k₀ k₁) ≤
      Submodule.span K ({ez} : Set _) :=
    (derivedSubmodule_le_iff _).mpr fun u v ↦ Submodule.mem_span_singleton.mpr
      ⟨heisenbergOddPairing u v, by simp [heisenbergOddLieSuperalgebra_bracket_apply, ez, ezOdd]⟩
  rcases Submodule.mem_span_singleton.mp (hle hz) with ⟨c, rfl⟩
  have hzr : heisenbergOddPairing x ez = 0 := by
    simpa only [ez, one_smul] using heisenbergOddPairing_z_right x (1 : K)
  rw [map_smul, heisenbergOddLieSuperalgebra_bracket_apply, hzr]; simp

/-- When `m ≥ 1`, `H_o(m, k₀, k₁)` has superbreadth `(0, 1)`. -/
theorem hasSuperbreadth_heisenbergOdd (K : Type*) [Field K] (m k₀ k₁ : ℕ) (hm : 1 ≤ m) :
    HasSuperbreadth (heisenbergOddGrading K m k₀ k₁) 0 1 := by
  rw [hasSuperbreadth_zero_one_iff]
  let ez : HeisenbergOddCarrier K m k₀ k₁ := (0, Pi.single (ezOdd m k₁) 1)
  have hez_ne : ez ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_arg Prod.snd h0) (ezOdd m k₁); simp [ez] at this
  have hder : derivedSubmodule (heisenbergOddGrading K m k₀ k₁) =
      Submodule.span K ({ez} : Set _) := by
    refine le_antisymm ((derivedSubmodule_le_iff _).mpr fun u v ↦
      Submodule.mem_span_singleton.mpr ⟨heisenbergOddPairing u v,
        by simp [heisenbergOddLieSuperalgebra_bracket_apply, ez, ezOdd]⟩)
      ((Submodule.span_le (s := ({ez} : Set _))).mpr (Set.singleton_subset_iff.mpr ?_))
    let x : HeisenbergOddCarrier K m k₀ k₁ := (Pi.single ⟨0, by omega⟩ 1, 0)
    let y : HeisenbergOddCarrier K m k₀ k₁ := (0, Pi.single ⟨0, by omega⟩ 1)
    have hxy : bracket (heisenbergOddGrading K m k₀ k₁) x y = ez := by
      ext <;> simp only [heisenbergOddLieSuperalgebra_bracket_apply, heisenbergOddPairing_def,
        x, y, Pi.single_apply, Fin.mk.injEq, Pi.zero_apply, zero_mul, sub_zero, ez, ezOdd]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [Pi.single_apply]
      · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hxy ▸ bracket_mem_derivedSubmodule _ x y
  have hez1 : ez ∈ heisenbergOddGrading K m k₀ k₁ 1 := by
    rw [heisenbergOddGrading_def, mem_prodGrading_one_iff]
  have hinf0 : derivedSubmodule (heisenbergOddGrading K m k₀ k₁) ⊓
      heisenbergOddGrading K m k₀ k₁ 0 = ⊥ := by
    rw [hder]
    refine eq_bot_iff.mpr fun x ⟨hx_sp, hx0⟩ ↦ ?_
    have hx1 : x ∈ heisenbergOddGrading K m k₀ k₁ 1 :=
      ((Submodule.span_le (s := ({ez} : Set _))).mpr (Set.singleton_subset_iff.mpr hez1)) hx_sp
    have h01 : x ∈ heisenbergOddGrading K m k₀ k₁ 0 ⊓
        heisenbergOddGrading K m k₀ k₁ 1 := ⟨hx0, hx1⟩
    rwa [Superalgebra.inf_eq_bot] at h01
  have hinf1 : derivedSubmodule (heisenbergOddGrading K m k₀ k₁) ⊓
      heisenbergOddGrading K m k₀ k₁ 1 = Submodule.span K ({ez} : Set _) := by
    rw [hder]
    exact inf_of_le_left ((Submodule.span_le (s := ({ez} : Set _))).mpr
      (Set.singleton_subset_iff.mpr hez1))
  ext
  · rw [superdim_fst, hinf0, finrank_bot]
  · rw [superdim_snd, hinf1]; exact finrank_span_singleton hez_ne

end HeisenbergModels

/-! ### Bilinear-form normal forms and Theorem 2.3 -/

section ClassificationHelpers

private lemma finLinearEquivOfFinite {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] :
    ∃ k : ℕ, Nonempty (V ≃ₗ[K] (Fin k → K)) := by
  let b := Module.Basis.ofVectorSpace K V
  have : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  let eι := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex K V)
  exact ⟨Fintype.card (Module.Basis.ofVectorSpaceIndex K V), ⟨(b.reindex eι).equivFun⟩⟩

private lemma finLinearEquivPointed {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {z₀ : V} (hz₀ : z₀ ≠ 0) :
    ∃ (k₀ : ℕ) (e : V ≃ₗ[K] (Fin (1 + k₀) → K)), e z₀ = Pi.single ⟨0, by omega⟩ 1 := by
  classical
  have hs : LinearIndepOn K id ({z₀} : Set V) :=
    (linearIndepOn_singleton_iff (R := K) (v := id) (i := z₀)).mpr hz₀
  let b := Module.Basis.extend hs
  let ι := hs.extend (Set.subset_univ ({z₀} : Set V))
  have : Fintype ι := Fintype.ofFinite ι
  let i₀ : ι := ⟨z₀, hs.subset_extend _ (Set.mem_singleton z₀)⟩
  let κ := {x : ι // x ≠ i₀}
  let k₀ := Fintype.card κ
  let eκ : κ ≃ Fin k₀ := Fintype.equivFin κ
  let eOpt : Option κ ≃ ι :=
    { toFun := fun o ↦ match o with | none => i₀ | some a => a.1
      invFun := fun x ↦ if hx : x = i₀ then none else some ⟨x, hx⟩
      left_inv := fun o ↦ by cases o with | none => simp | some a => simp [a.2]
      right_inv := fun x ↦ by by_cases hx : x = i₀ <;> simp [hx] }
  let eFin : Option κ ≃ Fin (1 + k₀) :=
    { toFun := fun o ↦ match o with | none => ⟨0, by omega⟩ | some a => ⟨(eκ a).1 + 1, by omega⟩
      invFun := fun j ↦ if hj : j.1 = 0 then none else some (eκ.symm ⟨j.1 - 1, by omega⟩)
      left_inv := fun o ↦ by cases o with | none => rfl | some a => simp
      right_inv := fun j ↦ by
        by_cases hj : j.1 = 0
        · simp [hj, Fin.ext_iff]
        · simp [hj, Fin.ext_iff]; omega }
  let eι : ι ≃ Fin (1 + k₀) := eOpt.symm.trans eFin
  have hi₀ : eι i₀ = ⟨0, by omega⟩ := by simp [eι, eOpt, eFin]
  let e : V ≃ₗ[K] (Fin (1 + k₀) → K) := (b.reindex eι).equivFun
  refine ⟨k₀, e, ?_⟩
  have hbi₀ : (b.reindex eι) ⟨0, by omega⟩ = z₀ := by
    rw [← hi₀, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Module.Basis.extend_apply_self hs i₀
  rw [← hbi₀]; exact funext fun j ↦ by
    rw [(b.reindex eι).equivFun_self ⟨0, by omega⟩ j]; simp [Pi.single_apply, eq_comm]

private def splitComplLine {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] K) (x₀ : V) (hx₀ : f x₀ = 1) : V ≃ₗ[K] (K × LinearMap.ker f) :=
  LinearEquiv.ofLinearMap
    { toFun := fun v ↦ (f v, ⟨v - f v • x₀, by simp [LinearMap.mem_ker, hx₀]⟩)
      map_add' := fun u v ↦ by ext <;> simp [add_smul]; abel
      map_smul' := fun r v ↦ by ext <;> simp [smul_sub, smul_smul] }
    { toFun := fun t ↦ t.1 • x₀ + t.2.1
      map_add' := fun t₁ t₂ ↦ by simp [add_smul]; abel
      map_smul' := fun r t ↦ by simp [smul_add, smul_smul] }
    (LinearMap.ext fun ⟨α, w⟩ ↦ by
      have hw : f w.1 = 0 := w.2
      ext <;> simp [hx₀, hw])
    (LinearMap.ext fun v ↦ by simp)

private def packSuccEquiv {K : Type*} [CommRing K] (d : ℕ) :
    (K × (Fin d → K)) ≃ₗ[K] (Fin (d + 1) → K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun t j ↦ if hj : j.1 = 0 then t.1 else t.2 ⟨j.1 - 1, by omega⟩
      map_add' := fun t₁ t₂ ↦ funext fun j ↦ by dsimp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun r t ↦ funext fun j ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
    { toFun := fun f ↦ (f ⟨0, by omega⟩, fun idx ↦ f ⟨idx.1 + 1, by omega⟩)
      map_add' := fun f g ↦ by ext <;> rfl
      map_smul' := fun r f ↦ by ext <;> rfl }
    (LinearMap.ext fun f ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      split_ifs with hj
      · congr 1; exact Fin.ext hj.symm
      · congr 1; ext; dsimp; omega)
    (LinearMap.ext fun ⟨α, g⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      ext <;> dsimp only
      · rfl
      · simp)

private lemma alternatingNormalFormAux {K : Type*} [Field K] :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V],
      Module.finrank K V = d →
      ∀ (B : V →ₗ[K] V →ₗ[K] K), (∀ v : V, B v v = 0) →
      ∀ {z₀ : V}, z₀ ≠ 0 → (∀ v : V, B z₀ v = 0) →
      ∃ (m k₀ : ℕ) (e : V ≃ₗ[K] (Fin (2 * m + 1 + k₀) → K)),
        e z₀ = Pi.single ⟨2 * m, by omega⟩ 1 ∧
        ∀ u v : V, B u v = ∑ i : Fin m,
          ((e u) ⟨i.1, by omega⟩ * (e v) ⟨i.1 + m, by omega⟩ -
            (e u) ⟨i.1 + m, by omega⟩ * (e v) ⟨i.1, by omega⟩) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd B halt z₀ hz₀ hz₀_ker
    have hskew : ∀ u v : V, B u v = -B v u := fun u v ↦ by
      have h0 := halt (u + v)
      simp only [map_add, LinearMap.add_apply, halt u, halt v, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    by_cases hB0 : ∀ u v : V, B u v = 0
    · rcases finLinearEquivPointed (K := K) (V := V) hz₀ with ⟨k₀, e, hez⟩
      exact ⟨0, k₀, e, hez, fun u v ↦ by simp [hB0 u v]⟩
    · push Not at hB0
      rcases hB0 with ⟨a, b, hab⟩
      let b' : V := (B a b)⁻¹ • b
      have hab' : B a b' = 1 := by simp [b', map_smul, inv_mul_cancel₀ hab]
      have hb'a : B b' a = -1 := by rw [hskew, hab']
      let f₁ : V →ₗ[K] K := -B b'
      have hf₁a : f₁ a = 1 := by simp [f₁, hb'a]
      let e₁ := splitComplLine f₁ a hf₁a
      let f₂ : LinearMap.ker f₁ →ₗ[K] K := (B a).comp (LinearMap.ker f₁).subtype
      have hb'W₁ : b' ∈ LinearMap.ker f₁ := by simp [f₁, LinearMap.mem_ker, halt b']
      have hf₂b' : f₂ ⟨b', hb'W₁⟩ = 1 := hab'
      let e₂ := splitComplLine f₂ ⟨b', hb'W₁⟩ hf₂b'
      let W := LinearMap.ker f₂
      let decomp : V ≃ₗ[K] (K × K × W) := e₁.trans ((LinearEquiv.refl K K).prodCongr e₂)
      have hdim_eq : Module.finrank K V = 2 + Module.finrank K W := by
        rw [decomp.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega
      have hz₀W₁ : z₀ ∈ LinearMap.ker f₁ := by
        rw [LinearMap.mem_ker]
        simp only [f₁, LinearMap.neg_apply, hskew b' z₀, hz₀_ker b', neg_zero]
      have hz₀W : ⟨z₀, hz₀W₁⟩ ∈ W := by
        rw [LinearMap.mem_ker]
        simp only [f₂, LinearMap.comp_apply, Submodule.coe_subtype, hskew a z₀, hz₀_ker a, neg_zero]
      let BW : W →ₗ[K] W →ₗ[K] K :=
        { toFun := fun w₁ ↦ (B w₁.1.1).comp ((LinearMap.ker f₁).subtype.comp W.subtype)
          map_add' := fun w₁ w₂ ↦ LinearMap.ext fun w₃ ↦ by simp
          map_smul' := fun r w₁ ↦ LinearMap.ext fun w₃ ↦ by simp }
      rcases ih (Module.finrank K W) (by omega) rfl BW (fun w ↦ halt w.1.1)
        (z₀ := ⟨⟨z₀, hz₀W₁⟩, hz₀W⟩) (fun h0 ↦ hz₀ (congr_arg (fun x : W ↦ x.1.1) h0))
        (fun w ↦ hz₀_ker w.1.1) with ⟨m', k₀, eW, heWz, heWB⟩
      let fwd : ℕ → ℕ := fun x ↦
        if x = 0 then 0 else if x = 1 then m' + 1 else if x < m' + 2 then x - 1 else x
      let bwd : ℕ → ℕ := fun y ↦
        if y = 0 then 0 else if y < m' + 1 then y + 1 else if y = m' + 1 then 1 else y
      let eIdx : Fin (2 * m' + 1 + k₀ + 1 + 1) ≃ Fin (2 * (m' + 1) + 1 + k₀) :=
        { toFun := fun j ↦ ⟨fwd j.1, by have hj := j.2; dsimp only [fwd]; split_ifs <;> omega⟩
          invFun := fun k ↦ ⟨bwd k.1, by have hk := k.2; dsimp only [bwd]; split_ifs <;> omega⟩
          left_inv := fun j ↦ Fin.ext (by
            dsimp only [fwd, bwd]
            by_cases hx0 : j.1 = 0
            · simp [hx0]
            by_cases hx1 : j.1 = 1
            · simp [hx1]
            by_cases hx2 : j.1 < m' + 2
            · simp [hx0, hx1, hx2]; split_ifs <;> omega
            · simp [hx0, hx1, hx2]; split_ifs <;> omega)
          right_inv := fun k ↦ Fin.ext (by
            dsimp only [fwd, bwd]
            by_cases hy0 : k.1 = 0
            · simp [hy0]
            by_cases hy1 : k.1 < m' + 1
            · simp [hy0, hy1]
            by_cases hy2 : k.1 = m' + 1
            · simp [hy2]
            · simp [hy0, hy1, hy2]; split_ifs <;> omega) }
      let e : V ≃ₗ[K] (Fin (2 * (m' + 1) + 1 + k₀) → K) :=
        (decomp.trans ((LinearEquiv.refl K K).prodCongr
          (((LinearEquiv.refl K K).prodCongr eW).trans
            (packSuccEquiv (K := K) (2 * m' + 1 + k₀))))).trans
          ((packSuccEquiv (K := K) (2 * m' + 1 + k₀ + 1)).trans
            (LinearEquiv.piCongrLeft' K (fun _ ↦ K) eIdx))
      refine ⟨m' + 1, k₀, e, ?_, ?_⟩
      · funext k
        have hdecomp_z : decomp z₀ = (0, 0, ⟨⟨z₀, hz₀W₁⟩, hz₀W⟩) := by
          ext <;> simp [decomp, e₁, e₂, splitComplLine, f₁, f₂, hskew a z₀, hskew b' z₀, hz₀_ker]
        have hk : k.1 < 2 * (m' + 1) + 1 + k₀ := k.2
        simp only [e, LinearEquiv.trans_apply, LinearEquiv.piCongrLeft'_apply,
          LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, hdecomp_z, heWz]
        dsimp only [eIdx, packSuccEquiv, LinearEquiv.ofLinearMap,
          Equiv.coe_fn_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, fwd, bwd]
        simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | omega
      · intro u v
        have hu := decomp.symm_apply_apply u
        have hv := decomp.symm_apply_apply v
        set t₁ := decomp u; set t₂ := decomp v
        have hw1a : B t₁.2.2.1.1 a = 0 := by
          have : B a t₁.2.2.1.1 = 0 := t₁.2.2.2; rw [hskew, this, neg_zero]
        have hw1b : B t₁.2.2.1.1 b' = 0 := by
          have : -B b' t₁.2.2.1.1 = 0 := t₁.2.2.1.2
          rw [hskew, neg_neg] at this; exact this
        have hawt2 : B a t₂.2.2.1.1 = 0 := t₂.2.2.2
        have hbwt2 : B b' t₂.2.2.1.1 = 0 := by
          have : -B b' t₂.2.2.1.1 = 0 := t₂.2.2.1.2; exact neg_eq_zero.mp this
        have hBuv : B u v = t₁.1 * t₂.2.1 - t₁.2.1 * t₂.1 + BW t₁.2.2 t₂.2.2 := by
          conv_lhs => rw [← hu, ← hv]
          simp [decomp, e₁, e₂, splitComplLine, BW, map_add, map_smul, halt a, halt b', hab', hb'a,
            hw1a, hw1b, hawt2, hbwt2]; ring
        rw [hBuv, heWB t₁.2.2 t₂.2.2, Fin.sum_univ_succ]
        have he0u : (e u) ⟨0, by omega⟩ = t₁.1 := by
          simp [e, t₁, LinearEquiv.piCongrLeft'_apply, packSuccEquiv, eIdx, bwd]
        have hemu : (e u) ⟨m' + 1, by omega⟩ = t₁.2.1 := by
          simp [e, t₁, LinearEquiv.piCongrLeft'_apply, packSuccEquiv, eIdx, bwd]
        have he0v : (e v) ⟨0, by omega⟩ = t₂.1 := by
          simp [e, t₂, LinearEquiv.piCongrLeft'_apply, packSuccEquiv, eIdx, bwd]
        have hemv : (e v) ⟨m' + 1, by omega⟩ = t₂.2.1 := by
          simp [e, t₂, LinearEquiv.piCongrLeft'_apply, packSuccEquiv, eIdx, bwd]
        simp only [Fin.val_zero, zero_add, Fin.val_succ]
        rw [he0u, hemu, he0v, hemv]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := i.2
        have eu1 : (e u) ⟨i.1 + 1, by omega⟩ = (eW t₁.2.2) ⟨i.1, by omega⟩ := by
          simp [e, t₁, LinearEquiv.piCongrLeft'_apply, packSuccEquiv, eIdx, bwd]
        have ev1 : (e v) ⟨i.1 + 1, by omega⟩ = (eW t₂.2.2) ⟨i.1, by omega⟩ := by
          simp [e, t₂, LinearEquiv.piCongrLeft'_apply, packSuccEquiv, eIdx, bwd]
        have eu2 : (e u) ⟨i.1 + 1 + (m' + 1), by omega⟩ = (eW t₁.2.2) ⟨i.1 + m', by omega⟩ := by
          simp only [e, LinearEquiv.trans_apply, LinearEquiv.piCongrLeft'_apply,
            LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
          dsimp only [eIdx, packSuccEquiv, LinearEquiv.ofLinearMap,
            Equiv.coe_fn_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, bwd]
          simp only [ite_eq_right (by omega : ¬(i.1 + 1 + (m' + 1) = 0)),
            ite_eq_right (by omega : ¬(i.1 + 1 + (m' + 1) < m' + 1)),
            ite_eq_right (by omega : ¬(i.1 + 1 + (m' + 1) = m' + 1))]
          split_ifs <;> first
            | contradiction | omega | exact congrArg (eW t₁.2.2) (Fin.ext (by simp only; omega))
        have ev2 : (e v) ⟨i.1 + 1 + (m' + 1), by omega⟩ = (eW t₂.2.2) ⟨i.1 + m', by omega⟩ := by
          simp only [e, LinearEquiv.trans_apply, LinearEquiv.piCongrLeft'_apply,
            LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
          dsimp only [eIdx, packSuccEquiv, LinearEquiv.ofLinearMap,
            Equiv.coe_fn_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, bwd]
          simp only [ite_eq_right (by omega : ¬(i.1 + 1 + (m' + 1) = 0)),
            ite_eq_right (by omega : ¬(i.1 + 1 + (m' + 1) < m' + 1)),
            ite_eq_right (by omega : ¬(i.1 + 1 + (m' + 1) = m' + 1))]
          split_ifs <;> first
            | contradiction | omega | exact congrArg (eW t₂.2.2) (Fin.ext (by simp only; omega))
        rw [eu1, ev1, eu2, ev2]

private lemma symmetricNormalFormAux {K : Type*} [Field K] [NeZero (2 : K)]
    (hsq : ∀ a : K, ∃ b : K, b ^ 2 = a) :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V],
      Module.finrank K V = d →
      ∀ (S : V →ₗ[K] V →ₗ[K] K), (∀ u v : V, S u v = S v u) →
      ∃ (n k₁ : ℕ) (e : V ≃ₗ[K] (Fin (n + k₁) → K)),
        ∀ u v : V, S u v = ∑ j : Fin n, (e u) ⟨j.1, by omega⟩ * (e v) ⟨j.1, by omega⟩ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd S hsymm
    by_cases hS0 : ∀ u v : V, S u v = 0
    · rcases finLinearEquivOfFinite (K := K) (V := V) with ⟨k₁, ⟨e⟩⟩
      exact ⟨0, k₁, e.trans (LinearEquiv.piCongrLeft' K (fun _ ↦ K) (finCongr (zero_add k₁).symm)),
        fun u v ↦ by simp [hS0 u v]⟩
    · have hex_diag : ∃ u₀ : V, S u₀ u₀ ≠ 0 := by
        by_contra hdiag; push Not at hdiag
        apply hS0; intro u v
        have hpol := hdiag (u + v)
        simp only [map_add, LinearMap.add_apply, hdiag u, hdiag v, zero_add, add_zero,
          hsymm v u] at hpol
        have h2 : (2 : K) * S u v = 0 := by rw [two_mul]; exact hpol
        exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
      rcases hex_diag with ⟨u₀, hu₀⟩
      rcases hsq (S u₀ u₀)⁻¹ with ⟨c, hc⟩
      let y₀ : V := c • u₀
      have hy₀ : S y₀ y₀ = 1 := by
        simp only [y₀, map_smul, LinearMap.smul_apply, smul_eq_mul]
        calc c * (c * S u₀ u₀) = c ^ 2 * S u₀ u₀ := by ring
          _ = (S u₀ u₀)⁻¹ * S u₀ u₀ := by rw [hc]
          _ = 1 := inv_mul_cancel₀ hu₀
      let decomp := splitComplLine (S y₀) y₀ hy₀
      let W := LinearMap.ker (S y₀)
      have hdim_eq : Module.finrank K V = 1 + Module.finrank K W := by
        rw [decomp.finrank_eq, Module.finrank_prod, Module.finrank_self]
      let SW : W →ₗ[K] W →ₗ[K] K :=
        { toFun := fun w₁ ↦ (S w₁.1).comp W.subtype
          map_add' := fun w₁ w₂ ↦ LinearMap.ext fun w₃ ↦ by simp
          map_smul' := fun r w₁ ↦ LinearMap.ext fun w₃ ↦ by simp }
      rcases ih (Module.finrank K W) (by omega) rfl SW (fun w₁ w₂ ↦ hsymm w₁.1 w₂.1) with
        ⟨n', k₁, eW, heWS⟩
      let e : V ≃ₗ[K] (Fin ((n' + 1) + k₁) → K) :=
        (decomp.trans (((LinearEquiv.refl K K).prodCongr eW).trans
          (packSuccEquiv (K := K) (n' + k₁)))).trans
          (LinearEquiv.piCongrLeft' K (fun _ ↦ K)
            (finCongr (by omega : n' + k₁ + 1 = (n' + 1) + k₁)))
      refine ⟨n' + 1, k₁, e, fun u v ↦ ?_⟩
      have hu := decomp.symm_apply_apply u
      have hv := decomp.symm_apply_apply v
      set t₁ := decomp u; set t₂ := decomp v
      have hw1 : S t₁.2.1 y₀ = 0 := by rw [hsymm]; exact t₁.2.2
      have hw2 : S t₂.2.1 y₀ = 0 := by rw [hsymm]; exact t₂.2.2
      have hSuv : S u v = t₁.1 * t₂.1 + SW t₁.2 t₂.2 := by
        conv_lhs => rw [← hu, ← hv]
        simp [decomp, splitComplLine, SW, map_add, map_smul, hy₀, hw1]; ring
      rw [hSuv, heWS t₁.2 t₂.2, Fin.sum_univ_succ]
      simp [e, t₁, t₂, packSuccEquiv]

private lemma bilinearPairingNormalFormAux {K : Type*} [Field K] :
    ∀ (d : ℕ) {V₀ V₁ : Type*} [AddCommGroup V₀] [Module K V₀] [Module.Finite K V₀]
      [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁],
      Module.finrank K V₀ = d →
      ∀ (β : V₀ →ₗ[K] V₁ →ₗ[K] K) {z₁ : V₁}, z₁ ≠ 0 → (∀ x : V₀, β x z₁ = 0) →
      ∃ (m k₀ k₁ : ℕ) (e₀ : V₀ ≃ₗ[K] (Fin (m + k₀) → K))
        (e₁ : V₁ ≃ₗ[K] (Fin (m + 1 + k₁) → K)),
        e₁ z₁ = Pi.single ⟨m, by omega⟩ 1 ∧
        ∀ x y : V₀ × V₁, β x.1 y.2 - β y.1 x.2 =
          ∑ i : Fin m, ((e₀ x.1) ⟨i.1, by omega⟩ * (e₁ y.2) ⟨i.1, by omega⟩ -
            (e₁ x.2) ⟨i.1, by omega⟩ * (e₀ y.1) ⟨i.1, by omega⟩) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V₀ V₁ _ _ _ _ _ _ hd β z₁ hz₁ hz₁_ker
    by_cases hβ0 : ∀ x y, β x y = 0
    · rcases finLinearEquivOfFinite (K := K) (V := V₀) with ⟨k₀, ⟨e₀⟩⟩
      rcases finLinearEquivPointed (K := K) (V := V₁) hz₁ with ⟨k₁, e₁, hez⟩
      exact ⟨0, k₀, k₁,
        e₀.trans (LinearEquiv.piCongrLeft' K (fun _ ↦ K) (finCongr (zero_add k₀).symm)),
        e₁, hez, fun x y ↦ by simp [hβ0]⟩
    · push Not at hβ0
      rcases hβ0 with ⟨x₀, y₀, hxy₀⟩
      let y₀' : V₁ := (β x₀ y₀)⁻¹ • y₀
      have hxy₀' : β x₀ y₀' = 1 := by simp [y₀', map_smul, inv_mul_cancel₀ hxy₀]
      let f₀ : V₀ →ₗ[K] K := β.flip y₀'
      have hf₀x₀ : f₀ x₀ = 1 := hxy₀'
      let decomp₀ := splitComplLine f₀ x₀ hf₀x₀
      let decomp₁ := splitComplLine (β x₀) y₀' hxy₀'
      let W₀ := LinearMap.ker f₀
      let W₁ := LinearMap.ker (β x₀)
      have hz₁W : z₁ ∈ W₁ := hz₁_ker x₀
      have hdim_eq : Module.finrank K V₀ = 1 + Module.finrank K W₀ := by
        rw [decomp₀.finrank_eq, Module.finrank_prod, Module.finrank_self]
      let βW : W₀ →ₗ[K] W₁ →ₗ[K] K :=
        { toFun := fun w₀ ↦ (β w₀.1).comp W₁.subtype
          map_add' := fun w₁ w₂ ↦ LinearMap.ext fun w₃ ↦ by simp
          map_smul' := fun r w₁ ↦ LinearMap.ext fun w₃ ↦ by simp }
      rcases ih (Module.finrank K W₀) (by omega) rfl βW (z₁ := ⟨z₁, hz₁W⟩)
        (fun h0 ↦ hz₁ (congr_arg Subtype.val h0)) (fun w₀ ↦ hz₁_ker w₀.1) with
        ⟨m', k₀, k₁, eW₀, eW₁, heWz, heWβ⟩
      let e₀ : V₀ ≃ₗ[K] (Fin ((m' + 1) + k₀) → K) :=
        (decomp₀.trans (((LinearEquiv.refl K K).prodCongr eW₀).trans
          (packSuccEquiv (K := K) (m' + k₀)))).trans
          (LinearEquiv.piCongrLeft' K (fun _ ↦ K)
            (finCongr (by omega : m' + k₀ + 1 = (m' + 1) + k₀)))
      let e₁ : V₁ ≃ₗ[K] (Fin ((m' + 1) + 1 + k₁) → K) :=
        (decomp₁.trans (((LinearEquiv.refl K K).prodCongr eW₁).trans
          (packSuccEquiv (K := K) (m' + 1 + k₁)))).trans
          (LinearEquiv.piCongrLeft' K (fun _ ↦ K)
            (finCongr (by omega : m' + 1 + k₁ + 1 = (m' + 1) + 1 + k₁)))
      refine ⟨m' + 1, k₀, k₁, e₀, e₁, ?_, ?_⟩
      · funext j
        have hdecomp_z : decomp₁ z₁ = (0, ⟨z₁, hz₁W⟩) := by
          ext <;> simp [decomp₁, splitComplLine, hz₁_ker]
        simp only [e₁, LinearEquiv.trans_apply, LinearEquiv.piCongrLeft'_apply,
          LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, hdecomp_z, heWz]
        generalize hj'def :
          (finCongr (by omega : m' + 1 + k₁ + 1 = (m' + 1) + 1 + k₁)).symm j = j'
        have hj' : j'.1 < m' + 1 + k₁ + 1 := j'.2
        have hjj' : j.1 = j'.1 := by subst hj'def; rfl
        dsimp only [packSuccEquiv, LinearEquiv.ofLinearMap,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.single_apply, Fin.ext_iff, hjj']
        split_ifs <;> first | rfl | omega
      · intro x y
        have hx0 := decomp₀.symm_apply_apply x.1
        have hx1 := decomp₁.symm_apply_apply x.2
        have hy0 := decomp₀.symm_apply_apply y.1
        have hy1 := decomp₁.symm_apply_apply y.2
        set s₁ := decomp₀ x.1; set t₁ := decomp₁ x.2
        set s₂ := decomp₀ y.1; set t₂ := decomp₁ y.2
        have hw10 : β s₁.2.1 y₀' = 0 := s₁.2.2
        have hw21 : β x₀ t₂.2.1 = 0 := t₂.2.2
        have hw20 : β s₂.2.1 y₀' = 0 := s₂.2.2
        have hw11 : β x₀ t₁.2.1 = 0 := t₁.2.2
        have hβ1 : β x.1 y.2 = s₁.1 * t₂.1 + βW s₁.2 t₂.2 := by
          conv_lhs => rw [← hx0, ← hy1]
          simp [decomp₀, decomp₁, splitComplLine, βW, map_add, map_smul, hxy₀', hw10, hw21]; ring
        have hβ2 : β y.1 x.2 = s₂.1 * t₁.1 + βW s₂.2 t₁.2 := by
          conv_lhs => rw [← hy0, ← hx1]
          simp [decomp₀, decomp₁, splitComplLine, βW, map_add, map_smul, hxy₀', hw20, hw11]; ring
        rw [hβ1, hβ2,
          show s₁.1 * t₂.1 + βW s₁.2 t₂.2 - (s₂.1 * t₁.1 + βW s₂.2 t₁.2) =
            (s₁.1 * t₂.1 - t₁.1 * s₂.1) + (βW s₁.2 t₂.2 - βW s₂.2 t₁.2) by ring,
          heWβ (s₁.2, t₁.2) (s₂.2, t₂.2), Fin.sum_univ_succ]
        simp [e₀, e₁, s₁, t₁, s₂, t₂, packSuccEquiv]

end ClassificationHelpers

/-! ### Theorem 2.4: Classification of nilpotent Lie superalgebras of total breadth `1` -/

section Theorem2_3

private noncomputable def spanSingletonCoord {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {z : L} (hz_ne : z ≠ 0) :
    LinearMap.range (LinearMap.toSpanSingleton K L z) ≃ₗ[K] K :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton K L z) fun _ _ h ↦
    smul_left_injective K hz_ne (by simpa using h)).symm

private lemma mem_range_toSpanSingleton_of_mem_derived {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {z : L} (hder_eq : derivedSubmodule ℒ = Submodule.span K ({z} : Set L))
    {w : L} (hw : w ∈ derivedSubmodule ℒ) :
    w ∈ LinearMap.range (LinearMap.toSpanSingleton K L z) := by
  rw [hder_eq, Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩; exact ⟨c, rfl⟩

private noncomputable def bracketCoord {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {z : L} (hz_ne : z ≠ 0) (hder_eq : derivedSubmodule ℒ = Submodule.span K ({z} : Set L))
    (i j : ZMod 2) : ↥(ℒ i) →ₗ[K] ↥(ℒ j) →ₗ[K] K :=
  let coord := (spanSingletonCoord (K := K) (L := L) hz_ne).toLinearMap
  { toFun := fun u ↦
      { toFun := fun v ↦ coord ⟨bracket ℒ u.1 v.1,
          mem_range_toSpanSingleton_of_mem_derived ℒ hder_eq (bracket_mem_derivedSubmodule ℒ _ _)⟩
        map_add' := fun v₁ v₂ ↦ by rw [← map_add coord]; congr 1; exact Subtype.ext (map_add _ _ _)
        map_smul' := fun r v ↦ by
          rw [RingHom.id_apply, ← map_smul coord]; congr 1; exact Subtype.ext (map_smul _ _ _) }
    map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      rw [← map_add coord]; congr 1; exact Subtype.ext (by simp)
    map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      rw [← smul_eq_mul, ← map_smul coord]; congr 1; exact Subtype.ext (by simp) }

private lemma bracketCoord_spec {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {z : L} (hz_ne : z ≠ 0) (hder_eq : derivedSubmodule ℒ = Submodule.span K ({z} : Set L))
    {i j : ZMod 2} (u : ↥(ℒ i)) (v : ↥(ℒ j)) :
    bracketCoord ℒ hz_ne hder_eq i j u v • z = bracket ℒ u.1 v.1 :=
  congr_arg Subtype.val ((spanSingletonCoord (K := K) (L := L) hz_ne).symm_apply_apply
    ⟨bracket ℒ u.1 v.1,
      mem_range_toSpanSingleton_of_mem_derived ℒ hder_eq (bracket_mem_derivedSubmodule ℒ _ _)⟩)

private noncomputable def splitGradingEquiv {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] :
    L ≃ₗ[K] (↥(ℒ 0) × ↥(ℒ 1)) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ (⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩, ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩)
      map_add' := fun a b ↦ by ext <;> simp
      map_smul' := fun r a ↦ by ext <;> simp }
    { toFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun p q ↦ by simp; abel
      map_smul' := fun r p ↦ by simp [smul_add] }
    (LinearMap.ext fun ⟨a, b⟩ ↦ by
      ext <;> simp [proj_of_mem_same ℒ a.2, proj_of_mem_same ℒ b.2,
        proj_of_mem_ne (j := 1) ℒ a.2 (by decide), proj_of_mem_ne (j := 0) ℒ b.2 (by decide)])
    (LinearMap.ext fun x ↦ by simp [proj_zero_add_proj_one])

private lemma exists_central_generator_of_finrank_derived_eq_one {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hN : IsNilpotent ℒ) (hdim : Module.finrank K (derivedSubmodule ℒ) = 1) :
    ∃ (i : ZMod 2) (z : L) (_hz_der : z ∈ derivedSubmodule ℒ),
      z ∈ ℒ i ∧ z ≠ 0 ∧ z ∈ centerSubmodule ℒ ∧
      derivedSubmodule ℒ = Submodule.span K ({z} : Set L) := by
  have hder_pos : ⊥ < derivedSubmodule ℒ := bot_lt_iff_ne_bot.mpr fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim; omega
  rcases exists_homogeneous_mem_sdiff_bracket_le ℒ hN
    (isGradedIdeal_derivedSubmodule ℒ) hder_pos with ⟨i, z, hz_der, hzi, hz_ne, hz_Z⟩
  have hz_center : z ∈ centerSubmodule ℒ := (mem_centerSubmodule_iff ℒ).mpr fun y ↦ by
    rw [← proj_zero_add_proj_one ℒ y, map_add,
      (bracket_eq_zero_comm_of_mem ℒ hzi (proj_mem ℒ 0 y)).mpr (hz_Z _),
      (bracket_eq_zero_comm_of_mem ℒ hzi (proj_mem ℒ 1 y)).mpr (hz_Z _), add_zero]
  have hder_eq : derivedSubmodule ℒ = Submodule.span K ({z} : Set L) := by
    refine (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_le (s := ({z} : Set L))).mpr (Set.singleton_subset_iff.mpr hz_der)) ?_).symm
    rw [finrank_span_singleton hz_ne, hdim]
  exact ⟨i, z, hz_der, hzi, hz_ne, hz_center, hder_eq⟩

/-- **Theorem 2.4** (`main.tex:135-147`): Over a field `K` with `2 ≠ 0` and square roots, a
finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` has superbreadth `(r, s)` with `r + s = 1`
if and only if it is isomorphic to an even-center Heisenberg Lie superalgebra `H_e(m, n, k₀, k₁)`
(`m + n ≥ 1`) or an odd-center Heisenberg Lie superalgebra `H_o(m, k₀, k₁)` (`m ≥ 1`). -/
theorem exists_add_eq_one_hasSuperbreadth_iff_iso_heisenberg {K L : Type*} [Field K]
    [NeZero (2 : K)] (hsq : ∀ a : K, ∃ b : K, b ^ 2 = a)
    [AddCommGroup L] [Module K L] [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hN : IsNilpotent ℒ) :
    (∃ r s : ℕ, r + s = 1 ∧ HasSuperbreadth ℒ r s) ↔
      (∃ (m n k₀ k₁ : ℕ), 1 ≤ m + n ∧
        Nonempty ((ℒ ≃ₗₛ[K] heisenbergEvenGrading K m n k₀ k₁))) ∨
      (∃ (m k₀ k₁ : ℕ), 1 ≤ m ∧
        Nonempty ((ℒ ≃ₗₛ[K] heisenbergOddGrading K m k₀ k₁))) := by
  constructor
  · rintro ⟨r, s, hrs, hb⟩
    have hcases : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have hsd := (hasSuperbreadth_one_zero_iff ℒ).mp hb
      have hdim : Module.finrank K (derivedSubmodule ℒ) = 1 := by
        rw [← superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ), hsd]; rfl
      rcases exists_central_generator_of_finrank_derived_eq_one ℒ hN hdim with
        ⟨i, z, hz_der, hzi, hz_ne, hz_center, hder_eq⟩
      have hz0 : z ∈ ℒ 0 := by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · exact hzi
        · exfalso
          have hbot1 : derivedSubmodule ℒ ⊓ ℒ 1 = ⊥ :=
            (derived_inf_one_eq_bot_iff_superdim_snd_eq_zero ℒ).mpr (congr_arg Prod.snd hsd)
          have hmem : z ∈ derivedSubmodule ℒ ⊓ ℒ 1 := ⟨hz_der, hzi⟩
          rw [hbot1, Submodule.mem_bot] at hmem
          exact hz_ne hmem
      have h01 : ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 1, bracket ℒ x y = 0 :=
        (bracket_zero_one_eq_zero_of_derived_inf_one_eq_bot ℒ).mp
          ((derived_inf_one_eq_bot_iff_superdim_snd_eq_zero ℒ).mpr (congr_arg Prod.snd hsd))
      let B₀ := bracketCoord ℒ hz_ne hder_eq 0 0
      let S₁ := bracketCoord ℒ hz_ne hder_eq 1 1
      have hB₀_alt : ∀ u : ↥(ℒ 0), B₀ u u = 0 := fun u ↦ by
        have hsk := bracket_skew u.2 u.2; rw [koszulSign_zero_left, one_smul] at hsk
        have h2 : (2 : K) • bracket ℒ u.1 u.1 = 0 := by
          rw [two_smul]; conv_lhs => (rhs; rw [hsk])
          exact add_neg_cancel _
        have hbr0 : bracket ℒ u.1 u.1 = 0 := (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
        have hsp := bracketCoord_spec ℒ hz_ne hder_eq u u
        rw [hbr0, smul_eq_zero] at hsp; exact hsp.resolve_right hz_ne
      have hS₁_symm : ∀ u v : ↥(ℒ 1), S₁ u v = S₁ v u := fun u v ↦ by
        dsimp only [S₁, bracketCoord, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; refine Subtype.ext ?_; dsimp only
        rw [bracket_skew u.2 v.2, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      rcases alternatingNormalFormAux (Module.finrank K ↥(ℒ 0)) rfl B₀ hB₀_alt
        (z₀ := ⟨z, hz0⟩) (fun h0 ↦ hz_ne (congr_arg Subtype.val h0)) (fun v ↦ by
          have hsp := bracketCoord_spec ℒ hz_ne hder_eq ⟨z, hz0⟩ v
          rw [(mem_centerSubmodule_iff ℒ).mp hz_center v.1, smul_eq_zero] at hsp
          exact hsp.resolve_right hz_ne) with ⟨m, k₀, e₀, he₀z, he₀B⟩
      rcases symmetricNormalFormAux hsq (Module.finrank K ↥(ℒ 1)) rfl S₁ hS₁_symm with
        ⟨n, k₁, e₁, he₁S⟩
      let equiv : L ≃ₗ[K] HeisenbergEvenCarrier K m n k₀ k₁ :=
        (splitGradingEquiv ℒ).trans (e₀.prodCongr e₁)
      have hmn : 1 ≤ m + n := by
        by_contra h0
        have hm0 : m = 0 := by omega
        have hn0 : n = 0 := by omega
        have hbr0 : ∀ a b : L, bracket ℒ a b = 0 := fun a b ↦ by
          rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
          simp only [map_add, LinearMap.add_apply]
          have ha0 := bracketCoord_spec ℒ hz_ne hder_eq
            ⟨proj ℒ 0 a, proj_mem ℒ 0 a⟩ ⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩
          have hb1 := bracketCoord_spec ℒ hz_ne hder_eq
            ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩ ⟨proj ℒ 1 b, proj_mem ℒ 1 b⟩
          have hc0 := he₀B ⟨proj ℒ 0 a, proj_mem ℒ 0 a⟩ ⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩
          have hc1 := he₁S ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩ ⟨proj ℒ 1 b, proj_mem ℒ 1 b⟩
          subst hm0 hn0; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc0 hc1
          rw [hc0, zero_smul] at ha0; rw [hc1, zero_smul] at hb1
          rw [← ha0, ← hb1, h01 _ (proj_mem ℒ 0 a) _ (proj_mem ℒ 1 b),
            (bracket_eq_zero_comm_of_mem ℒ (proj_mem ℒ 1 a) (proj_mem ℒ 0 b)).mpr
              (h01 _ (proj_mem ℒ 0 b) _ (proj_mem ℒ 1 a))]; simp
        have hbot : derivedSubmodule ℒ = ⊥ := eq_bot_iff.mpr ((derivedSubmodule_le_iff ℒ).mpr hbr0)
        rw [hbot, Submodule.mem_bot] at hz_der; exact hz_ne hz_der
      refine ⟨m, n, k₀, k₁, hmn, ⟨{
        toLinearEquiv := equiv
        map_mem' := fun i x hx ↦ by
          rcases eq_zero_or_eq_one i with rfl | rfl
          · rw [heisenbergEvenGrading_def, mem_prodGrading_zero_iff]
            simp [equiv, splitGradingEquiv, proj_of_mem_ne (j := 1) ℒ hx (by decide)]
          · rw [heisenbergEvenGrading_def, mem_prodGrading_one_iff]
            simp [equiv, splitGradingEquiv, proj_of_mem_ne (j := 0) ℒ hx (by decide)]
        map_bracket' := fun a b ↦ by
          have heq_z : equiv z = (Pi.single ⟨2 * m, by omega⟩ 1, 0) := by
            have he₁0 : e₁ ⟨proj ℒ 1 z, proj_mem ℒ 1 z⟩ = 0 := by
              have hsub : (⟨proj ℒ 1 z, proj_mem ℒ 1 z⟩ : ↥(ℒ 1)) = 0 :=
                Subtype.ext (proj_of_mem_ne (j := 1) ℒ hz0 (by decide))
              rw [hsub, map_zero]
            ext <;> simp [equiv, splitGradingEquiv, proj_of_mem_same ℒ hz0, he₀z, he₁0]
          have hbr_z : bracket ℒ a b = heisenbergEvenPairing (equiv a) (equiv b) • z := by
            conv_lhs => rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
            simp only [map_add, LinearMap.add_apply]
            rw [h01 _ (proj_mem ℒ 0 a) _ (proj_mem ℒ 1 b),
              (bracket_eq_zero_comm_of_mem ℒ (proj_mem ℒ 1 a) (proj_mem ℒ 0 b)).mpr
                (h01 _ (proj_mem ℒ 0 b) _ (proj_mem ℒ 1 a)),
              ← bracketCoord_spec ℒ hz_ne hder_eq
                ⟨proj ℒ 0 a, proj_mem ℒ 0 a⟩ ⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩,
              ← bracketCoord_spec ℒ hz_ne hder_eq
                ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩ ⟨proj ℒ 1 b, proj_mem ℒ 1 b⟩]
            simp only [add_zero, zero_add, ← add_smul]; congr 1; rw [he₀B, he₁S]; rfl
          change equiv (bracket ℒ a b) =
            bracket (heisenbergEvenGrading K m n k₀ k₁) (equiv a) (equiv b)
          rw [hbr_z, map_smul, heq_z, heisenbergEvenLieSuperalgebra_bracket_apply]; ext <;> simp }⟩⟩
    · right
      have hsd := (hasSuperbreadth_zero_one_iff ℒ).mp hb
      have hdim : Module.finrank K (derivedSubmodule ℒ) = 1 := by
        rw [← superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ), hsd]; rfl
      rcases exists_central_generator_of_finrank_derived_eq_one ℒ hN hdim with
        ⟨i, z, hz_der, hzi, hz_ne, hz_center, hder_eq⟩
      have hz1 : z ∈ ℒ 1 := by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · exfalso
          have hbot0 : derivedSubmodule ℒ ⊓ ℒ 0 = ⊥ :=
            (derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero ℒ).mpr (congr_arg Prod.fst hsd)
          have hmem : z ∈ derivedSubmodule ℒ ⊓ ℒ 0 := ⟨hz_der, hzi⟩
          rw [hbot0, Submodule.mem_bot] at hmem; exact hz_ne hmem
        · exact hzi
      rcases (bracket_even_odd_self_eq_zero_of_derived_inf_zero_eq_bot ℒ).mp
        ((derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero ℒ).mpr (congr_arg Prod.fst hsd)) with
        ⟨h00, h11⟩
      let β := bracketCoord ℒ hz_ne hder_eq 0 1
      rcases bilinearPairingNormalFormAux (Module.finrank K ↥(ℒ 0)) rfl β
        (z₁ := ⟨z, hz1⟩) (fun h0 ↦ hz_ne (congr_arg Subtype.val h0)) (fun u ↦ by
          have hsp := bracketCoord_spec ℒ hz_ne hder_eq u ⟨z, hz1⟩
          rw [bracket_eq_zero_of_mem_center_right ℒ u.1 hz_center, smul_eq_zero] at hsp
          exact hsp.resolve_right hz_ne) with ⟨m, k₀, k₁, e₀, e₁, he₁z, heβ⟩
      let equiv : L ≃ₗ[K] HeisenbergOddCarrier K m k₀ k₁ :=
        (splitGradingEquiv ℒ).trans (e₀.prodCongr e₁)
      have hm : 1 ≤ m := by
        by_contra hm0
        have hm' : m = 0 := by omega
        have hbr0 : ∀ a b : L, bracket ℒ a b = 0 := fun a b ↦ by
          rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
          simp only [map_add, LinearMap.add_apply]
          have h01' := (bracketCoord_spec ℒ hz_ne hder_eq
            ⟨proj ℒ 0 a, proj_mem ℒ 0 a⟩ ⟨proj ℒ 1 b, proj_mem ℒ 1 b⟩).symm
          have h10' : bracket ℒ (proj ℒ 1 a) (proj ℒ 0 b) =
              -(β ⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩ ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩ • z) := by
            rw [bracket_skew (proj_mem ℒ 1 a) (proj_mem ℒ 0 b), koszulSign_zero_right, one_smul]
            congr 1
            exact (bracketCoord_spec ℒ hz_ne hder_eq
              ⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩ ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩).symm
          have hc := heβ (⟨proj ℒ 0 a, proj_mem ℒ 0 a⟩, ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩)
            (⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩, ⟨proj ℒ 1 b, proj_mem ℒ 1 b⟩)
          subst hm'; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
          rw [h00 _ (proj_mem ℒ 0 a) _ (proj_mem ℒ 0 b),
            h11 _ (proj_mem ℒ 1 a) _ (proj_mem ℒ 1 b), h01', h10', sub_eq_zero.mp hc]; simp
        have hbot : derivedSubmodule ℒ = ⊥ := eq_bot_iff.mpr ((derivedSubmodule_le_iff ℒ).mpr hbr0)
        rw [hbot, Submodule.mem_bot] at hz_der; exact hz_ne hz_der
      refine ⟨m, k₀, k₁, hm, ⟨{
        toLinearEquiv := equiv
        map_mem' := fun i x hx ↦ by
          rcases eq_zero_or_eq_one i with rfl | rfl
          · rw [heisenbergOddGrading_def, mem_prodGrading_zero_iff]
            simp [equiv, splitGradingEquiv, proj_of_mem_ne (j := 1) ℒ hx (by decide)]
          · rw [heisenbergOddGrading_def, mem_prodGrading_one_iff]
            simp [equiv, splitGradingEquiv, proj_of_mem_ne (j := 0) ℒ hx (by decide)]
        map_bracket' := fun a b ↦ by
          have heq_z : equiv z = (0, Pi.single ⟨m, by omega⟩ 1) := by
            have he₀0 : e₀ ⟨proj ℒ 0 z, proj_mem ℒ 0 z⟩ = 0 := by
              have hsub : (⟨proj ℒ 0 z, proj_mem ℒ 0 z⟩ : ↥(ℒ 0)) = 0 :=
                Subtype.ext (proj_of_mem_ne (j := 0) ℒ hz1 (by decide))
              rw [hsub, map_zero]
            ext <;> simp [equiv, splitGradingEquiv, proj_of_mem_same ℒ hz1, he₁z, he₀0]
          have hbr_z : bracket ℒ a b = heisenbergOddPairing (equiv a) (equiv b) • z := by
            conv_lhs => rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
            simp only [map_add, LinearMap.add_apply]
            have h01' := (bracketCoord_spec ℒ hz_ne hder_eq
              ⟨proj ℒ 0 a, proj_mem ℒ 0 a⟩ ⟨proj ℒ 1 b, proj_mem ℒ 1 b⟩).symm
            have h10' : bracket ℒ (proj ℒ 1 a) (proj ℒ 0 b) =
                -(β ⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩ ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩ • z) := by
              rw [bracket_skew (proj_mem ℒ 1 a) (proj_mem ℒ 0 b), koszulSign_zero_right, one_smul]
              congr 1
              exact (bracketCoord_spec ℒ hz_ne hder_eq
                ⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩ ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩).symm
            rw [h00 _ (proj_mem ℒ 0 a) _ (proj_mem ℒ 0 b),
              h11 _ (proj_mem ℒ 1 a) _ (proj_mem ℒ 1 b), zero_add, add_zero, h01', h10',
              neg_add_eq_sub, ← sub_smul]
            congr 1
            exact heβ (⟨proj ℒ 0 a, proj_mem ℒ 0 a⟩, ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩)
              (⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩, ⟨proj ℒ 1 b, proj_mem ℒ 1 b⟩)
          change equiv (bracket ℒ a b) =
            bracket (heisenbergOddGrading K m k₀ k₁) (equiv a) (equiv b)
          rw [hbr_z, map_smul, heq_z, heisenbergOddLieSuperalgebra_bracket_apply]
          ext <;> simp }⟩⟩
  · rintro (⟨m, n, k₀, k₁, hmn, ⟨e⟩⟩ | ⟨m, k₀, k₁, hm, ⟨e⟩⟩)
    · exact ⟨1, 0, rfl, (equiv_hasSuperbreadth_iff e 1 0).mpr
        (hasSuperbreadth_heisenbergEven K m n k₀ k₁ hmn)⟩
    · exact ⟨0, 1, rfl, (equiv_hasSuperbreadth_iff e 0 1).mpr
        (hasSuperbreadth_heisenbergOdd K m k₀ k₁ hm)⟩

end Theorem2_3

/-! ### 3-dimensional real counterexample without square roots -/

section RealCounterexample

/-- Underlying 3-dimensional real vector space `ℝ × (Fin 2 → ℝ)` of the indefinite odd-form
Heisenberg Lie superalgebra with `[y₁, y₁] = z` and `[y₂, y₂] = -z`. -/
abbrev RealIndefHeisenbergCarrier : Type := ℝ × (Fin 2 → ℝ)

/-- The `ZMod 2`-grading on `RealIndefHeisenbergCarrier` (`0 ↦ ℝ × {0}`, `1 ↦ {0} × ℝ²`). -/
@[expose] def realIndefHeisenbergGrading : ZMod 2 → Submodule ℝ RealIndefHeisenbergCarrier :=
  prodGrading ℝ ℝ (Fin 2 → ℝ)

theorem realIndefHeisenbergGrading_def (i : ZMod 2) :
    realIndefHeisenbergGrading i = prodGrading ℝ ℝ (Fin 2 → ℝ) i := rfl

@[simp] theorem realIndefHeisenbergGrading_zero :
    realIndefHeisenbergGrading 0 = prodGrading ℝ ℝ (Fin 2 → ℝ) 0 := rfl

@[simp] theorem realIndefHeisenbergGrading_one :
    realIndefHeisenbergGrading 1 = prodGrading ℝ ℝ (Fin 2 → ℝ) 1 := rfl

/-- Internal `ZMod 2`-decomposition of `realIndefHeisenbergGrading`. -/
instance instDecompositionRealIndefHeisenbergGrading :
    DirectSum.Decomposition realIndefHeisenbergGrading :=
  instDecompositionProdGrading ℝ ℝ (Fin 2 → ℝ)

/-- Lie superalgebra structure on `ℝ × (Fin 2 → ℝ)` with `[y₁, y₁] = z` and `[y₂, y₂] = -z`. -/
instance realIndefHeisenbergLieSuperalgebra :
    LieSuperalgebra ℝ realIndefHeisenbergGrading where
  bracket :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (u.2 0 * v.2 0 - u.2 1 * v.2 1, 0)
          map_add' := fun v₁ v₂ ↦ by ext <;> simp; ring
          map_smul' := fun r v ↦ by ext <;> simp; ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by ext <;> simp; ring
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by ext <;> simp; ring }
  bracket_mem_grading {i j u v} hu hv := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [add_zero, realIndefHeisenbergGrading_def, mem_prodGrading_zero_iff]; rfl
    · rw [realIndefHeisenbergGrading_def, mem_prodGrading_zero_iff] at hu
      rw [zero_add, realIndefHeisenbergGrading_def, mem_prodGrading_one_iff]; simp [hu]
    · rw [realIndefHeisenbergGrading_def, mem_prodGrading_zero_iff] at hv
      rw [add_zero, realIndefHeisenbergGrading_def, mem_prodGrading_one_iff]; simp [hv]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, realIndefHeisenbergGrading_def,
        mem_prodGrading_zero_iff]; rfl
  bracket_skew {i j u v} hu hv := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [realIndefHeisenbergGrading_def, mem_prodGrading_zero_iff] at hu hv; simp [hu, hv]
    · rw [realIndefHeisenbergGrading_def, mem_prodGrading_zero_iff] at hu; simp [hu]
    · rw [realIndefHeisenbergGrading_def, mem_prodGrading_zero_iff] at hv; simp [hv]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, koszulSign_one_one,
        Units.neg_smul, one_smul, neg_neg]; ext <;> simp; ring
  bracket_jacobi _ _ _ _ _ _ := by simp

@[simp] theorem realIndefHeisenbergLieSuperalgebra_bracket_apply
    (u v : RealIndefHeisenbergCarrier) :
    bracket realIndefHeisenbergGrading u v = (u.2 0 * v.2 0 - u.2 1 * v.2 1, 0) := rfl

/-- Over `ℝ`, the 3-dimensional nilpotent Lie superalgebra `ℝ × (Fin 2 → ℝ)` with `[y₁, y₁] = z`
and `[y₂, y₂] = -z` is nilpotent and has superbreadth `(1, 0)`, yet is not isomorphic to any
canonical Heisenberg Lie superalgebra `H_e(m, n, k₀, k₁)` or `H_o(m, k₀, k₁)`, demonstrating
that the square-root hypothesis in Theorem 2.4 is essential. -/
theorem not_thm2_3_over_real :
    IsNilpotent realIndefHeisenbergGrading ∧
      HasSuperbreadth realIndefHeisenbergGrading 1 0 ∧
      ¬ ((∃ (m n k₀ k₁ : ℕ), 1 ≤ m + n ∧
            Nonempty ((realIndefHeisenbergGrading ≃ₗₛ[ℝ] heisenbergEvenGrading ℝ m n k₀ k₁))) ∨
          (∃ (m k₀ k₁ : ℕ), 1 ≤ m ∧
            Nonempty ((realIndefHeisenbergGrading ≃ₗₛ[ℝ] heisenbergOddGrading ℝ m k₀ k₁)))) := by
  let z : RealIndefHeisenbergCarrier := (1, 0)
  have hz_ne : z ≠ 0 := fun h ↦ by simpa [z] using congr_arg Prod.fst h
  have hder : derivedSubmodule realIndefHeisenbergGrading = Submodule.span ℝ ({z} : Set _) := by
    refine le_antisymm ((derivedSubmodule_le_iff _).mpr fun u v ↦
      Submodule.mem_span_singleton.mpr ⟨u.2 0 * v.2 0 - u.2 1 * v.2 1, by ext <;> simp [z]⟩)
      ((Submodule.span_le (s := ({z} : Set _))).mpr (Set.singleton_subset_iff.mpr ?_))
    let y₁ : RealIndefHeisenbergCarrier := (0, ![1, 0])
    have hy₁ : bracket realIndefHeisenbergGrading y₁ y₁ = z := by ext <;> simp [y₁, z]
    exact hy₁ ▸ bracket_mem_derivedSubmodule _ y₁ y₁
  have hnil : IsNilpotent realIndefHeisenbergGrading := by
    refine ⟨2, eq_bot_iff.mpr ?_⟩
    rw [lowerCentralSeries_succ, lowerCentralSeries_one_eq_derivedSubmodule,
      bracketSubmodule_le_iff, hder]
    rintro x _ w hw; rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩; simp [z]
  have hsb : HasSuperbreadth realIndefHeisenbergGrading 1 0 := by
    rw [hasSuperbreadth_one_zero_iff]
    have hz0 : z ∈ realIndefHeisenbergGrading 0 := by
      rw [realIndefHeisenbergGrading_def, mem_prodGrading_zero_iff]
    have hinf0 : derivedSubmodule realIndefHeisenbergGrading ⊓ realIndefHeisenbergGrading 0 =
        Submodule.span ℝ ({z} : Set _) := by
      rw [hder]; exact inf_of_le_left ((Submodule.span_le (s := ({z} : Set _))).mpr
        (Set.singleton_subset_iff.mpr hz0))
    have hinf1 : derivedSubmodule realIndefHeisenbergGrading ⊓ realIndefHeisenbergGrading 1 =
        ⊥ := by
      rw [hder]; refine eq_bot_iff.mpr fun x ⟨hx_sp, hx1⟩ ↦ ?_
      have hx0 : x ∈ realIndefHeisenbergGrading 0 :=
        ((Submodule.span_le (s := ({z} : Set _))).mpr (Set.singleton_subset_iff.mpr hz0)) hx_sp
      have h01 : x ∈ realIndefHeisenbergGrading 0 ⊓ realIndefHeisenbergGrading 1 := ⟨hx0, hx1⟩
      rwa [Superalgebra.inf_eq_bot] at h01
    ext
    · rw [superdim_fst, hinf0]; exact finrank_span_singleton hz_ne
    · rw [superdim_snd, hinf1, finrank_bot]
  refine ⟨hnil, hsb, ?_⟩
  rintro (⟨m, n, k₀, k₁, hmn, ⟨e⟩⟩ | ⟨m, k₀, k₁, hm, ⟨e⟩⟩)
  · have hdim0 : Module.finrank ℝ ↥(realIndefHeisenbergGrading 0) =
        Module.finrank ℝ ↥(heisenbergEvenGrading ℝ m n k₀ k₁ 0) := by
      have hmap := (e.toLinearEquiv.submoduleMap (realIndefHeisenbergGrading 0)).finrank_eq
      rwa [equiv_map_grading e 0] at hmap
    have hlhs0 : Module.finrank ℝ ↥(realIndefHeisenbergGrading 0) = 1 := by
      rw [realIndefHeisenbergGrading_zero, prodGrading_zero,
        (LinearEquiv.ofInjective _ LinearMap.inl_injective).finrank_eq.symm, Module.finrank_self]
    have hrhs0 : Module.finrank ℝ ↥(heisenbergEvenGrading ℝ m n k₀ k₁ 0) = 2 * m + 1 + k₀ := by
      rw [heisenbergEvenGrading_zero, prodGrading_zero,
        (LinearEquiv.ofInjective _ LinearMap.inl_injective).finrank_eq.symm,
        Module.finrank_pi, Fintype.card_fin]
    have hm0 : m = 0 := (by omega); have hk₀0 : k₀ = 0 := (by omega); subst hm0 hk₀0
    let y₁ : RealIndefHeisenbergCarrier := (0, ![1, 0])
    let y₂ : RealIndefHeisenbergCarrier := (0, ![0, 1])
    have hy₁_br : bracket realIndefHeisenbergGrading y₁ y₁ = z := by ext <;> simp [y₁, z]
    have hy₂_br : bracket realIndefHeisenbergGrading y₂ y₂ = -z := by ext <;> simp [y₂, z]
    have hez_ne : e z ≠ 0 := fun h0 ↦ hz_ne (e.toLinearEquiv.injective (by simpa using h0))
    have hez_mem0 : e z ∈ heisenbergEvenGrading ℝ 0 n 0 k₁ 0 :=
      e.map_mem (by rw [realIndefHeisenbergGrading_def, mem_prodGrading_zero_iff])
    rw [heisenbergEvenGrading_def, mem_prodGrading_zero_iff] at hez_mem0
    have hez_fst0_ne : (e z).1 ⟨0, by omega⟩ ≠ 0 := fun h0 ↦ by
      apply hez_ne; ext i
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hi0, h0]; rfl
      · exact congr_fun hez_mem0 i
    have h1 := congr_fun (congr_arg Prod.fst (e.map_bracket y₁ y₁)) ⟨0, by omega⟩
    have h2 := congr_fun (congr_arg Prod.fst (e.map_bracket y₂ y₂)) ⟨0, by omega⟩
    rw [hy₁_br, heisenbergEvenLieSuperalgebra_bracket_apply] at h1
    rw [hy₂_br, map_neg, heisenbergEvenLieSuperalgebra_bracket_apply] at h2
    simp only [Prod.fst_neg, Pi.neg_apply] at h2
    have hnonneg1 : (0 : ℝ) ≤ (e z).1 ⟨0, by omega⟩ := by
      rw [h1]; simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one, heisenbergEvenPairing_def, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    have hnonneg2 : (0 : ℝ) ≤ -(e z).1 ⟨0, by omega⟩ := by
      rw [h2]; simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one, heisenbergEvenPairing_def, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    exact hez_fst0_ne (by linarith)
  · have hsb_odd : HasSuperbreadth realIndefHeisenbergGrading 0 1 :=
      (equiv_hasSuperbreadth_iff e 0 1).mpr (hasSuperbreadth_heisenbergOdd ℝ m k₀ k₁ hm)
    have h1 := (hasSuperbreadth_one_zero_iff realIndefHeisenbergGrading).mp hsb
    have h2 := (hasSuperbreadth_zero_one_iff realIndefHeisenbergGrading).mp hsb_odd
    rw [h1] at h2; exact absurd (congr_arg Prod.fst h2) one_ne_zero

end RealCounterexample

end Papers.arxiv_2209_02507
