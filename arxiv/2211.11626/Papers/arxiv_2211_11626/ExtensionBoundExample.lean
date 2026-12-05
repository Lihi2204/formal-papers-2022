module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Representability of the Direct Sum of $q$-Matroids", arXiv:2211.11626,
   https://arxiv.org/abs/2211.11626, DOI: https://doi.org/10.1007/s10801-025-01438-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Basic
public import PaperLib.Combinatorics.QMatroid.Representable
public import PaperLib.Combinatorics.QMatroid.Union
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_11626.Defs

import PaperLib.Combinatorics.QMatroid.DirectSum
import PaperLib.InformationTheory.Coding.Gabidulin
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_11626.DirectSumBackground
import Papers.arxiv_2211_11626.PavingObstruction
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Submodule.Prod

/-!
# Extension-Degree Threshold for `U_{1,2} ⊕ U_{1,2}` and Direct Sums with Free $q$-Matroids

This module formalizes the remaining Section 3 results of Gluesing-Luerssen and Jany (2025):
1. `E-DSNonRepr3`: `U_{1,2}(F)` is representable over any extension `K / F` of degree
   `2 ≤ [K : F]`, while `U_{1,2}(F) ⊕ U_{1,2}(F)` is representable over `K` iff `4 ≤ [K : F]`
   (ruling out `m = 1, 2` and all three subcases of `m = 3`, and constructing an explicit
   representation `!![1, z, 0, 0; 0, 0, 1, z ^ 2]` for any `z` with `1, z, z ^ 2, z ^ 3`
   `F`-linearly independent, obtained over finite `F` via a primitive element).
2. Proposition `free ⊕ M₂`: the rank formula `(e-rhoDSG)` for `(free F E₁).directSum M₂`, the
   block-diagonal representation `blockDiagMatrix 1 G₂` when `M₂ = ofMatrix F G₂`, and the
   general `K`-representability of `(free F E₁).directSum M₂` whenever `M₂` is `K`-representable.

## Main declarations

- `Papers.arxiv_2211_11626.ofMatrix_one_alpha_eq_uniform_one_two`,
  `Papers.arxiv_2211_11626.uniform_one_two_isRepresentable_of_two_le_finrank`,
  `Papers.arxiv_2211_11626.uniform_one_two_zmod_isRepresentable_galoisField`:
  degree-`2` representability of `U_{1,2}(F)` (`E-DSNonRepr3`).
- `Papers.arxiv_2211_11626.directSum_uniform_one_two_rk_finrank_one`,
  `Papers.arxiv_2211_11626.directSum_uniform_one_two_rk_finrank_two`,
  `Papers.arxiv_2211_11626.directSum_uniform_one_two_isDep_iff`:
  rank values and dependent subspaces of `U_{1,2}(F) ⊕ U_{1,2}(F)` (`(e-rhotilde2)` and
  `(e-DepSpacestildeG)`).
- `Papers.arxiv_2211_11626.directSum_uniform_one_two_repr_normal_form`,
  `Papers.arxiv_2211_11626.directSum_uniform_one_two_not_isRepresentable_of_finrank_lt_four`:
  block-diagonal normal form and non-representability for `[K : F] < 4` (`m = 1, 2, 3`).
- `Papers.arxiv_2211_11626.ofMatrix_one_z_zSq_eq_directSum_uniform_one_two`,
  `Papers.arxiv_2211_11626.directSum_uniform_one_two_isRepresentable_of_four_le_finrank`,
  `Papers.arxiv_2211_11626.directSum_uniform_one_two_isRepresentable_iff`,
  `Papers.arxiv_2211_11626.directSum_uniform_one_two_zmod_galoisField_witness`:
  explicit representation for `4 ≤ [K : F]` and the full degree-`4` threshold (`E-DSNonRepr3`).
- `Papers.arxiv_2211_11626.free_directSum_rk_eq`,
  `Papers.arxiv_2211_11626.free_directSum_ofMatrix_eq`,
  `Papers.arxiv_2211_11626.IsRepresentable.free_directSum`:
  rank formula `(e-rhoDSG)` and `K`-representability of `(free F E₁).directSum M₂`.

## Source correspondence

In `main.tex`:
- Proposition `E-DSNonRepr3` (L687–813), including `(e-rhotilde2)` (L699–701), `(e-DepSpacestildeG)`
  (L744–758), and `(e-GtY)` (L778–780).
- Section 3 Proposition `free ⊕ M₂` (L828–893), including `(e-Y)` (L842–844), `(e-rhoDSG)`
  (L853–855), and `(e-rhoDS)` (L858–860).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_11626

open QMatroid Submodule
open scoped Matrix Polynomial

/-! ### 1. Representability of `U_{1,2}(F)` and Structure of `U_{1,2}(F) ⊕ U_{1,2}(F)` -/

section UniformOneTwo

private lemma pair_coeff_eq_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    {α : K} (hα : α ∉ Set.range (algebraMap F K)) {c₀ c₁ : F}
    (hc : algebraMap F K c₀ + algebraMap F K c₁ * α = 0) : c₀ = 0 ∧ c₁ = 0 := by
  have hc1 : c₁ = 0 := by
    by_contra hne
    apply hα
    refine ⟨-c₀ / c₁, ?_⟩
    have hmul : algebraMap F K c₁ ≠ 0 := by simpa using hne
    rw [map_div₀, map_neg, div_eq_iff hmul]
    calc -(algebraMap F K c₀)
        = algebraMap F K c₁ * α - (algebraMap F K c₀ + algebraMap F K c₁ * α) := by ring
      _ = α * algebraMap F K c₁ := by rw [hc, sub_zero, mul_comm]
  have hc0 : c₀ = 0 := by
    simp only [hc1, map_zero, zero_mul, add_zero] at hc
    exact (algebraMap F K).injective (hc.trans (map_zero _).symm)
  exact ⟨hc0, hc1⟩

private lemma linearIndependent_one_pair {F K : Type*} [Field F] [Field K] [Algebra F K]
    {α : K} (hα : α ∉ Set.range (algebraMap F K)) :
    LinearIndependent F (![1, α] : Fin 2 → K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hc
  rcases pair_coeff_eq_zero hα hc with ⟨hc0, hc1⟩
  fin_cases i <;> assumption

private lemma linearIndependent_scale_pair {F K : Type*} [Field F] [Field K] [Algebra F K]
    {α u : K} (hα : α ∉ Set.range (algebraMap F K)) (hu : u ≠ 0) :
    LinearIndependent F (![u, u * α] : Fin 2 → K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def] at hc
  have hfac : u * (algebraMap F K (c 0) + algebraMap F K (c 1) * α) = 0 := by
    calc u * (algebraMap F K (c 0) + algebraMap F K (c 1) * α)
        = algebraMap F K (c 0) * u + algebraMap F K (c 1) * (u * α) := by ring
      _ = 0 := hc
  rcases pair_coeff_eq_zero hα ((mul_eq_zero.mp hfac).resolve_left hu) with ⟨hc0, hc1⟩
  fin_cases i <;> assumption

/-- For any field extension `K / F` and `α ∈ K \ F`, the `1 × 2` matrix `![1, α]` represents
the uniform $q$-matroid `uniform F (Fin 2 → F) 1`. -/
theorem ofMatrix_one_alpha_eq_uniform_one_two {F K : Type*} [Field F] [Field K] [Algebra F K]
    {α : K} (hα : α ∉ Set.range (algebraMap F K)) :
    ofMatrix F (Matrix.of fun (_ : Fin 1) ↦ ![1, α]) = uniform F (Fin 2 → F) 1 := by
  let G : Matrix (Fin 1) (Fin 2) K := Matrix.of fun _ ↦ ![1, α]
  rw [ofMatrix_eq_uniform_iff_forall_rank_mul_transpose (by decide : 1 ≤ 2),
    forall_rank_mul_transpose_iff_min_rankWeight (by decide : 1 ≤ 2)]
  intro u hu
  have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by fin_cases i; exact h0)
  have huG : u ᵥ* G = ![u 0, u 0 * α] := by
    ext j; fin_cases j <;> simp [G, Matrix.vecMul, dotProduct]
  rw [huG, RankMetric.vectorRankWeight_def,
    finrank_span_eq_card (linearIndependent_scale_pair hα hu0), Fintype.card_fin]

/-- Whenever `K / F` is a field extension with `2 ≤ Module.finrank F K`,
`uniform F (Fin 2 → F) 1` is representable over `K`. -/
theorem uniform_one_two_isRepresentable_of_two_le_finrank
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hdim : 2 ≤ Module.finrank F K) :
    (uniform F (Fin 2 → F) 1).IsRepresentable K := by
  have hne : ∃ α : K, α ∉ Set.range (algebraMap F K) := by
    by_contra hall
    push Not at hall
    have htop : (⊤ : Submodule F K) ≤ Submodule.span F {(1 : K)} := fun α _ ↦ by
      obtain ⟨c, rfl⟩ := hall α
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hle : Module.finrank F K ≤ 1 := by
      rw [← finrank_top (R := F) (M := K)]
      exact (Submodule.finrank_mono htop).trans
        (finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)).le
    omega
  obtain ⟨α, hα⟩ := hne
  rw [← ofMatrix_one_alpha_eq_uniform_one_two hα]
  exact isRepresentable_ofMatrix _

/-- Concrete witness: for any prime `p`, `uniform (ZMod p) (Fin 2 → ZMod p) 1` is representable
over `GaloisField p 2`. -/
theorem uniform_one_two_zmod_isRepresentable_galoisField (p : ℕ) [Fact p.Prime] :
    (uniform (ZMod p) (Fin 2 → ZMod p) 1).IsRepresentable (GaloisField p 2) :=
  uniform_one_two_isRepresentable_of_two_le_finrank
    (by rw [GaloisField.finrank p (by decide : 2 ≠ 0)])

private lemma map_fst_eq_bot_iff {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    (V : Submodule F (E₁ × E₂)) :
    V.map (LinearMap.fst F E₁ E₂) = ⊥ ↔ V ≤ Submodule.snd F E₁ E₂ := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
  exact ⟨fun h x hx ↦ Submodule.mem_snd_iff.mpr (h hx),
    fun h x hx ↦ Submodule.mem_snd_iff.mp (h hx)⟩

private lemma map_snd_eq_bot_iff {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    (V : Submodule F (E₁ × E₂)) :
    V.map (LinearMap.snd F E₁ E₂) = ⊥ ↔ V ≤ Submodule.fst F E₁ E₂ := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
  exact ⟨fun h x hx ↦ Submodule.mem_fst_iff.mpr (h hx),
    fun h x hx ↦ Submodule.mem_fst_iff.mp (h hx)⟩

private lemma fst_eq_prod_top_bot (F E₁ E₂ : Type*) [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂] :
    Submodule.fst F E₁ E₂ = (⊤ : Submodule F E₁).prod ⊥ := by
  ext ⟨x, y⟩; simp [Submodule.mem_fst_iff]

private lemma snd_eq_prod_bot_top (F E₁ E₂ : Type*) [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂] :
    Submodule.snd F E₁ E₂ = (⊥ : Submodule F E₁).prod ⊤ := by
  ext ⟨x, y⟩; simp [Submodule.mem_snd_iff]

private lemma finrank_fst_fin_two {F : Type*} [DivisionRing F] :
    Module.finrank F (Submodule.fst F (Fin 2 → F) (Fin 2 → F)) = 2 := by
  rw [(Submodule.fstEquiv F (Fin 2 → F) (Fin 2 → F)).finrank_eq, Module.finrank_fin_fun]

private lemma finrank_snd_fin_two {F : Type*} [DivisionRing F] :
    Module.finrank F (Submodule.snd F (Fin 2 → F) (Fin 2 → F)) = 2 := by
  rw [(Submodule.sndEquiv F (Fin 2 → F) (Fin 2 → F)).finrank_eq, Module.finrank_fin_fun]

private lemma not_mem_excessSet_of_finrank_le_one {F : Type*} [DivisionRing F]
    {X : Submodule F ((Fin 2 → F) × (Fin 2 → F))} (hX : Module.finrank F X ≤ 1) :
    X ∉ directSumExcessSet (uniform F (Fin 2 → F) 1) (uniform F (Fin 2 → F) 1) := by
  rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply,
    uniform_rk_apply, uniform_rk_apply]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hX with h0 | h1
  · have hX0 : X = ⊥ := finrank_eq_zero.mp h0
    subst hX0
    simp
  · have hXne : X ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at h1; omega
    obtain ⟨⟨x₁, x₂⟩, hxX, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hXne
    have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra hboth; push Not at hboth; exact hxne (Prod.ext hboth.1 hboth.2)
    rcases hne with hx₁ | hx₂
    · have hdim : 1 ≤ Module.finrank F (X.map (LinearMap.fst F _ _)) :=
        (finrank_span_singleton hx₁).symm.trans_le
          (Submodule.finrank_mono (span_le.mpr
            (Set.singleton_subset_iff.mpr ⟨(x₁, x₂), hxX, rfl⟩)))
      omega
    · have hdim : 1 ≤ Module.finrank F (X.map (LinearMap.snd F _ _)) :=
        (finrank_span_singleton hx₂).symm.trans_le
          (Submodule.finrank_mono (span_le.mpr
            (Set.singleton_subset_iff.mpr ⟨(x₁, x₂), hxX, rfl⟩)))
      omega

private lemma directSum_uniform_one_two_mem_excessSet_iff {F : Type*} [DivisionRing F]
    (X : Submodule F ((Fin 2 → F) × (Fin 2 → F))) :
    X ∈ directSumExcessSet (uniform F (Fin 2 → F) 1) (uniform F (Fin 2 → F) 1) ↔
      3 ≤ Module.finrank F X ∨
        X = Submodule.fst F (Fin 2 → F) (Fin 2 → F) ∨
        X = Submodule.snd F (Fin 2 → F) (Fin 2 → F) := by
  constructor
  · intro hX
    by_cases h3 : 3 ≤ Module.finrank F X
    · exact Or.inl h3
    · right
      have hnot1 : ¬ Module.finrank F X ≤ 1 := fun h1 ↦
        not_mem_excessSet_of_finrank_le_one h1 hX
      have hdim2 : Module.finrank F X = 2 := by omega
      rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply,
        uniform_rk_apply, uniform_rk_apply, hdim2] at hX
      have hzero : Module.finrank F (X.map (LinearMap.fst F _ _)) = 0 ∨
          Module.finrank F (X.map (LinearMap.snd F _ _)) = 0 := by omega
      rcases hzero with hfst0 | hsnd0
      · right
        have hle := (map_fst_eq_bot_iff X).mp (finrank_eq_zero.mp hfst0)
        exact Submodule.eq_of_le_of_finrank_eq hle (hdim2.trans finrank_snd_fin_two.symm)
      · left
        have hle := (map_snd_eq_bot_iff X).mp (finrank_eq_zero.mp hsnd0)
        exact Submodule.eq_of_le_of_finrank_eq hle (hdim2.trans finrank_fst_fin_two.symm)
  · rintro (h3 | rfl | rfl)
    · rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply,
        uniform_rk_apply, uniform_rk_apply]
      omega
    · rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply, fst_eq_prod_top_bot,
        Submodule.prod_map_fst, Submodule.prod_map_snd, uniform_rk_apply, uniform_rk_apply,
        finrank_top, finrank_bot, Module.finrank_fin_fun, ← fst_eq_prod_top_bot,
        finrank_fst_fin_two]
      decide
    · rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply, snd_eq_prod_bot_top,
        Submodule.prod_map_fst, Submodule.prod_map_snd, uniform_rk_apply, uniform_rk_apply,
        finrank_top, finrank_bot, Module.finrank_fin_fun, ← snd_eq_prod_bot_top,
        finrank_snd_fin_two]
      decide

/-- Every `1`-dimensional subspace of `F² × F²` has rank `1` in `U_{1,2}(F) ⊕ U_{1,2}(F)`. -/
theorem directSum_uniform_one_two_rk_finrank_one {F : Type*} [DivisionRing F]
    {V : Submodule F ((Fin 2 → F) × (Fin 2 → F))} (hV : Module.finrank F V = 1) :
    ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).rk V = 1 := by
  have hind : ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).IsIndep V := by
    rw [directSum_isIndep_iff_disjoint_excessSet]
    intro X hXV
    exact not_mem_excessSet_of_finrank_le_one ((Submodule.finrank_mono hXV).trans_eq hV)
  exact hind.rk_eq_finrank.trans hV

/-- Rank of any `2`-dimensional subspace of `F² × F²` in `U_{1,2}(F) ⊕ U_{1,2}(F)`
(`(e-rhotilde2)`). -/
theorem directSum_uniform_one_two_rk_finrank_two {F : Type*} [DivisionRing F]
    {V : Submodule F ((Fin 2 → F) × (Fin 2 → F))} (hV : Module.finrank F V = 2) :
    ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).rk V =
      @ite ℕ (V = Submodule.fst F (Fin 2 → F) (Fin 2 → F) ∨
        V = Submodule.snd F (Fin 2 → F) (Fin 2 → F)) (Classical.propDecidable _) 1 2 := by
  classical
  by_cases hcoord : V = Submodule.fst F (Fin 2 → F) (Fin 2 → F) ∨
      V = Submodule.snd F (Fin 2 → F) (Fin 2 → F)
  · split_ifs
    rcases hcoord with rfl | rfl
    · rw [fst_eq_prod_top_bot, directSum_rk_prod, uniform_rk_apply, uniform_rk_apply,
        finrank_top, finrank_bot, Module.finrank_fin_fun]
      decide
    · rw [snd_eq_prod_bot_top, directSum_rk_prod, uniform_rk_apply, uniform_rk_apply,
        finrank_top, finrank_bot, Module.finrank_fin_fun]
      decide
  · split_ifs
    have hind : ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).IsIndep V := by
      rw [directSum_isIndep_iff_disjoint_excessSet]
      intro X hXV hXexc
      rcases (directSum_uniform_one_two_mem_excessSet_iff X).mp hXexc with h3 | hfst | hsnd
      · have hle := (Submodule.finrank_mono hXV).trans_eq hV
        omega
      · rw [hfst] at hXV
        have heq := Submodule.eq_of_le_of_finrank_eq hXV (finrank_fst_fin_two.trans hV.symm)
        exact hcoord (Or.inl heq.symm)
      · rw [hsnd] at hXV
        have heq := Submodule.eq_of_le_of_finrank_eq hXV (finrank_snd_fin_two.trans hV.symm)
        exact hcoord (Or.inr heq.symm)
    exact hind.rk_eq_finrank.trans hV

/-- Dependent subspaces of `U_{1,2}(F) ⊕ U_{1,2}(F)` (`(e-DepSpacestildeG)`). -/
theorem directSum_uniform_one_two_isDep_iff {F : Type*} [DivisionRing F]
    (V : Submodule F ((Fin 2 → F) × (Fin 2 → F))) :
    ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).IsDep V ↔
      3 ≤ Module.finrank F V ∨
        V = Submodule.fst F (Fin 2 → F) (Fin 2 → F) ∨
        V = Submodule.snd F (Fin 2 → F) (Fin 2 → F) := by
  rw [directSum_isDep_iff_exists_excessSet]
  constructor
  · rintro ⟨X, hXexc, hXV⟩
    rcases (directSum_uniform_one_two_mem_excessSet_iff X).mp hXexc with h3 | rfl | rfl
    · exact Or.inl (h3.trans (Submodule.finrank_mono hXV))
    · by_cases heq : Submodule.fst F (Fin 2 → F) (Fin 2 → F) = V
      · exact Or.inr (Or.inl heq.symm)
      · have hdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hXV heq)
        rw [finrank_fst_fin_two] at hdim
        exact Or.inl hdim
    · by_cases heq : Submodule.snd F (Fin 2 → F) (Fin 2 → F) = V
      · exact Or.inr (Or.inr heq.symm)
      · have hdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hXV heq)
        rw [finrank_snd_fin_two] at hdim
        exact Or.inl hdim
  · intro hV
    exact ⟨V, (directSum_uniform_one_two_mem_excessSet_iff V).mpr hV, le_rfl⟩

end UniformOneTwo

/-! ### 2. Normal Form and Non-Representability for `[K : F] < 4` (`E-DSNonRepr3`) -/

section NonRepresentableBelowFour

private lemma uniform_one_two_ne_ofMatrix_of_vec_ker {F K : Type*} [Field F] [Field K]
    [Algebra F K] {G : Matrix (Fin 1) (Fin 2) K}
    (hG : uniform F (Fin 2 → F) 1 = ofMatrix F G) {v : Fin 2 → F} (hv : v ≠ 0)
    (hmap : matrixToLinearMap F G v = 0) : False := by
  have hrk1 : (uniform F (Fin 2 → F) 1).rk (F ∙ v) = 1 := by
    rw [uniform_rk_apply, finrank_span_singleton hv]; decide
  have hspan : Submodule.span K (matrixToLinearMap F G '' ((F ∙ v : Submodule F _) : Set _)) =
      ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    simp [hmap]
  have hrk0 : (ofMatrix F G).rk (F ∙ v) = 0 := by rw [ofMatrix_rk_apply, hspan, finrank_bot]
  rw [hG] at hrk1
  omega

private lemma uniform_one_two_ofMatrix_normal_form {F K : Type*} [Field F] [Field K]
    [Algebra F K] {G : Matrix (Fin 1) (Fin 2) K}
    (hG : uniform F (Fin 2 → F) 1 = ofMatrix F G) :
    ∃ α : K, α ∉ Set.range (algebraMap F K) ∧ G 0 0 ≠ 0 ∧
      (Matrix.of fun (_ _ : Fin 1) ↦ (G 0 0)⁻¹) * G =
        Matrix.of fun (_ : Fin 1) ↦ ![1, α] := by
  let e1 : Fin 2 → F := ![1, 0]
  have he1 : e1 ≠ 0 := fun h ↦ absurd (by simpa [e1] using congrFun h 0)
    (one_ne_zero (α := F))
  have hG00 : G 0 0 ≠ 0 := fun h0 ↦ uniform_one_two_ne_ofMatrix_of_vec_ker hG he1 (by
    ext i; fin_cases i; simp [matrixToLinearMap_apply, Matrix.mulVec, dotProduct, e1, h0])
  let α : K := (G 0 0)⁻¹ * G 0 1
  let P : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (G 0 0)⁻¹
  let Q : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ G 0 0
  have hP : IsUnit P := ⟨⟨P, Q,
    by ext i j; fin_cases i; fin_cases j; simp [P, Q, Matrix.mul_apply, inv_mul_cancel₀ hG00],
    by ext i j; fin_cases i; fin_cases j; simp [P, Q, Matrix.mul_apply, mul_inv_cancel₀ hG00]⟩,
    rfl⟩
  have hPG : P * G = Matrix.of fun (_ : Fin 1) ↦ ![1, α] := by
    ext i j; fin_cases i; fin_cases j <;> simp [P, α, Matrix.mul_apply, inv_mul_cancel₀ hG00]
  have hα : α ∉ Set.range (algebraMap F K) := by
    rintro ⟨a, ha⟩
    let v : Fin 2 → F := ![-a, 1]
    have hv : v ≠ 0 := fun h ↦ absurd (by simpa [v] using congrFun h 1)
      (one_ne_zero (α := F))
    have hmat_eq : uniform F (Fin 2 → F) 1 =
        ofMatrix F (Matrix.of fun (_ : Fin 1) ↦ ![1, α]) := by
      rw [hG, ← ofMatrix_mul_left_of_isUnit hP G, hPG]
    exact uniform_one_two_ne_ofMatrix_of_vec_ker hmat_eq hv (by
      ext i; fin_cases i; simp [matrixToLinearMap_apply, Matrix.mulVec, dotProduct, v, ha])
  exact ⟨α, hα, hG00, hPG⟩

private lemma blockDiagMatrix_one_one {K : Type*} [Zero K]
    (A B : Matrix (Fin 1) (Fin 1) K) :
    blockDiagMatrix A B = Matrix.of ![![A 0 0, 0], ![0, B 0 0]] := by
  ext i j; fin_cases i <;> fin_cases j
  · exact blockDiagMatrix_castAdd_castAdd A B 0 0
  · exact blockDiagMatrix_castAdd_natAdd A B 0 0
  · exact blockDiagMatrix_natAdd_castAdd A B 0 0
  · exact blockDiagMatrix_natAdd_natAdd A B 0 0

private lemma blockDiagMatrix_one_two {K : Type*} [Zero K]
    (A B : Matrix (Fin 1) (Fin 2) K) :
    blockDiagMatrix A B = Matrix.of ![![A 0 0, A 0 1, 0, 0], ![0, 0, B 0 0, B 0 1]] := by
  ext i j; fin_cases i <;> fin_cases j
  · exact blockDiagMatrix_castAdd_castAdd A B 0 0
  · exact blockDiagMatrix_castAdd_castAdd A B 0 1
  · exact blockDiagMatrix_castAdd_natAdd A B 0 0
  · exact blockDiagMatrix_castAdd_natAdd A B 0 1
  · exact blockDiagMatrix_natAdd_castAdd A B 0 0
  · exact blockDiagMatrix_natAdd_castAdd A B 0 1
  · exact blockDiagMatrix_natAdd_natAdd A B 0 0
  · exact blockDiagMatrix_natAdd_natAdd A B 0 1

/-- Block-diagonal normal form for any `K`-representation of `U_{1,2}(F) ⊕ U_{1,2}(F)`
(`E-DSNonRepr3`, via `T-DSReprMat`). -/
theorem directSum_uniform_one_two_repr_normal_form {F K : Type*} [Field F] [Field K]
    [Algebra F K]
    (hrep : (((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).mapEquiv
      (prodFinFunEquiv F 2 2)).IsRepresentable K) :
    ∃ β γ : K, β ∉ Set.range (algebraMap F K) ∧ γ ∉ Set.range (algebraMap F K) ∧
      ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).mapEquiv
        (prodFinFunEquiv F 2 2) =
        ofMatrix F (Matrix.of ![![1, β, 0, 0], ![0, 0, 1, γ]]) := by
  let U := uniform F (Fin 2 → F) 1
  have hrep0 : (U.directSum U).IsRepresentable K :=
    (QMatroid.IsEquiv.isRepresentable_iff
      ⟨(U.directSum U).mapEquivEquiv (prodFinFunEquiv F 2 2)⟩).mpr hrep
  obtain ⟨G₁₀, G₂₀, hU₁₀, hU₂₀, hM⟩ := directSum_isRepresentable_exists_blockDiagMatrix' hrep0
  have hrk : U.rank = 1 := by simp [U]
  let e : Fin U.rank ≃ Fin 1 := finCongr hrk
  let G₁ : Matrix (Fin 1) (Fin 2) K := G₁₀.reindex e (_root_.Equiv.refl (Fin 2))
  let G₂ : Matrix (Fin 1) (Fin 2) K := G₂₀.reindex e (_root_.Equiv.refl (Fin 2))
  have hU₁ : U = ofMatrix F G₁ := by
    rw [hU₁₀]; refine ofMatrix_eq_of_span_range_eq _ _ (le_antisymm ?_ ?_) <;>
      refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨i, rfl⟩
    · exact Submodule.subset_span ⟨e i, by ext j; simp [G₁]⟩
    · exact Submodule.subset_span ⟨e.symm i, by ext j; simp [G₁]⟩
  have hU₂ : U = ofMatrix F G₂ := by
    rw [hU₂₀]; refine ofMatrix_eq_of_span_range_eq _ _ (le_antisymm ?_ ?_) <;>
      refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨i, rfl⟩
    · exact Submodule.subset_span ⟨e i, by ext j; simp [G₂]⟩
    · exact Submodule.subset_span ⟨e.symm i, by ext j; simp [G₂]⟩
  have hcast (a : Fin U.rank) :
      (blockDiagMatrix G₁ G₂).row (Fin.castAdd 1 (e a)) =
        (blockDiagMatrix G₁₀ G₂₀).row (Fin.castAdd U.rank a) := by
    ext j; rcases finSumFinEquiv.surjective j with ⟨b | b, rfl⟩
    · rw [finSumFinEquiv_apply_left]
      change blockDiagMatrix G₁ G₂ (Fin.castAdd 1 (e a)) (Fin.castAdd 2 b) =
        blockDiagMatrix G₁₀ G₂₀ (Fin.castAdd U.rank a) (Fin.castAdd 2 b)
      rw [blockDiagMatrix_castAdd_castAdd, blockDiagMatrix_castAdd_castAdd]; simp [G₁]
    · rw [finSumFinEquiv_apply_right]
      change blockDiagMatrix G₁ G₂ (Fin.castAdd 1 (e a)) (Fin.natAdd 2 b) =
        blockDiagMatrix G₁₀ G₂₀ (Fin.castAdd U.rank a) (Fin.natAdd 2 b)
      rw [blockDiagMatrix_castAdd_natAdd, blockDiagMatrix_castAdd_natAdd]
  have hnat (a : Fin U.rank) :
      (blockDiagMatrix G₁ G₂).row (Fin.natAdd 1 (e a)) =
        (blockDiagMatrix G₁₀ G₂₀).row (Fin.natAdd U.rank a) := by
    ext j; rcases finSumFinEquiv.surjective j with ⟨b | b, rfl⟩
    · rw [finSumFinEquiv_apply_left]
      change blockDiagMatrix G₁ G₂ (Fin.natAdd 1 (e a)) (Fin.castAdd 2 b) =
        blockDiagMatrix G₁₀ G₂₀ (Fin.natAdd U.rank a) (Fin.castAdd 2 b)
      rw [blockDiagMatrix_natAdd_castAdd, blockDiagMatrix_natAdd_castAdd]
    · rw [finSumFinEquiv_apply_right]
      change blockDiagMatrix G₁ G₂ (Fin.natAdd 1 (e a)) (Fin.natAdd 2 b) =
        blockDiagMatrix G₁₀ G₂₀ (Fin.natAdd U.rank a) (Fin.natAdd 2 b)
      rw [blockDiagMatrix_natAdd_natAdd, blockDiagMatrix_natAdd_natAdd]; simp [G₂]
  have hM' : (U.directSum U).mapEquiv (prodFinFunEquiv F 2 2) =
      ofMatrix F (blockDiagMatrix G₁ G₂) := by
    rw [hM]; refine ofMatrix_eq_of_span_range_eq _ _ (le_antisymm ?_ ?_) <;>
      refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨i, rfl⟩ <;>
      rcases finSumFinEquiv.surjective i with ⟨a | a, rfl⟩
    · exact Submodule.subset_span ⟨Fin.castAdd 1 (e a), by
        rw [finSumFinEquiv_apply_left]; exact hcast a⟩
    · exact Submodule.subset_span ⟨Fin.natAdd 1 (e a), by
        rw [finSumFinEquiv_apply_right]; exact hnat a⟩
    · exact Submodule.subset_span ⟨Fin.castAdd U.rank (e.symm a), by
        rw [finSumFinEquiv_apply_left]; simpa using (hcast (e.symm a)).symm⟩
    · exact Submodule.subset_span ⟨Fin.natAdd U.rank (e.symm a), by
        rw [finSumFinEquiv_apply_right]; simpa using (hnat (e.symm a)).symm⟩
  obtain ⟨β, hβ, hG₁00, hPG₁⟩ := uniform_one_two_ofMatrix_normal_form hU₁
  obtain ⟨γ, hγ, hG₂00, hPG₂⟩ := uniform_one_two_ofMatrix_normal_form hU₂
  let P₁ : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (G₁ 0 0)⁻¹
  let P₂ : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (G₂ 0 0)⁻¹
  let Q₁ : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ G₁ 0 0
  let Q₂ : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ G₂ 0 0
  let P := blockDiagMatrix P₁ P₂
  let Q := blockDiagMatrix Q₁ Q₂
  have hP : IsUnit P := by
    refine ⟨⟨P, Q, ?_, ?_⟩, rfl⟩ <;>
      · ext i j
        simp only [P, Q, blockDiagMatrix_one_one, P₁, P₂, Q₁, Q₂, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> simp [inv_mul_cancel₀ hG₁00, mul_inv_cancel₀ hG₁00,
          inv_mul_cancel₀ hG₂00, mul_inv_cancel₀ hG₂00]
  have hmul : P * blockDiagMatrix G₁ G₂ = Matrix.of ![![1, β, 0, 0], ![0, 0, 1, γ]] := by
    ext i j
    have h1 := congrFun (congrFun hPG₁ 0)
    have h2 := congrFun (congrFun hPG₂ 0)
    simp only [P, blockDiagMatrix_one_one, blockDiagMatrix_one_two, P₁, P₂, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply]
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply] using h1 0
    · simpa [Matrix.mul_apply] using h1 1
    · simp
    · simp
    · simp
    · simp
    · simpa [Matrix.mul_apply] using h2 0
    · simpa [Matrix.mul_apply] using h2 1
  refine ⟨β, γ, hβ, hγ, ?_⟩
  rw [hM', ← ofMatrix_mul_left_of_isUnit hP (blockDiagMatrix G₁ G₂), hmul]

private lemma not_repr_normal_form_of_witness {F K : Type*} [Field F] [Field K] [Algebra F K]
    {β γ : K}
    (hEq : ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).mapEquiv
      (prodFinFunEquiv F 2 2) =
      ofMatrix F (Matrix.of ![![1, β, 0, 0], ![0, 0, 1, γ]]))
    (Y : Matrix (Fin 2) (Fin 4) F)
    (hY02 : Y 0 2 = 0) (hY03 : Y 0 3 = 1) (hY12 : Y 1 2 = 1) (hY13 : Y 1 3 = 0)
    (hY1_left : Y 1 0 ≠ 0 ∨ Y 1 1 ≠ 0)
    (hdet : (Matrix.of ![![1, β, 0, 0], ![0, 0, 1, γ]] *
      (Y.map (algebraMap F K))ᵀ).det = 0) : False := by
  let G : Matrix (Fin 2) (Fin 4) K := Matrix.of ![![1, β, 0, 0], ![0, 0, 1, γ]]
  let V : Submodule F (Fin 4 → F) := Submodule.span F (Set.range Y)
  have hYli : LinearIndependent F Y.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.row_apply, hY02, hY03, hY12, hY13, mul_zero, mul_one, zero_add, add_zero,
      Pi.zero_apply] at h2 h3
    fin_cases i <;> assumption
  have hVdim : Module.finrank F V = 2 := by
    change Module.finrank F (Submodule.span F (Set.range Y.row)) = 2
    rw [finrank_span_eq_card hYli, Fintype.card_fin]
  let e := prodFinFunEquiv F 2 2
  let V' : Submodule F ((Fin 2 → F) × (Fin 2 → F)) := V.map e.symm.toLinearMap
  have hV'dim : Module.finrank F V' = 2 :=
    (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective V).finrank_eq.symm.trans
      hVdim
  have hyV' : e.symm (Y 1) ∈ V' := ⟨Y 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩
  have hne_fst : V' ≠ Submodule.fst F (Fin 2 → F) (Fin 2 → F) := by
    intro h
    have hmem := Submodule.mem_fst_iff.mp (h ▸ hyV')
    have h0 := congrFun hmem 0
    simp only [e, prodFinFunEquiv_symm_snd, Pi.zero_apply] at h0
    change Y 1 2 = 0 at h0
    rw [hY12] at h0
    exact one_ne_zero h0
  have hne_snd : V' ≠ Submodule.snd F (Fin 2 → F) (Fin 2 → F) := by
    intro h
    have hmem := Submodule.mem_snd_iff.mp (h ▸ hyV')
    rcases hY1_left with h10 | h11
    · have h0 := congrFun hmem 0
      simp only [e, prodFinFunEquiv_symm_fst, Pi.zero_apply] at h0
      change Y 1 0 = 0 at h0
      exact h10 h0
    · have h1 := congrFun hmem 1
      simp only [e, prodFinFunEquiv_symm_fst, Pi.zero_apply] at h1
      change Y 1 1 = 0 at h1
      exact h11 h1
  have hrk_M : ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).rk V' = 2 := by
    classical
    rw [directSum_uniform_one_two_rk_finrank_two hV'dim]
    split_ifs with hbad
    · exact absurd hbad (not_or.mpr ⟨hne_fst, hne_snd⟩)
    · rfl
  have hrk_map : (((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).mapEquiv
      e).rk V = 2 := by
    rw [mapEquiv_rk_apply]; exact hrk_M
  have hrk_G : (ofMatrix F G).rk V = (G * (Y.map (algebraMap F K))ᵀ).rank :=
    ofMatrix_rk_rowSpace G Y
  have hnotUnit : ¬ IsUnit (G * (Y.map (algebraMap F K))ᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change ¬ IsUnit (Matrix.of ![![1, β, 0, 0], ![0, 0, 1, γ]] * (Y.map (algebraMap F K))ᵀ).det
    rw [hdet]
    exact not_isUnit_zero
  have hnotInj : ¬ Function.Injective (G * (Y.map (algebraMap F K))ᵀ).mulVec := by
    rwa [Matrix.mulVec_injective_iff_isUnit]
  have hrk_ne : (G * (Y.map (algebraMap F K))ᵀ).rank ≠ 2 := by
    intro hrk2
    apply hnotInj
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
    exact hrk2
  rw [hEq, hrk_G] at hrk_map
  exact hrk_ne hrk_map

private lemma minpoly_natDegree_three_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (hdim : Module.finrank F K = 3)
    {β : K} (hβ : β ∉ Set.range (algebraMap F K)) :
    (minpoly F β).natDegree = 3 := by
  let L : IntermediateField F K := IntermediateField.adjoin F {β}
  have hβ_int : IsIntegral F β := IsIntegral.of_finite F β
  have hmul : Module.finrank F L * Module.finrank L K = 3 := by
    rw [Module.finrank_mul_finrank F L K, hdim]
  have hL_ge2 : 2 ≤ Module.finrank F L := by
    have hpos : 0 < Module.finrank F L := Module.finrank_pos
    by_contra hlt
    have hL1 : Module.finrank F L = 1 := by omega
    let S₁ : Submodule F K := F ∙ (1 : K)
    let SL : Submodule F K := L.toSubalgebra.toSubmodule
    have hS₁_le : S₁ ≤ SL := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr L.one_mem)
    have hS₁_dim : Module.finrank F S₁ = 1 := finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)
    have hSeq : S₁ = SL := Submodule.eq_of_le_of_finrank_eq hS₁_le (hS₁_dim.trans hL1.symm)
    have hmem : β ∈ S₁ := hSeq ▸ IntermediateField.mem_adjoin_simple_self F β
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact hβ ⟨c, by rw [Algebra.algebraMap_eq_smul_one, hc]⟩
  have hdvd : Module.finrank F L ∣ 3 := ⟨Module.finrank L K, hmul.symm⟩
  rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) _ hdvd) with h1 | h3
  · omega
  · rw [← IntermediateField.adjoin.finrank hβ_int]; exact h3

private lemma linearIndependent_powers_lt_natDegree_minpoly {F K : Type*} [Field F] [Field K]
    [Algebra F K] {z : K} {n : ℕ} (hn : n ≤ (minpoly F z).natDegree) :
    LinearIndependent F (fun i : Fin n ↦ z ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact Fin.elim0 i
  · let p : F[X] := ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
    have hp_aeval : Polynomial.aeval z p = 0 := by
      simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      simpa [Algebra.smul_def] using hc
    have hp_zero : p = 0 := by
      by_contra hpne
      have hnat : (minpoly F z).natDegree ≤ p.natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F z hpne hp_aeval)
      have hdeg_le : p.natDegree ≤ n - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
        exact (Polynomial.natDegree_C_mul_X_pow_le (c j) (j : ℕ)).trans
          (Nat.le_sub_one_of_lt j.isLt)
      omega
    have hcoeff := congrArg (fun q : F[X] ↦ q.coeff (i : ℕ)) hp_zero
    have hsum : p.coeff (i : ℕ) = c i := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hji.symm
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa [hsum] using hcoeff

private lemma beta_cube_eq_comb {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {β : K} (hdeg : (minpoly F β).natDegree = 3) :
    ∃ b₀ b₁ b₂ : F, β ^ 3 = algebraMap F K b₀ + algebraMap F K b₁ * β +
      algebraMap F K b₂ * β ^ 2 := by
  have hβ_int : IsIntegral F β := IsIntegral.of_finite F β
  let f := minpoly F β
  have hmonic : f.Monic := minpoly.monic hβ_int
  have hlead : f.coeff 3 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]; exact hmonic.leadingCoeff
  have hf_eq : f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    ext n
    rcases Nat.lt_trichotomy n 3 with hn3 | rfl | hn3
    · interval_cases n <;> simp [Polynomial.coeff_X_pow]
    · simp [hlead, Polynomial.coeff_X_pow]
    · have hzero : f.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [show f.natDegree = 3 from hdeg]; exact hn3)
      have hn0 : n ≠ 0 := by omega
      have hn1 : 1 ≠ n := by omega
      have hn2 : n ≠ 2 := by omega
      have hn3' : n ≠ 3 := by omega
      simp [hzero, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        hn0, hn1, hn2, hn3']
  have haeval : Polynomial.aeval β f = 0 := minpoly.aeval F β
  rw [hf_eq] at haeval
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at haeval
  refine ⟨-(f.coeff 0), -(f.coeff 1), -(f.coeff 2), ?_⟩
  simp only [map_neg]
  rw [eq_neg_of_add_eq_zero_right haeval]
  ring

private lemma det_two_by_four_witness {F K : Type*} [Field F] [Field K] [Algebra F K]
    (β γ : K) (y₀₀ y₀₁ y₁₀ y₁₁ : F) :
    let G : Matrix (Fin 2) (Fin 4) K := Matrix.of ![![1, β, 0, 0], ![0, 0, 1, γ]]
    let Y : Matrix (Fin 2) (Fin 4) F := Matrix.of ![![y₀₀, y₀₁, 0, 1], ![y₁₀, y₁₁, 1, 0]]
    (G * (Y.map (algebraMap F K))ᵀ).det =
      (algebraMap F K y₀₀ + algebraMap F K y₀₁ * β) -
        (algebraMap F K y₁₀ + algebraMap F K y₁₁ * β) * γ := by
  intro G Y
  rw [Matrix.det_fin_two]
  simp [G, Y, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- Non-representability for `[K : F] < 4` (`E-DSNonRepr3`, covering `m = 1, 2, 3`). -/
theorem directSum_uniform_one_two_not_isRepresentable_of_finrank_lt_four
    {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (hdim : Module.finrank F K < 4) :
    ¬ ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).IsRepresentable K := by
  intro hrep0
  let U := uniform F (Fin 2 → F) 1
  have hrep : ((U.directSum U).mapEquiv (prodFinFunEquiv F 2 2)).IsRepresentable K :=
    (QMatroid.IsEquiv.isRepresentable_iff
      ⟨(U.directSum U).mapEquivEquiv (prodFinFunEquiv F 2 2)⟩).mp hrep0
  obtain ⟨β, γ, hβ, hγ, hEq⟩ := directSum_uniform_one_two_repr_normal_form hrep
  have hpos : 0 < Module.finrank F K := Module.finrank_pos
  have hm : Module.finrank F K = 1 ∨ Module.finrank F K = 2 ∨ Module.finrank F K = 3 := by omega
  rcases hm with hm1 | hm2 | hm3
  · have hspan : Submodule.span F {(1 : K)} = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)).trans hm1.symm)
    have hmem : β ∈ Submodule.span F {(1 : K)} := hspan.symm ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact hβ ⟨c, by rw [Algebra.algebraMap_eq_smul_one, hc]⟩
  · have hli := linearIndependent_one_pair hβ
    have hspan : Submodule.span F (Set.range (![1, β] : Fin 2 → K)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans
        (by rw [Fintype.card_fin, hm2]))
    have hmem : γ ∈ Submodule.span F (Set.range (![1, β] : Fin 2 → K)) :=
      hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hc
    let Y : Matrix (Fin 2) (Fin 4) F := Matrix.of ![![c 0, c 1, 0, 1], ![1, 0, 1, 0]]
    exact not_repr_normal_form_of_witness hEq Y rfl rfl rfl rfl (Or.inl one_ne_zero)
      (by rw [det_two_by_four_witness]; simp [hc])
  · have hdeg : (minpoly F β).natDegree = 3 := minpoly_natDegree_three_eq hm3 hβ
    have hpow : (![1, β, β ^ 2] : Fin 3 → K) = fun i : Fin 3 ↦ β ^ (i : ℕ) := by
      ext i; fin_cases i <;> simp
    have hli : LinearIndependent F (![1, β, β ^ 2] : Fin 3 → K) := by
      rw [hpow]
      exact linearIndependent_powers_lt_natDegree_minpoly (by omega : 3 ≤ (minpoly F β).natDegree)
    have hspan : Submodule.span F (Set.range (![1, β, β ^ 2] : Fin 3 → K)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans
        (by rw [Fintype.card_fin, hm3]))
    have hmem : γ ∈ Submodule.span F (Set.range (![1, β, β ^ 2] : Fin 3 → K)) :=
      hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Algebra.smul_def, mul_one] at hc
    obtain ⟨b₀, b₁, b₂, hβ3⟩ := beta_cube_eq_comb hdeg
    let c₀ := c 0; let c₁ := c 1; let c₂ := c 2
    have hγ_eq : γ = algebraMap F K c₀ + algebraMap F K c₁ * β + algebraMap F K c₂ * β ^ 2 :=
      hc.symm
    have hβγ : β * γ = algebraMap F K (c₂ * b₀) + algebraMap F K (c₀ + c₂ * b₁) * β +
        algebraMap F K (c₁ + c₂ * b₂) * β ^ 2 := by
      calc β * γ = algebraMap F K c₀ * β + algebraMap F K c₁ * β ^ 2 +
            algebraMap F K c₂ * β ^ 3 := by rw [hγ_eq]; ring
        _ = _ := by rw [hβ3]; simp only [map_add, map_mul]; ring
    by_cases hc₂ : c₂ = 0
    · let Y : Matrix (Fin 2) (Fin 4) F := Matrix.of ![![c₀, c₁, 0, 1], ![1, 0, 1, 0]]
      exact not_repr_normal_form_of_witness hEq Y rfl rfl rfl rfl (Or.inl one_ne_zero)
        (by rw [det_two_by_four_witness]; simp [hγ_eq, hc₂])
    · by_cases hc₁b₂ : c₁ + c₂ * b₂ = 0
      · let Y : Matrix (Fin 2) (Fin 4) F :=
          Matrix.of ![![c₂ * b₀, c₀ + c₂ * b₁, 0, 1], ![0, 1, 1, 0]]
        exact not_repr_normal_form_of_witness hEq Y rfl rfl rfl rfl (Or.inr one_ne_zero) (by
          rw [det_two_by_four_witness]
          simp only [map_zero, map_one, one_mul, zero_add]
          rw [hβγ, hc₁b₂, map_zero, zero_mul, add_zero]; ring)
      · let f₀ : F := (c₁ + c₂ * b₂) * c₀ - c₂ * (c₂ * b₀)
        let f₁ : F := (c₁ + c₂ * b₂) * c₁ - c₂ * (c₀ + c₂ * b₁)
        let Y : Matrix (Fin 2) (Fin 4) F :=
          Matrix.of ![![f₀, f₁, 0, 1], ![c₁ + c₂ * b₂, -c₂, 1, 0]]
        have hdet : (Matrix.of ![![1, β, 0, 0], ![0, 0, 1, γ]] *
            (Y.map (algebraMap F K))ᵀ).det = 0 := by
          rw [det_two_by_four_witness β γ f₀ f₁ (c₁ + c₂ * b₂) (-c₂)]
          have hrel : (algebraMap F K (c₁ + c₂ * b₂) + algebraMap F K (-c₂) * β) * γ =
              algebraMap F K f₀ + algebraMap F K f₁ * β := by
            calc (algebraMap F K (c₁ + c₂ * b₂) + algebraMap F K (-c₂) * β) * γ
                = algebraMap F K (c₁ + c₂ * b₂) * γ - algebraMap F K c₂ * (β * γ) := by
                    rw [map_neg]; ring
              _ = _ := by rw [hβγ, hγ_eq]; simp only [f₀, f₁, map_sub, map_mul]; ring
          rw [hrel, sub_self]
        exact not_repr_normal_form_of_witness hEq Y rfl rfl rfl rfl (Or.inl hc₁b₂) hdet

end NonRepresentableBelowFour

/-! ### 3. Explicit Representation for `4 ≤ [K : F]` and Degree-4 Threshold (`E-DSNonRepr3`) -/

section RepresentableFromFour

private lemma coeff_eq_zero_of_linearIndependent_four {F K : Type*} [Field F] [Field K]
    [Algebra F K] {z : K} (hz : LinearIndependent F (![1, z, z ^ 2, z ^ 3] : Fin 4 → K))
    {a₀ a₁ a₂ a₃ : F}
    (ha : algebraMap F K a₀ * 1 + algebraMap F K a₁ * z + algebraMap F K a₂ * z ^ 2 +
      algebraMap F K a₃ * z ^ 3 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  have h := Fintype.linearIndependent_iff.mp hz ![a₀, a₁, a₂, a₃] (by
    rw [Fin.sum_univ_four]
    simpa [Algebra.smul_def, add_assoc] using ha)
  exact ⟨h 0, h 1, h 2, h 3⟩

private lemma block_two_four_vanish_dichotomy {F : Type*} [Field F]
    {Y : Matrix (Fin 2) (Fin 4) F} (hYli : LinearIndependent F Y.row)
    (h1 : Y 0 0 * Y 1 2 = Y 1 0 * Y 0 2)
    (h2 : Y 0 1 * Y 1 2 = Y 1 1 * Y 0 2)
    (h3 : Y 0 0 * Y 1 3 = Y 1 0 * Y 0 3)
    (h4 : Y 0 1 * Y 1 3 = Y 1 1 * Y 0 3) :
    (Y 0 0 = 0 ∧ Y 0 1 = 0 ∧ Y 1 0 = 0 ∧ Y 1 1 = 0) ∨
      (Y 0 2 = 0 ∧ Y 0 3 = 0 ∧ Y 1 2 = 0 ∧ Y 1 3 = 0) := by
  by_contra hboth
  rw [not_or] at hboth
  rcases hboth with ⟨hL, hR⟩
  have hrow1_ne : Y.row 1 ≠ 0 := hYli.ne_zero 1
  by_cases hR1 : Y 1 2 = 0 ∧ Y 1 3 = 0
  · have hC : Y 0 2 ≠ 0 ∨ Y 0 3 ≠ 0 := by
      by_contra hC0; push Not at hC0; exact hR ⟨hC0.1, hC0.2, hR1.1, hR1.2⟩
    have ha₂ : Y 1 0 = 0 := by
      rcases hC with hc1 | hd1
      · exact mul_right_cancel₀ hc1 (by rw [← h1, hR1.1, mul_zero, zero_mul])
      · exact mul_right_cancel₀ hd1 (by rw [← h3, hR1.2, mul_zero, zero_mul])
    have hb₂ : Y 1 1 = 0 := by
      rcases hC with hc1 | hd1
      · exact mul_right_cancel₀ hc1 (by rw [← h2, hR1.1, mul_zero, zero_mul])
      · exact mul_right_cancel₀ hd1 (by rw [← h4, hR1.2, mul_zero, zero_mul])
    exact hrow1_ne (funext fun j ↦ by fin_cases j <;> simp [ha₂, hb₂, hR1.1, hR1.2])
  · let Δ : F := Y 1 2 * Y 0 3 - Y 0 2 * Y 1 3
    by_cases hΔ : Δ = 0
    · by_cases hc₂ : Y 1 2 = 0
      · have hd₂ : Y 1 3 ≠ 0 := fun hd ↦ hR1 ⟨hc₂, hd⟩
        have hlin : Y 1 3 • Y.row 0 - Y 0 3 • Y.row 1 = 0 := by
          ext j; fin_cases j <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.row_apply, Pi.zero_apply]
          · change Y 1 3 * Y 0 0 - Y 0 3 * Y 1 0 = 0
            rw [mul_comm _ (Y 0 0), h3, mul_comm, sub_self]
          · change Y 1 3 * Y 0 1 - Y 0 3 * Y 1 1 = 0
            rw [mul_comm _ (Y 0 1), h4, mul_comm, sub_self]
          · change Y 1 3 * Y 0 2 - Y 0 3 * Y 1 2 = 0
            have hΔ' : Y 1 2 * Y 0 3 = Y 0 2 * Y 1 3 := sub_eq_zero.mp hΔ
            rw [mul_comm _ (Y 0 2), ← hΔ', mul_comm, sub_self]
          · change Y 1 3 * Y 0 3 - Y 0 3 * Y 1 3 = 0; ring
        have hc := Fintype.linearIndependent_iff.mp hYli ![Y 1 3, -Y 0 3] (by
          rw [Fin.sum_univ_two]; simpa [neg_smul, sub_eq_add_neg] using hlin) 0
        exact hd₂ hc
      · have hlin : Y 1 2 • Y.row 0 - Y 0 2 • Y.row 1 = 0 := by
          ext j; fin_cases j <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.row_apply, Pi.zero_apply]
          · change Y 1 2 * Y 0 0 - Y 0 2 * Y 1 0 = 0
            rw [mul_comm _ (Y 0 0), h1, mul_comm, sub_self]
          · change Y 1 2 * Y 0 1 - Y 0 2 * Y 1 1 = 0
            rw [mul_comm _ (Y 0 1), h2, mul_comm, sub_self]
          · change Y 1 2 * Y 0 2 - Y 0 2 * Y 1 2 = 0; ring
          · change Y 1 2 * Y 0 3 - Y 0 2 * Y 1 3 = 0; exact hΔ
        have hc := Fintype.linearIndependent_iff.mp hYli ![Y 1 2, -Y 0 2] (by
          rw [Fin.sum_univ_two]; simpa [neg_smul, sub_eq_add_neg] using hlin) 0
        exact hc₂ hc
    · have ha₁ : Y 0 0 = 0 := (mul_eq_zero.mp (by
        calc Y 0 0 * Δ = (Y 0 0 * Y 1 2) * Y 0 3 - (Y 0 0 * Y 1 3) * Y 0 2 := by ring
          _ = (Y 1 0 * Y 0 2) * Y 0 3 - (Y 1 0 * Y 0 3) * Y 0 2 := by rw [h1, h3]
          _ = 0 := by ring)).resolve_right hΔ
      have hb₁ : Y 0 1 = 0 := (mul_eq_zero.mp (by
        calc Y 0 1 * Δ = (Y 0 1 * Y 1 2) * Y 0 3 - (Y 0 1 * Y 1 3) * Y 0 2 := by ring
          _ = (Y 1 1 * Y 0 2) * Y 0 3 - (Y 1 1 * Y 0 3) * Y 0 2 := by rw [h2, h4]
          _ = 0 := by ring)).resolve_right hΔ
      have ha₂ : Y 1 0 = 0 := (mul_eq_zero.mp (by
        calc Y 1 0 * Δ = (Y 1 0 * Y 0 3) * Y 1 2 - (Y 1 0 * Y 0 2) * Y 1 3 := by ring
          _ = (Y 0 0 * Y 1 3) * Y 1 2 - (Y 0 0 * Y 1 2) * Y 1 3 := by rw [← h3, ← h1]
          _ = 0 := by ring)).resolve_right hΔ
      have hb₂ : Y 1 1 = 0 := (mul_eq_zero.mp (by
        calc Y 1 1 * Δ = (Y 1 1 * Y 0 3) * Y 1 2 - (Y 1 1 * Y 0 2) * Y 1 3 := by ring
          _ = (Y 0 1 * Y 1 3) * Y 1 2 - (Y 0 1 * Y 1 2) * Y 1 3 := by rw [← h4, ← h2]
          _ = 0 := by ring)).resolve_right hΔ
      exact hL ⟨ha₁, hb₁, ha₂, hb₂⟩

private lemma det_G_mul_transpose_expand {F K : Type*} [Field F] [Field K] [Algebra F K]
    (z : K) (Y : Matrix (Fin 2) (Fin 4) F) :
    (Matrix.of ![![1, z, 0, 0], ![0, 0, 1, z ^ 2]] * (Y.map (algebraMap F K))ᵀ).det =
      algebraMap F K (Y 0 0 * Y 1 2 - Y 1 0 * Y 0 2) * 1 +
        algebraMap F K (Y 0 1 * Y 1 2 - Y 1 1 * Y 0 2) * z +
        algebraMap F K (Y 0 0 * Y 1 3 - Y 1 0 * Y 0 3) * z ^ 2 +
        algebraMap F K (Y 0 1 * Y 1 3 - Y 1 1 * Y 0 3) * z ^ 3 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.transpose_apply, Matrix.map_apply,
    map_sub, map_mul, zero_mul, add_zero, zero_add, one_mul]
  ring

private lemma finrank_ker_proj_fin_two {K : Type*} [Field K] (i : Fin 2) :
    Module.finrank K (LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) i)) =
      1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) i)
  have hsurj : LinearMap.range (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) i) = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨fun j ↦ if j = i then c else 0, by simp⟩
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  omega

/-- For any field extension `K / F` and any `z : K` such that `1, z, z^2, z^3` are `F`-linearly
independent, the `2 × 4` matrix `![![1, z, 0, 0], ![0, 0, 1, z^2]]` represents
`U_{1,2}(F) ⊕ U_{1,2}(F)` (`E-DSNonRepr3`). -/
theorem ofMatrix_one_z_zSq_eq_directSum_uniform_one_two
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    {z : K} (hz : LinearIndependent F (![1, z, z ^ 2, z ^ 3] : Fin 4 → K)) :
    ofMatrix F (Matrix.of ![![1, z, 0, 0], ![0, 0, 1, z ^ 2]]) =
      ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).mapEquiv
        (prodFinFunEquiv F 2 2) := by
  let G : Matrix (Fin 2) (Fin 4) K := Matrix.of ![![1, z, 0, 0], ![0, 0, 1, z ^ 2]]
  let e := prodFinFunEquiv F 2 2
  let U := uniform F (Fin 2 → F) 1
  change ofMatrix F G = (U.directSum U).mapEquiv e
  refine ext_of_isDep_iff fun V ↦ ?_
  let V' : Submodule F ((Fin 2 → F) × (Fin 2 → F)) := V.map e.symm.toLinearMap
  have hV'dim : Module.finrank F V' = Module.finrank F V :=
    (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective V).finrank_eq.symm
  have hM_dep : ((U.directSum U).mapEquiv e).IsDep V ↔ 3 ≤ Module.finrank F V ∨
      V' = Submodule.fst F (Fin 2 → F) (Fin 2 → F) ∨
      V' = Submodule.snd F (Fin 2 → F) (Fin 2 → F) := by
    have h1 : ((U.directSum U).mapEquiv e).IsDep V ↔ (U.directSum U).IsDep V' := by
      simp only [isDep_iff_rk_lt_finrank, mapEquiv_rk_apply, hV'dim]; rfl
    rw [h1, directSum_uniform_one_two_isDep_iff, hV'dim]
  rw [hM_dep]
  constructor
  · intro hMG
    rw [isDep_iff_rk_lt_finrank] at hMG
    by_cases h3 : 3 ≤ Module.finrank F V
    · exact Or.inl h3
    · right
      rcases Nat.lt_trichotomy (Module.finrank F V) 2 with hlt2 | hdim2 | hgt2
      · have hdim1 : Module.finrank F V = 0 ∨ Module.finrank F V = 1 := by omega
        rcases hdim1 with h0 | h1
        · rw [finrank_eq_zero.mp h0, (ofMatrix F G).rk_bot, finrank_bot] at hMG; omega
        · exfalso
          have hVne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at h1; omega
          obtain ⟨y, hyV, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
          have hrk0 : (ofMatrix F G).rk V = 0 := by omega
          have hmap0 : matrixToLinearMap F G y = 0 := by
            have hbot : Submodule.span K
                (matrixToLinearMap F G '' (V : Set (Fin 4 → F))) = ⊥ :=
              finrank_eq_zero.mp (by simpa [ofMatrix_rk_apply] using hrk0)
            have hmem : matrixToLinearMap F G y ∈ (⊥ : Submodule K (Fin 2 → K)) :=
              hbot ▸ Submodule.subset_span ⟨y, hyV, rfl⟩
            simpa using hmem
          have hrow0 := congrFun hmap0 0
          have hrow1 := congrFun hmap0 1
          simp only [G, matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            zero_mul, add_zero, zero_add, one_mul, Pi.zero_apply] at hrow0 hrow1
          have h01 := coeff_eq_zero_of_linearIndependent_four hz (a₀ := y 0) (a₁ := y 1)
            (a₂ := 0) (a₃ := 0) (by
              simp only [map_zero, zero_mul, add_zero, mul_one]
              rw [mul_comm _ z]; exact hrow0)
          have h23 := coeff_eq_zero_of_linearIndependent_four hz (a₀ := y 2) (a₁ := 0)
            (a₂ := y 3) (a₃ := 0) (by
              simp only [map_zero, zero_mul, add_zero, mul_one]
              rw [mul_comm _ (z ^ 2)]; exact hrow1)
          exact hyne (funext fun j ↦ by
            fin_cases j <;> first | exact h01.1 | exact h01.2.1 | exact h23.1 | exact h23.2.2.1)
      · obtain ⟨Y₀, _, hY₀span⟩ := exists_matrix_rowSpace_eq V
        let eRow : Fin (Module.finrank F V) ≃ Fin 2 := finCongr hdim2
        let Y : Matrix (Fin 2) (Fin 4) F := Y₀.reindex eRow (_root_.Equiv.refl (Fin 4))
        have hYspan : Submodule.span F (Set.range Y) = V := by
          rw [← hY₀span]; congr 1; ext v
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨eRow.symm i, hi⟩,
            fun ⟨j, hj⟩ ↦ ⟨eRow j, by rw [← hj]; ext l; simp [Y]⟩⟩
        have hYli : LinearIndependent F Y.row := by
          rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
          change 2 = Module.finrank F (Submodule.span F (Set.range Y))
          rw [hYspan, hdim2]
        have hdet : (G * (Y.map (algebraMap F K))ᵀ).det = 0 := by
          by_contra hdet_ne
          have hunit : IsUnit (G * (Y.map (algebraMap F K))ᵀ) :=
            (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
          have hinj : Function.Injective (G * (Y.map (algebraMap F K))ᵀ).mulVec :=
            Matrix.mulVec_injective_of_isUnit hunit
          have hrk2 : (G * (Y.map (algebraMap F K))ᵀ).rank = 2 :=
            (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj |>.trans (Fintype.card_fin 2)
          have hMG' : (ofMatrix F G).rk (Submodule.span F (Set.range Y)) < 2 := by
            rw [hYspan]; exact hMG.trans_eq hdim2
          rw [ofMatrix_rk_rowSpace] at hMG'
          omega
        change (Matrix.of ![![1, z, 0, 0], ![0, 0, 1, z ^ 2]] *
          (Y.map (algebraMap F K))ᵀ).det = 0 at hdet
        rw [det_G_mul_transpose_expand z Y] at hdet
        rcases coeff_eq_zero_of_linearIndependent_four hz hdet with ⟨h1', h2', h3', h4'⟩
        rcases block_two_four_vanish_dichotomy hYli (sub_eq_zero.mp h1') (sub_eq_zero.mp h2')
            (sub_eq_zero.mp h3') (sub_eq_zero.mp h4') with
            ⟨ha₁, hb₁, ha₂, hb₂⟩ | ⟨hc₁, hd₁, hc₂, hd₂⟩
        · right
          refine Submodule.eq_of_le_of_finrank_eq ?_
            ((hV'dim.trans hdim2).trans finrank_snd_fin_two.symm)
          rw [Submodule.map_le_iff_le_comap, ← hYspan, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_snd_iff]
          ext j; fin_cases i <;> fin_cases j <;>
            simp only [e, Pi.zero_apply] <;>
            first | exact ha₁ | exact hb₁ | exact ha₂ | exact hb₂
        · left
          refine Submodule.eq_of_le_of_finrank_eq ?_
            ((hV'dim.trans hdim2).trans finrank_fst_fin_two.symm)
          rw [Submodule.map_le_iff_le_comap, ← hYspan, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_fst_iff]
          ext j; fin_cases i <;> fin_cases j <;>
            simp only [e, Pi.zero_apply] <;>
            first | exact hc₁ | exact hd₁ | exact hc₂ | exact hd₂
      · omega
  · rintro (h3 | hfst | hsnd)
    · rw [isDep_iff_rk_lt_finrank]
      have hle : (ofMatrix F G).rk V ≤ 2 :=
        ((ofMatrix F G).rk_le_rank V).trans (by
          rw [ofMatrix_rank]
          exact G.rank_le_card_height.trans_eq (Fintype.card_fin 2))
      omega
    · rw [isDep_iff_rk_lt_finrank]
      have hdimV : Module.finrank F V = 2 := by rw [← hV'dim, hfst, finrank_fst_fin_two]
      have hle : Submodule.span K (matrixToLinearMap F G '' (V : Set (Fin 4 → F))) ≤
          LinearMap.ker (LinearMap.proj (R := K) (1 : Fin 2)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, hv, rfl⟩
        have hv' : e.symm v ∈ Submodule.fst F (Fin 2 → F) (Fin 2 → F) := by
          rw [← hfst]; exact ⟨v, hv, rfl⟩
        rw [Submodule.mem_fst_iff] at hv'
        have hv2 : v 2 = 0 := by
          have h := congrFun hv' 0; simp only [e, prodFinFunEquiv_symm_snd] at h; exact h
        have hv3 : v 3 = 0 := by
          have h := congrFun hv' 1; simp only [e, prodFinFunEquiv_symm_snd] at h; exact h
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
        simp [G, matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2, hv3]
      have hrk_le : (ofMatrix F G).rk V ≤ 1 := by
        rw [ofMatrix_rk_apply]
        exact (Submodule.finrank_mono hle).trans_eq (finrank_ker_proj_fin_two 1)
      omega
    · rw [isDep_iff_rk_lt_finrank]
      have hdimV : Module.finrank F V = 2 := by rw [← hV'dim, hsnd, finrank_snd_fin_two]
      have hle : Submodule.span K (matrixToLinearMap F G '' (V : Set (Fin 4 → F))) ≤
          LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, hv, rfl⟩
        have hv' : e.symm v ∈ Submodule.snd F (Fin 2 → F) (Fin 2 → F) := by
          rw [← hsnd]; exact ⟨v, hv, rfl⟩
        rw [Submodule.mem_snd_iff] at hv'
        have hv0 : v 0 = 0 := by
          have h := congrFun hv' 0; simp only [e, prodFinFunEquiv_symm_fst] at h; exact h
        have hv1 : v 1 = 0 := by
          have h := congrFun hv' 1; simp only [e, prodFinFunEquiv_symm_fst] at h; exact h
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
        simp [G, matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1]
      have hrk_le : (ofMatrix F G).rk V ≤ 1 := by
        rw [ofMatrix_rk_apply]
        exact (Submodule.finrank_mono hle).trans_eq (finrank_ker_proj_fin_two 0)
      omega

/-- Over a finite field `F`, whenever `4 ≤ [K : F]`, `U_{1,2}(F) ⊕ U_{1,2}(F)` is representable
over `K` (`E-DSNonRepr3`). -/
theorem directSum_uniform_one_two_isRepresentable_of_four_le_finrank
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (hdim : 4 ≤ Module.finrank F K) :
    ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).IsRepresentable K := by
  obtain ⟨z, hz_top⟩ := Field.exists_primitive_element_of_finite_bot F K
  have hz_int : IsIntegral F z := IsIntegral.of_finite F z
  have hdeg : 4 ≤ (minpoly F z).natDegree := by
    rw [← IntermediateField.adjoin.finrank hz_int, hz_top]
    have htop : Module.finrank F (⊤ : IntermediateField F K) = Module.finrank F K :=
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    omega
  have hpow : (![1, z, z ^ 2, z ^ 3] : Fin 4 → K) = fun i : Fin 4 ↦ z ^ (i : ℕ) := by
    ext i; fin_cases i <;> simp
  have hz_li : LinearIndependent F (![1, z, z ^ 2, z ^ 3] : Fin 4 → K) := by
    rw [hpow]
    exact linearIndependent_powers_lt_natDegree_minpoly hdeg
  let U := uniform F (Fin 2 → F) 1
  have hEq := ofMatrix_one_z_zSq_eq_directSum_uniform_one_two hz_li
  have hrep_map : ((U.directSum U).mapEquiv (prodFinFunEquiv F 2 2)).IsRepresentable K := by
    rw [← hEq]
    exact isRepresentable_ofMatrix _
  exact (QMatroid.IsEquiv.isRepresentable_iff
    ⟨(U.directSum U).mapEquivEquiv (prodFinFunEquiv F 2 2)⟩).mpr hrep_map

/-- Full threshold characterization (`E-DSNonRepr3`): over a finite field `F` and a finite
extension `K / F`, `U_{1,2}(F) ⊕ U_{1,2}(F)` is representable over `K` if and only if
`4 ≤ [K : F]`. -/
theorem directSum_uniform_one_two_isRepresentable_iff
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] [FiniteDimensional F K] :
    ((uniform F (Fin 2 → F) 1).directSum (uniform F (Fin 2 → F) 1)).IsRepresentable K ↔
      4 ≤ Module.finrank F K := by
  refine ⟨fun hrep ↦ ?_, directSum_uniform_one_two_isRepresentable_of_four_le_finrank⟩
  by_contra hlt
  push Not at hlt
  exact directSum_uniform_one_two_not_isRepresentable_of_finrank_lt_four hlt hrep

/-- Concrete witness: for any prime `p`, `U_{1,2}(F_p) ⊕ U_{1,2}(F_p)` is not representable over
`GaloisField p 3` and is representable over `GaloisField p 4`. -/
theorem directSum_uniform_one_two_zmod_galoisField_witness (p : ℕ) [Fact p.Prime] :
    ¬ ((uniform (ZMod p) (Fin 2 → ZMod p) 1).directSum
        (uniform (ZMod p) (Fin 2 → ZMod p) 1)).IsRepresentable (GaloisField p 3) ∧
      ((uniform (ZMod p) (Fin 2 → ZMod p) 1).directSum
        (uniform (ZMod p) (Fin 2 → ZMod p) 1)).IsRepresentable (GaloisField p 4) := by
  rw [directSum_uniform_one_two_isRepresentable_iff, directSum_uniform_one_two_isRepresentable_iff,
    GaloisField.finrank p (by decide : 3 ≠ 0), GaloisField.finrank p (by decide : 4 ≠ 0)]
  decide

end RepresentableFromFour

/-! ### 4. Direct Sum with the Free $q$-Matroid (Section 3 Proposition `free ⊕ M₂`) -/

section FreeDirectSum

private lemma finrank_map_fst_add_finrank_inter_snd {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (V : Submodule F (E₁ × E₂)) :
    Module.finrank F (V.map (LinearMap.fst F E₁ E₂)) +
        Module.finrank F ((V ⊓ Submodule.snd F E₁ E₂).map (LinearMap.snd F E₁ E₂)) =
      Module.finrank F V := by
  let f : V →ₗ[F] E₁ := (LinearMap.fst F E₁ E₂).comp V.subtype
  have hrange : LinearMap.range f = V.map (LinearMap.fst F E₁ E₂) := by
    ext x; simp [f, Submodule.mem_map]
  let S := V ⊓ Submodule.snd F E₁ E₂
  have hker_map : (LinearMap.ker f).map V.subtype = S := by
    ext ⟨x₁, x₂⟩
    simp only [f, S, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.fst_apply, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right, Submodule.mem_inf, Submodule.mem_snd_iff]
    exact and_comm
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F S :=
    (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).finrank_eq.trans
      (congrArg (fun T : Submodule F (E₁ × E₂) ↦ Module.finrank F T) hker_map)
  have hS_inj : Function.Injective ((LinearMap.snd F E₁ E₂).comp S.subtype) := by
    intro ⟨⟨a₁, a₂⟩, ha⟩ ⟨⟨b₁, b₂⟩, hb⟩ hab
    exact Subtype.ext (Prod.ext ((Submodule.mem_snd_iff.mp ha.2).trans
      (Submodule.mem_snd_iff.mp hb.2).symm) hab)
  have hS_map : LinearMap.range ((LinearMap.snd F E₁ E₂).comp S.subtype) =
      S.map (LinearMap.snd F E₁ E₂) := by
    ext y; simp [Submodule.mem_map]
  have hS_dim : Module.finrank F (S.map (LinearMap.snd F E₁ E₂)) = Module.finrank F S := by
    rw [← hS_map]
    exact LinearMap.finrank_range_of_inj hS_inj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim, ← hS_dim] at hrn
  exact hrn

private lemma prod_bot_inter_snd_eq {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    (V : Submodule F (E₁ × E₂)) :
    (⊥ : Submodule F E₁).prod ((V ⊓ Submodule.snd F E₁ E₂).map (LinearMap.snd F E₁ E₂)) =
      V ⊓ Submodule.snd F E₁ E₂ := by
  ext ⟨x₁, x₂⟩
  simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_map, Submodule.mem_inf,
    Submodule.mem_snd_iff, LinearMap.snd_apply]
  constructor
  · rintro ⟨rfl, ⟨⟨y₁, y₂⟩, ⟨hyV, hy0⟩, hy2⟩⟩
    dsimp only at hy0 hy2; subst hy0 hy2
    exact ⟨hyV, rfl⟩
  · rintro ⟨hxV, hx0⟩
    exact ⟨hx0, ⟨(x₁, x₂), ⟨hxV, hx0⟩, rfl⟩⟩

/-- Rank formula `(e-rhoDSG)` for the direct sum of the free $q$-matroid `free F E₁` with an
arbitrary $q$-matroid `M₂` on `E₂` over any division ring `F`. -/
theorem free_directSum_rk_eq {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₂ : QMatroid F E₂) (V : Submodule F (E₁ × E₂)) :
    ((free F E₁).directSum M₂).rk V =
      Module.finrank F (V.map (LinearMap.fst F E₁ E₂)) +
        M₂.rk ((V ⊓ Submodule.snd F E₁ E₂).map (LinearMap.snd F E₁ E₂)) := by
  let V₁ := V.map (LinearMap.fst F E₁ E₂)
  let V₂ := (V ⊓ Submodule.snd F E₁ E₂).map (LinearMap.snd F E₁ E₂)
  have hdimV := finrank_map_fst_add_finrank_inter_snd V
  have hprod : (⊥ : Submodule F E₁).prod V₂ = V ⊓ Submodule.snd F E₁ E₂ :=
    prod_bot_inter_snd_eq V
  have hSdim : Module.finrank F ↥((⊥ : Submodule F E₁).prod V₂) = Module.finrank F V₂ := by
    rw [((⊥ : Submodule F E₁).prodEquiv V₂).finrank_eq, Module.finrank_prod, finrank_bot,
      zero_add]
  refine le_antisymm ?_ ?_
  · rw [directSum_def]
    have hle := ((free F E₁).liftFst E₂).union_rk_le (liftSnd E₁ M₂)
      (hprod.symm ▸ (inf_le_left : V ⊓ Submodule.snd F E₁ E₂ ≤ V))
    rw [liftFst_rk_prod, liftSnd_rk_prod, free_rk_apply, finrank_bot, zero_add, hSdim] at hle
    change ((free F E₁).liftFst E₂ |>.union (liftSnd E₁ M₂)).rk V ≤ _ at hle
    dsimp only [V₁, V₂] at hdimV hle ⊢
    omega
  · rw [directSum_def]
    obtain ⟨X, hXV, hXeq⟩ := ((free F E₁).liftFst E₂).exists_le_union_rk_eq (liftSnd E₁ M₂) V
    rw [liftFst_rk_apply, liftSnd_rk_apply, free_rk_apply] at hXeq
    let X₂ := (X ⊓ Submodule.snd F E₁ E₂).map (LinearMap.snd F E₁ E₂)
    have hX₂_le_V₂ : X₂ ≤ V₂ := Submodule.map_mono (inf_le_inf_right _ hXV)
    have hX₂_le_X : X₂ ≤ X.map (LinearMap.snd F E₁ E₂) := Submodule.map_mono inf_le_left
    have hnull := M₂.rk_sub_le_rk_sup_add_finrank hX₂_le_V₂
    have hmono := M₂.rk_mono hX₂_le_X
    have hdimX := finrank_map_fst_add_finrank_inter_snd X
    have hdimXV := Submodule.finrank_mono hXV
    dsimp only [V₁, V₂, X₂] at hdimV hnull hmono hdimX hXeq ⊢
    omega

private lemma basis_coe_sum_repr {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
    {ι : Type*} [Fintype ι] (S : Submodule F E) (b : Module.Basis ι F S) {x : E} (hx : x ∈ S) :
    x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : E) := by
  have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
  change ↑(∑ i, b.repr ⟨x, hx⟩ i • b i) = x at h
  rw [Submodule.coe_sum] at h; simp_rw [Submodule.coe_smul] at h; exact h.symm

/-- Explicit block-diagonal matrix representation of `(free F (Fin n₁ → F)).directSum
(ofMatrix F G₂)` (`Section 3 Proposition free ⊕ M₂`, `main.tex` L828–834). -/
theorem free_directSum_ofMatrix_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    (n₁ : ℕ) {k₂ n₂ : ℕ} (G₂ : Matrix (Fin k₂) (Fin n₂) K) :
    ((free F (Fin n₁ → F)).directSum (ofMatrix F G₂)).mapEquiv (prodFinFunEquiv F n₁ n₂) =
      ofMatrix F (blockDiagMatrix (1 : Matrix (Fin n₁) (Fin n₁) K) G₂) := by
  classical
  let E₁ := Fin n₁ → F
  let E₂ := Fin n₂ → F
  let e := prodFinFunEquiv F n₁ n₂
  let G : Matrix (Fin (n₁ + k₂)) (Fin (n₁ + n₂)) K :=
    blockDiagMatrix (1 : Matrix (Fin n₁) (Fin n₁) K) G₂
  refine ext_rk fun V' ↦ ?_
  let V : Submodule F (E₁ × E₂) := V'.map e.symm.toLinearMap
  have hV' : V' = V.map e.toLinearMap := by
    dsimp only [V]; rw [← Submodule.map_comp]; ext x; simp
  rw [hV', mapEquiv_rk_map, free_directSum_rk_eq]
  let S : Submodule F (E₁ × E₂) := V ⊓ Submodule.snd F E₁ E₂
  let V₁ : Submodule F E₁ := V.map (LinearMap.fst F E₁ E₂)
  let V₂ : Submodule F E₂ := S.map (LinearMap.snd F E₁ E₂)
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (S.comap V.subtype)
  let W : Submodule F (E₁ × E₂) := W'.map V.subtype
  have hWV : W ≤ V := Submodule.map_subtype_le V W'
  have hSW_inf : S ⊓ W = ⊥ := eq_bot_iff.mpr fun x ⟨hxS, hxW⟩ ↦ by
    rcases Submodule.mem_map.mp hxW with ⟨⟨y, hyV⟩, hyW', rfl⟩
    have hy : (⟨y, hyV⟩ : V) ∈ (⊥ : Submodule F V) := hW'.inf_eq_bot ▸ ⟨hxS, hyW'⟩
    rw [Submodule.mem_bot] at hy
    exact congrArg Subtype.val hy
  have hWS_sup : W ⊔ S = V := le_antisymm (sup_le hWV inf_le_left) fun x hxV ↦ by
    rcases Submodule.mem_sup.mp (hW'.sup_eq_top ▸ Submodule.mem_top :
        (⟨x, hxV⟩ : V) ∈ S.comap V.subtype ⊔ W') with ⟨⟨a, _⟩, ha, ⟨b, _⟩, hb, hsum⟩
    have hsum' : a + b = x := congrArg Subtype.val hsum
    rw [← hsum', add_comm]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hb) ha
  let φ₁ : W →ₗ[F] E₁ := (LinearMap.fst F E₁ E₂).comp W.subtype
  have hφ₁_inj : Function.Injective φ₁ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, hwW⟩ hw0
    have hw_bot : w ∈ S ⊓ W := ⟨⟨hWV hwW, Submodule.mem_snd_iff.mpr hw0⟩, hwW⟩
    rw [hSW_inf, Submodule.mem_bot] at hw_bot
    exact Subtype.ext hw_bot
  have hφ₁_range : LinearMap.range φ₁ = V₁ := by
    have hSfst : S.map (LinearMap.fst F E₁ E₂) = ⊥ := (map_fst_eq_bot_iff S).mpr inf_le_right
    have hWfst : W.map (LinearMap.fst F E₁ E₂) = V₁ := by
      calc W.map (LinearMap.fst F E₁ E₂)
          = W.map (LinearMap.fst F E₁ E₂) ⊔ S.map (LinearMap.fst F E₁ E₂) := by
              rw [hSfst, sup_bot_eq]
        _ = (W ⊔ S).map (LinearMap.fst F E₁ E₂) := (Submodule.map_sup _ _ _).symm
        _ = V₁ := by rw [hWS_sup]
    rw [← hWfst]
    ext y; simp [φ₁, Submodule.mem_map]
  let eW : W ≃ₗ[F] V₁ :=
    (LinearEquiv.ofInjective φ₁ hφ₁_inj).trans (LinearEquiv.ofEq _ _ hφ₁_range)
  have hdimW : Module.finrank F W = Module.finrank F V₁ := eW.finrank_eq
  let ℓ₁ := Module.finrank F V₁
  let ℓ₂ := Module.finrank F V₂
  let bW : Module.Basis (Fin ℓ₁) F W := (Module.finBasis F W).reindex (finCongr hdimW)
  let b₂ : Module.Basis (Fin ℓ₂) F V₂ := Module.finBasis F V₂
  let Y₁ : Matrix (Fin ℓ₁) (Fin n₁) F := Matrix.of fun i ↦ (bW i : E₁ × E₂).1
  let Y₂ : Matrix (Fin ℓ₂) (Fin n₂) F := Matrix.of fun j ↦ (b₂ j : E₂)
  have hY₁_li : LinearIndependent F Y₁.row := by
    have hmap : Y₁.row = (V₁.subtype.comp eW.toLinearMap) ∘ bW := by ext i a; rfl
    rw [hmap]
    exact (bW.linearIndependent.map' eW.toLinearMap
      (LinearEquiv.ker eW)).map' V₁.subtype V₁.ker_subtype
  have hY₂_span : Submodule.span F (Set.range Y₂) = V₂ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
    · rintro _ ⟨j, rfl⟩; exact (b₂ j).2
    · rw [basis_coe_sum_repr V₂ b₂ hv]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let Y : Matrix (Fin (ℓ₁ + ℓ₂)) (Fin (n₁ + n₂)) F :=
    Matrix.of fun r ↦ Sum.elim (fun i ↦ e (bW i : E₁ × E₂)) (fun j ↦ e ((0 : E₁), (b₂ j : E₂)))
      (finSumFinEquiv.symm r)
  have hY_left (i : Fin ℓ₁) : Y (Fin.castAdd ℓ₂ i) = e (bW i : E₁ × E₂) := by
    ext a; simp [Y]
  have hY_right (j : Fin ℓ₂) : Y (Fin.natAdd ℓ₁ j) = e ((0 : E₁), (b₂ j : E₂)) := by
    ext a; simp [Y]
  have hY_span : Submodule.span F (Set.range Y) = V.map e.toLinearMap := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨r, rfl⟩
      rcases finSumFinEquiv.surjective r with ⟨i | j, rfl⟩
      · rw [finSumFinEquiv_apply_left, hY_left]
        exact ⟨(bW i : E₁ × E₂), hWV (bW i).2, rfl⟩
      · rw [finSumFinEquiv_apply_right, hY_right]
        have hjS : ((0 : E₁), (b₂ j : E₂)) ∈ S := by
          change ((0 : E₁), (b₂ j : E₂)) ∈ V ⊓ Submodule.snd F E₁ E₂
          rw [← prod_bot_inter_snd_eq V]; exact ⟨rfl, (b₂ j).2⟩
        exact ⟨((0 : E₁), (b₂ j : E₂)), (inf_le_left : S ≤ V) hjS, rfl⟩
    · rintro _ ⟨v, hvV, rfl⟩
      rw [← hWS_sup] at hvV
      rcases Submodule.mem_sup.mp hvV with ⟨w, hwW, s, hsS, rfl⟩
      rw [map_add]
      refine Submodule.add_mem _ ?_ ?_
      · rw [basis_coe_sum_repr W bW hwW, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [LinearMap.map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd ℓ₂ i, hY_left i⟩)
      · have hs_prod : s ∈ (⊥ : Submodule F E₁).prod V₂ := (prod_bot_inter_snd_eq V).symm ▸ hsS
        have hs1 : s.1 = 0 := hs_prod.1
        have hs2 : s.2 ∈ V₂ := hs_prod.2
        have hs_eq : s = ∑ j, b₂.repr ⟨s.2, hs2⟩ j • ((0 : E₁), (b₂ j : E₂)) := by
          refine Prod.ext (by simp [hs1, Prod.fst_sum]) ?_
          simpa [Prod.snd_sum] using basis_coe_sum_repr V₂ b₂ hs2
        rw [hs_eq, map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [LinearMap.map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.natAdd ℓ₁ j, hY_right j⟩)
  let B : Matrix (Fin (n₁ + k₂)) (Fin (ℓ₁ + ℓ₂)) K := G * (Y.map (algebraMap F K))ᵀ
  let B₂ : Matrix (Fin k₂) (Fin ℓ₂) K := G₂ * (Y₂.map (algebraMap F K))ᵀ
  have hY_left_fst (r₁ : Fin ℓ₁) (j₁ : Fin n₁) :
      Y (Fin.castAdd ℓ₂ r₁) (Fin.castAdd n₂ j₁) = Y₁ r₁ j₁ := by
    rw [hY_left, ← Prod.eta (bW r₁ : E₁ × E₂), prodFinFunEquiv_apply_castAdd]; rfl
  have hY_right_fst (r₂ : Fin ℓ₂) (j₁ : Fin n₁) :
      Y (Fin.natAdd ℓ₁ r₂) (Fin.castAdd n₂ j₁) = 0 := by
    rw [hY_right]; simp [e, E₁]
  have hY_right_snd (r₂ : Fin ℓ₂) (j₂ : Fin n₂) :
      Y (Fin.natAdd ℓ₁ r₂) (Fin.natAdd n₁ j₂) = Y₂ r₂ j₂ := by
    rw [hY_right]; simp [e, Y₂]
  have hB_fst (i₁ : Fin n₁) (v : Fin (ℓ₁ + ℓ₂) → K) :
      (B *ᵥ v) (Fin.castAdd k₂ i₁) =
        ((Y₁.map (algebraMap F K))ᵀ *ᵥ fun r₁ ↦ v (Fin.castAdd ℓ₂ r₁)) i₁ := by
    simp only [B, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply]
    rw [Fin.sum_univ_add]
    have hright : (∑ r₂ : Fin ℓ₂, (∑ j : Fin (n₁ + n₂),
        G (Fin.castAdd k₂ i₁) j * algebraMap F K (Y (Fin.natAdd ℓ₁ r₂) j)) *
        v (Fin.natAdd ℓ₁ r₂)) = 0 :=
      Finset.sum_eq_zero fun r₂ _ ↦ by rw [Fin.sum_univ_add]; simp [G, hY_right_fst]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Fin.sum_univ_add]
    have hsum1 : (∑ j₁ : Fin n₁, G (Fin.castAdd k₂ i₁) (Fin.castAdd n₂ j₁) *
        algebraMap F K (Y (Fin.castAdd ℓ₂ r₁) (Fin.castAdd n₂ j₁))) =
        algebraMap F K (Y₁ r₁ i₁) := by simp [G, hY_left_fst, Matrix.one_apply]
    have hsum2 : (∑ j₂ : Fin n₂, G (Fin.castAdd k₂ i₁) (Fin.natAdd n₁ j₂) *
        algebraMap F K (Y (Fin.castAdd ℓ₂ r₁) (Fin.natAdd n₁ j₂))) = 0 := by simp [G]
    rw [hsum1, hsum2, add_zero]
  have hB_snd (i₂ : Fin k₂) (v : Fin (ℓ₁ + ℓ₂) → K)
      (hv₁ : ∀ r₁ : Fin ℓ₁, v (Fin.castAdd ℓ₂ r₁) = 0) :
      (B *ᵥ v) (Fin.natAdd n₁ i₂) =
        (B₂ *ᵥ fun r₂ ↦ v (Fin.natAdd ℓ₁ r₂)) i₂ := by
    simp only [B, B₂, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply]
    rw [Fin.sum_univ_add]
    have hleft : (∑ r₁ : Fin ℓ₁, (∑ j : Fin (n₁ + n₂),
        G (Fin.natAdd n₁ i₂) j * algebraMap F K (Y (Fin.castAdd ℓ₂ r₁) j)) *
        v (Fin.castAdd ℓ₂ r₁)) = 0 :=
      Finset.sum_eq_zero fun r₁ _ ↦ by rw [hv₁ r₁, mul_zero]
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Fin.sum_univ_add]
    simp [G, hY_right_snd]
  have hY₁K_li : LinearIndependent K (Y₁.map (algebraMap F K)).row :=
    Matrix.linearIndependent_map_algebraMap_row_iff.mpr hY₁_li
  have hker_fst_zero : ∀ v ∈ LinearMap.ker B.mulVecLin,
      ∀ r₁ : Fin ℓ₁, v (Fin.castAdd ℓ₂ r₁) = 0 := by
    intro v hv r₁
    have hmul0 : (Y₁.map (algebraMap F K))ᵀ *ᵥ (fun r ↦ v (Fin.castAdd ℓ₂ r)) = 0 := by
      ext i₁
      rw [← hB_fst i₁ v]
      exact congrFun (LinearMap.mem_ker.mp hv) (Fin.castAdd k₂ i₁)
    refine Fintype.linearIndependent_iff.mp hY₁K_li (fun r ↦ v (Fin.castAdd ℓ₂ r)) ?_ r₁
    ext i₁
    have hi := congrFun hmul0 i₁
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.zero_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.map_apply,
      Pi.zero_apply]
    rw [← hi]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let eKer : LinearMap.ker B.mulVecLin ≃ₗ[K] LinearMap.ker B₂.mulVecLin :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨fun r₂ ↦ v (Fin.natAdd ℓ₁ r₂), by
        rw [LinearMap.mem_ker]; ext i₂
        rw [Matrix.mulVecLin_apply, ← hB_snd i₂ v (hker_fst_zero v hv)]
        exact congrFun (LinearMap.mem_ker.mp hv) (Fin.natAdd n₁ i₂)⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨Sum.elim (fun _ ↦ 0) u ∘ finSumFinEquiv.symm, by
        rw [LinearMap.mem_ker]; ext i
        rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩
        · rw [finSumFinEquiv_apply_left, Matrix.mulVecLin_apply, hB_fst]
          simp [Matrix.mulVec, dotProduct]
        · rw [finSumFinEquiv_apply_right, Matrix.mulVecLin_apply,
            hB_snd i₂ _ (fun _ ↦ by simp)]
          have hi : (B₂ *ᵥ fun r₂ ↦ u r₂) i₂ = 0 := congrFun (LinearMap.mem_ker.mp hu) i₂
          simpa using hi⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun r ↦ by
        rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, rfl⟩
        · simpa using (hker_fst_zero v hv r₁).symm
        · simp)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (funext fun r₂ ↦ by simp) }
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrnB₂ := LinearMap.finrank_range_add_finrank_ker B₂.mulVecLin
  rw [Module.finrank_fin_fun] at hrnB hrnB₂
  have hker_eq : Module.finrank K (LinearMap.ker B.mulVecLin) =
      Module.finrank K (LinearMap.ker B₂.mulVecLin) := eKer.finrank_eq
  change ℓ₁ + (ofMatrix F G₂).rk V₂ = (ofMatrix F G).rk (V.map e.toLinearMap)
  rw [← hY_span, ← hY₂_span, ofMatrix_rk_rowSpace, ofMatrix_rk_rowSpace]
  change ℓ₁ + B₂.rank = B.rank
  have hrkB : B.rank = Module.finrank K (LinearMap.range B.mulVecLin) := rfl
  have hrkB₂ : B₂.rank = Module.finrank K (LinearMap.range B₂.mulVecLin) := rfl
  omega

/-- Taking the direct sum with a free $q$-matroid `free F E₁` preserves `K`-representability
(`Section 3 Proposition free ⊕ M₂`). -/
theorem IsRepresentable.free_directSum {F K E₁ E₂ : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₂ : QMatroid F E₂} (hM₂ : M₂.IsRepresentable K) :
    ((free F E₁).directSum M₂).IsRepresentable K := by
  obtain ⟨k₂, G₂, hG₂⟩ := hM₂
  let n₁ := Module.finrank F E₁
  let n₂ := Module.finrank F E₂
  let e₁ : E₁ ≃ₗ[F] (Fin n₁ → F) := (Module.finBasis F E₁).equivFun
  have heq₁ : (free F E₁).IsEquiv (free F (Fin n₁ → F)) :=
    ⟨{ toLinearEquiv := e₁
       map_rk' := fun V ↦ by
         rw [free_rk_apply, free_rk_apply]
         exact (Submodule.equivMapOfInjective e₁.toLinearMap e₁.injective V).finrank_eq.symm }⟩
  have heq_ds : ((free F E₁).directSum M₂).IsEquiv
      ((free F (Fin n₁ → F)).directSum (ofMatrix F G₂)) :=
    heq₁.directSum hG₂
  have heq_map : ((free F (Fin n₁ → F)).directSum (ofMatrix F G₂)).IsEquiv
      (((free F (Fin n₁ → F)).directSum (ofMatrix F G₂)).mapEquiv (prodFinFunEquiv F n₁ n₂)) :=
    ⟨QMatroid.mapEquivEquiv _ (prodFinFunEquiv F n₁ n₂)⟩
  have hrep_rhs : (((free F (Fin n₁ → F)).directSum (ofMatrix F G₂)).mapEquiv
      (prodFinFunEquiv F n₁ n₂)).IsRepresentable K := by
    rw [free_directSum_ofMatrix_eq n₁ G₂]
    exact isRepresentable_ofMatrix _
  exact hrep_rhs.of_isEquiv (heq_ds.trans heq_map).symm

end FreeDirectSum

end Papers.arxiv_2211_11626
