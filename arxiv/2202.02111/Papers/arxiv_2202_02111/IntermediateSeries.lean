module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junze Zhang, "Complex structures on
   stratified Lie algebras", arXiv:2202.02111v1, https://arxiv.org/abs/2202.02111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.CarnotAlgebra
public import Papers.arxiv_2202_02111.CentralSeries
public import TauCeti.Algebra.Lie.GeneralLinear.Borel

import Mathlib.Tactic.FinCases

/-!
# Intermediate Descending Series, Center Dimension Bounds, and Upper Triangular Examples

Formalization of Sections 2.4–2.5 of *Complex structures on stratified Lie algebras* by Junze
Zhang (`arXiv:2202.02111v1`, 2022).

## Main declarations

- `Papers.arxiv_2202_02111.pSeries`: the intermediate descending series of Lie ideals
  `p_0 = ⊤`, `p_{j+1} = [p_j, ⊤] + [J p_j, ⊤]`.
- `Papers.arxiv_2202_02111.pSeriesSupMap`: the `J`-invariant descending central series of Lie
  ideals `p_j + J p_j`.
- `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_tfae`: equivalence between step-`j₀`
  nilpotency of `J`, step-`j₀` vanishing of `pSeries J`, and step-`j₀` vanishing of
  `jInvDescending J`.
- `Papers.arxiv_2202_02111.pSeries_eq_lcs_and_isNilpotentComplexOfStep_of_invt_lcs`: if `J`
  preserves every `c_j` of a step-`k` nilpotent Lie algebra, then `p_j = c_j` and `J` is nilpotent
  of step `k`.
- `Papers.arxiv_2202_02111.finrank_center_bounds_of_isNilpotentComplex`: on a finite-dimensional
  non-abelian Lie algebra with a nilpotent complex structure, `2 ≤ dim z ≤ dim L - 2`.
- `Papers.arxiv_2202_02111.not_isNilpotentComplex_upperTriangular`: the Lie algebra of
  `n × n` upper triangular matrices admits no nilpotent complex structure.

## Source correspondence

- `Complex_structures_on_stratified_Lie_algebras.tex` (Section 2,
  `arXiv:2202.02111v1`):
  - , Remark 2.10: `pSeries`, `pSeries_zero`, `pSeries_succ_toSubmodule`,
    `pSeries_antitone`, `pSeries_one_eq_lowerCentralSeries_one`.
  - : `lowerCentralSeries_le_pSeries`, `pSeries_le_jInvDescending`,
    `map_pSeries_le_jInvDescending`, `pSeries_sup_map_le_jInvDescending`.
  - : `map_mkQ_pSeries_le_center`, `pSeriesSupMap`, `pSeriesSupMap_antitone`,
    `pSeriesSupMap_invt`, `map_mkQ_pSeriesSupMap_le_center`.
  - : `isNilpotentComplexOfStep_tfae`,
    `isNilpotentComplexOfStep_iff_pSeries_eq_bot`,
    `isNilpotentComplexOfStep_iff_jInvDescending_eq_bot`.
  - : `lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending`.
  - : `pSeries_eq_lcs_and_isNilpotentComplexOfStep_of_invt_lcs`.
  - : `center_invt_of_step_eq_of_lcs_pred_eq_center`.
  - : `not_jInvDescending_sub_le_jInvAscending_pred`.
  - : `finrank_center_bounds_of_isNilpotentComplex`.
  - Remark after : `not_isNilpotentComplex_of_finrank_center_eq_one`,
    `finrank_center_upperTriangular`, `not_isNilpotentComplex_upperTriangular`.

## Formalization Notes

- None in Sections 2.4–2.5 (the index hypothesis `1 ≤ j ∧ j ≤ j₀` in
  `not_jInvDescending_sub_le_jInvAscending_pred` makes explicit the nonnegativity of the subscript
  `j₀ - j` in the source formula, guarding truncated natural-number subtraction).
-/

public section

namespace Papers.arxiv_2202_02111

open LieModule LieAlgebra

/-! ### 1. The Intermediate Descending Series `pSeries` -/

section IntermediateSeries

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma lieIdeal_oper_toSubmodule_eq_lieBracketSpan (I K : LieIdeal ℝ L) :
    (⁅I, K⁆).toSubmodule = Submodule.lieBracketSpan I.toSubmodule K.toSubmodule := by
  refine le_antisymm ?_ ?_
  · rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.lie_mem_lieBracketSpan hx hy
  · rw [Submodule.lieBracketSpan_le]
    intro x hx y hy
    exact LieSubmodule.lie_mem_lie hx hy

private lemma comp_self_apply {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    J (J x) = -x := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x

private def pSeriesSubmodule (J : Module.End ℝ L) : ℕ → Submodule ℝ L
  | 0 => ⊤
  | j + 1 =>
    let prev := pSeriesSubmodule J j
    Submodule.lieBracketSpan prev ⊤ ⊔ Submodule.lieBracketSpan (prev.map J) ⊤

private lemma pSeriesSubmodule_succ_le (J : Module.End ℝ L) (j : ℕ) :
    pSeriesSubmodule J (j + 1) ≤ pSeriesSubmodule J j := by
  induction j with
  | zero => exact le_top
  | succ j ih =>
    rw [pSeriesSubmodule, pSeriesSubmodule]
    exact sup_le_sup (Submodule.lieBracketSpan_mono ih le_rfl)
      (Submodule.lieBracketSpan_mono (Submodule.map_mono ih) le_rfl)

private lemma lie_mem_pSeriesSubmodule (J : Module.End ℝ L) (j : ℕ) {y x : L}
    (hx : x ∈ pSeriesSubmodule J j) : ⁅y, x⁆ ∈ pSeriesSubmodule J j := by
  rw [← lie_skew]
  exact (pSeriesSubmodule J j).neg_mem
    (pSeriesSubmodule_succ_le J j
      (Submodule.mem_sup_left (Submodule.lie_mem_lieBracketSpan hx trivial)))

/-- The intermediate descending series `p_j` attached to `(L, J)`, defined by `p_0 = ⊤` and
`p_{j+1} = [p_j, ⊤] + [J p_j, ⊤]`. -/
def pSeries (J : Module.End ℝ L) (j : ℕ) : LieIdeal ℝ L where
  __ := pSeriesSubmodule J j
  lie_mem := fun {_ _} hm ↦ lie_mem_pSeriesSubmodule J j hm

/-- Definitional unfolding of `pSeries` on `0`. -/
@[simp]
theorem pSeries_zero (J : Module.End ℝ L) : pSeries J 0 = ⊤ := by rfl

/-- Definitional unfolding of `pSeries` at `j + 1` on underlying submodules:
`p_{j+1} = [p_j, ⊤] + [J p_j, ⊤]`. -/
theorem pSeries_succ_toSubmodule (J : Module.End ℝ L) (j : ℕ) :
    (pSeries J (j + 1)).toSubmodule =
      Submodule.lieBracketSpan (pSeries J j).toSubmodule ⊤ ⊔
        Submodule.lieBracketSpan ((pSeries J j).toSubmodule.map J) ⊤ := by rfl

/-- Ideal bracket form of `pSeries_succ_toSubmodule`. -/
theorem pSeries_succ_toSubmodule' (J : Module.End ℝ L) (j : ℕ) :
    (pSeries J (j + 1)).toSubmodule =
      (⁅pSeries J j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule ⊔
        Submodule.lieBracketSpan ((pSeries J j).toSubmodule.map J) ⊤ := by
  rw [pSeries_succ_toSubmodule, lieIdeal_oper_toSubmodule_eq_lieBracketSpan]
  rfl

/-- `[p_j, ⊤] ≤ p_{j+1}` as Lie ideals. -/
theorem lie_pSeries_le_pSeries_succ (J : Module.End ℝ L) (j : ℕ) :
    ⁅pSeries J j, (⊤ : LieIdeal ℝ L)⁆ ≤ pSeries J (j + 1) := by
  intro x hx
  change x ∈ (pSeries J (j + 1)).toSubmodule
  rw [pSeries_succ_toSubmodule']
  exact Submodule.mem_sup_left hx

/-- `[J p_j, ⊤] ≤ p_{j+1}` as submodules. -/
theorem lieBracketSpan_map_pSeries_le_pSeries_succ (J : Module.End ℝ L) (j : ℕ) :
    Submodule.lieBracketSpan ((pSeries J j).toSubmodule.map J) ⊤ ≤
      (pSeries J (j + 1)).toSubmodule := by
  rw [pSeries_succ_toSubmodule]
  exact le_sup_right

/-- The intermediate series `pSeries J` is antitone (`p_{j+1} ≤ p_j`, and `i ≤ j → p_j ≤ p_i`). -/
theorem pSeries_antitone (J : Module.End ℝ L) : Antitone (pSeries J) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact (pSeriesSubmodule_succ_le J m).trans ih

/-- The first term `p_1` equals the derived ideal `c_1 = [⊤, ⊤]`. -/
theorem pSeries_one_eq_lowerCentralSeries_one (J : Module.End ℝ L) :
    pSeries J 1 = lowerCentralSeries ℝ L L 1 := by
  rw [lowerCentralSeries_one_eq_top_lie_top]
  apply LieSubmodule.toSubmodule_injective
  rw [pSeries_succ_toSubmodule', pSeries_zero, lieIdeal_oper_toSubmodule_eq_lieBracketSpan]
  refine sup_eq_left.mpr (Submodule.lieBracketSpan_mono ?_ le_rfl)
  exact le_top

/-- Every lower central series term `c_j` is contained in `p_j`. -/
theorem lowerCentralSeries_le_pSeries (J : Module.End ℝ L) (j : ℕ) :
    lowerCentralSeries ℝ L L j ≤ pSeries J j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [lowerCentralSeries_succ, LieSubmodule.lie_comm]
    exact (LieSubmodule.mono_lie_left (⊤ : LieIdeal ℝ L) ih).trans
      (lie_pSeries_le_pSeries_succ J j)

/-- Every term `p_j` is contained in `d_j`, and `J p_j ≤ d_j`. -/
theorem pSeries_and_map_le_jInvDescending (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id)
    (j : ℕ) :
    pSeries J j ≤ jInvDescending J hJ2 j ∧
      (pSeries J j).toSubmodule.map J ≤ (jInvDescending J hJ2 j).toSubmodule := by
  induction j with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [jInvDescending_zero, LieSubmodule.top_toSubmodule]
    exact le_top
  | succ j ih =>
    have hbr1 : Submodule.lieBracketSpan (pSeries J j).toSubmodule ⊤ ≤
        (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule := by
      rw [lieIdeal_oper_toSubmodule_eq_lieBracketSpan]
      exact Submodule.lieBracketSpan_mono ih.1 le_rfl
    have hbr2 : Submodule.lieBracketSpan ((pSeries J j).toSubmodule.map J) ⊤ ≤
        (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule := by
      rw [lieIdeal_oper_toSubmodule_eq_lieBracketSpan]
      exact Submodule.lieBracketSpan_mono ih.2 le_rfl
    have hp_le_br : (pSeries J (j + 1)).toSubmodule ≤
        (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule := by
      rw [pSeries_succ_toSubmodule]
      exact sup_le hbr1 hbr2
    have hp_le : pSeries J (j + 1) ≤ jInvDescending J hJ2 (j + 1) := fun x hx ↦ by
      change x ∈ (jInvDescending J hJ2 (j + 1)).toSubmodule
      rw [jInvDescending_succ_toSubmodule]
      exact Submodule.mem_sup_left (hp_le_br hx)
    refine ⟨hp_le, ?_⟩
    have hmap : (pSeries J (j + 1)).toSubmodule.map J ≤
        (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J :=
      Submodule.map_mono hp_le_br
    refine hmap.trans ?_
    rw [jInvDescending_succ_toSubmodule]
    exact le_sup_right

/-- Every term `p_j` is contained in `d_j`. -/
theorem pSeries_le_jInvDescending (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id) (j : ℕ) :
    pSeries J j ≤ jInvDescending J hJ2 j :=
  (pSeries_and_map_le_jInvDescending J hJ2 j).1

/-- For every `j : ℕ`, `J p_j ≤ d_j`. -/
theorem map_pSeries_le_jInvDescending (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id)
    (j : ℕ) :
    (pSeries J j).toSubmodule.map J ≤ (jInvDescending J hJ2 j).toSubmodule :=
  (pSeries_and_map_le_jInvDescending J hJ2 j).2

/-- For every `j : ℕ`, `p_j / p_{j+1}` is contained in the center of `L ⧸ p_{j+1}`. -/
theorem map_mkQ_pSeries_le_center (J : Module.End ℝ L) (j : ℕ) :
    LieIdeal.map (LieIdeal.mkQ (pSeries J (j + 1))) (pSeries J j) ≤
      LieAlgebra.center ℝ (L ⧸ pSeries J (j + 1)) := by
  set I : LieIdeal ℝ L := pSeries J (j + 1)
  intro q hq
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective I.surjective_mkQ] at hq
  rcases hq with ⟨x, hx, rfl⟩
  rw [LieModule.mem_maxTrivSubmodule]
  intro q'
  obtain ⟨y, rfl⟩ := I.surjective_mkQ q'
  rw [LieHom.coe_toLinearMap, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero, ← lie_skew]
  have hx' : x ∈ pSeries J j := hx
  exact I.neg_mem (lie_pSeries_le_pSeries_succ J j
    (LieSubmodule.lie_mem_lie hx' (LieSubmodule.mem_top y)))

/-- The `J`-invariant ideal `p_j + J p_j` attached to `pSeries J j`. -/
def pSeriesSupMap (J : Module.End ℝ L) (j : ℕ) : LieIdeal ℝ L where
  __ := (pSeries J j).toSubmodule ⊔ (pSeries J j).toSubmodule.map J
  lie_mem := fun {y x} hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    rw [lie_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_left ?_)
    · rw [← lie_skew]
      have ha' : a ∈ pSeries J j := ha
      exact (pSeries J j).neg_mem (pSeries_antitone J (Nat.le_succ j)
        (lie_pSeries_le_pSeries_succ J j
          (LieSubmodule.lie_mem_lie ha' (LieSubmodule.mem_top y))))
    · rw [← lie_skew]
      exact (pSeries J j).neg_mem
        (pSeries_antitone J (Nat.le_succ j)
          (lieBracketSpan_map_pSeries_le_pSeries_succ J j
            (Submodule.lie_mem_lieBracketSpan (Submodule.mem_map_of_mem hb) trivial)))

/-- Definitional unfolding of `pSeriesSupMap` on underlying submodules:
`(pSeriesSupMap J j).toSubmodule = p_j + J p_j`. -/
theorem pSeriesSupMap_toSubmodule (J : Module.End ℝ L) (j : ℕ) :
    (pSeriesSupMap J j).toSubmodule =
      (pSeries J j).toSubmodule ⊔ (pSeries J j).toSubmodule.map J := by rfl

@[simp]
theorem pSeriesSupMap_zero (J : Module.End ℝ L) : pSeriesSupMap J 0 = ⊤ := by
  apply LieSubmodule.toSubmodule_injective
  rw [pSeriesSupMap_toSubmodule, pSeries_zero, LieSubmodule.top_toSubmodule]
  exact sup_eq_left.mpr le_top

/-- `p_j ≤ p_j + J p_j`. -/
theorem pSeries_le_pSeriesSupMap (J : Module.End ℝ L) (j : ℕ) :
    pSeries J j ≤ pSeriesSupMap J j := by
  change (pSeries J j).toSubmodule ≤ (pSeriesSupMap J j).toSubmodule
  rw [pSeriesSupMap_toSubmodule]
  exact le_sup_left

/-- `p_j + J p_j` is contained in `d_j`. -/
theorem pSeriesSupMap_le_jInvDescending (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id)
    (j : ℕ) :
    pSeriesSupMap J j ≤ jInvDescending J hJ2 j := by
  change (pSeriesSupMap J j).toSubmodule ≤ (jInvDescending J hJ2 j).toSubmodule
  rw [pSeriesSupMap_toSubmodule]
  exact sup_le (pSeries_le_jInvDescending J hJ2 j) (map_pSeries_le_jInvDescending J hJ2 j)

/-- `p_j + J p_j` is antitone in `j`. -/
theorem pSeriesSupMap_antitone (J : Module.End ℝ L) : Antitone (pSeriesSupMap J) := by
  intro a b hab
  change (pSeriesSupMap J b).toSubmodule ≤ (pSeriesSupMap J a).toSubmodule
  rw [pSeriesSupMap_toSubmodule, pSeriesSupMap_toSubmodule]
  have hle : (pSeries J b).toSubmodule ≤ (pSeries J a).toSubmodule := pSeries_antitone J hab
  exact sup_le_sup hle (Submodule.map_mono hle)

/-- When `J ∘ₗ J = -id`, every term `p_j + J p_j` is `J`-invariant. -/
theorem pSeriesSupMap_invt (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id) (j : ℕ) :
    (pSeriesSupMap J j).toSubmodule ∈ Module.End.invtSubmodule J := by
  intro x hx
  rw [Submodule.mem_comap]
  change x ∈ (pSeriesSupMap J j).toSubmodule at hx
  change J x ∈ (pSeriesSupMap J j).toSubmodule
  rw [pSeriesSupMap_toSubmodule] at hx ⊢
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
  rw [map_add, comp_self_apply hJ2 b, add_comm]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ((pSeries J j).neg_mem hb))
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem ha))

/-- `[p_j + J p_j, ⊤] ≤ p_{j+1}` as Lie ideals. -/
theorem lie_pSeriesSupMap_le_pSeries_succ (J : Module.End ℝ L) (j : ℕ) :
    ⁅pSeriesSupMap J j, (⊤ : LieIdeal ℝ L)⁆ ≤ pSeries J (j + 1) := by
  intro x hx
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  change x ∈ (pSeries J (j + 1)).toSubmodule
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ↦ add_mem)
    (fun c _ _ ↦ Submodule.smul_mem _ c) hx
  rintro _ ⟨t, ht, y, -, rfl⟩
  change t ∈ (pSeriesSupMap J j).toSubmodule at ht
  rw [pSeriesSupMap_toSubmodule] at ht
  rcases Submodule.mem_sup.mp ht with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
  rw [add_lie]
  have ha' : a ∈ pSeries J j := ha
  exact (pSeries J (j + 1)).add_mem
    (lie_pSeries_le_pSeries_succ J j
      (LieSubmodule.lie_mem_lie ha' (LieSubmodule.mem_top y)))
    (lieBracketSpan_map_pSeries_le_pSeries_succ J j
      (Submodule.lie_mem_lieBracketSpan (Submodule.mem_map_of_mem hb) trivial))

/-- Every `(p_j + J p_j) / (p_{j+1} + J p_{j+1})` is contained in the center of
`L ⧸ (p_{j+1} + J p_{j+1})`. -/
theorem map_mkQ_pSeriesSupMap_le_center (J : Module.End ℝ L) (j : ℕ) :
    LieIdeal.map (LieIdeal.mkQ (pSeriesSupMap J (j + 1))) (pSeriesSupMap J j) ≤
      LieAlgebra.center ℝ (L ⧸ pSeriesSupMap J (j + 1)) := by
  set I : LieIdeal ℝ L := pSeriesSupMap J (j + 1)
  intro q hq
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective I.surjective_mkQ] at hq
  rcases hq with ⟨x, hx, rfl⟩
  rw [LieModule.mem_maxTrivSubmodule]
  intro q'
  obtain ⟨y, rfl⟩ := I.surjective_mkQ q'
  rw [LieHom.coe_toLinearMap, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero, ← lie_skew]
  have hx' : x ∈ pSeriesSupMap J j := hx
  exact I.neg_mem (pSeries_le_pSeriesSupMap J (j + 1)
    (lie_pSeriesSupMap_le_pSeries_succ J j
      (LieSubmodule.lie_mem_lie hx' (LieSubmodule.mem_top y))))

end IntermediateSeries

/-! ### 2. Characterization of Nilpotent Complex Structures via `pSeries` and `jInvDescending` -/

section Characterization

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma pSeriesSupMap_eq_bot_of_pSeries_eq_bot (J : Module.End ℝ L) {m : ℕ}
    (hm : pSeries J m = ⊥) : pSeriesSupMap J m = ⊥ := by
  apply LieSubmodule.toSubmodule_injective
  rw [pSeriesSupMap_toSubmodule, hm, LieSubmodule.bot_toSubmodule, Submodule.map_bot, bot_sup_eq]

private lemma pSeriesSupMap_sub_le_jInvAscending {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {m : ℕ}
    (hm : pSeries J m = ⊥) :
    ∀ s ≤ m, pSeriesSupMap J (m - s) ≤ jInvAscending hJ s := fun s hs ↦ by
  induction s with
  | zero =>
    rw [Nat.sub_zero, pSeriesSupMap_eq_bot_of_pSeries_eq_bot J hm, jInvAscending_zero]
  | succ s ih =>
    have ih_s := ih (Nat.le_of_succ_le hs)
    have hsucc : m - s = (m - (s + 1)) + 1 := by omega
    intro x hx
    rw [mem_jInvAscending_succ_iff]
    intro y
    have hJx : J x ∈ pSeriesSupMap J (m - (s + 1)) := pSeriesSupMap_invt J hJ.1 (m - (s + 1)) hx
    have hbr1 : ⁅x, y⁆ ∈ pSeries J ((m - (s + 1)) + 1) :=
      lie_pSeriesSupMap_le_pSeries_succ J _ (LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top y))
    have hbr2 : ⁅J x, y⁆ ∈ pSeries J ((m - (s + 1)) + 1) :=
      lie_pSeriesSupMap_le_pSeries_succ J _ (LieSubmodule.lie_mem_lie hJx (LieSubmodule.mem_top y))
    refine ⟨ih_s (hsucc ▸ pSeries_le_pSeriesSupMap J _ hbr1),
      ih_s (hsucc ▸ pSeries_le_pSeriesSupMap J _ hbr2)⟩

private lemma pSeries_pred_le_jInvAscending_of_top {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (htop : jInvAscending hJ (j₀ - 1) = ⊤) :
    ∀ s : ℕ, 1 ≤ s → s ≤ j₀ → pSeries J (s - 1) ≤ jInvAscending hJ (j₀ - s) := by
  intro s hs1 hs2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  induction r with
  | zero =>
    rw [Nat.zero_add, Nat.sub_self, pSeries_zero, htop]
  | succ r ih =>
    have hlt : r + 1 ≤ j₀ := by omega
    have ih_r := ih (by omega) hlt
    have hsub : r + 1 + 1 - 1 = (r + 1 - 1) + 1 := by omega
    have hsucc : j₀ - (r + 1) = (j₀ - (r + 1 + 1)) + 1 := by omega
    intro x hx
    change x ∈ (pSeries J (r + 1 + 1 - 1)).toSubmodule at hx
    rw [hsub, pSeries_succ_toSubmodule] at hx
    have hle1 : Submodule.lieBracketSpan (pSeries J (r + 1 - 1)).toSubmodule ⊤ ≤
        (jInvAscending hJ (j₀ - (r + 1 + 1))).toSubmodule := by
      rw [Submodule.lieBracketSpan_le]
      intro u hu y _
      have hu' : u ∈ jInvAscending hJ ((j₀ - (r + 1 + 1)) + 1) := hsucc ▸ ih_r hu
      exact ((mem_jInvAscending_succ_iff hJ _ u).mp hu' y).1
    have hle2 : Submodule.lieBracketSpan ((pSeries J (r + 1 - 1)).toSubmodule.map J) ⊤ ≤
        (jInvAscending hJ (j₀ - (r + 1 + 1))).toSubmodule := by
      rw [Submodule.lieBracketSpan_le]
      rintro _ ⟨u, hu, rfl⟩ y _
      have hu' : u ∈ jInvAscending hJ ((j₀ - (r + 1 + 1)) + 1) := hsucc ▸ ih_r hu
      exact ((mem_jInvAscending_succ_iff hJ _ u).mp hu' y).2
    exact sup_le hle1 hle2 hx

private lemma jInvDescending_sub_le_jInvAscending {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (hbot : jInvDescending J hJ.1 j₀ = ⊥) :
    ∀ s ≤ j₀, jInvDescending J hJ.1 (j₀ - s) ≤ jInvAscending hJ s := fun s hs ↦ by
  induction s with
  | zero => rw [Nat.sub_zero, hbot, jInvAscending_zero]
  | succ s ih =>
    have ih_s := ih (Nat.le_of_succ_le hs)
    have hsucc : j₀ - s = (j₀ - (s + 1)) + 1 := by omega
    intro x hx
    rw [mem_jInvAscending_succ_iff]
    intro y
    have hJx : J x ∈ jInvDescending J hJ.1 (j₀ - (s + 1)) :=
      jInvDescending_invt J hJ.1 (j₀ - (s + 1)) hx
    have hbr1 : ⁅x, y⁆ ∈ jInvDescending J hJ.1 ((j₀ - (s + 1)) + 1) := by
      change ⁅x, y⁆ ∈ (jInvDescending J hJ.1 ((j₀ - (s + 1)) + 1)).toSubmodule
      rw [jInvDescending_succ_toSubmodule]
      exact Submodule.mem_sup_left (LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top y))
    have hbr2 : ⁅J x, y⁆ ∈ jInvDescending J hJ.1 ((j₀ - (s + 1)) + 1) := by
      change ⁅J x, y⁆ ∈ (jInvDescending J hJ.1 ((j₀ - (s + 1)) + 1)).toSubmodule
      rw [jInvDescending_succ_toSubmodule]
      exact Submodule.mem_sup_left (LieSubmodule.lie_mem_lie hJx (LieSubmodule.mem_top y))
    exact ⟨ih_s (hsucc ▸ hbr1), ih_s (hsucc ▸ hbr2)⟩

private lemma jInvDescending_pred_le_jInvAscending_of_top {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (htop : jInvAscending hJ (j₀ - 1) = ⊤) :
    ∀ s : ℕ, 1 ≤ s → s ≤ j₀ → jInvDescending J hJ.1 (s - 1) ≤ jInvAscending hJ (j₀ - s) := by
  intro s hs1 hs2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  induction r with
  | zero => rw [Nat.zero_add, Nat.sub_self, jInvDescending_zero, htop]
  | succ r ih =>
    have hlt : r + 1 ≤ j₀ := by omega
    have ih_r := ih (by omega) hlt
    have hsub : r + 1 + 1 - 1 = (r + 1 - 1) + 1 := by omega
    have hsucc : j₀ - (r + 1) = (j₀ - (r + 1 + 1)) + 1 := by omega
    have hbr : ⁅jInvDescending J hJ.1 (r + 1 - 1), (⊤ : LieIdeal ℝ L)⁆ ≤
        jInvAscending hJ (j₀ - (r + 1 + 1)) := by
      intro x hx
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ↦ add_mem)
        (fun c _ _ ↦ Submodule.smul_mem _ c) hx
      rintro _ ⟨u, hu, y, -, rfl⟩
      have hu' : u ∈ jInvAscending hJ ((j₀ - (r + 1 + 1)) + 1) := hsucc ▸ ih_r hu
      exact ((mem_jInvAscending_succ_iff hJ _ u).mp hu' y).1
    intro x hx
    change x ∈ (jInvDescending J hJ.1 (r + 1 + 1 - 1)).toSubmodule at hx
    rw [hsub, jInvDescending_succ_toSubmodule] at hx
    have hsup : (⁅jInvDescending J hJ.1 (r + 1 - 1), (⊤ : LieIdeal ℝ L)⁆).toSubmodule ⊔
        (⁅jInvDescending J hJ.1 (r + 1 - 1), (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J ≤
        (jInvAscending hJ (j₀ - (r + 1 + 1))).toSubmodule := by
      refine sup_le hbr ?_
      calc
        (⁅jInvDescending J hJ.1 (r + 1 - 1), (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J
          ≤ (jInvAscending hJ (j₀ - (r + 1 + 1))).toSubmodule.map J := Submodule.map_mono hbr
        _ = (jInvAscending hJ (j₀ - (r + 1 + 1))).toSubmodule :=
          map_eq_self_of_invtSubmodule hJ.1 (jInvAscending_invt hJ _)
    exact hsup hx

private lemma nontrivial_of_ideal_ne_bot (I : LieIdeal ℝ L) (hne : I ≠ ⊥) : Nontrivial L := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hne (Subsingleton.elim _ _)

/-- Three-way characterization of step-`j₀` nilpotent complex structures in terms of `d^j`,
`pSeries J`, and `jInvDescending J`. -/
theorem isNilpotentComplexOfStep_tfae {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j₀ : ℕ) :
    [IsNilpotentComplexOfStep hJ j₀,
      pSeries J j₀ = ⊥ ∧ pSeries J (j₀ - 1) ≠ ⊥,
      jInvDescending J hJ.1 j₀ = ⊥ ∧ jInvDescending J hJ.1 (j₀ - 1) ≠ ⊥].TFAE := by
  have h12 : IsNilpotentComplexOfStep hJ j₀ → pSeries J j₀ = ⊥ ∧ pSeries J (j₀ - 1) ≠ ⊥ := by
    intro hj₀
    obtain ⟨hj₀_pos, _, hj₀_ne⟩ := (isNilpotentComplexOfStep_iff hJ j₀).mp hj₀
    have hp0 : pSeries J j₀ = ⊥ := by
      have hpred : pSeriesSupMap J (j₀ - 1) ≤ jInvAscending hJ 1 :=
        (pSeriesSupMap_le_jInvDescending J hJ.1 (j₀ - 1)).trans
          (jInvDescending_pred_le_jInvAscending_one hJ hj₀)
      have hbr_le : pSeries J j₀ ≤ ⊥ := by
        have heq : j₀ = (j₀ - 1) + 1 := by omega
        rw [heq]
        intro x hx
        change x ∈ (pSeries J ((j₀ - 1) + 1)).toSubmodule at hx
        rw [pSeries_succ_toSubmodule] at hx
        have ha : Submodule.lieBracketSpan (pSeries J (j₀ - 1)).toSubmodule ⊤ ≤
            (⊥ : Submodule ℝ L) := by
          rw [Submodule.lieBracketSpan_le]
          intro u hu y _
          have hu' : u ∈ jInvAscending hJ 1 := hpred (pSeries_le_pSeriesSupMap J (j₀ - 1) hu)
          have hmem := ((mem_jInvAscending_succ_iff hJ 0 u).mp hu' y).1
          rwa [jInvAscending_zero] at hmem
        have hb : Submodule.lieBracketSpan ((pSeries J (j₀ - 1)).toSubmodule.map J) ⊤ ≤
            (⊥ : Submodule ℝ L) := by
          rw [Submodule.lieBracketSpan_le]
          rintro _ ⟨u, hu, rfl⟩ y _
          have hu' : u ∈ jInvAscending hJ 1 := hpred (pSeries_le_pSeriesSupMap J (j₀ - 1) hu)
          have hmem := ((mem_jInvAscending_succ_iff hJ 0 u).mp hu' y).2
          rwa [jInvAscending_zero] at hmem
        exact sup_le ha hb hx
      exact eq_bot_iff.mpr hbr_le
    refine ⟨hp0, ?_⟩
    intro hp_bot
    have hsub := pSeriesSupMap_sub_le_jInvAscending hJ hp_bot (j₀ - 1) le_rfl
    rw [Nat.sub_self, pSeriesSupMap_zero] at hsub
    exact hj₀_ne (top_unique hsub)
  have h21 : pSeries J j₀ = ⊥ ∧ pSeries J (j₀ - 1) ≠ ⊥ → IsNilpotentComplexOfStep hJ j₀ := by
    rintro ⟨hp0, hp_ne⟩
    have hj₀ : 1 ≤ j₀ := by
      by_contra hlt
      have h0 : j₀ = 0 := by omega
      subst h0
      exact hp_ne hp0
    have := nontrivial_of_ideal_ne_bot _ hp_ne
    have hsub1 : pSeriesSupMap J 1 ≤ jInvAscending hJ (j₀ - 1) := by
      have h := pSeriesSupMap_sub_le_jInvAscending hJ hp0 (j₀ - 1) (Nat.sub_le j₀ 1)
      rwa [Nat.sub_sub_self hj₀] at h
    have hab : IsLieAbelian (L ⧸ jInvAscending hJ (j₀ - 1)) := by
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨x, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ u
      obtain ⟨y, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ v
      rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
      have hbr : ⁅x, y⁆ ∈ lowerCentralSeries ℝ L L 1 := by
        rw [lowerCentralSeries_one_eq_top_lie_top]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
      rw [← pSeries_one_eq_lowerCentralSeries_one J] at hbr
      exact hsub1 (pSeries_le_pSeriesSupMap J 1 hbr)
    obtain ⟨m, hm_le, hm⟩ := isNilpotentComplex_le_of_isLieAbelian_quot hJ hj₀ hab
    have hm_top : jInvAscending hJ m = ⊤ := ((isNilpotentComplexOfStep_iff hJ m).mp hm).2.1
    have htop : jInvAscending hJ j₀ = ⊤ :=
      top_unique (hm_top ▸ jInvAscending_mono hJ hm_le)
    refine (isNilpotentComplexOfStep_iff hJ j₀).mpr ⟨hj₀, htop, ?_⟩
    intro htop_pred
    have hle := pSeries_pred_le_jInvAscending_of_top hJ htop_pred j₀ hj₀ le_rfl
    rw [Nat.sub_self, jInvAscending_zero] at hle
    exact hp_ne (eq_bot_iff.mpr hle)
  have h13 : IsNilpotentComplexOfStep hJ j₀ →
      jInvDescending J hJ.1 j₀ = ⊥ ∧ jInvDescending J hJ.1 (j₀ - 1) ≠ ⊥ := by
    intro hj₀
    have hd0 : jInvDescending J hJ.1 j₀ = ⊥ := by
      have h := jInvDescending_le_jInvAscending hJ hj₀ j₀
      rw [Nat.sub_self, jInvAscending_zero] at h
      exact eq_bot_iff.mpr h
    refine ⟨hd0, ?_⟩
    intro hd_bot
    have hp_bot : pSeries J (j₀ - 1) = ⊥ :=
      eq_bot_iff.mpr ((pSeries_le_jInvDescending J hJ.1 (j₀ - 1)).trans hd_bot.le)
    exact (h12 hj₀).2 hp_bot
  have h31 : jInvDescending J hJ.1 j₀ = ⊥ ∧ jInvDescending J hJ.1 (j₀ - 1) ≠ ⊥ →
      IsNilpotentComplexOfStep hJ j₀ := by
    rintro ⟨hd0, hd_ne⟩
    have hj₀ : 1 ≤ j₀ := by
      by_contra hlt
      have h0 : j₀ = 0 := by omega
      subst h0
      exact hd_ne hd0
    have := nontrivial_of_ideal_ne_bot _ hd_ne
    have hsub1 : jInvDescending J hJ.1 1 ≤ jInvAscending hJ (j₀ - 1) := by
      have h := jInvDescending_sub_le_jInvAscending hJ hd0 (j₀ - 1) (Nat.sub_le j₀ 1)
      rwa [Nat.sub_sub_self hj₀] at h
    have hab : IsLieAbelian (L ⧸ jInvAscending hJ (j₀ - 1)) := by
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨x, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ u
      obtain ⟨y, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ v
      rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
      have hbr : ⁅x, y⁆ ∈ lowerCentralSeries ℝ L L 1 := by
        rw [lowerCentralSeries_one_eq_top_lie_top]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
      exact hsub1 (lowerCentralSeries_le_jInvDescending J hJ.1 1 hbr)
    obtain ⟨m, hm_le, hm⟩ := isNilpotentComplex_le_of_isLieAbelian_quot hJ hj₀ hab
    have hm_top : jInvAscending hJ m = ⊤ := ((isNilpotentComplexOfStep_iff hJ m).mp hm).2.1
    have htop : jInvAscending hJ j₀ = ⊤ :=
      top_unique (hm_top ▸ jInvAscending_mono hJ hm_le)
    refine (isNilpotentComplexOfStep_iff hJ j₀).mpr ⟨hj₀, htop, ?_⟩
    intro htop_pred
    have hle := jInvDescending_pred_le_jInvAscending_of_top hJ htop_pred j₀ hj₀ le_rfl
    rw [Nat.sub_self, jInvAscending_zero] at hle
    exact hd_ne (eq_bot_iff.mpr hle)
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 1 → 3 := h13
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Equivalence between step-`j₀` nilpotency of `J` and step-`j₀` vanishing of `pSeries J`. -/
theorem isNilpotentComplexOfStep_iff_pSeries_eq_bot {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j₀ : ℕ) :
    IsNilpotentComplexOfStep hJ j₀ ↔ pSeries J j₀ = ⊥ ∧ pSeries J (j₀ - 1) ≠ ⊥ :=
  (isNilpotentComplexOfStep_tfae hJ j₀).out 1 2

/-- Equivalence between step-`j₀` nilpotency of `J` and step-`j₀` vanishing of
`jInvDescending J`. -/
theorem isNilpotentComplexOfStep_iff_jInvDescending_eq_bot {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j₀ : ℕ) :
    IsNilpotentComplexOfStep hJ j₀ ↔
      jInvDescending J hJ.1 j₀ = ⊥ ∧ jInvDescending J hJ.1 (j₀ - 1) ≠ ⊥ :=
  (isNilpotentComplexOfStep_tfae hJ j₀).out 1 3

/-- Full chain `c_j + J c_j ≤ p_j + J p_j ≤ d_j ≤ d^{j₀ - j}` when `J` is nilpotent of step
`j₀`. -/
theorem lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {j₀ : ℕ} (hj₀ : IsNilpotentComplexOfStep hJ j₀) (j : ℕ) :
    (lowerCentralSeries ℝ L L j).toSubmodule ⊔ (lowerCentralSeries ℝ L L j).toSubmodule.map J ≤
        (pSeriesSupMap J j).toSubmodule ∧
      (pSeriesSupMap J j).toSubmodule ≤ (jInvDescending J hJ.1 j).toSubmodule ∧
      (jInvDescending J hJ.1 j).toSubmodule ≤ (jInvAscending hJ (j₀ - j)).toSubmodule := by
  refine ⟨sup_le ?_ ?_, pSeriesSupMap_le_jInvDescending J hJ.1 j,
    jInvDescending_le_jInvAscending hJ hj₀ j⟩
  · exact (lowerCentralSeries_le_pSeries J j).trans (pSeries_le_pSeriesSupMap J j)
  · exact (Submodule.map_mono (lowerCentralSeries_le_pSeries J j)).trans
      (by rw [pSeriesSupMap_toSubmodule]; exact le_sup_right)

/-- If `L` is nilpotent of step `k` and `J` preserves every `c_j`, then `p_j = c_j` for all `j`
and `J` is nilpotent of step `k`. -/
theorem pSeries_eq_lcs_and_isNilpotentComplexOfStep_of_invt_lcs {k : ℕ}
    (hk : IsNilpotentOfStep ℝ L k) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hinv : ∀ j : ℕ, (lowerCentralSeries ℝ L L j).toSubmodule ∈ Module.End.invtSubmodule J) :
    (∀ j : ℕ, pSeries J j = lowerCentralSeries ℝ L L j) ∧ IsNilpotentComplexOfStep hJ k := by
  have hp : ∀ j : ℕ, pSeries J j = lowerCentralSeries ℝ L L j := fun j ↦ by
    refine le_antisymm ?_ (lowerCentralSeries_le_pSeries J j)
    induction j with
    | zero => simp
    | succ j ih =>
      intro x hx
      change x ∈ (pSeries J (j + 1)).toSubmodule at hx
      rw [pSeries_succ_toSubmodule] at hx
      have hle1 : Submodule.lieBracketSpan (pSeries J j).toSubmodule ⊤ ≤
          (lowerCentralSeries ℝ L L (j + 1)).toSubmodule := by
        rw [Submodule.lieBracketSpan_le]
        intro u hu y _
        rw [lowerCentralSeries_succ, ← lie_skew]
        exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (ih hu))
      have hle2 : Submodule.lieBracketSpan ((pSeries J j).toSubmodule.map J) ⊤ ≤
          (lowerCentralSeries ℝ L L (j + 1)).toSubmodule := by
        rw [Submodule.lieBracketSpan_le]
        rintro _ ⟨u, hu, rfl⟩ y _
        have hJu : J u ∈ lowerCentralSeries ℝ L L j := hinv j (ih hu)
        rw [lowerCentralSeries_succ, ← lie_skew]
        exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hJu)
      exact sup_le hle1 hle2 hx
  refine ⟨hp, (isNilpotentComplexOfStep_iff_pSeries_eq_bot hJ k).mpr ?_⟩
  rw [hp k, hp (k - 1)]
  exact ((isNilpotentOfStep_iff ℝ L k).mp hk).2

/-- If `L` is nilpotent of step `k`, `J` is nilpotent of step `k`, and `c_{k - 1} = z`, then
`z` is `J`-invariant. -/
theorem center_invt_of_step_eq_of_lcs_pred_eq_center {k : ℕ} (hk : IsNilpotentOfStep ℝ L k)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hkJ : IsNilpotentComplexOfStep hJ k)
    (hz : lowerCentralSeries ℝ L L (k - 1) = LieAlgebra.center ℝ L) :
    (LieAlgebra.center ℝ L).toSubmodule ∈ Module.End.invtSubmodule J := by
  have hk_pos : 1 ≤ k := ((isNilpotentOfStep_iff ℝ L k).mp hk).1
  have hchain := lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending
    hJ hkJ (k - 1)
  have h1 : (lowerCentralSeries ℝ L L (k - 1)).toSubmodule.map J ≤
      (jInvAscending hJ (k - (k - 1))).toSubmodule :=
    le_sup_right.trans (hchain.1.trans (hchain.2.1.trans hchain.2.2))
  rw [Nat.sub_sub_self hk_pos, hz] at h1
  have h2 : (jInvAscending hJ 1).toSubmodule ≤ (LieAlgebra.center ℝ L).toSubmodule := by
    rw [← ucs_bot_one_eq_center]
    exact jInvAscending_le_ucs_bot hJ 1
  exact Submodule.map_le_iff_le_comap.mp (h1.trans h2)

/-- For a nilpotent complex structure `J` of step `j₀` and `1 ≤ j ≤ j₀`, `d_{j₀ - j}` is not
contained in `d^{j - 1}`. -/
theorem not_jInvDescending_sub_le_jInvAscending_pred {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (hj₀ : IsNilpotentComplexOfStep hJ j₀) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ j₀) :
    ¬ jInvDescending J hJ.1 (j₀ - j) ≤ jInvAscending hJ (j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  induction m with
  | zero =>
    rw [Nat.zero_add, Nat.sub_self, jInvAscending_zero, le_bot_iff]
    exact ((isNilpotentComplexOfStep_iff_jInvDescending_eq_bot hJ j₀).mp hj₀).2
  | succ m ih =>
    have ih_m := ih (Nat.le_add_left 1 m) (Nat.le_of_succ_le hj2)
    intro hle
    apply ih_m
    have hsucc : j₀ - (m + 1) = (j₀ - (m + 1 + 1)) + 1 := by omega
    have hsub : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
    have hbr : ⁅jInvDescending J hJ.1 (j₀ - (m + 1 + 1)), (⊤ : LieIdeal ℝ L)⁆ ≤
        jInvAscending hJ (m + 1 - 1) := by
      intro x hx
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ↦ add_mem)
        (fun c _ _ ↦ Submodule.smul_mem _ c) hx
      rintro _ ⟨u, hu, y, -, rfl⟩
      have hu' : u ∈ jInvAscending hJ ((m + 1 - 1) + 1) := hsub ▸ hle hu
      exact ((mem_jInvAscending_succ_iff hJ _ u).mp hu' y).1
    intro x hx
    change x ∈ (jInvDescending J hJ.1 (j₀ - (m + 1))).toSubmodule at hx
    rw [hsucc, jInvDescending_succ_toSubmodule] at hx
    have hsup : (⁅jInvDescending J hJ.1 (j₀ - (m + 1 + 1)), (⊤ : LieIdeal ℝ L)⁆).toSubmodule ⊔
        (⁅jInvDescending J hJ.1 (j₀ - (m + 1 + 1)), (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J ≤
        (jInvAscending hJ (m + 1 - 1)).toSubmodule := by
      refine sup_le hbr ?_
      calc
        (⁅jInvDescending J hJ.1 (j₀ - (m + 1 + 1)), (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J
          ≤ (jInvAscending hJ (m + 1 - 1)).toSubmodule.map J := Submodule.map_mono hbr
        _ = (jInvAscending hJ (m + 1 - 1)).toSubmodule :=
          map_eq_self_of_invtSubmodule hJ.1 (jInvAscending_invt hJ _)
    exact hsup hx

end Characterization

/-! ### 3. Center Dimension Bounds and Non-Nilpotency on Upper Triangular Matrices -/

section CenterBoundsAndExamples

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- On a finite-dimensional non-abelian Lie algebra with a nilpotent complex structure,
`2 ≤ dim z ≤ dim L - 2` (and in particular `dim z + 2 ≤ dim L`). -/
theorem finrank_center_bounds_of_isNilpotentComplex [FiniteDimensional ℝ L]
    (hnonab : ¬ IsLieAbelian L) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hnil : IsNilpotentComplex hJ) :
    2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L) ∧
      Module.finrank ℝ (LieAlgebra.center ℝ L) + 2 ≤ Module.finrank ℝ L ∧
      Module.finrank ℝ (LieAlgebra.center ℝ L) ≤ Module.finrank ℝ L - 2 := by
  have hne : jInvAscending hJ 1 ≠ ⊥ := jInvAscending_one_ne_bot_of_isNilpotentComplex hJ hnil
  have hd1_inv : (jInvAscending hJ 1).toSubmodule ∈ Module.End.invtSubmodule J :=
    jInvAscending_invt hJ 1
  have h2_d1 : 2 ≤ Module.finrank ℝ (jInvAscending hJ 1) :=
    two_le_finrank_of_invtSubmodule hJ.1 hd1_inv
      (fun hbot ↦ hne (LieSubmodule.toSubmodule_injective hbot))
  have hd1_le : (jInvAscending hJ 1).toSubmodule ≤ (LieAlgebra.center ℝ L).toSubmodule := by
    rw [← ucs_bot_one_eq_center]
    exact jInvAscending_le_ucs_bot hJ 1
  have hlow : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L) :=
    h2_d1.trans (Submodule.finrank_mono hd1_le)
  have hex : ∃ x y : L, ⁅x, y⁆ ≠ 0 := by
    by_contra! hzero
    exact hnonab ⟨hzero⟩
  obtain ⟨x, y, hxy⟩ := hex
  set W : Submodule ℝ L := Submodule.span ℝ {x, y}
  have hlin : LinearIndependent ℝ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • x + g 1 • y = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hx_br : g 0 • ⁅x, y⁆ = 0 := by
      have := congrArg (fun u ↦ ⁅u, y⁆) hsum
      simp only [add_lie, smul_lie, lie_self, smul_zero, add_zero, zero_lie] at this
      exact this
    have hy_br : g 1 • ⁅x, y⁆ = 0 := by
      have := congrArg (fun u ↦ ⁅x, u⁆) hsum
      simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, lie_zero] at this
      exact this
    fin_cases i
    · exact (smul_eq_zero.mp hx_br).resolve_right hxy
    · exact (smul_eq_zero.mp hy_br).resolve_right hxy
  have hdimW : Module.finrank ℝ W = 2 := by
    have hsp : W = Submodule.span ℝ (Set.range ![x, y]) := by
      have hset : ({x, y} : Set L) = Set.range ![x, y] := by
        ext z
        simp [eq_comm, or_comm]
      rw [← hset]
    rw [hsp, finrank_span_eq_card hlin, Fintype.card_fin]
  have hdisj : Disjoint W (LieAlgebra.center ℝ L).toSubmodule := by
    rw [Submodule.disjoint_def]
    intro z hzW hzZ
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hzW
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hzZ
    have h1 := hzZ x
    have h2 := hzZ y
    simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, add_zero] at h1 h2
    have hb : b = 0 := (smul_eq_zero.mp h1).resolve_right hxy
    have ha : a = 0 := by
      rw [← lie_skew y x, smul_neg, neg_eq_zero] at h2
      exact (smul_eq_zero.mp h2).resolve_right hxy
    simp [ha, hb]
  have hsum : Module.finrank ℝ ↥(W ⊔ (LieAlgebra.center ℝ L).toSubmodule) +
      Module.finrank ℝ ↥(W ⊓ (LieAlgebra.center ℝ L).toSubmodule) =
      Module.finrank ℝ W + Module.finrank ℝ (LieAlgebra.center ℝ L).toSubmodule :=
    Submodule.finrank_sup_add_finrank_inf_eq W (LieAlgebra.center ℝ L).toSubmodule
  rw [hdisj.eq_bot, finrank_bot, add_zero, hdimW] at hsum
  have hleL : 2 + Module.finrank ℝ (LieAlgebra.center ℝ L) ≤ Module.finrank ℝ L := by
    calc
      2 + Module.finrank ℝ (LieAlgebra.center ℝ L)
        = Module.finrank ℝ ↥(W ⊔ (LieAlgebra.center ℝ L).toSubmodule) := hsum.symm
      _ ≤ Module.finrank ℝ L := Submodule.finrank_le _
  exact ⟨hlow, by omega, by omega⟩

/-- If `dim z(L) = 1` on a finite-dimensional real Lie algebra `L`, then no complex structure on `L`
is nilpotent. -/
theorem not_isNilpotentComplex_of_finrank_center_eq_one [FiniteDimensional ℝ L]
    (hz1 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 1) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    ¬ IsNilpotentComplex hJ := by
  intro hnil
  by_cases hab : IsLieAbelian L
  · have htop : (LieAlgebra.center ℝ L).toSubmodule = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
      intro y
      exact hab.trivial y x
    have hdimL : Module.finrank ℝ L = 1 := by
      change Module.finrank ℝ (LieAlgebra.center ℝ L).toSubmodule = 1 at hz1
      rwa [htop, finrank_top] at hz1
    obtain ⟨m, hm⟩ := even_finrank_of_comp_self_eq_neg_id hJ.1
    omega
  · have hbounds := (finrank_center_bounds_of_isNilpotentComplex hab hJ hnil).1
    omega

end CenterBoundsAndExamples

section UpperTriangularExamples

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For `1 ≤ n`, the center of the `n × n` real upper triangular Lie algebra has dimension `1`
(spanned by the identity matrix). -/
theorem finrank_center_upperTriangular {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LieAlgebra.center ℝ (TauCeti.upperTriangular ℝ (Fin n))) = 1 := by
  let zeroFin : Fin n := ⟨0, hn⟩
  let oneU : TauCeti.upperTriangular ℝ (Fin n) :=
    ⟨1, TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ Matrix.one_apply_ne (ne_of_gt hij)⟩
  have h1_ne : oneU ≠ 0 := by
    intro h0
    have hval : (1 : Matrix (Fin n) (Fin n) ℝ) zeroFin zeroFin = 0 :=
      congrArg (fun A : TauCeti.upperTriangular ℝ (Fin n) ↦
        (A : Matrix (Fin n) (Fin n) ℝ) zeroFin zeroFin) h0
    simp at hval
  have hcenter_eq :
      (LieAlgebra.center ℝ (TauCeti.upperTriangular ℝ (Fin n))).toSubmodule =
        Submodule.span ℝ {oneU} := by
    refine le_antisymm ?_ ?_
    · intro A hA
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hA
      have hdiag : (A : Matrix (Fin n) (Fin n) ℝ).IsDiag := by
        intro i j hij
        let Eii : TauCeti.upperTriangular ℝ (Fin n) :=
          ⟨Matrix.single i i 1,
            TauCeti.diagonalCartan_le_upperTriangular (TauCeti.single_self_mem_diagonalCartan i 1)⟩
        have hbr := hA Eii
        have hent : (⁅Eii, A⁆ : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
          change ((⁅Eii, A⁆ : TauCeti.upperTriangular ℝ (Fin n)) :
            Matrix (Fin n) (Fin n) ℝ) i j = 0
          rw [hbr]
          rfl
        have hcalc : (⁅(Eii : Matrix (Fin n) (Fin n) ℝ),
            (A : Matrix (Fin n) (Fin n) ℝ)⁆) i j =
            ((Eii : Matrix (Fin n) (Fin n) ℝ) i i -
              (Eii : Matrix (Fin n) (Fin n) ℝ) j j) *
              (A : Matrix (Fin n) (Fin n) ℝ) i j :=
          TauCeti.lie_apply_of_mem_diagonalCartan
            (TauCeti.single_self_mem_diagonalCartan i 1) _ i j
        have hEii_eq : (Eii : Matrix (Fin n) (Fin n) ℝ) i i = 1 := by simp [Eii]
        have hEii_ne : (Eii : Matrix (Fin n) (Fin n) ℝ) j j = 0 := by
          simp [Eii, hij]
        rw [hEii_eq, hEii_ne, sub_zero, one_mul] at hcalc
        exact hcalc.symm.trans hent
      have hconst : ∀ i j : Fin n,
          (A : Matrix (Fin n) (Fin n) ℝ) i i = (A : Matrix (Fin n) (Fin n) ℝ) j j := by
        have hlt_eq : ∀ i j : Fin n, i < j →
            (A : Matrix (Fin n) (Fin n) ℝ) i i = (A : Matrix (Fin n) (Fin n) ℝ) j j := by
          intro i j hij
          let Eij : TauCeti.upperTriangular ℝ (Fin n) :=
            ⟨Matrix.single i j 1, TauCeti.single_mem_upperTriangular hij.le 1⟩
          have hbr : ⁅A, Eij⁆ = 0 := by
            rw [← lie_skew, hA Eij, neg_zero]
          have hcalc : (⁅(A : Matrix (Fin n) (Fin n) ℝ),
              (Eij : Matrix (Fin n) (Fin n) ℝ)⁆) i j =
              (A : Matrix (Fin n) (Fin n) ℝ) i i - (A : Matrix (Fin n) (Fin n) ℝ) j j := by
            rw [TauCeti.lie_single_of_mem_diagonalCartan
              (TauCeti.mem_diagonalCartan_iff_isDiag.mpr hdiag) i j 1]
            simp
          have hent : (⁅A, Eij⁆ : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
            change ((⁅A, Eij⁆ : TauCeti.upperTriangular ℝ (Fin n)) :
              Matrix (Fin n) (Fin n) ℝ) i j = 0
            rw [hbr]
            rfl
          exact sub_eq_zero.mp (hcalc.symm.trans hent)
        intro i j
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact hlt_eq i j hij
        · rfl
        · exact (hlt_eq j i hij).symm
      rw [Submodule.mem_span_singleton]
      refine ⟨(A : Matrix (Fin n) (Fin n) ℝ) zeroFin zeroFin, Subtype.ext ?_⟩
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [oneU, hconst zeroFin i]
      · simp [oneU, hij, hdiag hij]
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
      intro B
      apply Subtype.ext
      change (B : Matrix (Fin n) (Fin n) ℝ) * 1 - 1 * (B : Matrix (Fin n) (Fin n) ℝ) = 0
      simp
  change Module.finrank ℝ (LieAlgebra.center ℝ (TauCeti.upperTriangular ℝ (Fin n))).toSubmodule = 1
  rw [hcenter_eq, finrank_span_singleton h1_ne]

/-- For every `n : ℕ`, the Lie algebra of `n × n` real upper triangular matrices does not admit a
nilpotent complex structure. -/
theorem not_isNilpotentComplex_upperTriangular (n : ℕ)
    {J : Module.End ℝ (TauCeti.upperTriangular ℝ (Fin n))}
    (hJ : LinearMap.IsComplexLieStructure
      (LieAlgebra.lieBracket ℝ (TauCeti.upperTriangular ℝ (Fin n))) J) :
    ¬ IsNilpotentComplex hJ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro hnil
    obtain ⟨j₀, hj₀⟩ := (isNilpotentComplex_iff hJ).mp hnil
    exact ((isNilpotentComplexOfStep_iff hJ j₀).mp hj₀).2.2 (Subsingleton.elim _ _)
  · exact not_isNilpotentComplex_of_finrank_center_eq_one
      (finrank_center_upperTriangular hn) hJ

end UpperTriangularExamples

end Papers.arxiv_2202_02111
