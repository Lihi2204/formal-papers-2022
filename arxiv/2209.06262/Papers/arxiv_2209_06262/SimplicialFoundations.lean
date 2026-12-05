module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "Unifying Causal
   Inference and Reinforcement Learning using Higher-Order Category Theory", arXiv:2209.06262
   (v1), https://arxiv.org/abs/2209.06262. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Quasicategory.StrictSegal
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Simplicial Sets, Nerves, Fibrations, and Higher-Order Categories

This module formalizes the foundational theory of simplicial objects, nerves of categories,
lifting properties, Kan fibrations, simplicial homotopies, and quasicategories from
`arXiv:2209.06262v1` (`uci.tex`, Sections 2 and 3).

## Main declarations

* `simplexDelta_apply_lt`, `simplexDelta_apply_ge`, `simplexSigma_apply_le`,
  `simplexSigma_apply_gt`, `simplexDelta_val`, `simplexSigma_val`: explicit formulas for
  elementary coface maps `SimplexCategory.δ` and codegeneracy maps `SimplexCategory.σ`.
* `δ_comp_δ`, `σ_comp_σ`, `δ_comp_σ_of_le`, `δ_comp_σ_self`, `δ_comp_σ_succ`,
  `δ_comp_σ_of_gt`, `cosimplicial_delta_comp_sigma_lt`, `cosimplicial_delta_comp_sigma_gt`:
  repaired cosimplicial identities in `SimplexCategory`.
* `printedSigma`, `printedSigma_not_surjective_and_retraction_fails`,
  `cosimplicial_sigma_delta_lt_ne_sigma_sigma`, `nerve_not_covariant_via_d_s`: explicit
  counterexamples for the cosimplicial formula and nerve-variance discrepancies in the source
  text.
* `IsFaceComposite`, `IsDegeneracyComposite`, `isFaceComposite_iff_mono`,
  `isDegeneracyComposite_iff_epi`, `simplexCategory_epi_mono_factorization`,
  `simplexGenRel_factorization`: epi-mono and generator factorizations in `SimplexCategory`.
* `nerveFunctor_fullyFaithful`, `functorEquivNerveHom`, `catHomEquivNerveHom`,
  `nerveMap_bijective`: full faithfulness of the nerve functor (`Cat` and `Functor` bijections).
* `hoFunctor_nerveFunctor_adjunction`, `nerveAdjunction_counit_isIso`,
  `truncation_two_map_boundary_three_isIso`, `hoFunctor_lossy_boundary_three`:
  the adjunction `hoFunctor ⊣ nerveFunctor`, lossless right adjoint, and lossiness of `hoFunctor`
  above dimension `2` (`∂Δ[3].ι` becomes an isomorphism under `hoFunctor`).
* `nerve_d0`, `nerve_d0_eq`, `nerve_dn`, `nerve_dn_eq`, `nerve_di`, `nerve_si`,
  `mem_nerve_degenerate_iff`: explicit face/degeneracy formulas and degeneracy criterion on
  `CategoryTheory.nerve C`.
* `simplexEquivMapFromStdSimplex`, `subcomplex_of_closed_δ_σ`, `boundary_mem_iff_not_surjective`,
  `horn_mem_iff_not_subset_insert`: Yoneda identification of `n`-simplices with maps from `Δ[n]`,
  subcomplexes closed under faces/degeneracies, boundaries, and horns.
* `surjective_iff_hasLiftingProperty_empty_punit`,
  `injective_iff_hasLiftingProperty_bool_punit`, `kanFibration_iff_forall_horn`,
  `kanComplex_iff_fibration_to_stdSimplex_zero`, `fibration_of_isIso`, `fibration_of_retract`:
  lifting-property characterizations and Kan fibration examples.
* `leftHomotopyι₀`, `leftHomotopyι₁`, `homotopyEquivLeftHomotopy`: equivalence between
  `SSet.Homotopy` (`X ⊗ Δ[1] ⟶ Y`) and `Δ[1] ⊗ X ⟶ Y` homotopies via braiding.
* `quasicategory_of_kanComplex`, `propertyC_iff_isStrictSegal`, `propertyC_iff_exists_iso_nerve`,
  `quasicategory_of_propertyC`, and concrete witnesses on `Δ[1]`, `Λ[2, 1]`, `∂Δ[2]`, and
  `SSet.singReal`.

## Source correspondence

Corresponds to Sections 2 and 3 of `uci.tex` (`arXiv:2209.06262v1`,
lines 200-626 and 882):
* Section 2 (Simplicial Objects, lines 201-303): `simplexDelta_apply_lt`, `simplexDelta_apply_ge`,
  `simplexSigma_apply_le`, `simplexSigma_apply_gt`, `δ_comp_δ`, `σ_comp_σ`, `δ_comp_σ_of_le`,
  `δ_comp_σ_self`, `δ_comp_σ_succ`, `δ_comp_σ_of_gt`, `cosimplicial_delta_comp_sigma_lt`,
  `simplexCategory_epi_mono_factorization`, `simplexGenRel_factorization`,
  `simplex_tikz_factorization_example`, `simplexEquivMapFromStdSimplex`.
* Section 2.1 (Definitions 1-7, Theorem 1, Examples 1-4, lines 307-430, 882):
  `coyonedaFunctor`, `yonedaFunctor`, `full_and_faithful_iff_map_bijective`,
  `adjunction_homEquiv`, `nerve_obj_zero_equiv`, `nerve_obj_one_equiv`, `nerve_obj_n_eq`,
  `nerveFunctor_fullyFaithful`, `functorEquivNerveHom`, `catHomEquivNerveHom`,
  `hoFunctor_nerveFunctor_adjunction`, `nerveAdjunction_counit_isIso`,
  `hoFunctor_lossy_boundary_three`, `nerve_d0`, `nerve_dn`, `nerve_di`, `nerve_si`,
  `mem_nerve_degenerate_iff`, `nerve_not_covariant_via_d_s`.
* Section 3.1 (Definitions 8-17, Examples 5-6, lines 440-568):
  `stdSimplex_obj_equiv`, `simplexEquivMapFromStdSimplex`, `stdSimplex_zero_terminal`,
  `subcomplex_of_closed_δ_σ`,
  `boundary_mem_iff_not_surjective`, `horn_mem_iff_not_subset_insert`,
  `horn_two_mem_δ_iff`, `hasLiftingProperty_iff_rlp_singleton`,
  `surjective_iff_hasLiftingProperty_empty_punit`,
  `injective_iff_hasLiftingProperty_bool_punit`, `retract_of_iso`,
  `retractArrow_preserved_by_functor`, `rlp_isStableUnderRetracts`.
* Section 3.2 (Definition 18-19, Examples 7-9, lines 572-600):
  `kanFibration_iff_forall_horn`, `kanComplex_iff_fibration_to_stdSimplex_zero`,
  `fibration_of_isIso`, `fibration_of_retract`, `homotopyEquivLeftHomotopy`.
* Section 3.3 (Definition 20, Properties K and C, lines 607-625):
  `quasicategory_of_kanComplex`, `propertyC_iff_isStrictSegal`, `propertyC_iff_exists_iso_nerve`,
  `quasicategory_of_propertyC`, `witness_stdSimplex_one`, `witness_horn_two_one`,
  `witness_boundary_two`, `witness_singReal`.

## Formalization Notes

* `uci.tex` lines 281-288 (`arXiv:2209.06262v1`): the displayed formula for `\sigma_j(k)` prints
  `j` (rather than `k`) for `0 ≤ k ≤ j`. `printedSigma_not_surjective_and_retraction_fails`
  shows that for `n = 1, j = 1` the printed map fails surjectivity (omitting `0`) and fails the
  simplicial identity `\sigma_1 ∘ \delta_1 = 1_{[1]}`; `simplexSigma_apply_le` and
  `simplexSigma_apply_gt` give the standard formula.
* `uci.tex` lines 295-302 (`arXiv:2209.06262v1`): the displayed cosimplicial identities for
  `\sigma_j ∘ \delta_i` in the branches `i < j` and `i > j + 1` print composites of two `\sigma`
  maps (`\sigma_i ∘ \sigma_{j+1}` and `\sigma_{i-1} ∘ \sigma_j`) rather than `\delta ∘ \sigma`.
  `cosimplicial_sigma_delta_lt_ne_sigma_sigma` proves that `\delta i ≫ \sigma j` is never an
  epimorphism when `i < j` or `i > j + 1` (including concrete cases on `[1]` and `[2]`), whereas
  every composite `\sigma a ≫ \sigma b` is an epimorphism; `cosimplicial_delta_comp_sigma_lt`
  and `cosimplicial_delta_comp_sigma_gt` state the standard identities.
* `uci.tex` lines 308 and 360 (`arXiv:2209.06262v1`): the nerve `N_\bullet(C)` is described as a
  covariant functor `\Delta \to \mathrm{Set}` assigning `N_n(\sigma_j) = d_j` and
  `N_n(\delta_i) = s_i`. `nerve_not_covariant_via_d_s` shows on `Fin 2` that even though
  `\delta_0 ≫ \sigma_1 = \sigma_0 ≫ \delta_0` in `\Delta`, `d_1 (s_0 x) ≠ s_0 (d_0 x)` on `0 ⟶ 1`,
  whereas `nerve C` is contravariant (`\Delta^{\mathrm{op}} \to \mathrm{Type}`).
-/

@[expose] public section

namespace Papers.arxiv_2209_06262

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe v u

/-! ### 1. Simplicial category `Δ`: coface/codegeneracy formulas, identities, and errata -/

section SimplexCategoryFormulas

/-- Coface evaluation below the skipped index: when `j.castSucc < i`, `(SimplexCategory.δ i) j`
equals `j.castSucc`. -/
theorem simplexDelta_apply_lt {n : ℕ} (i : Fin (n + 2)) {j : Fin (n + 1)}
    (h : j.castSucc < i) :
    (SimplexCategory.δ i).toOrderHom j = j.castSucc :=
  Fin.succAbove_of_castSucc_lt i j h

/-- Coface evaluation at or above the skipped index: when `i ≤ j.castSucc`,
`(SimplexCategory.δ i) j` equals `j.succ`. -/
theorem simplexDelta_apply_ge {n : ℕ} (i : Fin (n + 2)) {j : Fin (n + 1)}
    (h : i ≤ j.castSucc) :
    (SimplexCategory.δ i).toOrderHom j = j.succ :=
  Fin.succAbove_of_le_castSucc i j h

/-- Piecewise natural-number value of the elementary coface map `SimplexCategory.δ i`. -/
theorem simplexDelta_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom j : ℕ) = if j.1 < i.1 then j.1 else j.1 + 1 := by
  by_cases h : j.castSucc < i
  · have hlt : j.1 < i.1 := h
    rw [simplexDelta_apply_lt i h, Fin.val_castSucc]
    split_ifs
    rfl
  · have hge : i ≤ j.castSucc := not_lt.mp h
    have hnlt : ¬ j.1 < i.1 := not_lt.mpr hge
    rw [simplexDelta_apply_ge i hge, Fin.val_succ]
    split_ifs
    rfl

/-- Codegeneracy evaluation at or below the repeated index: when `k ≤ j.castSucc`,
`(SimplexCategory.σ j) k` equals `k.castPred`. -/
theorem simplexSigma_apply_le {n : ℕ} (j : Fin (n + 1)) {k : Fin (n + 2)}
    (h : k ≤ j.castSucc) :
    (SimplexCategory.σ j).toOrderHom k =
      k.castPred (Fin.ne_last_of_lt (h.trans_lt (Fin.castSucc_lt_last j))) :=
  Fin.predAbove_of_le_castSucc j k h

/-- Codegeneracy evaluation strictly above the repeated index: when `j.castSucc < k`,
`(SimplexCategory.σ j) k` equals `k.pred`. -/
theorem simplexSigma_apply_gt {n : ℕ} (j : Fin (n + 1)) {k : Fin (n + 2)}
    (h : j.castSucc < k) :
    (SimplexCategory.σ j).toOrderHom k = k.pred (Fin.ne_zero_of_lt h) :=
  Fin.predAbove_of_castSucc_lt j k h

/-- Piecewise natural-number value of the elementary codegeneracy map `SimplexCategory.σ j`. -/
theorem simplexSigma_val {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ((SimplexCategory.σ j).toOrderHom k : ℕ) = if k.1 ≤ j.1 then k.1 else k.1 - 1 := by
  by_cases h : k ≤ j.castSucc
  · have hle : k.1 ≤ j.1 := h
    rw [simplexSigma_apply_le j h, Fin.coe_castPred]
    split_ifs
    rfl
  · have hgt : j.castSucc < k := not_le.mp h
    have hnle : ¬ k.1 ≤ j.1 := not_le.mpr hgt
    rw [simplexSigma_apply_gt j hgt, Fin.val_pred]
    split_ifs
    rfl

/-- First cosimplicial identity in `SimplexCategory`: for `i ≤ j`,
`δ i ≫ δ j.succ = δ j ≫ δ i.castSucc`. -/
theorem δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    SimplexCategory.δ i ≫ SimplexCategory.δ j.succ =
      SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc :=
  SimplexCategory.δ_comp_δ h

/-- Fifth cosimplicial identity in `SimplexCategory`: for `i ≤ j`,
`σ i.castSucc ≫ σ j = σ j.succ ≫ σ i`. -/
theorem σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    SimplexCategory.σ i.castSucc ≫ SimplexCategory.σ j =
      SimplexCategory.σ j.succ ≫ SimplexCategory.σ i :=
  SimplexCategory.σ_comp_σ h

/-- Second cosimplicial identity in `SimplexCategory`: for `i ≤ j.castSucc`,
`δ i.castSucc ≫ σ j.succ = σ j ≫ δ i`. -/
theorem δ_comp_σ_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (h : i ≤ j.castSucc) :
    SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ j.succ =
      SimplexCategory.σ j ≫ SimplexCategory.δ i :=
  SimplexCategory.δ_comp_σ_of_le h

/-- Third cosimplicial identity (first part) in `SimplexCategory`: `δ i.castSucc ≫ σ i = 𝟙`. -/
theorem δ_comp_σ_self {n : ℕ} {i : Fin (n + 1)} :
    SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ i = 𝟙 ⦋n⦌ :=
  SimplexCategory.δ_comp_σ_self

/-- Third cosimplicial identity (second part) in `SimplexCategory`: `δ i.succ ≫ σ i = 𝟙`. -/
theorem δ_comp_σ_succ {n : ℕ} {i : Fin (n + 1)} :
    SimplexCategory.δ i.succ ≫ SimplexCategory.σ i = 𝟙 ⦋n⦌ :=
  SimplexCategory.δ_comp_σ_succ

/-- Fourth cosimplicial identity in `SimplexCategory`: for `j.castSucc < i`,
`δ i.succ ≫ σ j.castSucc = σ j ≫ δ i`. -/
theorem δ_comp_σ_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (h : j.castSucc < i) :
    SimplexCategory.δ i.succ ≫ SimplexCategory.σ j.castSucc =
      SimplexCategory.σ j ≫ SimplexCategory.δ i :=
  SimplexCategory.δ_comp_σ_of_gt h

/-- Repaired cosimplicial identity for `i < j`: `δ i ≫ σ j = σ (j - 1) ≫ δ i`. -/
theorem cosimplicial_delta_comp_sigma_lt {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (hij : i.1 < j.1) :
    SimplexCategory.δ i ≫ SimplexCategory.σ j =
      SimplexCategory.σ (j.pred (Fin.ne_zero_of_lt (show (0 : Fin (n + 2)) < j from
          Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)))) ≫
        SimplexCategory.δ (i.castPred (Fin.ne_last_of_lt (show i < Fin.last (n + 2) from
          Fin.lt_def.mpr (by simp only [Fin.val_last]; have := j.isLt; omega)))) := by
  obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last
    (Fin.ne_last_of_lt (show i < Fin.last (n + 2) from
      Fin.lt_def.mpr (by simp only [Fin.val_last]; have := j.isLt; omega)))
  obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero
    (Fin.ne_zero_of_lt (show (0 : Fin (n + 2)) < j from
      Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)))
  simp only [Fin.pred_succ, Fin.castPred_castSucc]
  exact SimplexCategory.δ_comp_σ_of_le (Fin.le_def.mpr (by
    change i'.1 ≤ j'.1
    have hlt : i'.castSucc.1 < j'.succ.1 := hij
    simp only [Fin.val_castSucc, Fin.val_succ] at hlt
    omega))

/-- Repaired cosimplicial identity for `j + 1 < i`: `δ i ≫ σ j = σ j ≫ δ (i - 1)`. -/
theorem cosimplicial_delta_comp_sigma_gt {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (hji : j.1 + 1 < i.1) :
    SimplexCategory.δ i ≫ SimplexCategory.σ j =
      SimplexCategory.σ (j.castPred (Fin.ne_last_of_lt (show j < Fin.last (n + 1) from
          Fin.lt_def.mpr (by simp only [Fin.val_last]; have := i.isLt; omega)))) ≫
        SimplexCategory.δ (i.pred (Fin.ne_zero_of_lt (show (0 : Fin (n + 3)) < i from
          Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)))) := by
  have hlt : j.succ < i := Fin.lt_def.mpr (by simpa [Fin.val_succ] using hji)
  rw [SimplexCategory.δ_comp_σ_of_gt' hlt]
  rfl

/-- The printed codegeneracy formula assigning `j` for `k ≤ j` and `k - 1` for `j < k`. -/
def printedSigma (n : ℕ) (j : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if k.1 ≤ j.1 then j else ⟨k.1 - 1, by omega⟩

/-- Definitional unfolding of `printedSigma`. -/
theorem printedSigma_def (n : ℕ) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    printedSigma n j k = if k.1 ≤ j.1 then j else ⟨k.1 - 1, by omega⟩ :=
  rfl

/-- Counterexample showing that for `n = 1` and `j = 1`, `printedSigma 1 1` is not surjective
(it misses `0`) and fails the simplicial retraction identity `σ₁ ∘ δ₁ = 1`. -/
theorem printedSigma_not_surjective_and_retraction_fails :
    ¬ Function.Surjective (printedSigma 1 1) ∧
      (0 : Fin 2) ∉ Set.range (printedSigma 1 1) ∧
      printedSigma 1 1 ((SimplexCategory.δ (1 : Fin 3)).toOrderHom 0) ≠ (0 : Fin 2) := by
  have hmiss : (0 : Fin 2) ∉ Set.range (printedSigma 1 1) := by
    rintro ⟨k, hk⟩
    fin_cases k <;> simp [printedSigma_def] at hk
  refine ⟨fun hsurj ↦ hmiss (hsurj 0), hmiss, ?_⟩
  decide

/-- Counterexample showing that `δ i ≫ σ j` in the `i < j` and `i > j + 1` branches is never an
epimorphism (hence never surjective and never equal to any composite `σ a ≫ σ b`), including
concrete cases in dimensions `1` and `2`. -/
theorem cosimplicial_sigma_delta_lt_ne_sigma_sigma :
    ¬ Epi (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)) ∧
    ¬ Epi (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.σ (1 : Fin 3)) ∧
    (∀ {m : ℕ} (a : Fin (m + 2)) (b : Fin (m + 1)),
      Epi (SimplexCategory.σ a ≫ SimplexCategory.σ b)) ∧
    (∀ {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)},
      i.1 < j.1 → ¬ Epi (SimplexCategory.δ i ≫ SimplexCategory.σ j)) ∧
    (∀ {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)},
      j.1 + 1 < i.1 → ¬ Epi (SimplexCategory.δ i ≫ SimplexCategory.σ j)) := by
  have hlt : ∀ {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)},
      i.1 < j.1 → ¬ Epi (SimplexCategory.δ i ≫ SimplexCategory.σ j) := by
    intro n i j hij hepi
    rw [cosimplicial_delta_comp_sigma_lt hij, SimplexCategory.epi_iff_surjective] at hepi
    obtain ⟨k, hk⟩ := hepi
      (i.castPred (Fin.ne_last_of_lt (show i < Fin.last (n + 2) from
        Fin.lt_def.mpr (by simp only [Fin.val_last]; have := j.isLt; omega))))
    exact Fin.succAbove_ne _ _ hk
  have hgt : ∀ {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)},
      j.1 + 1 < i.1 → ¬ Epi (SimplexCategory.δ i ≫ SimplexCategory.σ j) := by
    intro n i j hji hepi
    rw [cosimplicial_delta_comp_sigma_gt hji, SimplexCategory.epi_iff_surjective] at hepi
    obtain ⟨k, hk⟩ := hepi
      (i.pred (Fin.ne_zero_of_lt (show (0 : Fin (n + 3)) < i from
        Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega))))
    exact Fin.succAbove_ne _ _ hk
  refine ⟨hlt (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide),
    hlt (i := (0 : Fin 4)) (j := (1 : Fin 3)) (by decide),
    fun _ _ ↦ epi_comp _ _, @hlt, @hgt⟩

/-- Morphisms in `SimplexCategory` generated by elementary coface maps `SimplexCategory.δ`. -/
def IsFaceComposite : MorphismProperty SimplexCategory :=
  (MorphismProperty.ofHoms
    (fun x : Σ n : ℕ, Fin (n + 2) ↦ SimplexCategory.δ x.2)).multiplicativeClosure

/-- Morphisms in `SimplexCategory` generated by elementary codegeneracy maps
`SimplexCategory.σ`. -/
def IsDegeneracyComposite : MorphismProperty SimplexCategory :=
  (MorphismProperty.ofHoms
    (fun x : Σ n : ℕ, Fin (n + 1) ↦ SimplexCategory.σ x.2)).multiplicativeClosure

/-- Unfolding of `IsFaceComposite`. -/
theorem isFaceComposite_def :
    IsFaceComposite =
      (MorphismProperty.ofHoms
        (fun x : Σ n : ℕ, Fin (n + 2) ↦ SimplexCategory.δ x.2)).multiplicativeClosure :=
  rfl

/-- Unfolding of `IsDegeneracyComposite`. -/
theorem isDegeneracyComposite_def :
    IsDegeneracyComposite =
      (MorphismProperty.ofHoms
        (fun x : Σ n : ℕ, Fin (n + 1) ↦ SimplexCategory.σ x.2)).multiplicativeClosure :=
  rfl

/-- A morphism in `SimplexCategory` is a composite of elementary coface maps iff it is a
monomorphism (equivalently, injective). -/
theorem isFaceComposite_iff_mono {a b : SimplexCategory} (f : a ⟶ b) :
    IsFaceComposite f ↔ Mono f := by
  constructor
  · intro hf
    rw [isFaceComposite_def] at hf
    induction hf with
    | of _ h => rcases h with ⟨⟨_, i⟩⟩; infer_instance
    | id _ => infer_instance
    | comp_of _ _ _ hb _ =>
      rcases hb with ⟨⟨_, i⟩⟩
      exact mono_comp _ _
  · intro _
    rw [isFaceComposite_def]
    let W := (MorphismProperty.ofHoms
      (fun x : Σ n : ℕ, Fin (n + 2) ↦ SimplexCategory.δ x.2)).multiplicativeClosure
    have hδ : ∀ {n : ℕ} (i : Fin (n + 2)), W (SimplexCategory.δ i) := fun {n} i ↦
      MorphismProperty.multiplicativeClosure.of (SimplexCategory.δ i)
        ((MorphismProperty.ofHoms_iff _ _).mpr ⟨⟨n, i⟩, rfl⟩)
    exact SimplexCategory.mono_induction (motive := W)
      (fun _ ↦ W.id_mem _) (fun _ i h ↦ W.comp_mem _ _ h (hδ i)) f

/-- A morphism in `SimplexCategory` is a composite of elementary codegeneracy maps iff it is an
epimorphism (equivalently, surjective). -/
theorem isDegeneracyComposite_iff_epi {a b : SimplexCategory} (f : a ⟶ b) :
    IsDegeneracyComposite f ↔ Epi f := by
  constructor
  · intro hf
    rw [isDegeneracyComposite_def] at hf
    induction hf with
    | of _ h => rcases h with ⟨⟨_, i⟩⟩; infer_instance
    | id _ => infer_instance
    | comp_of _ _ _ hb _ =>
      rcases hb with ⟨⟨_, i⟩⟩
      exact epi_comp _ _
  · intro _
    rw [isDegeneracyComposite_def]
    let W := (MorphismProperty.ofHoms
      (fun x : Σ n : ℕ, Fin (n + 1) ↦ SimplexCategory.σ x.2)).multiplicativeClosure
    have hσ : ∀ {n : ℕ} (i : Fin (n + 1)), W (SimplexCategory.σ i) := fun {n} i ↦
      MorphismProperty.multiplicativeClosure.of (SimplexCategory.σ i)
        ((MorphismProperty.ofHoms_iff _ _).mpr ⟨⟨n, i⟩, rfl⟩)
    exact SimplexCategory.epi_induction (motive := W)
      (fun _ ↦ W.id_mem _) (fun _ i h ↦ W.comp_mem _ _ (hσ i) h) f

/-- Every morphism `f : ⦋m⦌ ⟶ ⦋n⦌` in `SimplexCategory` factors as a surjective degeneracy
composite followed by an injective coface composite. -/
theorem simplexCategory_epi_mono_factorization {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ∃ (k : ℕ) (e : ⦋m⦌ ⟶ ⦋k⦌) (g : ⦋k⦌ ⟶ ⦋n⦌),
      Epi e ∧ Function.Surjective e.toOrderHom ∧ IsDegeneracyComposite e ∧
      Mono g ∧ Function.Injective g.toOrderHom ∧ IsFaceComposite g ∧
      e ≫ g = f := by
  refine ⟨(image f).len, factorThruImage f, image.ι f, inferInstance, ?_, ?_,
    inferInstance, ?_, ?_, image.fac f⟩
  · exact SimplexCategory.epi_iff_surjective.mp inferInstance
  · exact (isDegeneracyComposite_iff_epi _).mpr inferInstance
  · exact SimplexCategory.mono_iff_injective.mp inferInstance
  · exact (isFaceComposite_iff_mono _).mpr inferInstance

/-- Presentation-level factorization in `SimplexCategoryGenRel` into a composite of degeneracies
followed by a composite of faces. -/
theorem simplexGenRel_factorization {x y : SimplexCategoryGenRel} (f : x ⟶ y) :
    ∃ (z : SimplexCategoryGenRel) (e : x ⟶ z) (m : z ⟶ y),
      SimplexCategoryGenRel.P_σ e ∧ SimplexCategoryGenRel.P_δ m ∧ f = e ≫ m := by
  obtain ⟨z, e, m, he, hm, fac⟩ := SimplexCategoryGenRel.exists_P_σ_P_δ_factorization f
  exact ⟨z, e, m, he, hm, fac⟩

/-- Concrete witness for the alternative coface/codegeneracy decomposition of a non-injective,
non-surjective monotone composite `⦋2⦌ ⟶ ⦋3⦌`:
`σ 1 ≫ δ 1 ≫ δ 2 = δ 1 ≫ σ 2 ≫ δ 2`. -/
theorem simplex_tikz_factorization_example :
    SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) ≫
        SimplexCategory.δ (2 : Fin 4) =
      SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.σ (2 : Fin 3) ≫
        SimplexCategory.δ (2 : Fin 4) := by
  decide

end SimplexCategoryFormulas

/-! ### 2. Functors, adjunctions, nerve embedding, and lossiness of `hoFunctor` -/

section FunctorsAndNerve

/-- Covariant representable functor `C(X, -) : C ⥤ Type v`. -/
abbrev coyonedaFunctor (C : Type u) [Category.{v} C] (X : C) : C ⥤ Type v :=
  coyoneda.obj (op X)

/-- Contravariant representable functor `C(-, X) : Cᵒᵖ ⥤ Type v`. -/
abbrev yonedaFunctor (C : Type u) [Category.{v} C] (X : C) : Cᵒᵖ ⥤ Type v :=
  yoneda.obj X

/-- A functor is both full and faithful iff it acts bijectively on every hom-set. -/
theorem full_and_faithful_iff_map_bijective {C : Type*} {D : Type*}
    [Category* C] [Category* D] (F : C ⥤ D) :
    (F.Full ∧ F.Faithful) ↔ ∀ X Y : C, Function.Bijective (F.map (X := X) (Y := Y)) := by
  constructor
  · rintro ⟨_, _⟩ X Y
    exact ⟨F.map_injective, F.map_surjective⟩
  · intro h
    exact ⟨⟨fun {X Y} ↦ (h X Y).2⟩, ⟨fun {X Y} ↦ (h X Y).1⟩⟩

/-- Adjoint functors `L ⊣ R` induce a natural bijection `(L.obj X ⟶ Y) ≃ (X ⟶ R.obj Y)`. -/
def adjunction_homEquiv {C : Type*} {D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : C) (Y : D) :
    (L.obj X ⟶ Y) ≃ (X ⟶ R.obj Y) :=
  adj.homEquiv X Y

/-- The `0`-simplices of `nerve C` are in bijection with the objects of `C`. -/
def nerve_obj_zero_equiv (C : Type u) [Category.{v} C] : (nerve C) _⦋0⦌ ≃ C :=
  nerveEquiv

/-- The `1`-simplices of `nerve C` are in bijection with the morphisms (`Arrow C`) of `C`. -/
def nerve_obj_one_equiv (C : Type u) [Category.{v} C] : (nerve C) _⦋1⦌ ≃ Arrow C :=
  ComposableArrows.arrowEquiv

/-- The `n`-simplices of `nerve C` are functors `Fin (n + 1) ⥤ C`. -/
theorem nerve_obj_n_eq (C : Type u) [Category.{v} C] (n : ℕ) :
    (nerve C) _⦋n⦌ = (Fin (n + 1) ⥤ C) :=
  rfl

/-- The nerve functor `Cat.{u, u} ⥤ SSet.{u}` is fully faithful. -/
noncomputable def nerveFunctor_fullyFaithful : nerveFunctor.{u, u}.FullyFaithful :=
  nerveFunctor.fullyfaithful

/-- Bijection `(C ⥤ D) ≃ (nerve C ⟶ nerve D)` induced by full faithfulness of the nerve
functor. -/
noncomputable def functorEquivNerveHom (C D : Type u) [Category.{u} C] [Category.{u} D] :
    (C ⥤ D) ≃ (nerve C ⟶ nerve D) :=
  (Functor.equivCatHom C D).trans nerveFunctor_fullyFaithful.homEquiv

/-- Evaluation of `functorEquivNerveHom C D` recovers `nerveMap`. -/
@[simp, grind =]
theorem functorEquivNerveHom_apply {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    functorEquivNerveHom C D F = nerveMap F :=
  rfl

/-- Bijection `Cat.Hom C D ≃ (nerve C ⟶ nerve D)` between morphisms in `Cat` and simplicial
maps between nerves. -/
noncomputable def catHomEquivNerveHom (C D : Cat.{u, u}) :
    Cat.Hom C D ≃ (nerve C ⟶ nerve D) :=
  nerveFunctor_fullyFaithful.homEquiv

/-- The map `F ↦ nerveMap F` from `C ⥤ D` to `nerve C ⟶ nerve D` is bijective. -/
theorem nerveMap_bijective (C D : Type u) [Category.{u} C] [Category.{u} D] :
    Function.Bijective (fun F : C ⥤ D ↦ nerveMap F) :=
  (functorEquivNerveHom C D).bijective

/-- The fundamental adjunction `hoFunctor ⊣ nerveFunctor` between the homotopy category functor
and the nerve functor. -/
noncomputable def hoFunctor_nerveFunctor_adjunction :
    SSet.hoFunctor.{u} ⊣ nerveFunctor.{u, u} :=
  nerveAdjunction

/-- The counit of `hoFunctor ⊣ nerveFunctor` is a natural isomorphism, reflecting that
`nerveFunctor` is a lossless (fully faithful) right adjoint. -/
theorem nerveAdjunction_counit_isIso : IsIso (nerveAdjunction.{u}.counit) :=
  inferInstance

/-- The boundary inclusion `∂Δ[3].ι : ∂Δ[3] ⟶ Δ[3]` becomes an isomorphism after `2`-truncation
because `∂Δ[3]` contains all simplices of dimension at most `2`. -/
theorem truncation_two_map_boundary_three_isIso :
    IsIso ((SSet.truncation 2).map (SSet.boundary.{u} 3).ι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨⟨m⟩, hm⟩⟩
  rw [isIso_iff_bijective]
  change Function.Bijective ((SSet.boundary.{u} 3).ι.app (op ⦋m⦌))
  have hm3 : m < 3 := by change m ≤ 2 at hm; omega
  have huniv : (SSet.boundary.{u} 3).obj (op ⦋m⦌) = Set.univ :=
    SSet.boundary_obj_eq_univ m 3 hm3
  constructor
  · intro x y hxy
    exact Subtype.ext hxy
  · intro y
    refine ⟨⟨y, by rw [huniv]; trivial⟩, rfl⟩

/-- The left adjoint `hoFunctor : SSet ⥤ Cat` is lossy above dimension `2`: `hoFunctor.map ∂Δ[3].ι`
is an isomorphism in `Cat`, even though `∂Δ[3].ι` is not an isomorphism and `∂Δ[3]` is not
isomorphic to `Δ[3]`. -/
theorem hoFunctor_lossy_boundary_three :
    IsIso (SSet.hoFunctor.map (SSet.boundary.{u} 3).ι) ∧
      ¬ IsIso (SSet.boundary.{u} 3).ι ∧
      IsEmpty ((SSet.boundary.{u} 3 : SSet.{u}) ≅ Δ[3]) := by
  have hiso_trunc : IsIso ((SSet.truncation 2).map (SSet.boundary.{u} 3).ι) :=
    truncation_two_map_boundary_three_isIso
  have hiso_ho : IsIso (SSet.hoFunctor.map (SSet.boundary.{u} 3).ι) := by
    change IsIso (SSet.Truncated.hoFunctor₂.map ((SSet.truncation 2).map (SSet.boundary.{u} 3).ι))
    infer_instance
  refine ⟨hiso_ho, fun hiso ↦ ?_, ⟨fun e ↦ ?_⟩⟩
  · have hsurj := (isIso_iff_bijective ((SSet.boundary.{u} 3).ι.app (op ⦋3⦌))).mp inferInstance |>.2
    obtain ⟨⟨y, hy⟩, hy_eq⟩ := hsurj (SSet.stdSimplex.objMk (m := op ⦋3⦌) OrderHom.id)
    change y = _ at hy_eq
    rw [hy_eq] at hy
    exact SSet.stdSimplex.notMem_boundary 3 hy
  · let x : (Δ[3] : SSet.{u}).nonDegenerate 3 :=
      ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋3⦌), SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 3⟩
    have hx := (SSet.nonDegenerateEquivOfIso.{u} e.symm).toFun x
    have hdim : SSet.HasDimensionLT (SSet.boundary.{u} 3) 3 := inferInstance
    have hdeg : (SSet.boundary.{u} 3 : SSet.{u}).nonDegenerate 3 = ∅ :=
      SSet.nonDegenerate_eq_empty_of_hasDimensionLT _ 3 3 le_rfl
    exact Set.eq_empty_iff_forall_notMem.mp hdeg hx.1 hx.2

/-- Counterexample showing that assigning `σ_j ↦ d_j` and `δ_i ↦ s_i` cannot define a covariant
functor `SimplexCategory ⥤ Type`: in `SimplexCategory`, `δ 0 ≫ σ 1 = σ 0 ≫ δ 0`, yet on the
non-identity `1`-simplex `0 ⟶ 1` of `nerve (Fin 2)` the covariant composition order gives
`d₁ (s₀ x) ≠ s₀ (d₀ x)`. -/
theorem nerve_not_covariant_via_d_s :
    (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)) ∧
    ((nerve (Fin 2)).δ (1 : Fin 3)
        ((nerve (Fin 2)).σ (0 : Fin 2)
          (ComposableArrows.mk₁ (homOfLE (by decide) : (0 : Fin 2) ⟶ 1))) ≠
      (nerve (Fin 2)).σ (0 : Fin 1)
        ((nerve (Fin 2)).δ (0 : Fin 2)
          (ComposableArrows.mk₁ (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)))) := by
  refine ⟨by decide, fun h ↦ ?_⟩
  have h0 : ((nerve (Fin 2)).δ (1 : Fin 3) ((nerve (Fin 2)).σ (0 : Fin 2)
      (ComposableArrows.mk₁ (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)))).obj 0 =
      ((nerve (Fin 2)).σ (0 : Fin 1) ((nerve (Fin 2)).δ (0 : Fin 2)
      (ComposableArrows.mk₁ (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)))).obj 0 :=
    congrArg (fun y : (nerve (Fin 2)) _⦋1⦌ ↦ y.obj 0) h
  change (0 : Fin 2) = (1 : Fin 2) at h0
  exact absurd h0 (by decide)

/-- The `0`-th face map on `nerve C` drops `C₀` and the first arrow (`x.δ₀`). -/
theorem nerve_d0_eq {C : Type u} [Category.{v} C] {n : ℕ} (x : (nerve C) _⦋n + 1⦌) :
    (nerve C).δ (0 : Fin (n + 2)) x = x.δ₀ :=
  rfl

/-- Explicit action of `(nerve C).δ 0` on objects and morphisms of a composable chain. -/
theorem nerve_d0 {C : Type u} [Category.{v} C] {n : ℕ} (x : (nerve C) _⦋n + 1⦌) :
    (∀ j : Fin (n + 1), ((nerve C).δ (0 : Fin (n + 2)) x).obj j = x.obj j.succ) ∧
      (∀ {a b : Fin (n + 1)} (hab : a ≤ b),
        ((nerve C).δ (0 : Fin (n + 2)) x).map (homOfLE hab) =
          x.map (homOfLE (Fin.succ_le_succ_iff.mpr hab))) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The `n`-th (last) face map on `nerve C` drops the terminal object and last arrow (`x.δlast`). -/
theorem nerve_dn_eq {C : Type u} [Category.{v} C] {n : ℕ} (x : (nerve C) _⦋n + 1⦌) :
    (nerve C).δ (Fin.last (n + 1)) x = x.δlast := by
  let xc : ComposableArrows C (n + 1) := x
  refine ComposableArrows.ext (fun j ↦ congrArg xc.obj (congrFun Fin.succAbove_last j))
    fun k hk ↦ ?_
  have hk' : k < n := hk
  have h0 : (Fin.last (n + 1)).succAbove ⟨k, by omega⟩ =
      (⟨k, by omega⟩ : Fin (n + 1)).castSucc :=
    congrFun Fin.succAbove_last _
  have h1 : (Fin.last (n + 1)).succAbove ⟨k + 1, by omega⟩ =
      (⟨k + 1, by omega⟩ : Fin (n + 1)).castSucc :=
    congrFun Fin.succAbove_last _
  change xc.map (homOfLE _) =
    eqToHom (congrArg xc.obj h0) ≫
      xc.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr (Fin.mk_le_mk.mpr (Nat.le_succ k)))) ≫
        eqToHom (congrArg xc.obj h1).symm
  have heq : (homOfLE (by
        exact (Fin.succAboveOrderEmb (Fin.last (n + 1))).monotone
          (Fin.mk_le_mk.mpr (Nat.le_succ k)) :
        (Fin.last (n + 1)).succAbove ⟨k, by omega⟩ ≤
          (Fin.last (n + 1)).succAbove ⟨k + 1, by omega⟩)) =
      eqToHom h0 ≫
        homOfLE (Fin.castSucc_le_castSucc_iff.mpr (Fin.mk_le_mk.mpr (Nat.le_succ k))) ≫
          eqToHom h1.symm :=
    Subsingleton.elim _ _
  rw [heq, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- Explicit action of `(nerve C).δ (Fin.last (n + 1))` on objects and morphisms of a composable
chain. -/
theorem nerve_dn {C : Type u} [Category.{v} C] {n : ℕ} (x : (nerve C) _⦋n + 1⦌) :
    (∀ j : Fin (n + 1), ((nerve C).δ (Fin.last (n + 1)) x).obj j = x.obj j.castSucc) ∧
      (∀ {a b : Fin (n + 1)} (hab : a ≤ b),
        ((nerve C).δ (Fin.last (n + 1)) x).map (homOfLE hab) =
          eqToHom (congrArg x.obj (congrFun Fin.succAbove_last a)) ≫
            x.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr hab)) ≫
              eqToHom (congrArg x.obj (congrFun Fin.succAbove_last b)).symm) := by
  refine ⟨fun j ↦ ?_, fun {a b} hab ↦ ?_⟩
  · change x.obj ((Fin.last (n + 1)).succAbove j) = x.obj j.castSucc
    rw [congrFun Fin.succAbove_last j]
  · let xc : ComposableArrows C (n + 1) := x
    change xc.map (homOfLE ((Fin.succAboveOrderEmb (Fin.last (n + 1))).monotone hab)) = _
    have hfa : Fin.succAboveOrderEmb (Fin.last (n + 1)) a = a.castSucc :=
      congrFun Fin.succAbove_last a
    have hfb : Fin.succAboveOrderEmb (Fin.last (n + 1)) b = b.castSucc :=
      congrFun Fin.succAbove_last b
    have heq : homOfLE ((Fin.succAboveOrderEmb (Fin.last (n + 1))).monotone hab) =
        eqToHom hfa ≫ homOfLE (Fin.castSucc_le_castSucc_iff.mpr hab) ≫ eqToHom hfb.symm :=
      Subsingleton.elim _ _
    rw [heq, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl

/-- Explicit action of an inner face `(nerve C).δ i` (`0 < i < Fin.last (n + 1)`): it deletes
vertex `i` and composes the incident arrows `(i - 1) ⟶ i ⟶ (i + 1)`. -/
theorem nerve_di {C : Type u} [Category.{v} C] {n : ℕ} (i : Fin (n + 2))
    (hi₀ : 0 < i) (hin : i < Fin.last (n + 1)) (x : (nerve C) _⦋n + 1⦌) :
    (∀ j : Fin (n + 1), j.castSucc < i → ((nerve C).δ i x).obj j = x.obj j.castSucc) ∧
      (∀ j : Fin (n + 1), i ≤ j.castSucc → ((nerve C).δ i x).obj j = x.obj j.succ) ∧
      let k₀ : Fin (n + 1) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Fin.lt_def.mp hin)⟩
      let k₁ : Fin (n + 1) := ⟨i.1, Fin.lt_def.mp hin⟩
      let a : Fin (n + 2) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      let c : Fin (n + 2) := ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hin)⟩
      ((nerve C).δ i x).map (homOfLE (Fin.mk_le_mk.mpr (Nat.sub_le i.1 1) : k₀ ≤ k₁)) =
        eqToHom (congrArg x.obj (show i.succAbove k₀ = a from by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by
            change i.1 - 1 < i.1; exact Nat.sub_lt (Fin.lt_def.mp hi₀) zero_lt_one))]
          rfl)) ≫
          x.map (homOfLE (Fin.mk_le_mk.mpr (Nat.sub_le i.1 1) : a ≤ i)) ≫
            x.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ i.1) : i ≤ c)) ≫
              eqToHom (congrArg x.obj (show c = i.succAbove k₁ from by
                rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by
                  change i.1 ≤ i.1; exact le_rfl))]
                rfl)) := by
  have hi_pos : 0 < i.1 := Fin.lt_def.mp hi₀
  have hi_lt : i.1 < n + 1 := Fin.lt_def.mp hin
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · change x.obj (i.succAbove j) = x.obj j.castSucc
    rw [Fin.succAbove_of_castSucc_lt i j hj]
  · change x.obj (i.succAbove j) = x.obj j.succ
    rw [Fin.succAbove_of_le_castSucc i j hj]
  · dsimp only
    let xc : ComposableArrows C (n + 1) := x
    let k₀ : Fin (n + 1) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi_lt⟩
    let k₁ : Fin (n + 1) := ⟨i.1, hi_lt⟩
    let a : Fin (n + 2) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    let c : Fin (n + 2) := ⟨i.1 + 1, Nat.succ_lt_succ hi_lt⟩
    have hleft : Fin.succAboveOrderEmb i k₀ = a := by
      change i.succAbove k₀ = a
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change i.1 - 1 < i.1; omega))]
      rfl
    have hright : Fin.succAboveOrderEmb i k₁ = c := by
      change i.succAbove k₁ = c
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change i.1 ≤ i.1; exact le_rfl))]
      rfl
    have hcomp : xc.map (homOfLE (show a ≤ c from Fin.mk_le_mk.mpr (by omega))) =
        xc.map (homOfLE (Fin.mk_le_mk.mpr (Nat.sub_le i.1 1) : a ≤ i)) ≫
          xc.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ i.1) : i ≤ c)) := by
      rw [← Functor.map_comp]
      rfl
    have hmap : ((nerve C).δ i x).map (homOfLE (Fin.mk_le_mk.mpr (Nat.sub_le i.1 1) : k₀ ≤ k₁)) =
        eqToHom (congrArg xc.obj hleft) ≫
          xc.map (homOfLE (show a ≤ c from Fin.mk_le_mk.mpr (by omega))) ≫
            eqToHom (congrArg xc.obj hright.symm) := by
      change xc.map (homOfLE ((Fin.succAboveOrderEmb i).monotone
        (Fin.mk_le_mk.mpr (Nat.sub_le i.1 1) : k₀ ≤ k₁))) = _
      have heq : homOfLE ((Fin.succAboveOrderEmb i).monotone
            (Fin.mk_le_mk.mpr (Nat.sub_le i.1 1) : k₀ ≤ k₁)) =
          eqToHom hleft ≫
            homOfLE (show a ≤ c from Fin.mk_le_mk.mpr (by omega)) ≫
              eqToHom hright.symm :=
        Subsingleton.elim _ _
      rw [heq, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change ((nerve C).δ i x).map _ =
      eqToHom (congrArg xc.obj hleft) ≫
        xc.map (homOfLE (Fin.mk_le_mk.mpr (Nat.sub_le i.1 1) : a ≤ i)) ≫
          xc.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ i.1) : i ≤ c)) ≫
            eqToHom (congrArg xc.obj hright.symm)
    rw [hmap, hcomp, Category.assoc]

/-- Explicit action of a degeneracy `(nerve C).σ i` on `nerve C`: it repeats `x.obj i` at
positions `i.castSucc` and `i.succ` and inserts the identity `𝟙 (x.obj i)`. -/
theorem nerve_si {C : Type u} [Category.{v} C] {n : ℕ} (i : Fin (n + 1)) (x : (nerve C) _⦋n⦌) :
    ((nerve C).σ i x).obj i.castSucc = x.obj i ∧
      ((nerve C).σ i x).obj i.succ = x.obj i ∧
      ((nerve C).σ i x).map (homOfLE i.castSucc_le_succ) =
        eqToHom (show ((nerve C).σ i x).obj i.castSucc = x.obj i from by
          change x.obj (i.predAbove i.castSucc) = x.obj i
          rw [Fin.predAbove_castSucc_self i]) ≫
          𝟙 (x.obj i) ≫
            eqToHom (show x.obj i = ((nerve C).σ i x).obj i.succ from by
              change x.obj i = x.obj (i.predAbove i.succ)
              rw [Fin.predAbove_succ_self i]) := by
  refine ⟨?_, ?_, ?_⟩
  · change x.obj (i.predAbove i.castSucc) = x.obj i
    rw [Fin.predAbove_castSucc_self i]
  · change x.obj (i.predAbove i.succ) = x.obj i
    rw [Fin.predAbove_succ_self i]
  · let xc : ComposableArrows C n := x
    change xc.map (homOfLE (i.predAboveOrderHom.monotone i.castSucc_le_succ)) = _
    have hpred₀ : i.predAboveOrderHom i.castSucc = i := Fin.predAbove_castSucc_self i
    have hpred₁ : i.predAboveOrderHom i.succ = i := Fin.predAbove_succ_self i
    have heq : homOfLE (i.predAboveOrderHom.monotone i.castSucc_le_succ) =
        eqToHom hpred₀ ≫ 𝟙 i ≫ eqToHom hpred₁.symm :=
      Subsingleton.elim _ _
    rw [heq, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id,
      eqToHom_map, eqToHom_map]
    rfl

private theorem nerve_σ_δ_succ_eq_self {C : Type u} [Category.{v} C] {n : ℕ}
    (x : ComposableArrows C (n + 1)) (i : Fin (n + 1)) (hobj : x.obj i.castSucc = x.obj i.succ)
    (hmap : x.map (homOfLE i.castSucc_le_succ) = eqToHom hobj) :
    (nerve C).σ i ((nerve C).δ i.succ x) = x := by
  have hφ : ∀ j : Fin (n + 2),
      i.succ.succAbove (i.predAbove j) = if j = i.succ then i.castSucc else j := by
    intro j
    split_ifs with hj
    · subst hj
      rw [Fin.predAbove_succ_self i, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
    · by_cases hle : j ≤ i.castSucc
      · rw [Fin.predAbove_of_le_castSucc _ _ hle,
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr (by
            simpa [Fin.le_def] using hle))]
        simp [Fin.castSucc_castPred]
      · have hlt : i.castSucc < j := not_le.mp hle
        have hgt : i.succ < j := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp hlt) (Ne.symm hj)
        rw [Fin.predAbove_of_castSucc_lt _ _ hlt,
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.mpr (by
            simpa [Fin.lt_def, Fin.val_pred] using hgt))]
        simp [Fin.succ_pred]
  have hobj_eq : ∀ j : Fin (n + 2),
      ((nerve C).σ i ((nerve C).δ i.succ x)).obj j = x.obj j := fun j ↦ by
    change x.obj (i.succ.succAbove (i.predAbove j)) = x.obj j
    rw [hφ j]
    split_ifs with hj
    · subst hj; exact hobj
    · rfl
  refine ComposableArrows.ext hobj_eq fun k hk ↦ ?_
  let k0 : Fin (n + 2) := ⟨k, Nat.lt_trans hk (Nat.lt_succ_self _)⟩
  let k1 : Fin (n + 2) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  change x.map (homOfLE (by
      exact (Fin.succAboveOrderEmb i.succ).monotone (i.predAboveOrderHom.monotone
        (Fin.mk_le_mk.mpr (Nat.le_succ k))) :
      i.succ.succAbove (i.predAbove k0) ≤ i.succ.succAbove (i.predAbove k1))) =
    eqToHom (hobj_eq k0) ≫ x.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ k))) ≫
      eqToHom (hobj_eq k1).symm
  rcases lt_trichotomy k i.1 with hlt | rfl | hgt
  · have h0 : k0 ≠ i.succ := Fin.ne_of_val_ne (by simp [k0]; omega)
    have h1 : k1 ≠ i.succ := Fin.ne_of_val_ne (by simp [k1]; omega)
    have hp0 : i.succ.succAbove (i.predAbove k0) = k0 := by
      rw [hφ k0]; split_ifs <;> first | rfl | contradiction
    have hp1 : i.succ.succAbove (i.predAbove k1) = k1 := by
      rw [hφ k1]; split_ifs <;> first | rfl | contradiction
    have hstep : (homOfLE (by
        exact (Fin.succAboveOrderEmb i.succ).monotone (i.predAboveOrderHom.monotone
          (Fin.mk_le_mk.mpr (Nat.le_succ k))) :
        i.succ.succAbove (i.predAbove k0) ≤ i.succ.succAbove (i.predAbove k1))) =
        eqToHom hp0 ≫ homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ k)) ≫ eqToHom hp1.symm :=
      Subsingleton.elim _ _
    rw [hstep, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl
  · have h0 : k0 ≠ i.succ := Fin.ne_of_val_ne (by simp [k0])
    have h1 : k1 = i.succ := Fin.ext (by simp [k1])
    have hp0 : i.succ.succAbove (i.predAbove k0) = k0 := by
      rw [hφ k0]; split_ifs <;> rfl
    have hp1 : i.succ.succAbove (i.predAbove k1) = i.castSucc := by
      rw [hφ k1]; split_ifs; rfl
    have hk0cs : k0 = i.castSucc := Fin.ext rfl
    have hstep : (homOfLE (by
        exact (Fin.succAboveOrderEmb i.succ).monotone (i.predAboveOrderHom.monotone
          (Fin.mk_le_mk.mpr (Nat.le_succ i.1))) :
        i.succ.succAbove (i.predAbove k0) ≤ i.succ.succAbove (i.predAbove k1))) =
        eqToHom (hp0.trans hk0cs) ≫ eqToHom hp1.symm :=
      Subsingleton.elim _ _
    rw [hstep, Functor.map_comp, eqToHom_map, eqToHom_map, eqToHom_trans]
    have hrhs : homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ i.1) : k0 ≤ k1) =
        eqToHom hk0cs ≫ homOfLE i.castSucc_le_succ ≫ eqToHom h1.symm :=
      Subsingleton.elim _ _
    rw [hrhs, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, hmap]
    simp only [eqToHom_trans]
    rfl
  · have h0_le : i.succ ≤ k0 := Fin.le_def.mpr (by simp [k0]; omega)
    have h1 : k1 ≠ i.succ := Fin.ne_of_val_ne (by simp [k1]; omega)
    have hp1 : i.succ.succAbove (i.predAbove k1) = k1 := by
      rw [hφ k1]; split_ifs <;> first | rfl | contradiction
    rcases eq_or_lt_of_le h0_le with hk0 | hk0
    · have hk0' : k0 = i.succ := hk0.symm
      have hp0 : i.succ.succAbove (i.predAbove k0) = i.castSucc := by
        rw [hφ k0]; split_ifs; rfl
      have hmid : (homOfLE (by
          exact (Fin.succAboveOrderEmb i.succ).monotone (i.predAboveOrderHom.monotone
            (Fin.mk_le_mk.mpr (Nat.le_succ k))) :
          i.succ.succAbove (i.predAbove k0) ≤ i.succ.succAbove (i.predAbove k1))) =
          eqToHom hp0 ≫ homOfLE i.castSucc_le_succ ≫ eqToHom hk0'.symm ≫
            homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ k)) ≫ eqToHom hp1.symm :=
        Subsingleton.elim _ _
      rw [hmid, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        eqToHom_map, eqToHom_map, eqToHom_map, hmap]
      simp only [eqToHom_trans_assoc]
      rfl
    · have h0 : k0 ≠ i.succ := hk0.ne'
      have hp0 : i.succ.succAbove (i.predAbove k0) = k0 := by
        rw [hφ k0]; split_ifs <;> first | rfl | contradiction
      have hstep : (homOfLE (by
          exact (Fin.succAboveOrderEmb i.succ).monotone (i.predAboveOrderHom.monotone
            (Fin.mk_le_mk.mpr (Nat.le_succ k))) :
          i.succ.succAbove (i.predAbove k0) ≤ i.succ.succAbove (i.predAbove k1))) =
          eqToHom hp0 ≫ homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ k)) ≫ eqToHom hp1.symm :=
        Subsingleton.elim _ _
      rw [hstep, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rfl

/-- Characterization of degenerate `(n + 1)`-simplices in `nerve C`: a composable chain is
degenerate iff some step `i` repeats an object (`x.obj i.castSucc = x.obj i.succ`) and carries
the identity (`eqToHom`) morphism. -/
theorem mem_nerve_degenerate_iff {C : Type u} [Category.{v} C] {n : ℕ}
    (x : (nerve C) _⦋n + 1⦌) :
    x ∈ (nerve C).degenerate (n + 1) ↔
      ∃ (i : Fin (n + 1)) (h : x.obj i.castSucc = x.obj i.succ),
        x.map (homOfLE i.castSucc_le_succ) = eqToHom h := by
  constructor
  · intro hx
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx
    obtain ⟨i, y, rfl⟩ := hx
    have hsi := nerve_si i y
    refine ⟨i, hsi.1.trans hsi.2.1.symm, ?_⟩
    have hm := hsi.2.2
    simp only [Category.id_comp, eqToHom_trans] at hm
    exact hm
  · rintro ⟨i, hobj, hmap⟩
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
    exact ⟨i, (nerve C).δ i.succ x, nerve_σ_δ_succ_eq_self x i hobj hmap⟩

end FunctorsAndNerve

/-! ### 3. Subcomplexes, boundaries, horns, lifting properties, and Kan fibrations -/

section SubcomplexesAndHorns

/-- Simplices of `Δ[n]` of dimension `m` identify with order-preserving morphisms `⦋m⦌ ⟶ ⦋n⦌`. -/
def stdSimplex_obj_equiv (n m : ℕ) : (Δ[n] : SSet.{u}) _⦋m⦌ ≃ (⦋m⦌ ⟶ ⦋n⦌) :=
  SSet.stdSimplex.objEquiv

/-- By the Yoneda lemma, an `n`-simplex of `X` identifies canonically with a simplicial map
`Δ[n] ⟶ X`. -/
def simplexEquivMapFromStdSimplex (X : SSet.{u}) (n : ℕ) : (Δ[n] ⟶ X) ≃ X _⦋n⦌ :=
  SSet.yonedaEquiv

/-- Evaluating `simplexEquivMapFromStdSimplex` agrees with `SSet.yonedaEquiv`. -/
@[simp]
theorem simplexEquivMapFromStdSimplex_apply (X : SSet.{u}) (n : ℕ) (f : Δ[n] ⟶ X) :
    simplexEquivMapFromStdSimplex X n f = SSet.yonedaEquiv f :=
  rfl

/-- The `0`-th standard simplex `Δ[0]` is terminal in `SSet`. -/
def stdSimplex_zero_terminal : IsTerminal (Δ[0] : SSet.{u}) :=
  SSet.stdSimplex.isTerminalObj₀

/-- Any family of subsets `T n ⊆ X _⦋n⦌` closed under all face maps `X.δ i` and degeneracy maps
`X.σ i` defines a subcomplex `X.Subcomplex`. -/
def subcomplex_of_closed_δ_σ {X : SSet.{u}} (T : ∀ n : ℕ, Set (X _⦋n⦌))
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)) {x : X _⦋n + 1⦌}, x ∈ T (n + 1) → X.δ i x ∈ T n)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)) {x : X _⦋n⦌}, x ∈ T n → X.σ i x ∈ T (n + 1)) :
    X.Subcomplex where
  obj m := T m.unop.len
  map {m₁ m₂} φ x hx := by
    let W : MorphismProperty SimplexCategory :=
      fun a b f ↦ ∀ y ∈ T b.len, X.map f.op y ∈ T a.len
    have hmult : W.IsMultiplicative :=
      { id_mem a y hy := by simpa using hy
        comp_mem f g hf hg y hy := by
          rw [op_comp, Functor.map_comp, types_comp_apply]
          exact hf _ (hg _ hy) }
    have hW : W = ⊤ :=
      SimplexCategory.morphismProperty_eq_top W
        (fun i y hy ↦ hδ i hy)
        (fun i y hy ↦ hσ i hy)
    have hmem : W φ.unop := by rw [hW]; trivial
    simpa using hmem x hx

/-- The `n`-simplices of `subcomplex_of_closed_δ_σ T hδ hσ` coincide with `T n`. -/
@[simp, grind =]
theorem subcomplex_of_closed_δ_σ_obj {X : SSet.{u}} (T : ∀ n : ℕ, Set (X _⦋n⦌))
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)) {x : X _⦋n + 1⦌}, x ∈ T (n + 1) → X.δ i x ∈ T n)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)) {x : X _⦋n⦌}, x ∈ T n → X.σ i x ∈ T (n + 1))
    (n : ℕ) :
    (subcomplex_of_closed_δ_σ T hδ hσ).obj (op ⦋n⦌) = T n :=
  rfl

/-- An `m`-simplex of `Δ[n]` belongs to the boundary `∂Δ[n]` iff it is not surjective as a
monotone function `Fin (m + 1) → Fin (n + 1)`. -/
theorem boundary_mem_iff_not_surjective {n m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) :
    x ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) ↔
      ¬ Function.Surjective (x : Fin (m + 1) → Fin (n + 1)) :=
  Iff.rfl

/-- An `m`-simplex of `Δ[n]` belongs to the horn `Λ[n, i]` iff `Fin (n + 1)` is not contained in
`range x ∪ {i}`. -/
theorem horn_mem_iff_not_subset_insert {n m : ℕ} (i : Fin (n + 1)) (x : (Δ[n] : SSet.{u}) _⦋m⦌) :
    x ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) ↔
      ¬ (Set.univ ⊆ Set.range (x : Fin (m + 1) → Fin (n + 1)) ∪ {i}) := by
  simp only [SSet.mem_horn_iff, ne_eq, Set.eq_univ_iff_forall, Set.subset_def,
    Set.mem_univ, forall_true_left]
  rfl

/-- The `j`-th face `stdSimplex.δ j` of `Δ[2]` lies in the horn `Λ[2, i]` iff `j ≠ i`. -/
theorem horn_two_mem_δ_iff (i j : Fin 3) :
    (SSet.stdSimplex.objEquiv (m := op ⦋1⦌)).symm (SimplexCategory.δ j) ∈
      (Λ[2, i] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) ↔ j ≠ i :=
  SSet.objEquiv_symm_δ_mem_horn_iff j i

end SubcomplexesAndHorns

section LiftingPropertiesAndFibrations

/-- A morphism `p` has the right lifting property with respect to `f` iff `p` lies in `{f}.rlp`. -/
theorem hasLiftingProperty_iff_rlp_singleton {C : Type*} [Category* C] {A B X Y : C}
    (f : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty f p ↔ (MorphismProperty.ofHoms (fun (_ : PUnit) ↦ f)).rlp p :=
  (MorphismProperty.rlp_ofHoms_iff_hasLiftingProperty PUnit f p).symm

/-- A function `p : X → Y` is surjective iff it has the right lifting property with respect to
`Empty.elim : Empty → PUnit` in `Type`. -/
theorem surjective_iff_hasLiftingProperty_empty_punit {X Y : Type} (p : X → Y) :
    Function.Surjective p ↔
      HasLiftingProperty (TypeCat.ofHom (Empty.elim : Empty → PUnit)) (TypeCat.ofHom p) := by
  constructor
  · intro hp
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hp (b PUnit.unit)
    exact CommSq.HasLift.mk'
      { l := TypeCat.ofHom (fun _ ↦ x)
        fac_left := by ext e; exact Empty.elim e
        fac_right := by ext ⟨⟩; exact hx }
  · intro _ y
    let sq : CommSq (TypeCat.ofHom (Empty.elim : Empty → X))
        (TypeCat.ofHom (Empty.elim : Empty → PUnit)) (TypeCat.ofHom p)
        (TypeCat.ofHom (fun _ : PUnit ↦ y)) :=
      ⟨by ext e; exact Empty.elim e⟩
    refine ⟨sq.lift PUnit.unit, ?_⟩
    exact types_congr_hom sq.fac_right PUnit.unit

/-- Universe-polymorphic form of surjectivity as a right lifting property against
`PEmpty.elim : PEmpty.{u + 1} → PUnit.{u + 1}` in `Type u`. -/
theorem surjective_iff_hasLiftingProperty_pempty_punit {X Y : Type u} (p : X → Y) :
    Function.Surjective p ↔
      HasLiftingProperty (TypeCat.ofHom (PEmpty.elim : PEmpty.{u + 1} → PUnit.{u + 1}))
        (TypeCat.ofHom p) := by
  constructor
  · intro hp
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hp (b PUnit.unit)
    exact CommSq.HasLift.mk'
      { l := TypeCat.ofHom (fun _ ↦ x)
        fac_left := by ext e; exact PEmpty.elim e
        fac_right := by ext ⟨⟩; exact hx }
  · intro _ y
    let sq : CommSq (TypeCat.ofHom (PEmpty.elim : PEmpty.{u + 1} → X))
        (TypeCat.ofHom (PEmpty.elim : PEmpty.{u + 1} → PUnit.{u + 1})) (TypeCat.ofHom p)
        (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ y)) :=
      ⟨by ext e; exact PEmpty.elim e⟩
    refine ⟨sq.lift PUnit.unit, ?_⟩
    exact types_congr_hom sq.fac_right PUnit.unit

/-- A function `p : X → Y` is injective iff it has the right lifting property with respect to
`fun _ : Bool ↦ PUnit.unit` in `Type`. -/
theorem injective_iff_hasLiftingProperty_bool_punit {X Y : Type} (p : X → Y) :
    Function.Injective p ↔
      HasLiftingProperty (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)) (TypeCat.ofHom p) := by
  constructor
  · intro hp
    refine ⟨fun {t b} sq ↦ ?_⟩
    have hsame : t false = t true := hp <| by
      have hf := types_congr_hom sq.w false
      have ht := types_congr_hom sq.w true
      exact hf.trans ht.symm
    exact CommSq.HasLift.mk'
      { l := TypeCat.ofHom (fun _ ↦ t true)
        fac_left := by
          ext c
          cases c
          · exact hsame.symm
          · rfl
        fac_right := by
          ext ⟨⟩
          exact types_congr_hom sq.w true }
  · intro _ x₁ x₂ hpx
    let t : Bool → X := fun b ↦ if b then x₂ else x₁
    let sq : CommSq (TypeCat.ofHom t) (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))
        (TypeCat.ofHom p) (TypeCat.ofHom (fun _ : PUnit ↦ p x₂)) :=
      ⟨by
        ext b
        cases b
        · exact hpx
        · rfl⟩
    have h0 : sq.lift PUnit.unit = x₁ := types_congr_hom sq.fac_left false
    have h1 : sq.lift PUnit.unit = x₂ := types_congr_hom sq.fac_left true
    exact h0.symm.trans h1

/-- Universe-polymorphic form of injectivity as a right lifting property against
`fun _ : ULift.{u} Bool ↦ PUnit.unit` in `Type u`. -/
theorem injective_iff_hasLiftingProperty_uliftBool_punit {X Y : Type u} (p : X → Y) :
    Function.Injective p ↔
      HasLiftingProperty (TypeCat.ofHom (fun _ : ULift.{u} Bool ↦ PUnit.unit.{u + 1}))
        (TypeCat.ofHom p) := by
  constructor
  · intro hp
    refine ⟨fun {t b} sq ↦ ?_⟩
    have hsame : t (ULift.up false) = t (ULift.up true) := hp <| by
      have hf := types_congr_hom sq.w (ULift.up false)
      have ht := types_congr_hom sq.w (ULift.up true)
      exact hf.trans ht.symm
    exact CommSq.HasLift.mk'
      { l := TypeCat.ofHom (fun _ ↦ t (ULift.up true))
        fac_left := by
          ext ⟨c⟩
          cases c
          · exact hsame.symm
          · rfl
        fac_right := by
          ext ⟨⟩
          exact types_congr_hom sq.w (ULift.up true) }
  · intro _ x₁ x₂ hpx
    let t : ULift.{u} Bool → X := fun b ↦ if b.down then x₂ else x₁
    let sq : CommSq (TypeCat.ofHom t)
        (TypeCat.ofHom (fun _ : ULift.{u} Bool ↦ PUnit.unit.{u + 1}))
        (TypeCat.ofHom p) (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ p x₂)) :=
      ⟨by
        ext ⟨b⟩
        cases b
        · exact hpx
        · rfl⟩
    have h0 : sq.lift PUnit.unit = x₁ := types_congr_hom sq.fac_left (ULift.up false)
    have h1 : sq.lift PUnit.unit = x₂ := types_congr_hom sq.fac_left (ULift.up true)
    exact h0.symm.trans h1

/-- Every isomorphism `e : X ≅ Y` exhibits `X` as a retract of `Y`. -/
def retract_of_iso {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) : Retract X Y :=
  Retract.ofIso e

/-- Functors preserve retracts of morphisms. -/
def retractArrow_preserved_by_functor {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    RetractArrow (F.map f) (F.map g) :=
  h.map F

/-- Right lifting property classes `T.rlp` are closed under retracts of morphisms. -/
theorem rlp_isStableUnderRetracts {C : Type*} [Category* C] (T : MorphismProperty C) :
    T.rlp.IsStableUnderRetracts :=
  inferInstance

section Fibrations

open scoped SSet.modelCategoryQuillen

/-- A morphism of simplicial sets `f : X ⟶ S` is a Kan fibration iff it has the right lifting
property against every horn inclusion `Λ[n, i].ι` with `n ≠ 0` (`n > 0`) and `0 ≤ i ≤ n`. -/
theorem kanFibration_iff_forall_horn {X S : SSet.{u}} (f : X ⟶ S) :
    HomotopicalAlgebra.Fibration f ↔
      ∀ (n : ℕ) [NeZero n] (i : Fin (n + 1)),
        HasLiftingProperty (Λ[n, i].ι : (Λ[n, i] : SSet.{u}) ⟶ Δ[n]) f := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  constructor
  · intro hf n _ i
    exact hf _ (SSet.modelCategoryQuillen.horn_ι_mem_J n i)
  · intro h A B g hg
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
    obtain ⟨m, ⟨i⟩⟩ := hg
    exact h (m + 1) i

/-- A simplicial set `X` is a Kan complex iff the canonical projection `X ⟶ Δ[0]` is a Kan
fibration. -/
theorem kanComplex_iff_fibration_to_stdSimplex_zero (X : SSet.{u}) :
    SSet.KanComplex X ↔
      HomotopicalAlgebra.Fibration (SSet.stdSimplex.isTerminalObj₀.from X) := by
  rw [show SSet.KanComplex X ↔ HomotopicalAlgebra.IsFibrant X from Iff.rfl,
    HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.fibration_iff,
    HomotopicalAlgebra.fibration_iff, SSet.modelCategoryQuillen.fibrations_eq]
  let e : Arrow.mk (terminal.from X) ≅ Arrow.mk (SSet.stdSimplex.isTerminalObj₀.from X) :=
    Arrow.isoMk (Iso.refl X)
      (terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact MorphismProperty.arrow_mk_iso_iff _ e

/-- Every isomorphism of simplicial sets is a Kan fibration. -/
theorem fibration_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    HomotopicalAlgebra.Fibration f :=
  inferInstance

/-- Any retract of a Kan fibration is a Kan fibration. -/
theorem fibration_of_retract {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : RetractArrow f g) [hg : HomotopicalAlgebra.Fibration g] :
    HomotopicalAlgebra.Fibration f := by
  rw [SSet.modelCategoryQuillen.fibration_iff] at hg ⊢
  exact SSet.modelCategoryQuillen.J.rlp.of_retract h hg

end Fibrations

end LiftingPropertiesAndFibrations

/-! ### 4. Simplicial homotopies, quasicategories, Property K, and Property C -/

section HomotopyAndQuasicategories

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

/-- The `0`-inclusion `X ⟶ Δ[1] ⊗ X` used for left-cylinder homotopies `Δ[1] ⊗ X ⟶ Y`. -/
noncomputable def leftHomotopyι₀ (X : SSet.{u}) : X ⟶ Δ[1] ⊗ X :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 X)

/-- The `1`-inclusion `X ⟶ Δ[1] ⊗ X` used for left-cylinder homotopies `Δ[1] ⊗ X ⟶ Y`. -/
noncomputable def leftHomotopyι₁ (X : SSet.{u}) : X ⟶ Δ[1] ⊗ X :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 X)

/-- Composing `SSet.ι₀` with the cylinder braiding gives `leftHomotopyι₀`. -/
@[reassoc]
theorem ι₀_comp_braiding_hom (X : SSet.{u}) :
    (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) ≫ (β_ X Δ[1]).hom = leftHomotopyι₀ X := by
  apply hom_ext <;> simp [leftHomotopyι₀, SSet.ι₀]

/-- Composing `SSet.ι₁` with the cylinder braiding gives `leftHomotopyι₁`. -/
@[reassoc]
theorem ι₁_comp_braiding_hom (X : SSet.{u}) :
    (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) ≫ (β_ X Δ[1]).hom = leftHomotopyι₁ X := by
  apply hom_ext <;> simp [leftHomotopyι₁, SSet.ι₁]

/-- Composing `leftHomotopyι₀` with the reverse cylinder braiding gives `SSet.ι₀`. -/
@[reassoc (attr := simp)]
theorem leftHomotopyι₀_comp_braiding_hom (X : SSet.{u}) :
    leftHomotopyι₀ X ≫ (β_ Δ[1] X).hom = (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by
  apply hom_ext <;> simp [leftHomotopyι₀, SSet.ι₀]

/-- Composing `leftHomotopyι₁` with the reverse cylinder braiding gives `SSet.ι₁`. -/
@[reassoc (attr := simp)]
theorem leftHomotopyι₁_comp_braiding_hom (X : SSet.{u}) :
    leftHomotopyι₁ X ≫ (β_ Δ[1] X).hom = (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) := by
  apply hom_ext <;> simp [leftHomotopyι₁, SSet.ι₁]

/-- Simplicial homotopies `SSet.Homotopy f₀ f₁` (`X ⊗ Δ[1] ⟶ Y`) are canonically equivalent to
morphisms `h : Δ[1] ⊗ X ⟶ Y` restricting to `f₀` on `{0} ⊗ X` and `f₁` on `{1} ⊗ X`. -/
noncomputable def homotopyEquivLeftHomotopy {X Y : SSet.{u}} (f₀ f₁ : X ⟶ Y) :
    SSet.Homotopy f₀ f₁ ≃
      { h : Δ[1] ⊗ X ⟶ Y // leftHomotopyι₀ X ≫ h = f₀ ∧ leftHomotopyι₁ X ≫ h = f₁ } where
  toFun H := ⟨(β_ Δ[1] X).hom ≫ H.h,
    ⟨by rw [← Category.assoc, leftHomotopyι₀_comp_braiding_hom, H.h₀],
     by rw [← Category.assoc, leftHomotopyι₁_comp_braiding_hom, H.h₁]⟩⟩
  invFun h :=
    { h := (β_ X Δ[1]).hom ≫ h.1
      h₀ := by
        rw [← Category.assoc, ι₀_comp_braiding_hom, h.2.1]
        rfl
      h₁ := by
        rw [← Category.assoc, ι₁_comp_braiding_hom, h.2.2]
        rfl
      rel := by
        ext n x
        exact False.elim x.1.2 }
  left_inv H := by
    apply SSet.RelativeMorphism.Homotopy.ext
    change (β_ X Δ[1]).hom ≫ (β_ Δ[1] X).hom ≫ H.h = H.h
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  right_inv h := by
    ext1
    change (β_ Δ[1] X).hom ≫ (β_ X Δ[1]).hom ≫ h.1 = h.1
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- Property K (`SSet.KanComplex`) implies `SSet.Quasicategory`. -/
theorem quasicategory_of_kanComplex (X : SSet.{u}) [SSet.KanComplex X] :
    SSet.Quasicategory X :=
  inferInstance

/-- Property C (unique filling of every inner horn `Λ[n, i]` for `0 < i < Fin.last n`) is
equivalent to `X.IsStrictSegal`. -/
theorem propertyC_iff_isStrictSegal (X : SSet.{u}) :
    (∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
        ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀) ↔
      X.IsStrictSegal :=
  (SSet.isStrictSegal_iff_existsUnique_innerHorn X).symm

/-- Property C (unique inner horn fillers) holds iff `X` is isomorphic to the nerve of a small
category. -/
theorem propertyC_iff_exists_iso_nerve (X : SSet.{u}) :
    (∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
        ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀) ↔
      ∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C) :=
  (SSet.exists_iso_nerve_iff_existsUnique_innerHorn X).symm

/-- Property C implies `SSet.Quasicategory`. -/
theorem quasicategory_of_propertyC (X : SSet.{u})
    (hC : ∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀) :
    SSet.Quasicategory X :=
  ⟨fun _ i σ₀ h0 hn ↦ let ⟨σ, hσ, _⟩ := hC i h0 hn σ₀; ⟨σ, hσ.symm⟩⟩

/-! #### Concrete simplicial witnesses on `Δ[1]`, `Λ[2, 1]`, `∂Δ[2]`, and `singReal` -/

/-- Witness on `Δ[1]`: `Δ[1]` has nontrivial vertices, is strict Segal (hence satisfies Property C
and is a `Quasicategory`), yet is not a `KanComplex` (an outer horn `Λ[2, 0] ⟶ Δ[1]` fails to
extend). -/
theorem witness_stdSimplex_one :
    Nontrivial ((Δ[1] : SSet.{0}) _⦋0⦌) ∧
      (Δ[1] : SSet.{0}).IsStrictSegal ∧
      SSet.Quasicategory (Δ[1] : SSet.{0}) ∧
      ¬ SSet.KanComplex (Δ[1] : SSet.{0}) := by
  refine ⟨SSet.isStrictSegal_stdSimplex_one.1, SSet.isStrictSegal_stdSimplex_one.2,
    inferInstance, fun hkan ↦ ?_⟩
  let d1 : Δ[1] ⟶ (Δ[1] : SSet.{0}) := 𝟙 Δ[1]
  let d2 : Δ[1] ⟶ (Δ[1] : SSet.{0}) :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let f : ∀ (j : Fin 3) (_ : j ≠ 0), Δ[1] ⟶ (Δ[1] : SSet.{0}) :=
    fun j _ ↦ if j = 2 then d1 else d2
  have hcomp : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hj
    · exact absurd rfl hj
    · exact absurd rfl hj
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro z
      fin_cases z
      dsimp [f, d1, d2]
      rfl
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
  obtain ⟨φ, hφ⟩ := hkan.hornFilling (SSet.horn.IsCompatible.desc hcomp)
  have h02 : (SSet.yonedaEquiv φ) 1 ≤ (SSet.yonedaEquiv φ) 2 :=
    SSet.stdSimplex.monotone_apply (SSet.yonedaEquiv φ) (by decide : (1 : Fin 3) ≤ 2)
  have h1eq : SSet.stdSimplex.δ (2 : Fin 3) ≫ φ = d1 := by
    have hfac := (SSet.horn.ι 0 2 (by decide) ≫= hφ.symm).trans
      (SSet.horn.IsCompatible.ι_desc hcomp 2 (by decide))
    simpa [Category.assoc, f] using hfac
  have h2eq : SSet.stdSimplex.δ (1 : Fin 3) ≫ φ = d2 := by
    have hfac := (SSet.horn.ι 0 1 (by decide) ≫= hφ.symm).trans
      (SSet.horn.IsCompatible.ι_desc hcomp 1 (by decide))
    simpa [Category.assoc, f] using hfac
  have hv1 : (SSet.yonedaEquiv φ) 1 = 1 := by
    have hval := congrArg (fun g : Δ[1] ⟶ (Δ[1] : SSet.{0}) ↦ (SSet.yonedaEquiv g) 1) h1eq
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_apply] at hval
    change (SSet.yonedaEquiv φ) 1 = 1 at hval
    exact hval
  have hv2 : (SSet.yonedaEquiv φ) 2 = 0 := by
    have hval := congrArg (fun g : Δ[1] ⟶ (Δ[1] : SSet.{0}) ↦ (SSet.yonedaEquiv g) 1) h2eq
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_apply] at hval
    change (SSet.yonedaEquiv φ) 2 = 0 at hval
    exact hval
  rw [hv1, hv2] at h02
  exact absurd h02 (by decide)

/-- Witness on `Λ[2, 1]`: the inner horn contains faces `0` and `2`, omits face `1`, embeds
strictly inside `∂Δ[2]`, and is not itself a quasicategory. -/
theorem witness_horn_two_one :
    (SSet.stdSimplex.objEquiv (m := op ⦋1⦌)).symm (SimplexCategory.δ 0) ∈
        (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) ∧
      (SSet.stdSimplex.objEquiv (m := op ⦋1⦌)).symm (SimplexCategory.δ 2) ∈
        (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) ∧
      (SSet.stdSimplex.objEquiv (m := op ⦋1⦌)).symm (SimplexCategory.δ 1) ∉
        (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) ∧
      (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex) < ∂Δ[2] ∧
      ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) := by
  have hle : (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex) ≤ ∂Δ[2] := by
    rw [SSet.horn_eq_iSup, SSet.boundary_eq_iSup]
    exact iSup_le fun j ↦ le_iSup (fun k : Fin 3 ↦ SSet.stdSimplex.face {k}ᶜ) j.1
  have hlt : (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex) < ∂Δ[2] := by
    refine lt_of_le_not_ge hle fun hge ↦ ?_
    have hmem : (SSet.stdSimplex.objEquiv (m := op ⦋1⦌)).symm (SimplexCategory.δ 1) ∈
        (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) :=
      SSet.face_singleton_compl_le_boundary (1 : Fin 3) _
        (by rw [SSet.stdSimplex.face_singleton_compl]; exact SSet.Subcomplex.mem_ofSimplex_obj _)
    exact (horn_two_mem_δ_iff 1 1).mp (hge _ hmem) rfl
  refine ⟨(horn_two_mem_δ_iff 1 0).mpr (by decide),
    (horn_two_mem_δ_iff 1 2).mpr (by decide),
    mt (horn_two_mem_δ_iff 1 1).mp (by decide), hlt, fun hqc ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (S := (Λ[2, 1] : SSet.{0}))
    (n := 2) (i := 1) (by decide) (by decide) (𝟙 (Λ[2, 1] : SSet.{0}))
  have hid : Λ[2, 1].ι ≫ σ ≫ Λ[2, 1].ι = Λ[2, 1].ι ≫ 𝟙 Δ[2] := by
    rw [← Category.assoc, ← hσ, Category.id_comp, Category.comp_id]
  have htop : (SSet.stdSimplex.objEquiv (m := op ⦋2⦌)).symm (𝟙 ⦋2⦌) ∈
      (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := by
    have hx : (SSet.yonedaEquiv (σ ≫ Λ[2, 1].ι)) ∈
        (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := by
      change ((σ ≫ Λ[2, 1].ι).app (op ⦋2⦌)) (SSet.yonedaEquiv (𝟙 Δ[2])) ∈ _
      rw [SSet.comp_app, types_comp_apply]
      exact (σ.app (op ⦋2⦌) (SSet.yonedaEquiv (𝟙 Δ[2]))).2
    have h0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ (σ ≫ Λ[2, 1].ι) = SSet.stdSimplex.δ 0 := by
      simpa [Category.assoc] using (SSet.horn.ι (1 : Fin 3) 0 (by decide) ≫= hid)
    have h2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ (σ ≫ Λ[2, 1].ι) = SSet.stdSimplex.δ 2 := by
      simpa [Category.assoc] using (SSet.horn.ι (1 : Fin 3) 2 (by decide) ≫= hid)
    have hv0 : ∀ k : Fin 2,
        (SSet.yonedaEquiv (σ ≫ Λ[2, 1].ι)) ((0 : Fin 3).succAbove k) =
          (0 : Fin 3).succAbove k := fun k ↦ by
      have hval := congrArg (fun g : Δ[1] ⟶ (Δ[2] : SSet.{0}) ↦ (SSet.yonedaEquiv g) k) h0
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at hval
      exact hval
    have hv2 : ∀ k : Fin 2,
        (SSet.yonedaEquiv (σ ≫ Λ[2, 1].ι)) ((2 : Fin 3).succAbove k) =
          (2 : Fin 3).succAbove k := fun k ↦ by
      have hval := congrArg (fun g : Δ[1] ⟶ (Δ[2] : SSet.{0}) ↦ (SSet.yonedaEquiv g) k) h2
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at hval
      exact hval
    have heq : SSet.yonedaEquiv (σ ≫ Λ[2, 1].ι) =
        (SSet.stdSimplex.objEquiv (m := op ⦋2⦌)).symm (𝟙 ⦋2⦌) := by
      apply SSet.stdSimplex.ext
      intro a
      fin_cases a
      · exact hv2 0
      · exact hv2 1
      · exact hv0 1
    rwa [← heq]
  exact SSet.objEquiv_symm_notMem_horn_of_isIso 1 (𝟙 ⦋2⦌) htop

/-- Witness on `∂Δ[2]`: the boundary of the `2`-simplex has nontrivial vertices and fails
to be a quasicategory, strict Segal, or a Kan complex. -/
theorem witness_boundary_two :
    Nontrivial ((∂Δ[2] : SSet.{0}) _⦋0⦌) ∧
      ¬ SSet.Quasicategory (∂Δ[2] : SSet.{0}) ∧
      ¬ (∂Δ[2] : SSet.{0}).IsStrictSegal ∧
      ¬ SSet.KanComplex (∂Δ[2] : SSet.{0}) :=
  ⟨SSet.instNontrivialBoundaryTwoObjZero,
    SSet.not_quasicategory_boundary_two,
    SSet.not_isStrictSegal_boundary_two,
    fun _ ↦ SSet.not_quasicategory_boundary_two inferInstance⟩

/-- Witness on `SSet.singReal`: `singReal` is a nontrivial Kan complex (Property K) and hence a
quasicategory, yet is not isomorphic to the nerve of any small category (fails Property C). -/
theorem witness_singReal :
    SSet.KanComplex (SSet.singReal.{0}) ∧
      SSet.Quasicategory (SSet.singReal.{0}) ∧
      ¬ (SSet.singReal.{0}).IsStrictSegal :=
  ⟨inferInstance, inferInstance, SSet.not_isStrictSegal_singReal⟩

end HomotopyAndQuasicategories

end Papers.arxiv_2209_06262
