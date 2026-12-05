module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2207_06575.DihedralStructure
public import Papers.arxiv_2207_06575.Notation
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative

import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2207_06575.AlternatingFourDescent
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Lift
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Explicit Construction of `D₈`-Galois Extensions from Quadratic Norm Generators

This module constructs `DihedralGroup 4`-Galois subextensions `K = F(√c₀, √a₀, √α)` of
`SeparableClosure F / F` from norm-compatible quadratic elements `α ∈ F(√a₀)ˣ` satisfying
`N_{F(√a₀)/F}(α) = d² a₀ c₀`, supporting Section 4 (Proposition 4.3) of Chungan Ji and Dasheng Wei,
"On the number of certain Galois extensions of local fields" (`arXiv:2207.06575v1`).

## Main declarations

* `Papers.«arxiv-2207.06575».dihedralField_of_generators`: constructs a `DihedralGroup 4`-Galois
  extension `K = (F⟮r_c⟯ ⊔ F⟮r_a⟯) ⊔ F⟮s_d⟯` in `SeparableClosure F` from non-square generators
  `r_a² = a₀`, `r_c² = c₀` in distinct square classes and `s_d² = α` with
  `Algebra.norm F α = d² * a₀ * c₀`, identifying `dihedralCenterSubfield K` and
  `dihedralCyclicFixedField K`.

## Source correspondence

* `main.tex`, Section 4, proof of Proposition 4.3 (construction of
  `D₈`-extensions from quadratic norm solutions):
  - `dihedralField_of_generators`
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti IntermediateField

private lemma eq_zero_or_eq_zero_of_add_mul_sq_mem {F B : Type*} [Field F] [Field B] [Algebra F B]
    (h2 : (2 : B) ≠ 0) {A : IntermediateField F B} {r x y : B}
    (hr2 : r ^ 2 ∈ A) (hrA : r ∉ A) (hx : x ∈ A) (hy : y ∈ A) (hsq : (x + y * r) ^ 2 ∈ A) :
    x = 0 ∨ y = 0 := by
  by_contra hnot; push Not at hnot
  have hx0 : x ≠ 0 := hnot.1
  have hy0 : y ≠ 0 := hnot.2
  have hmul : (2 : B) * x * y ≠ 0 := mul_ne_zero (mul_ne_zero h2 hx0) hy0
  have h2xy : (2 : B) * x * y * r = (x + y * r) ^ 2 - x ^ 2 - y ^ 2 * r ^ 2 := by ring
  have hr_eq : r = (2 * x * y)⁻¹ * ((x + y * r) ^ 2 - x ^ 2 - y ^ 2 * r ^ 2) := by
    rw [← h2xy]; field_simp [hmul, hx0, hy0]
  exact hrA <| hr_eq ▸ A.mul_mem (A.inv_mem (A.mul_mem (A.mul_mem (A.natCast_mem 2) hx) hy))
    (A.sub_mem (A.sub_mem hsq (by simpa [sq] using A.mul_mem hx hx))
      (A.mul_mem (by simpa [sq] using A.mul_mem hy hy) hr2))

private lemma dihedralField_splits_biquad {F K : Type*} [Field F] [Field K] [Algebra F K]
    {a₀ c₀ : Fˣ} {r_a r_c s₁ s₂ : K} {tr nr : F} (hnr0 : nr ≠ 0)
    (hra : r_a ^ 2 = algebraMap F K a₀) (hrc : r_c ^ 2 = algebraMap F K c₀)
    (htr : algebraMap F K tr = s₁ ^ 2 + s₂ ^ 2) (hnr : algebraMap F K nr = s₁ ^ 2 * s₂ ^ 2)
    (hgen : ∀ A : IntermediateField F K, r_a ∈ A → r_c ∈ A → s₁ ∈ A → A = ⊤) :
    Polynomial.IsSplittingField F K
      ((Polynomial.X ^ 2 - Polynomial.C (a₀ : F)) * (Polynomial.X ^ 2 - Polynomial.C (c₀ : F)) *
        (Polynomial.X ^ 4 - Polynomial.C tr * Polynomial.X ^ 2 + Polynomial.C nr)) := by
  let P : Polynomial F :=
    (Polynomial.X ^ 2 - Polynomial.C (a₀ : F)) * (Polynomial.X ^ 2 - Polynomial.C (c₀ : F)) *
      (Polynomial.X ^ 4 - Polynomial.C tr * Polynomial.X ^ 2 + Polynomial.C nr)
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, mul_zero,
      neg_zero, zero_add] at hev
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr a₀.ne_zero) (neg_ne_zero.mpr c₀.ne_zero))
      hnr0 hev
  have hP_map : P.map (algebraMap F K) =
      ((Polynomial.X - Polynomial.C r_a) * (Polynomial.X + Polynomial.C r_a)) *
        ((Polynomial.X - Polynomial.C r_c) * (Polynomial.X + Polynomial.C r_c)) *
        (((Polynomial.X - Polynomial.C s₁) * (Polynomial.X + Polynomial.C s₁)) *
          ((Polynomial.X - Polynomial.C s₂) * (Polynomial.X + Polynomial.C s₂))) := by
    have h1 : Polynomial.X ^ 2 - Polynomial.C (algebraMap F K (a₀ : F)) =
        (Polynomial.X - Polynomial.C r_a) * (Polynomial.X + Polynomial.C r_a) := by
      rw [← hra, Polynomial.C_pow]; ring
    have h2 : Polynomial.X ^ 2 - Polynomial.C (algebraMap F K (c₀ : F)) =
        (Polynomial.X - Polynomial.C r_c) * (Polynomial.X + Polynomial.C r_c) := by
      rw [← hrc, Polynomial.C_pow]; ring
    have h3 : Polynomial.X ^ 4 - Polynomial.C (algebraMap F K tr) * Polynomial.X ^ 2 +
          Polynomial.C (algebraMap F K nr) =
        ((Polynomial.X - Polynomial.C s₁) * (Polynomial.X + Polynomial.C s₁)) *
          ((Polynomial.X - Polynomial.C s₂) * (Polynomial.X + Polynomial.C s₂)) := by
      rw [htr, hnr, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_pow]; ring
    simp only [P, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [h1, h2, h3]
  refine ⟨?_, ?_⟩
  · rw [hP_map]
    exact (((Polynomial.Splits.X_sub_C r_a).mul (Polynomial.Splits.X_add_C r_a)).mul
      ((Polynomial.Splits.X_sub_C r_c).mul (Polynomial.Splits.X_add_C r_c))).mul
      (((Polynomial.Splits.X_sub_C s₁).mul (Polynomial.Splits.X_add_C s₁)).mul
        ((Polynomial.Splits.X_sub_C s₂).mul (Polynomial.Splits.X_add_C s₂)))
  · rw [← IntermediateField.top_toSubalgebra,
      ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun _ hx ↦ ⟨P, hP_ne0, (Polynomial.mem_rootSet_of_ne hP_ne0).mp hx⟩),
      IntermediateField.toSubalgebra_inj]
    refine hgen _ ?_ ?_ ?_ <;>
      exact IntermediateField.subset_adjoin F _ ((Polynomial.mem_rootSet_of_ne hP_ne0).mpr (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP_map]; simp))

private lemma dihedralField_not_mem_and_galois (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    {a₀ c₀ d : Fˣ} (ha₀ : ¬ IsSquare a₀) (hc₀ : ¬ IsSquare c₀)
    (hac : squareClass a₀ ≠ squareClass c₀)
    {r_a r_c s_d : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    {L M E K : IntermediateField F (SeparableClosure F)}
    (hL_eq : L = F⟮r_c⟯) (hM_eq : M = F⟮r_a⟯) (hE_eq : E = L ⊔ M) (hK_eq : K = E ⊔ F⟮s_d⟯)
    (α : Mˣ) (hα_norm : Algebra.norm F α.1 = (d : F) ^ 2 * a₀ * c₀)
    (hs_sq : s_d ^ 2 = α.1.1) :
    Module.finrank F L = 2 ∧ Module.finrank F M = 2 ∧ M ≠ L ∧ r_c ∉ M ∧ r_a ∉ L ∧
      Module.finrank F E = 4 ∧ s_d ∉ E ∧ Module.finrank F K = 8 ∧ IsGalois F K := by
  classical
  have : NeZero (2 : F) := ⟨h2⟩
  have hac_nsq : ¬ IsSquare (a₀ * c₀) := (squareClass_eq_iff_isSquare_mul a₀ c₀).not.mp hac
  have hL_fin : Module.finrank F L = 2 := by
    rw [hL_eq]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hrc
      (Units.isSquare_coe_iff.not.mpr hc₀)
  have hM_fin : Module.finrank F M = 2 := by
    rw [hM_eq]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hra
      (Units.isSquare_coe_iff.not.mpr ha₀)
  have _ : FiniteDimensional F L := Module.finite_of_finrank_pos (by rw [hL_fin]; decide)
  have _ : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [hM_fin]; decide)
  have hML_ne : M ≠ L := fun hEq ↦ hac <| quadKummer_injective h2 <| by
    rw [quadKummer_squareClass_eq_adjoin h2 hra, quadKummer_squareClass_eq_adjoin h2 hrc,
      ← hM_eq, ← hL_eq]
    exact hEq
  have hrcM : r_c ∉ M := fun hm ↦ hML_ne (IntermediateField.eq_of_le_of_finrank_eq
    (hL_eq ▸ IntermediateField.adjoin_simple_le_iff.mpr hm) (by rw [hL_fin, hM_fin])).symm
  have hraL : r_a ∉ L := fun hm ↦ hML_ne (IntermediateField.eq_of_le_of_finrank_eq
    (hM_eq ▸ IntermediateField.adjoin_simple_le_iff.mpr hm) (by rw [hM_fin, hL_fin]))
  have hE_fin : Module.finrank F E = 4 := by
    rw [hE_eq, sup_comm, hL_eq,
      IntermediateField.finrank_sup_adjoin_simple_eq_mul_two M
        (by rw [hrc]; exact M.algebraMap_mem (c₀ : F)) hrcM, hM_fin]
  have _ : Algebra.IsQuadraticExtension F M := ⟨hM_fin⟩
  have h2sep : (2 : SeparableClosure F) ≠ 0 :=
    (NeZero.nat_of_injective (algebraMap F (SeparableClosure F)).injective).out
  let αM : M := α.1
  have hs_not_E : s_d ∉ E := fun hsE ↦ by
    have hrc2M : r_c ^ 2 ∈ M := by rw [hrc]; exact M.algebraMap_mem (c₀ : F)
    obtain ⟨u, v, huM, hvM, hsv⟩ := TauCeti.IntermediateField.exists_add_mul_of_mem_sup_adjoin_sq
      hrc2M (by rw [hE_eq, sup_comm, hL_eq] at hsE; exact hsE)
    have hcontra_sq (z : F) (hz : (a₀ : F) * c₀ = z ^ 2) : False :=
      hac_nsq ⟨Units.mk0 z (fun h0 ↦ mul_ne_zero a₀.ne_zero c₀.ne_zero
        (by rw [hz, h0, zero_pow two_ne_zero])), Units.ext (by simpa [sq] using hz)⟩
    rcases eq_zero_or_eq_zero_of_add_mul_sq_mem h2sep hrc2M hrcM huM hvM
        (by rw [← hsv, hs_sq]; exact αM.2) with rfl | rfl
    · have hα_eq : αM = algebraMap F M c₀ * ⟨v, hvM⟩ ^ 2 := Subtype.ext <| by
        simpa [αM, hsv, mul_pow, hrc, mul_comm] using hs_sq.symm
      have hn := congrArg (Algebra.norm F) hα_eq
      rw [show Algebra.norm F αM = (d : F) ^ 2 * a₀ * c₀ from hα_norm, map_mul,
        Algebra.norm_algebraMap, hM_fin, map_pow] at hn
      refine hcontra_sq (c₀ * Algebra.norm F (⟨v, hvM⟩ : M) / d) ?_
      have hd0 : (d : F) ≠ 0 := d.ne_zero
      calc (a₀ : F) * c₀ = ((d : F) ^ 2 * a₀ * c₀) / (d : F) ^ 2 := by field_simp [hd0]
        _ = ((c₀ : F) ^ 2 * (Algebra.norm F (⟨v, hvM⟩ : M)) ^ 2) / (d : F) ^ 2 := by rw [hn]
        _ = (c₀ * Algebra.norm F (⟨v, hvM⟩ : M) / d) ^ 2 := by ring
    · have hα_eq : αM = ⟨u, huM⟩ ^ 2 := Subtype.ext <| by simpa [αM, hsv] using hs_sq.symm
      have hn := congrArg (Algebra.norm F) hα_eq
      rw [show Algebra.norm F αM = (d : F) ^ 2 * a₀ * c₀ from hα_norm, map_pow] at hn
      refine hcontra_sq (Algebra.norm F (⟨u, huM⟩ : M) / d) ?_
      have hd0 : (d : F) ≠ 0 := d.ne_zero
      calc (a₀ : F) * c₀ = ((d : F) ^ 2 * a₀ * c₀) / (d : F) ^ 2 := by field_simp [hd0]
        _ = (Algebra.norm F (⟨u, huM⟩ : M)) ^ 2 / (d : F) ^ 2 := by rw [hn]
        _ = (Algebra.norm F (⟨u, huM⟩ : M) / d) ^ 2 := by ring
  have hK_fin : Module.finrank F K = 8 := by
    rw [hK_eq, IntermediateField.finrank_sup_adjoin_simple_eq_mul_two E
      (by rw [hs_sq]; exact (hE_eq ▸ le_sup_right : M ≤ E) αM.2) hs_not_E, hE_fin]
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [hK_fin]; decide)
  have hEK : E ≤ K := hK_eq ▸ le_sup_left
  have hLK : L ≤ K := (hE_eq ▸ le_sup_left : L ≤ E).trans hEK
  have hMK : M ≤ K := (hE_eq ▸ le_sup_right : M ≤ E).trans hEK
  have hsK : F⟮s_d⟯ ≤ K := hK_eq ▸ le_sup_right
  let r_cK : K := ⟨r_c, hLK (hL_eq ▸ IntermediateField.mem_adjoin_simple_self F r_c)⟩
  let r_aK : K := ⟨r_a, hMK (hM_eq ▸ IntermediateField.mem_adjoin_simple_self F r_a)⟩
  let s_dK : K := ⟨s_d, hsK (IntermediateField.mem_adjoin_simple_self F s_d)⟩
  have hrcK_sq : r_cK ^ 2 = algebraMap F K c₀ := Subtype.ext (by simpa [r_cK] using hrc)
  have hraK_sq : r_aK ^ 2 = algebraMap F K a₀ := Subtype.ext (by simpa [r_aK] using hra)
  have hsdK_sq : s_dK ^ 2 = IntermediateField.inclusion hMK αM :=
    Subtype.ext (by simpa [s_dK, αM] using hs_sq)
  obtain ⟨σ_M, hσ_M_ne1⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F M
  have hα_K_ne0 : IntermediateField.inclusion hMK αM ≠ 0 := (map_ne_zero _).mpr α.ne_zero
  let s' : K := (r_cK * algebraMap F K d * r_aK / IntermediateField.inclusion hMK αM) * s_dK
  have hs'_sq : s' ^ 2 = IntermediateField.inclusion hMK (σ_M αM) := by
    have hprod : IntermediateField.inclusion hMK αM *
        IntermediateField.inclusion hMK (σ_M αM) = algebraMap F K ((d : F) ^ 2 * a₀ * c₀) := by
      rw [← map_mul, ← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F M hσ_M_ne1,
        show Algebra.norm F αM = _ from hα_norm, AlgHom.commutes]
    have hs'2 : s' ^ 2 = algebraMap F K ((d : F) ^ 2 * a₀ * c₀) /
        IntermediateField.inclusion hMK αM := by
      simp only [s', mul_pow, div_pow, hsdK_sq, hrcK_sq, hraK_sq]
      field_simp [hα_K_ne0]; simp only [map_mul, map_pow]; ring
    rw [hs'2, ← hprod, mul_div_cancel_left₀ _ hα_K_ne0]
  let P_d : Polynomial F :=
    (Polynomial.X ^ 2 - Polynomial.C (a₀ : F)) * (Polynomial.X ^ 2 - Polynomial.C (c₀ : F)) *
      (Polynomial.X ^ 4 - Polynomial.C (Algebra.trace F M αM) * Polynomial.X ^ 2 +
        Polynomial.C (Algebra.norm F αM))
  have hgen_top (A : IntermediateField F K) (hraA : r_aK ∈ A) (hrcA : r_cK ∈ A)
      (hsdA : s_dK ∈ A) : A = ⊤ := eq_top_iff.mpr fun y _ ↦ (IntermediateField.mem_lift y).mp <| by
    have hle : (F⟮r_c⟯ ⊔ F⟮r_a⟯) ⊔ F⟮s_d⟯ ≤ IntermediateField.lift A := sup_le (sup_le
      (IntermediateField.adjoin_simple_le_iff.mpr ((IntermediateField.mem_lift r_cK).mpr hrcA))
      (IntermediateField.adjoin_simple_le_iff.mpr ((IntermediateField.mem_lift r_aK).mpr hraA)))
      (IntermediateField.adjoin_simple_le_iff.mpr ((IntermediateField.mem_lift s_dK).mpr hsdA))
    exact hle (by rw [← hL_eq, ← hM_eq, ← hE_eq, ← hK_eq]; exact y.2)
  have _ : Polynomial.IsSplittingField F K P_d := dihedralField_splits_biquad (s₂ := s')
    (show Algebra.norm F αM ≠ 0 by
      rw [show Algebra.norm F αM = (d : F) ^ 2 * a₀ * c₀ from hα_norm]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 d.ne_zero) a₀.ne_zero) c₀.ne_zero)
    hraK_sq hrcK_sq
    (by
      rw [← AlgHom.commutes (IntermediateField.inclusion hMK),
        Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F M hσ_M_ne1, map_add,
        hsdK_sq, hs'_sq])
    (by
      rw [← AlgHom.commutes (IntermediateField.inclusion hMK),
        Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F M hσ_M_ne1, map_mul,
        hsdK_sq, hs'_sq])
    hgen_top
  have _ : Normal F K := Normal.of_isSplittingField P_d
  have _ : Algebra.IsSeparable F K :=
    Algebra.isSeparable_tower_bot_of_isSeparable F K (SeparableClosure F)
  have _ : IsGalois F K := ⟨⟩
  exact ⟨hL_fin, hM_fin, hML_ne, hrcM, hraL, hE_fin, hs_not_E, hK_fin, inferInstance⟩

private lemma exists_quad_aut_fixing_restrict {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [Algebra.IsSeparable F Ω] {L E : IntermediateField F Ω} (hLE : L ≤ E)
    (hL : Module.finrank F L = 2) (hE : Module.finrank F E = 4)
    {x y : Ω} {a : Fˣ} (hx : x ∈ L) (hy : y ∈ E) (hyL : y ∉ L)
    (hy2 : y ^ 2 = algebraMap F Ω a) :
    ∃ τ : Gal(E/F), τ ⟨x, hLE hx⟩ = ⟨x, hLE hx⟩ ∧
      τ ⟨y, hy⟩ = -⟨y, hy⟩ ∧ τ ^ 2 = 1 := by
  have _ : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have _ : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E Ω
  let L_in : IntermediateField F E := IntermediateField.restrict hLE
  have _ : Algebra.IsSeparable L_in E := Algebra.isSeparable_tower_top_of_isSeparable F L_in E
  have hL_in : Module.finrank F L_in = 2 := by
    rw [← (IntermediateField.restrictAlgEquiv hLE).toLinearEquiv.finrank_eq]; exact hL
  have hEL : Module.finrank L_in E = 2 := by
    have hmul := Module.finrank_mul_finrank F L_in E
    rw [hL_in, hE] at hmul; omega
  have _ : Algebra.IsQuadraticExtension L_in E := ⟨hEL⟩
  obtain ⟨τ₀, hτ₀⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one L_in E
  refine ⟨τ₀.restrictScalars F, ?_, ?_, ?_⟩
  · exact τ₀.commutes ⟨⟨x, hLE hx⟩, (IntermediateField.mem_restrict hLE ⟨x, hLE hx⟩).mpr hx⟩
  · refine (sq_eq_sq_iff_eq_or_eq_neg.mp (by
      change (τ₀ ⟨y, hy⟩) ^ 2 = (⟨y, hy⟩ : E) ^ 2
      rw [← map_pow, show (⟨y, hy⟩ : E) ^ 2 = algebraMap L_in E (algebraMap F L_in a) from
        Subtype.ext hy2, τ₀.commutes])).resolve_left fun hfix ↦ hyL ?_
    obtain ⟨b, hb⟩ :=
      (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self L_in E hτ₀).mpr hfix
    have hbL := (IntermediateField.mem_restrict hLE b.1).mp b.2
    have hby : (b.1 : Ω) = y := congrArg (Subtype.val : E → Ω) hb
    rwa [hby] at hbL
  · apply AlgEquiv.ext; intro z
    have hsq := congrArg (fun φ : E ≃ₐ[L_in] E ↦ φ z)
      (Algebra.IsQuadraticExtension.algEquiv_mul_self L_in E τ₀)
    change τ₀ (τ₀ z) = z
    exact hsq

private lemma dihedralField_biquad_aut {F : Type*} [Field F]
    {a₀ c₀ : Fˣ} {r_a r_c : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    {L M E : IntermediateField F (SeparableClosure F)}
    (hL_eq : L = F⟮r_c⟯) (hM_eq : M = F⟮r_a⟯) (hE_eq : E = L ⊔ M)
    (hL_fin : Module.finrank F L = 2) (hM_fin : Module.finrank F M = 2)
    (hrcM : r_c ∉ M) (hraL : r_a ∉ L) (hE_fin : Module.finrank F E = 4)
    (hrcE : r_c ∈ E) (hraE : r_a ∈ E) :
    ∃ τ_E σ_E : Gal(E/F), Normal F E ∧ τ_E ⟨r_c, hrcE⟩ = ⟨r_c, hrcE⟩ ∧
      σ_E ⟨r_a, hraE⟩ = ⟨r_a, hraE⟩ ∧ τ_E ⟨r_a, hraE⟩ = -⟨r_a, hraE⟩ ∧
      σ_E ⟨r_c, hrcE⟩ = -⟨r_c, hrcE⟩ ∧ τ_E ^ 2 = 1 ∧ σ_E ^ 2 = 1 ∧
      (σ_E * τ_E) * (σ_E * τ_E) = 1 := by
  have _ : Normal F M := @Algebra.IsQuadraticExtension.normal F M _ _ _ ⟨hM_fin⟩
  have _ : Normal F L := @Algebra.IsQuadraticExtension.normal F L _ _ _ ⟨hL_fin⟩
  have hLE : L ≤ E := hE_eq ▸ le_sup_left
  have hME : M ≤ E := hE_eq ▸ le_sup_right
  have hnormE : Normal F E := hE_eq ▸ IntermediateField.normal_sup F (SeparableClosure F) L M
  have hrcL : r_c ∈ L := hL_eq ▸ IntermediateField.mem_adjoin_simple_self F r_c
  have hraM : r_a ∈ M := hM_eq ▸ IntermediateField.mem_adjoin_simple_self F r_a
  obtain ⟨τ_E, hτ_E_rc, hτ_E_ra, hτ_E_sq⟩ :=
    exists_quad_aut_fixing_restrict hLE hL_fin hE_fin hrcL hraE hraL hra
  obtain ⟨σ_E, hσ_E_ra, hσ_E_rc, hσ_E_sq⟩ :=
    exists_quad_aut_fixing_restrict hME hM_fin hE_fin hraM hrcE hrcM hrc
  have hst_E : (σ_E * τ_E) * (σ_E * τ_E) = 1 := by
    let ψ : Gal(E/F) := (σ_E * τ_E) * (σ_E * τ_E)
    have hfix_a : ψ ⟨r_a, hraE⟩ = ⟨r_a, hraE⟩ := by
      change σ_E (τ_E (σ_E (τ_E ⟨r_a, hraE⟩))) = ⟨r_a, hraE⟩
      rw [hτ_E_ra, map_neg, hσ_E_ra, map_neg, hτ_E_ra, neg_neg, hσ_E_ra]
    have hfix_c : ψ ⟨r_c, hrcE⟩ = ⟨r_c, hrcE⟩ := by
      change σ_E (τ_E (σ_E (τ_E ⟨r_c, hrcE⟩))) = ⟨r_c, hrcE⟩
      rw [hτ_E_rc, hσ_E_rc, map_neg, hτ_E_rc, map_neg, hσ_E_rc, neg_neg]
    let EqE : IntermediateField F E :=
      { carrier := {x | ψ x = x}
        zero_mem' := map_zero ψ
        one_mem' := map_one ψ
        add_mem' := fun {a b} ha hb ↦ by
          change ψ a = a at ha; change ψ b = b at hb
          change ψ (a + b) = a + b; rw [map_add, ha, hb]
        mul_mem' := fun {a b} ha hb ↦ by
          change ψ a = a at ha; change ψ b = b at hb
          change ψ (a * b) = a * b; rw [map_mul, ha, hb]
        algebraMap_mem' := fun r ↦ ψ.commutes r
        inv_mem' := fun {a} ha ↦ by
          change ψ a = a at ha; change ψ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
    have hE_top : EqE = ⊤ := eq_top_iff.mpr fun x _ ↦ (IntermediateField.mem_lift x).mp <| by
      have hle : F⟮r_c⟯ ⊔ F⟮r_a⟯ ≤ IntermediateField.lift EqE := sup_le
        (IntermediateField.adjoin_simple_le_iff.mpr
          ((IntermediateField.mem_lift (⟨r_c, hrcE⟩ : E)).mpr hfix_c))
        (IntermediateField.adjoin_simple_le_iff.mpr
          ((IntermediateField.mem_lift (⟨r_a, hraE⟩ : E)).mpr hfix_a))
      exact hle (by rw [← hL_eq, ← hM_eq, ← hE_eq]; exact x.2)
    apply AlgEquiv.ext; intro y
    exact (hE_top ▸ trivial : y ∈ EqE)
  exact ⟨τ_E, σ_E, hnormE, hτ_E_rc, hσ_E_ra, hτ_E_ra, hσ_E_rc, hτ_E_sq, hσ_E_sq, hst_E⟩

private lemma aut_on_quad_of_apply_gen {F K M : Type*} [Field F] [Field K] [Field M]
    [Algebra F K] [Algebra F M] [Algebra.IsQuadraticExtension F M] [Normal F M]
    (h2K : (2 : K) ≠ 0) (f : M →ₐ[F] K) {σ : Gal(M/F)} (hσ : σ ≠ 1)
    {x : M} (hx0 : f x ≠ 0) (hσx : σ x = -x) (g : Gal(K/F)) :
    (g (f x) = f x → ∀ z : M, g (f z) = f z) ∧
    (g (f x) = -f x → ∀ z : M, g (f z) = f (σ z)) := by
  refine ⟨fun hfix z ↦ ?_, fun hneg z ↦ ?_⟩
  · have hres : f.restrictNormalHom g = 1 :=
      (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F M hσ
        (f.restrictNormalHom g)).resolve_right fun h ↦ by
        have h1 := f.restrictNormalHom_commutes g x
        rw [h, hσx, map_neg, hfix] at h1
        have h2x : (2 : K) * f x = 0 := by linear_combination -h1
        exact hx0 ((mul_eq_zero.mp h2x).resolve_left h2K)
    have hcomm := f.restrictNormalHom_commutes g z
    rw [hres, AlgEquiv.one_apply] at hcomm
    exact hcomm.symm
  · have hres : f.restrictNormalHom g = σ :=
      (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F M hσ
        (f.restrictNormalHom g)).resolve_left fun h ↦ by
        have h1 := f.restrictNormalHom_commutes g x
        rw [h, AlgEquiv.one_apply, hneg] at h1
        have h2x : (2 : K) * f x = 0 := by linear_combination h1
        exact hx0 ((mul_eq_zero.mp h2x).resolve_left h2K)
    have hcomm := f.restrictNormalHom_commutes g z
    rw [hres] at hcomm
    exact hcomm.symm

private lemma q_aut_relations {F M K : Type*} [Field F] [Field M] [Field K]
    [Algebra F M] [Algebra F K] [Algebra.IsQuadraticExtension F M]
    (inclMK : M →ₐ[F] K) {σ_M : Gal(M/F)} (hσ_M_ne1 : σ_M ≠ 1)
    {a₀ c₀ d : Fˣ} {αM : M} (hα0 : inclMK αM ≠ 0)
    (hα_norm : Algebra.norm F αM = (d : F) ^ 2 * a₀ * c₀)
    {r_aK r_cK s_dK : K}
    (hraK_sq : r_aK ^ 2 = algebraMap F K a₀)
    (hrcK_sq : r_cK ^ 2 = algebraMap F K c₀)
    (hsdK_sq : s_dK ^ 2 = inclMK αM)
    (s_aut r_aut : Gal(K/F))
    (hs_rcK : s_aut r_cK = -r_cK) (hs_raK : s_aut r_aK = r_aK)
    (hr_rcK : r_aut r_cK = r_cK) (hr_raK : r_aut r_aK = -r_aK)
    (hs_on_M : ∀ z : M, s_aut (inclMK z) = inclMK z)
    (hr_on_M : ∀ z : M, r_aut (inclMK z) = inclMK (σ_M z)) :
    let q_K : K := r_cK * algebraMap F K d * r_aK / inclMK αM
    (∃ η : K, (η = 1 ∨ η = -1) ∧ s_aut s_dK = η * s_dK) ∧
    (∃ ε : K, (ε = 1 ∨ ε = -1) ∧ r_aut s_dK = ε * q_K * s_dK) ∧
    r_aut q_K * q_K = -1 ∧ s_aut q_K = -q_K := by
  let q_K : K := r_cK * algebraMap F K d * r_aK / inclMK αM
  have hprod : inclMK αM * inclMK (σ_M αM) = algebraMap F K ((d : F) ^ 2 * a₀ * c₀) := by
    rw [← map_mul, ← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F M hσ_M_ne1,
      hα_norm, AlgHom.commutes]
  have hs_sd : ∃ η : K, (η = 1 ∨ η = -1) ∧ s_aut s_dK = η * s_dK := by
    have hsq : (s_aut s_dK) ^ 2 = s_dK ^ 2 := by rw [← map_pow, hsdK_sq, hs_on_M]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2'
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h1⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact h2'⟩
  have hr_sd : ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ r_aut s_dK = ε * q_K * s_dK := by
    have hq_sq : (q_K * s_dK) ^ 2 = inclMK (σ_M αM) := by
      have hq2 : (q_K * s_dK) ^ 2 = algebraMap F K ((d : F) ^ 2 * a₀ * c₀) / inclMK αM := by
        dsimp only [q_K]
        rw [mul_pow, div_pow, mul_pow, mul_pow, hsdK_sq, hrcK_sq, hraK_sq]
        field_simp [hα0]
        simp only [map_mul, map_pow]; ring
      rw [hq2, ← hprod, mul_div_cancel_left₀ _ hα0]
    have hsq : (r_aut s_dK) ^ 2 = (q_K * s_dK) ^ 2 := by
      rw [← map_pow, hsdK_sq, hr_on_M, ← hq_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2'
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h1⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, neg_mul]; exact h2'⟩
  have hq_prod : r_aut q_K * q_K = -1 := by
    have h1 : r_aut q_K = r_cK * algebraMap F K d * (-r_aK) / inclMK (σ_M αM) := by
      dsimp only [q_K]
      rw [map_div₀, map_mul, map_mul, hr_rcK, hr_raK, AlgEquiv.commutes, hr_on_M]
    have hdac : algebraMap F K ((d : F) ^ 2 * a₀ * c₀) ≠ 0 := (map_ne_zero _).mpr
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 d.ne_zero) a₀.ne_zero) c₀.ne_zero)
    rw [h1]
    calc (r_cK * algebraMap F K d * (-r_aK) / inclMK (σ_M αM)) *
          (r_cK * algebraMap F K d * r_aK / inclMK αM)
        = -(r_cK ^ 2 * (algebraMap F K d) ^ 2 * r_aK ^ 2) / (inclMK αM * inclMK (σ_M αM)) := by
            ring
      _ = -(algebraMap F K ((d : F) ^ 2 * a₀ * c₀)) / algebraMap F K ((d : F) ^ 2 * a₀ * c₀) := by
            rw [hrcK_sq, hraK_sq, hprod]; simp only [map_mul, map_pow]; ring
      _ = -1 := by rw [neg_div, div_self hdac]
  have hs_qK : s_aut q_K = -q_K := by
    dsimp only [q_K]
    rw [map_div₀, map_mul, map_mul, hs_rcK, hs_raK, AlgEquiv.commutes, hs_on_M]
    ring
  exact ⟨hs_sd, hr_sd, hq_prod, hs_qK⟩

private lemma dihedralField_lift_involutions (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    {a₀ c₀ d : Fˣ} (ha₀ : ¬ IsSquare a₀)
    {r_a r_c s_d : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    {L M E K : IntermediateField F (SeparableClosure F)}
    (hM_eq : M = F⟮r_a⟯) (hE_eq : E = L ⊔ M) (hK_eq : K = E ⊔ F⟮s_d⟯)
    (α : Mˣ) (hα_norm : Algebra.norm F α.1 = (d : F) ^ 2 * a₀ * c₀)
    (hs_sq : s_d ^ 2 = α.1.1)
    (hM_fin : Module.finrank F M = 2) (hE_fin : Module.finrank F E = 4)
    (hK_fin : Module.finrank F K = 8) (hK_gal : IsGalois F K)
    {τ_E σ_E : Gal(E/F)} (hnormE : Normal F E)
    (hrcE : r_c ∈ E) (hraE : r_a ∈ E)
    (hτ_E_rc : τ_E ⟨r_c, hrcE⟩ = ⟨r_c, hrcE⟩)
    (hσ_E_ra : σ_E ⟨r_a, hraE⟩ = ⟨r_a, hraE⟩)
    (hτ_E_ra : τ_E ⟨r_a, hraE⟩ = -⟨r_a, hraE⟩)
    (hσ_E_rc : σ_E ⟨r_c, hrcE⟩ = -⟨r_c, hrcE⟩) :
    have hEK : E ≤ K := hK_eq ▸ le_sup_left
    have hMK : M ≤ K := (hE_eq ▸ le_sup_right : M ≤ E).trans hEK
    let inclEK : E →ₐ[F] K := IntermediateField.inclusion hEK
    let r_cK : K := ⟨r_c, hEK hrcE⟩
    let r_aK : K := ⟨r_a, hEK hraE⟩
    let s_dK : K := ⟨s_d, (hK_eq ▸ le_sup_right : F⟮s_d⟯ ≤ K)
      (IntermediateField.mem_adjoin_simple_self F s_d)⟩
    let q_K : K := r_cK * algebraMap F K d * r_aK / IntermediateField.inclusion hMK α.1
    ∃ (s_aut r_aut : Gal(K/F)) (η ε : K),
      (∀ z : E, s_aut (inclEK z) = inclEK (σ_E z)) ∧
      (∀ z : E, r_aut (inclEK z) = inclEK (τ_E z)) ∧
      s_aut r_cK = -r_cK ∧ r_aut r_cK = r_cK ∧
      (η = 1 ∨ η = -1) ∧ s_aut s_dK = η * s_dK ∧
      (ε = 1 ∨ ε = -1) ∧ r_aut s_dK = ε * q_K * s_dK ∧
      r_aut q_K * q_K = -1 ∧ s_aut q_K = -q_K := by
  have : NeZero (2 : F) := ⟨h2⟩
  have _ : IsGalois F K := hK_gal
  have _ : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [hM_fin]; decide)
  have _ : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE_fin]; decide)
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [hK_fin]; decide)
  have _ : Algebra.IsQuadraticExtension F M := ⟨hM_fin⟩
  have _ : Normal F M := Algebra.IsQuadraticExtension.normal F M
  have hEK : E ≤ K := hK_eq ▸ le_sup_left
  have hMK : M ≤ K := (hE_eq ▸ le_sup_right : M ≤ E).trans hEK
  let inclEK : E →ₐ[F] K := IntermediateField.inclusion hEK
  obtain ⟨s_aut, hs_aut⟩ := inclEK.restrictNormalHom_surjective σ_E
  obtain ⟨r_aut, hr_aut⟩ := inclEK.restrictNormalHom_surjective τ_E
  have hs_on_E (z : E) : s_aut (inclEK z) = inclEK (σ_E z) := by
    rw [← hs_aut]; exact (inclEK.restrictNormalHom_commutes s_aut z).symm
  have hr_on_E (z : E) : r_aut (inclEK z) = inclEK (τ_E z) := by
    rw [← hr_aut]; exact (inclEK.restrictNormalHom_commutes r_aut z).symm
  let r_cK : K := ⟨r_c, hEK hrcE⟩
  let r_aK : K := ⟨r_a, hEK hraE⟩
  let s_dK : K :=
    ⟨s_d, (hK_eq ▸ le_sup_right : F⟮s_d⟯ ≤ K) (IntermediateField.mem_adjoin_simple_self F s_d)⟩
  have hs_rcK : s_aut r_cK = -r_cK := by
    have h1 := hs_on_E ⟨r_c, hrcE⟩; rw [hσ_E_rc, map_neg] at h1; exact h1
  have hs_raK : s_aut r_aK = r_aK := by
    have h1 := hs_on_E ⟨r_a, hraE⟩; rw [hσ_E_ra] at h1; exact h1
  have hr_rcK : r_aut r_cK = r_cK := by
    have h1 := hr_on_E ⟨r_c, hrcE⟩; rw [hτ_E_rc] at h1; exact h1
  have hr_raK : r_aut r_aK = -r_aK := by
    have h1 := hr_on_E ⟨r_a, hraE⟩; rw [hτ_E_ra, map_neg] at h1; exact h1
  have h2K : (2 : K) ≠ 0 := (NeZero.nat_of_injective (algebraMap F K).injective).out
  have hraK_sq : r_aK ^ 2 = algebraMap F K a₀ := Subtype.ext hra
  have hrcK_sq : r_cK ^ 2 = algebraMap F K c₀ := Subtype.ext hrc
  have hraK_ne0 : r_aK ≠ 0 := fun h0 ↦ a₀.ne_zero <| FaithfulSMul.algebraMap_injective F K
    (by simpa [h0] using hraK_sq.symm)
  obtain ⟨σ_M, hσ_M_ne1⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F M
  let r_aM : M := ⟨r_a, hM_eq ▸ IntermediateField.mem_adjoin_simple_self F r_a⟩
  have hraM_sq : r_aM ^ 2 = algebraMap F M a₀ := Subtype.ext hra
  have hσ_ra : σ_M r_aM = -r_aM :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by
      rw [← map_pow, hraM_sq, σ_M.commutes])).resolve_left fun hfix ↦ by
      obtain ⟨b, hb⟩ :=
        (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self
          F M hσ_M_ne1).mpr hfix
      have hb_sq : algebraMap F M b ^ 2 = algebraMap F M a₀ := by rw [hb, hraM_sq]
      have hb2 : (b : F) ^ 2 = a₀ :=
        FaithfulSMul.algebraMap_injective F M (by simpa [map_pow] using hb_sq)
      exact ha₀ ⟨Units.mk0 b (fun h0 ↦ a₀.ne_zero (by simpa [h0] using hb2.symm)),
        Units.ext (by simpa [sq] using hb2.symm)⟩
  let inclMK : M →ₐ[F] K := IntermediateField.inclusion hMK
  have hs_on_M : ∀ z : M, s_aut (inclMK z) = inclMK z :=
    (aut_on_quad_of_apply_gen h2K inclMK hσ_M_ne1 hraK_ne0 hσ_ra s_aut).1 hs_raK
  have hr_on_M : ∀ z : M, r_aut (inclMK z) = inclMK (σ_M z) :=
    (aut_on_quad_of_apply_gen h2K inclMK hσ_M_ne1 hraK_ne0 hσ_ra r_aut).2 hr_raK
  have hsdK_sq : s_dK ^ 2 = inclMK α.1 := Subtype.ext hs_sq
  obtain ⟨⟨η, hη, hs_sd_eq⟩, ⟨ε, hε, hr_sd_eq⟩, hq_prod, hs_qK⟩ :=
    q_aut_relations inclMK hσ_M_ne1 ((map_ne_zero inclMK).mpr α.ne_zero) hα_norm
      hraK_sq hrcK_sq hsdK_sq s_aut r_aut hs_rcK hs_raK hr_rcK hr_raK
      hs_on_M hr_on_M
  exact ⟨s_aut, r_aut, η, ε, hs_on_E, hr_on_E, hs_rcK, hr_rcK, hη, hs_sd_eq, hε, hr_sd_eq,
    hq_prod, hs_qK⟩

private lemma dihedralField_aut_relations {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {r_a r_c s_d : SeparableClosure F}
    {L M E K : IntermediateField F (SeparableClosure F)}
    (hL_eq : L = F⟮r_c⟯) (hM_eq : M = F⟮r_a⟯) (hE_eq : E = L ⊔ M) (hK_eq : K = E ⊔ F⟮s_d⟯)
    (hEK : E ≤ K) (hrcE : r_c ∈ E) (hraE : r_a ∈ E) (hsdK : s_d ∈ K)
    {τ_E σ_E : Gal(E/F)} (hτ_E_sq : τ_E ^ 2 = 1) (hσ_E_sq : σ_E ^ 2 = 1)
    (hst_E : (σ_E * τ_E) * (σ_E * τ_E) = 1)
    {s_aut r_aut : Gal(K/F)} {η ε q_K : K}
    (hs_on_E : ∀ z : E, s_aut (IntermediateField.inclusion hEK z) =
      IntermediateField.inclusion hEK (σ_E z))
    (hr_on_E : ∀ z : E, r_aut (IntermediateField.inclusion hEK z) =
      IntermediateField.inclusion hEK (τ_E z))
    (hs_rcK : s_aut ⟨r_c, hEK hrcE⟩ = -⟨r_c, hEK hrcE⟩)
    (hr_rcK : r_aut ⟨r_c, hEK hrcE⟩ = ⟨r_c, hEK hrcE⟩)
    (hsdK_ne0 : (⟨s_d, hsdK⟩ : K) ≠ 0) (hrcK_ne0 : (⟨r_c, hEK hrcE⟩ : K) ≠ 0)
    (hη : η = 1 ∨ η = -1) (hs_sd_eq : s_aut ⟨s_d, hsdK⟩ = η * ⟨s_d, hsdK⟩)
    (hε : ε = 1 ∨ ε = -1) (hr_sd_eq : r_aut ⟨s_d, hsdK⟩ = ε * q_K * ⟨s_d, hsdK⟩)
    (hq_prod : r_aut q_K * q_K = -1) (hs_qK : s_aut q_K = -q_K) :
    s_aut * s_aut = 1 ∧ s_aut ≠ 1 ∧ (s_aut * r_aut) * (s_aut * r_aut) = 1 ∧
      s_aut * r_aut ≠ 1 ∧ orderOf r_aut = 4 := by
  let inclEK : E →ₐ[F] K := IntermediateField.inclusion hEK
  let r_cK : K := ⟨r_c, hEK hrcE⟩
  let s_dK : K := ⟨s_d, hsdK⟩
  have h2K : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap F K)).mpr h2
  have hK_gen_eq {g₁ g₂ : Gal(K/F)} (heE : ∀ z : E, g₁ (inclEK z) = g₂ (inclEK z))
      (hes : g₁ s_dK = g₂ s_dK) : g₁ = g₂ := by
    let EqK : IntermediateField F K :=
      { carrier := {y | g₁ y = g₂ y}
        zero_mem' := by simp
        one_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change g₁ a = g₂ a at ha; change g₁ b = g₂ b at hb
          change g₁ (a + b) = g₂ (a + b); rw [map_add, map_add, ha, hb]
        mul_mem' := fun {a b} ha hb ↦ by
          change g₁ a = g₂ a at ha; change g₁ b = g₂ b at hb
          change g₁ (a * b) = g₂ (a * b); rw [map_mul, map_mul, ha, hb]
        algebraMap_mem' := fun r ↦ by change g₁ _ = g₂ _; rw [g₁.commutes, g₂.commutes]
        inv_mem' := fun {x} hx ↦ by
          change g₁ x = g₂ x at hx; change g₁ x⁻¹ = g₂ x⁻¹; rw [map_inv₀, map_inv₀, hx] }
    have htop : EqK = ⊤ := eq_top_iff.mpr fun y _ ↦ (IntermediateField.mem_lift y).mp <| by
      have hle : (F⟮r_c⟯ ⊔ F⟮r_a⟯) ⊔ F⟮s_d⟯ ≤ IntermediateField.lift EqK := sup_le (sup_le
        (IntermediateField.adjoin_simple_le_iff.mpr
          ((IntermediateField.mem_lift (⟨r_c, hEK hrcE⟩ : K)).mpr (heE ⟨r_c, hrcE⟩)))
        (IntermediateField.adjoin_simple_le_iff.mpr
          ((IntermediateField.mem_lift (⟨r_a, hEK hraE⟩ : K)).mpr (heE ⟨r_a, hraE⟩))))
        (IntermediateField.adjoin_simple_le_iff.mpr
          ((IntermediateField.mem_lift s_dK).mpr hes))
      exact hle (by rw [← hL_eq, ← hM_eq, ← hE_eq, ← hK_eq]; exact y.2)
    apply AlgEquiv.ext; intro y
    exact (htop ▸ trivial : y ∈ EqK)
  have hs_sq_aut : s_aut * s_aut = 1 := hK_gen_eq
    (fun z ↦ by
      change s_aut (s_aut (inclEK z)) = inclEK z; rw [hs_on_E, hs_on_E]
      have hz := congrArg (fun φ : Gal(E/F) ↦ φ z) hσ_E_sq
      change σ_E (σ_E z) = z at hz; exact congrArg inclEK hz)
    (by
      change s_aut (s_aut s_dK) = s_dK
      rcases hη with rfl | rfl
      · rw [hs_sd_eq, one_mul, hs_sd_eq, one_mul]
      · rw [hs_sd_eq, neg_mul, one_mul, map_neg, hs_sd_eq, neg_mul, one_mul, neg_neg])
  have hs_ne1_aut : s_aut ≠ 1 := fun h1 ↦ hrcK_ne0 <| by
    have h2' := congrArg (fun φ : Gal(K/F) ↦ φ r_cK) h1
    rw [AlgEquiv.one_apply, hs_rcK] at h2'
    have h2rc : (2 : K) * r_cK = 0 := by linear_combination -h2'
    exact (mul_eq_zero.mp h2rc).resolve_left h2K
  have hr2_sd : (r_aut ^ 2) s_dK = -s_dK := by
    rw [sq, AlgEquiv.mul_apply, hr_sd_eq]
    rcases hε with rfl | rfl
    · simp only [one_mul, map_mul, hr_sd_eq]; rw [← mul_assoc, hq_prod]; ring
    · simp only [neg_mul, one_mul, map_neg, map_mul, hr_sd_eq, mul_neg, neg_neg]
      rw [← mul_assoc, hq_prod]; ring
  have hr4_aut : r_aut ^ 4 = 1 := by
    have hr2_on_E (z : E) : (r_aut ^ 2) (inclEK z) = inclEK z := by
      rw [sq, AlgEquiv.mul_apply, hr_on_E, hr_on_E]
      have hz := congrArg (fun φ : Gal(E/F) ↦ φ z) hτ_E_sq
      change τ_E (τ_E z) = z at hz; exact congrArg inclEK hz
    have h4 : (r_aut ^ 2) * (r_aut ^ 2) = 1 := hK_gen_eq
      (fun z ↦ by rw [AlgEquiv.mul_apply, hr2_on_E, hr2_on_E, AlgEquiv.one_apply])
      (by rw [AlgEquiv.mul_apply, hr2_sd, map_neg, hr2_sd, neg_neg, AlgEquiv.one_apply])
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]; exact h4
  have hr2_ne1_aut : r_aut ^ 2 ≠ 1 := fun h1 ↦ hsdK_ne0 <| by
    have h2' := congrArg (fun φ : Gal(K/F) ↦ φ s_dK) h1
    rw [AlgEquiv.one_apply, hr2_sd] at h2'
    have h2sd : (2 : K) * s_dK = 0 := by linear_combination -h2'
    exact (mul_eq_zero.mp h2sd).resolve_left h2K
  have hr_ord : orderOf r_aut = 4 := by
    have hdvd : orderOf r_aut ∣ 4 := orderOf_dvd_of_pow_eq_one hr4_aut
    have hle4 : orderOf r_aut ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf r_aut :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hr4_aut⟩)
    interval_cases hord : orderOf r_aut
    · exact absurd (by
        have := pow_orderOf_eq_one r_aut; rw [hord, pow_one] at this; rw [this, one_pow])
        hr2_ne1_aut
    · exact absurd (by
        have := pow_orderOf_eq_one r_aut; rw [hord] at this; exact this) hr2_ne1_aut
    · exact absurd hdvd (by decide)
    · rfl
  have ht_sq_aut : (s_aut * r_aut) * (s_aut * r_aut) = 1 := hK_gen_eq
    (fun z ↦ by
      have h1 : s_aut (r_aut (s_aut (r_aut (inclEK z)))) = inclEK (σ_E (τ_E (σ_E (τ_E z)))) := by
        rw [hr_on_E, hs_on_E, hr_on_E, hs_on_E]
      have h2' := congrArg (fun φ : Gal(E/F) ↦ φ z) hst_E
      change σ_E (τ_E (σ_E (τ_E z))) = z at h2'
      change s_aut (r_aut (s_aut (r_aut (inclEK z)))) = inclEK z
      rw [h1, h2'])
    (by
      have hs_fix (u : K) (hu : u = 1 ∨ u = -1) : s_aut u = u := by
        rcases hu with rfl | rfl <;> simp
      have hr_fix (u : K) (hu : u = 1 ∨ u = -1) : r_aut u = u := by
        rcases hu with rfl | rfl <;> simp
      have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
      have hstep1 : s_aut (ε * q_K * s_dK) = -(ε * η) * q_K * s_dK := by
        rw [map_mul, map_mul, hs_fix ε hε, hs_qK, hs_sd_eq]; ring
      have hstep2 : r_aut (-(ε * η) * q_K * s_dK) = η * s_dK := by
        rw [map_mul, map_mul, map_neg, map_mul, hr_fix ε hε, hr_fix η hη, hr_sd_eq]
        have h1 : -(ε * η) * r_aut q_K * (ε * q_K * s_dK) =
            -(ε ^ 2) * η * (r_aut q_K * q_K) * s_dK := by ring
        rw [h1, hε2, hq_prod]; ring
      have hstep3 : s_aut (η * s_dK) = s_dK := by
        rw [map_mul, hs_fix η hη, hs_sd_eq, ← mul_assoc, ← sq, hη2, one_mul]
      change s_aut (r_aut (s_aut (r_aut s_dK))) = s_dK
      rw [hr_sd_eq, hstep1, hstep2, hstep3])
  have ht_ne1_aut : s_aut * r_aut ≠ 1 := fun h1 ↦ hrcK_ne0 <| by
    have h2' := congrArg (fun φ : Gal(K/F) ↦ φ r_cK) h1
    rw [AlgEquiv.one_apply, AlgEquiv.mul_apply, hr_rcK, hs_rcK] at h2'
    have h2rc : (2 : K) * r_cK = 0 := by linear_combination -h2'
    exact (mul_eq_zero.mp h2rc).resolve_left h2K
  exact ⟨hs_sq_aut, hs_ne1_aut, ht_sq_aut, ht_ne1_aut, hr_ord⟩

private lemma mem_fixingSubgroup_adjoin_simple_of_apply_eq {F K : Type*} [Field F] [Field K]
    [Algebra F K] {τ : K ≃ₐ[F] K} {x : K} (hx : τ x = x) : τ ∈ F⟮x⟯.fixingSubgroup := by
  rw [IntermediateField.fixingSubgroup_adjoin_simple]
  exact MulAction.mem_stabilizer_iff.mpr hx

private lemma dihedralField_galois_iso (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    {c₀ : Fˣ} (hc₀ : ¬ IsSquare c₀)
    {r_a r_c s_d : SeparableClosure F}
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    {L M E K : IntermediateField F (SeparableClosure F)}
    (hL_eq : L = F⟮r_c⟯) (hM_eq : M = F⟮r_a⟯) (hE_eq : E = L ⊔ M) (hK_eq : K = E ⊔ F⟮s_d⟯)
    (hEK : E ≤ K) (hrcE : r_c ∈ E) (hraE : r_a ∈ E) (hsdK : s_d ∈ K)
    (α : Mˣ) (hs_sq : s_d ^ 2 = α.1.1)
    (hL_fin : Module.finrank F L = 2) (hE_fin : Module.finrank F E = 4)
    (hK_fin : Module.finrank F K = 8) (hK_gal : IsGalois F K) (hnormE : Normal F E)
    {τ_E σ_E : Gal(E/F)} (hτ_E_sq : τ_E ^ 2 = 1) (hσ_E_sq : σ_E ^ 2 = 1)
    (hst_E : (σ_E * τ_E) * (σ_E * τ_E) = 1)
    {s_aut r_aut : Gal(K/F)} {η ε q_K : K}
    (hs_on_E : ∀ z : E, s_aut (IntermediateField.inclusion hEK z) =
      IntermediateField.inclusion hEK (σ_E z))
    (hr_on_E : ∀ z : E, r_aut (IntermediateField.inclusion hEK z) =
      IntermediateField.inclusion hEK (τ_E z))
    (hs_rcK : s_aut ⟨r_c, hEK hrcE⟩ = -⟨r_c, hEK hrcE⟩)
    (hr_rcK : r_aut ⟨r_c, hEK hrcE⟩ = ⟨r_c, hEK hrcE⟩)
    (hη : η = 1 ∨ η = -1) (hs_sd_eq : s_aut ⟨s_d, hsdK⟩ = η * ⟨s_d, hsdK⟩)
    (hε : ε = 1 ∨ ε = -1) (hr_sd_eq : r_aut ⟨s_d, hsdK⟩ = ε * q_K * ⟨s_d, hsdK⟩)
    (hq_prod : r_aut q_K * q_K = -1) (hs_qK : s_aut q_K = -q_K) :
    K ∈ galoisExtensionSet F (DihedralGroup 4) ∧
      dihedralCenterSubfield K = E ∧ dihedralCyclicFixedField K = L := by
  classical
  have _ : IsGalois F K := hK_gal
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [hK_fin]; decide)
  have hLK : L ≤ K := (hE_eq ▸ le_sup_left : L ≤ E).trans hEK
  have hMK : M ≤ K := (hE_eq ▸ le_sup_right : M ≤ E).trans hEK
  let r_cK : K := ⟨r_c, hEK hrcE⟩
  let s_dK : K := ⟨s_d, hsdK⟩
  have hrcK_sq : r_cK ^ 2 = algebraMap F K c₀ := Subtype.ext (by simpa [r_cK] using hrc)
  have hsdK_sq : s_dK ^ 2 = IntermediateField.inclusion hMK α.1 :=
    Subtype.ext (by simpa [s_dK] using hs_sq)
  have hrcK_ne0 : r_cK ≠ 0 := fun h0 ↦ c₀.ne_zero <| FaithfulSMul.algebraMap_injective F K
    (by simpa [h0] using hrcK_sq.symm)
  have hsdK_ne0 : s_dK ≠ 0 := fun h0 ↦ α.ne_zero <| Subtype.ext <| by
    have h0' := hsdK_sq; rw [h0, zero_pow (by decide : 2 ≠ 0)] at h0'
    exact (congrArg (Subtype.val : K → SeparableClosure F) h0').symm
  obtain ⟨hs_sq_aut, hs_ne1_aut, ht_sq_aut, ht_ne1_aut, hr_ord⟩ :=
    dihedralField_aut_relations h2 hL_eq hM_eq hE_eq hK_eq hEK hrcE hraE hsdK
      hτ_E_sq hσ_E_sq hst_E hs_on_E hr_on_E hs_rcK hr_rcK
      hsdK_ne0 hrcK_ne0 hη hs_sd_eq hε hr_sd_eq hq_prod hs_qK
  let t_aut : Gal(K/F) := s_aut * r_aut
  have hst_ord : orderOf (s_aut * t_aut) = 4 := by
    have hst : s_aut * t_aut = r_aut := by dsimp [t_aut]; rw [← mul_assoc, hs_sq_aut, one_mul]
    rw [hst]; exact hr_ord
  let φ := dihedralHom hs_sq_aut ht_sq_aut (hst_ord ▸ pow_orderOf_eq_one (s_aut * t_aut))
  have hφ_bij : Function.Bijective φ := by
    let _ : Fintype (DihedralGroup 4) := Fintype.ofFinite _
    let _ : Fintype Gal(K/F) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨dihedralHom_injective hs_sq_aut ht_sq_aut hs_ne1_aut ht_ne1_aut hst_ord, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, DihedralGroup.nat_card,
      IsGalois.card_aut_eq_finrank, hK_fin]
  let eGal : Gal(K/F) ≃* DihedralGroup 4 := (MulEquiv.ofBijective φ hφ_bij).symm
  have hK_mem : K ∈ galoisExtensionSet F (DihedralGroup 4) := ⟨inferInstance, ⟨eGal⟩⟩
  let E_K : IntermediateField F K := IntermediateField.restrict hEK
  let L_K : IntermediateField F K := IntermediateField.restrict hLK
  have _ : Normal F E_K := Normal.of_algEquiv (IntermediateField.restrictAlgEquiv hEK)
  have hE_K_norm : E_K.fixingSubgroup.Normal := by
    rw [← IntermediateField.restrictNormalHom_ker E_K]
    exact MonoidHom.normal_ker _
  have hE_K_card : Nat.card E_K.fixingSubgroup = 2 := by
    have hE_K_fin : Module.finrank F E_K = 4 := by
      rw [← (IntermediateField.restrictAlgEquiv hEK).toLinearEquiv.finrank_eq]; exact hE_fin
    have hmul := E_K.fixingSubgroup.index_mul_card
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hE_K_fin,
      IsGalois.card_aut_eq_finrank, hK_fin] at hmul; omega
  have hZ_eq_EK : E_K.fixingSubgroup = Subgroup.center Gal(K/F) :=
    (existsUnique_normal_card_eq_two_of_mulEquiv eGal).2.2
      E_K.fixingSubgroup hE_K_norm hE_K_card
  have hcenter_eq : dihedralCenterSubfield K = E := by
    rw [dihedralCenterSubfield_eq hK_mem, ← hZ_eq_EK, IsGalois.fixedField_fixingSubgroup]
    exact IntermediateField.lift_restrict hEK
  have hL_K_card : Nat.card L_K.fixingSubgroup = 4 := by
    have hL_K_fin : Module.finrank F L_K = 2 := by
      rw [← (IntermediateField.restrictAlgEquiv hLK).toLinearEquiv.finrank_eq]; exact hL_fin
    have hmul := L_K.fixingSubgroup.index_mul_card
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hL_K_fin,
      IsGalois.card_aut_eq_finrank, hK_fin] at hmul; omega
  have hr_mem_LK : r_aut ∈ L_K.fixingSubgroup := fun ⟨x, hx⟩ ↦ by
    have hL_K_eq : L_K = F⟮r_cK⟯ := IntermediateField.eq_of_le_of_finrank_eq
      (IntermediateField.adjoin_simple_le_iff.mpr (by
        rw [IntermediateField.mem_restrict, hL_eq]
        exact IntermediateField.mem_adjoin_simple_self F r_c))
      (by rw [TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hrcK_sq
            (Units.isSquare_coe_iff.not.mpr hc₀),
          ← (IntermediateField.restrictAlgEquiv hLK).toLinearEquiv.finrank_eq, hL_fin]) |>.symm
    have hle : Subgroup.zpowers r_aut ≤ L_K.fixingSubgroup := Subgroup.zpowers_le.mpr <| by
      rw [hL_K_eq]
      exact mem_fixingSubgroup_adjoin_simple_of_apply_eq hr_rcK
    exact (hle (Subgroup.mem_zpowers r_aut)) ⟨x, hx⟩
  have hL_fix_eq_zpow : L_K.fixingSubgroup = Subgroup.zpowers r_aut :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hr_mem_LK)
      (by rw [Nat.card_zpowers, hr_ord, hL_K_card])).symm
  have hC_eq_LK : L_K.fixingSubgroup = dihedralCyclicSubgroup Gal(K/F) hK_mem.2 := by
    rw [hL_fix_eq_zpow]
    exact dihedralCyclicSubgroup_eq_of_isCyclic_card_eq_four hK_mem.2 inferInstance
      (by rw [Nat.card_zpowers, hr_ord])
  have hcyc_eq : dihedralCyclicFixedField K = L := by
    rw [dihedralCyclicFixedField_eq hK_mem, ← hC_eq_LK, IsGalois.fixedField_fixingSubgroup]
    exact IntermediateField.lift_restrict hLK
  exact ⟨hK_mem, hcenter_eq, hcyc_eq⟩

/-- Given non-square units `a₀, c₀ ∈ Fˣ` representing distinct square classes, square roots
`r_a² = a₀` and `r_c² = c₀` in `SeparableClosure F`, a unit `α ∈ F⟮r_a⟯ˣ` with norm
`N_{F⟮r_a⟯/F}(α) = d² * a₀ * c₀`, and `s_d² = α`, the extension
`K = (F⟮r_c⟯ ⊔ F⟮r_a⟯) ⊔ F⟮s_d⟯` is a `DihedralGroup 4`-Galois extension of `F` with
`dihedralCenterSubfield K = F⟮r_c⟯ ⊔ F⟮r_a⟯` and `dihedralCyclicFixedField K = F⟮r_c⟯`. -/
lemma dihedralField_of_generators (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    {a₀ c₀ d : Fˣ} (ha₀ : ¬ IsSquare a₀) (hc₀ : ¬ IsSquare c₀)
    (hac : squareClass a₀ ≠ squareClass c₀)
    {r_a r_c s_d : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    (α : (F⟮r_a⟯ : IntermediateField F (SeparableClosure F))ˣ)
    (hα_norm : Algebra.norm F α.1 = (d : F) ^ 2 * a₀ * c₀)
    (hs_sq : s_d ^ 2 = α.1.1) :
    let E : IntermediateField F (SeparableClosure F) := F⟮r_c⟯ ⊔ F⟮r_a⟯
    let K : IntermediateField F (SeparableClosure F) := E ⊔ F⟮s_d⟯
    s_d ∉ E ∧ K ∈ galoisExtensionSet F (DihedralGroup 4) ∧
      dihedralCenterSubfield K = E ∧ dihedralCyclicFixedField K = F⟮r_c⟯ := by
  let L : IntermediateField F (SeparableClosure F) := F⟮r_c⟯
  let M : IntermediateField F (SeparableClosure F) := F⟮r_a⟯
  let E : IntermediateField F (SeparableClosure F) := L ⊔ M
  let K : IntermediateField F (SeparableClosure F) := E ⊔ F⟮s_d⟯
  obtain ⟨hL_fin, hM_fin, -, hrcM, hraL, hE_fin, hs_not_E, hK_fin, hK_gal⟩ :=
    dihedralField_not_mem_and_galois F h2 ha₀ hc₀ hac hra hrc
      (L := L) (M := M) (E := E) (K := K) rfl rfl rfl rfl α hα_norm hs_sq
  have hrcE : r_c ∈ E := (le_sup_left : L ≤ E) (IntermediateField.mem_adjoin_simple_self F r_c)
  have hraE : r_a ∈ E := (le_sup_right : M ≤ E) (IntermediateField.mem_adjoin_simple_self F r_a)
  have hEK : E ≤ K := le_sup_left
  have hsdK : s_d ∈ K :=
    (le_sup_right : F⟮s_d⟯ ≤ K) (IntermediateField.mem_adjoin_simple_self F s_d)
  obtain ⟨τ_E, σ_E, hnormE, hτ_E_rc, hσ_E_ra, hτ_E_ra, hσ_E_rc, hτ_E_sq, hσ_E_sq, hst_E⟩ :=
    dihedralField_biquad_aut hra hrc rfl rfl rfl hL_fin hM_fin hrcM hraL hE_fin hrcE hraE
  obtain ⟨s_aut, r_aut, η, ε, hs_on_E, hr_on_E, hs_rcK, hr_rcK, hη, hs_sd_eq, hε, hr_sd_eq,
      hq_prod, hs_qK⟩ :=
    dihedralField_lift_involutions F h2 ha₀ hra hrc rfl rfl rfl α hα_norm hs_sq
      hM_fin hE_fin hK_fin hK_gal hnormE hrcE hraE hτ_E_rc hσ_E_ra hτ_E_ra hσ_E_rc
  obtain ⟨hK_mem, hcenter_eq, hcyc_eq⟩ :=
    dihedralField_galois_iso F h2 hc₀ hrc rfl rfl rfl rfl hEK hrcE hraE hsdK α hs_sq
      hL_fin hE_fin hK_fin hK_gal hnormE hτ_E_sq hσ_E_sq hst_E hs_on_E hr_on_E hs_rcK hr_rcK hη
      hs_sd_eq hε hr_sd_eq hq_prod hs_qK
  exact ⟨hs_not_E, hK_mem, hcenter_eq, hcyc_eq⟩

end Papers.arxiv_2207_06575

end
