module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Polverino, Paolo Santonastaso, John
   Sheekey, Ferdinando Zullo, "Divisible Linear Rank Metric Codes", arXiv:2211.08180,
   https://arxiv.org/abs/2211.08180, DOI: https://doi.org/10.1109/tit.2023.3241780. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2211_08180.Defs
public import Papers.arxiv_2211_08180.ModelsAndSystems

import PaperLib.FieldTheory.FiniteDirection.Theorem
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Divisible Linear Rank Metric Codes: Subsection 4.1 (Square Case)

This module formalizes Subsection 4.1 (Square case) of Olga Polverino, Paolo Santonastaso,
John Sheekey, and Ferdinando Zullo, *"Divisible Linear Rank Metric Codes"*, `arXiv:2211.08180`
(IEEE Transactions on Information Theory, 2023):

1. **Proposition 4.1 (`\label{prop:case2}`, `prop_case2`)**: Any `2`-dimensional `E`-linear
   rank metric code `C = ⟨f₁, f₂⟩_E ≤ (E →ₗ[F] E)` containing an invertible `f₁` whose second
   largest rank weight is `m - e` (`1 ≤ e`, `m = [E : F]`) satisfies `e ∣ m`, is `e`-divisible,
   and is equivalent to `C' = ⟨id, f₂ ∘ f₁⁻¹⟩_E` with `f₂ ∘ f₁⁻¹` linear over
   `IntermediateField.frobeniusPow F E e`.
2. **Theorem 4.2 (`\label{th:mxmqelinear}`, `square_linPoly_eDivisible_frobPow` and
   `square_linPoly_eDivisible_frobPow_basis`)**: Every `e`-divisible `E`-linear code
   `C ≤ (E →ₗ[F] E)` containing an invertible element satisfies `1 ≤ e`, `e ∣ m`, and is
   equivalent to `C' = C ∘ f₁⁻¹` in which every element is `IntermediateField.frobeniusPow F E e`-
   linear.
3. **Remark 4.3 (`linPolyCentralizer`, `linPolyCentralizer_le_mulLeftRange`)**: The centralizer
   of a linearized polynomial code is antitone, contains `L(C)` inside `C` when `id ∈ C`, equals
   the scalar subfield `ℱ = (Algebra.lmul F E).range` on `ℱ` itself, and therefore satisfies
   `Cent(C) ≤ ℱ` whenever `id ∈ C` and `ℱ ≤ L(C)`, uniquely determining any subring of fixed
   cardinality inside `Cent(C)`.
4. **Corollary 4.4 (`\label{cor:matrixmmFqe}`, `square_matrixCode_divisible_iff_arisesFromExtension`
   and `square_matrixCode_divisible_iff_arisesFromExtension_direct`)**: A square `E`-linear
   matrix rank metric code `C ≤ Matrix (Fin m) (Fin m) F` containing an invertible matrix is
   `e`-divisible (`e = [K : F]`) if and only if it is equivalent to (in fact, directly equal to)
   a matrix code arising from a rank metric code over `K`.

## Main declarations

* `Papers.arxiv_2211_08180.prop_case2`
* `Papers.arxiv_2211_08180.square_linPoly_eDivisible_frobPow`
* `Papers.arxiv_2211_08180.square_linPoly_eDivisible_frobPow_basis`
* `Papers.arxiv_2211_08180.linPolyCentralizer`
* `Papers.arxiv_2211_08180.linPolyCentralizer_antitone`
* `Papers.arxiv_2211_08180.linPolyLeftIdealizer_le_of_id_mem`
* `Papers.arxiv_2211_08180.linPolyCentralizer_mulLeftRange`
* `Papers.arxiv_2211_08180.linPolyCentralizer_le_mulLeftRange`
* `Papers.arxiv_2211_08180.subring_eq_of_le_linPolyCentralizer_of_natCard_eq`
* `Papers.arxiv_2211_08180.square_matrixCode_divisible_iff_arisesFromExtension_direct`
* `Papers.arxiv_2211_08180.square_matrixCode_divisible_iff_arisesFromExtension`

## Source correspondence

* `main.tex` (`arXiv:2211.08180`, Subsection 4.1, lines 470–540):
  * Proposition 4.1 (`\label{prop:case2}`, `main.tex:476-496`): `prop_case2`.
  * Theorem 4.2 (`\label{th:mxmqelinear}`, `main.tex:505-514`):
    `square_linPoly_eDivisible_frobPow`, `square_linPoly_eDivisible_frobPow_basis`.
  * Remark 4.3 (`main.tex:519-529`): `linPolyCentralizer`, `linPolyCentralizer_antitone`,
    `linPolyLeftIdealizer_le_of_id_mem`, `linPolyCentralizer_mulLeftRange`,
    `linPolyCentralizer_le_mulLeftRange`, `subring_eq_of_le_linPolyCentralizer_of_natCard_eq`.
  * Corollary 4.4 (`\label{cor:matrixmmFqe}`, `main.tex:533-539`):
    `square_matrixCode_divisible_iff_arisesFromExtension_direct`,
    `square_matrixCode_divisible_iff_arisesFromExtension`.
-/

public section

namespace Papers.arxiv_2211_08180

open scoped Matrix

/-! ### 1. Auxiliary Rank, Direction-Set, and Subfield-Linearity Lemmas -/

section Helpers

private lemma linPolyRank_smul_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {c : E} (hc : c ≠ 0) (f : E →ₗ[F] E) :
    linPolyRank (c • f) = linPolyRank f := by
  let φ : E ≃ₗ[F] E :=
    { toFun := fun x ↦ c * x
      invFun := fun x ↦ c⁻¹ * x
      left_inv := fun x ↦ by simp [hc]
      right_inv := fun x ↦ by simp [hc]
      map_add' := fun x y ↦ mul_add c x y
      map_smul' := fun a x ↦ by simp [Algebra.smul_def, mul_left_comm] }
  have hrange : LinearMap.range (c • f) = Submodule.map φ.toLinearMap (LinearMap.range f) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  rw [linPolyRank_apply, linPolyRank_apply, hrange, LinearEquiv.finrank_map_eq]

private lemma linPolyRank_comp_equiv_right {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E →ₗ[F] E) (h : E ≃ₗ[F] E) :
    linPolyRank (f.comp h.toLinearMap) = linPolyRank f := by
  rw [linPolyRank_apply, linPolyRank_apply, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top]

private lemma mulLeft_eq_smul_id {F E : Type*} [Field F] [Field E] [Algebra F E] (a : E) :
    LinearMap.mulLeft F a = a • (LinearMap.id : E →ₗ[F] E) := by
  ext x
  rfl

private lemma mem_directionSet_iff_ker_ne_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : E →ₗ[F] E) (a : E) :
    a ∈ FiniteField.directionSet g ↔ LinearMap.ker (g - LinearMap.mulLeft F a) ≠ ⊥ := by
  rw [FiniteField.mem_directionSet_iff_exists_eq]
  constructor
  · rintro ⟨x, y, hxy, hEq⟩
    intro hbot
    have hmem : x - y ∈ LinearMap.ker (g - LinearMap.mulLeft F a) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply, map_sub]
      linear_combination hEq
    rw [hbot, Submodule.mem_bot] at hmem
    exact hxy (sub_eq_zero.mp hmem)
  · intro hne
    obtain ⟨z, hzker, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply] at hzker
    refine ⟨z, 0, hz0, ?_⟩
    rw [g.map_zero, mul_zero, sub_zero]
    exact hzker

private lemma mem_directionSet_iff_linPolyRank_lt {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (g : E →ₗ[F] E) (a : E) :
    a ∈ FiniteField.directionSet g ↔
      linPolyRank (g - LinearMap.mulLeft F a) < Module.finrank F E := by
  rw [mem_directionSet_iff_ker_ne_bot]
  have hrank := linPolyRank_add_finrank_ker (g - LinearMap.mulLeft F a)
  have hker : LinearMap.ker (g - LinearMap.mulLeft F a) ≠ ⊥ ↔
      0 < Module.finrank F (LinearMap.ker (g - LinearMap.mulLeft F a)) := by
    rw [ne_eq, ← Submodule.finrank_eq_zero, Nat.pos_iff_ne_zero]
  rw [hker]
  omega

private lemma dvd_linPolyRank_of_frobeniusPow_linear {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {e : ℕ} (hdvd : e ∣ Module.finrank F E)
    (f : E →ₗ[F] E)
    (hlin : ∀ c ∈ IntermediateField.frobeniusPow F E e, ∀ x : E, f (c * x) = c * f x) :
    e ∣ linPolyRank f := by
  let _ : Finite E := Module.finite_of_finite F
  let K₀ := IntermediateField.frobeniusPow F E e
  let fK : E →ₗ[K₀] E :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x ↦ hlin c.1 c.2 x }
  have hrange : LinearMap.range f = (LinearMap.range fK).restrictScalars F := by
    ext y
    rfl
  rw [linPolyRank_apply, hrange]
  change e ∣ Module.finrank F ↥(LinearMap.range fK)
  rw [← Module.finrank_mul_finrank F K₀ ↥(LinearMap.range fK),
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd]
  exact dvd_mul_right e _

private lemma areEquivLinPolyCodes_comp_right_equiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule E (E →ₗ[F] E)) (h : E ≃ₗ[F] E) :
    let C' : Submodule E (E →ₗ[F] E) := C.map (LinearMap.lcomp E E h.symm.toLinearMap)
    AreEquivLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) := by
  intro C'
  have hc : ∀ c : F, (RingEquiv.refl E) (algebraMap F E c) =
      algebraMap F E ((RingEquiv.refl F) c) := fun _ ↦ rfl
  have hconj : ∀ u : E →ₗ[F] E, conjEndByAut (RingEquiv.refl E) (RingEquiv.refl F) hc u = u := by
    intro u
    ext x
    rw [conjEndByAut_apply]
    rfl
  rw [areEquivLinPolyCodes_iff]
  refine ⟨LinearEquiv.refl F E, h, RingEquiv.refl E, RingEquiv.refl F, hc, ?_⟩
  ext f
  simp only [SetLike.mem_coe, Submodule.restrictScalars_mem, Set.mem_image, C',
    Submodule.mem_map]
  have hid : ∀ f₀ : E →ₗ[F] E,
      (LinearEquiv.refl F E).toLinearMap.comp
        ((conjEndByAut (RingEquiv.refl E) (RingEquiv.refl F) hc
          (f₀.comp h.symm.toLinearMap)).comp h.toLinearMap) = f₀ := by
    intro f₀
    rw [hconj]
    ext x
    simp
  constructor
  · intro hf
    refine ⟨f.comp h.symm.toLinearMap, ⟨f, hf, rfl⟩, ?_⟩
    rw [hconj]
    ext x
    simp
  · rintro ⟨_, ⟨f₀, hf₀, rfl⟩, rfl⟩
    have heq :
        (LinearEquiv.refl F E).toLinearMap.comp
          ((conjEndByAut (RingEquiv.refl E) (RingEquiv.refl F) hc
            ((LinearMap.lcomp E E h.symm.toLinearMap) f₀)).comp h.toLinearMap) = f₀ := by
      rw [hconj]
      ext x
      simp
    rwa [heq]

end Helpers

/-! ### 2. Proposition 4.1 -/

section PropositionCase2

/-- **Proposition 4.1** (`\label{prop:case2}`, `main.tex:476-496`): let `E / F` be a finite
extension of finite fields of degree `m = Module.finrank F E`, and let
`C = Submodule.span E {f₁, f₂} ≤ (E →ₗ[F] E)` be a `2`-dimensional `E`-subspace with
`Function.Bijective f₁`. Suppose `C` has second largest rank weight `m - e` with `1 ≤ e`
(i.e., `∃ f₀ ∈ C, f₀ ≠ 0 ∧ linPolyRank f₀ = m - e` and every `f ∈ C` with `linPolyRank f < m`
satisfies `linPolyRank f ≤ m - e`). Then:
1. `e ∣ m`,
2. `IsDivisibleLinPolyCode e (C.restrictScalars F)`,
3. `C` is equivalent to `C' = Submodule.span E {LinearMap.id, f₂ ∘ f₁⁻¹}`, and
4. `g = f₂ ∘ f₁⁻¹` is linear over `IntermediateField.frobeniusPow F E e`. -/
theorem prop_case2 {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {C : Submodule E (E →ₗ[F] E)} {f₁ f₂ : E →ₗ[F] E} {e : ℕ}
    (hdim : Module.finrank E C = 2) (hspan : C = Submodule.span E {f₁, f₂})
    (hf₁ : Function.Bijective f₁) (he1 : 1 ≤ e)
    (hex : ∃ f₀ ∈ C, f₀ ≠ 0 ∧ linPolyRank f₀ = Module.finrank F E - e)
    (hmax : ∀ f ∈ C, linPolyRank f < Module.finrank F E →
      linPolyRank f ≤ Module.finrank F E - e) :
    let f₁Equiv := LinearEquiv.ofBijective f₁ hf₁
    let g : E →ₗ[F] E := f₂.comp f₁Equiv.symm.toLinearMap
    let C' : Submodule E (E →ₗ[F] E) := Submodule.span E {LinearMap.id, g}
    e ∣ Module.finrank F E ∧
      IsDivisibleLinPolyCode e (C.restrictScalars F) ∧
      AreEquivLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) ∧
      ∀ c ∈ IntermediateField.frobeniusPow F E e, ∀ x : E, g (c * x) = c * g x := by
  classical
  let _ : Finite E := Module.finite_of_finite F
  intro f₁Equiv g C'
  set m := Module.finrank F E
  let φ : (E →ₗ[F] E) ≃ₗ[E] (E →ₗ[F] E) :=
    { toLinearMap := LinearMap.lcomp E E f₁Equiv.symm.toLinearMap
      invFun := fun f ↦ f.comp f₁
      left_inv := fun f ↦ by ext x; change f (f₁Equiv.symm (f₁Equiv x)) = f x; simp
      right_inv := fun f ↦ by ext x; change f (f₁Equiv (f₁Equiv.symm x)) = f x; simp }
  have hC'_map : C' = C.map φ.toLinearMap := by
    have hset : ({LinearMap.id, g} : Set (E →ₗ[F] E)) = φ.toLinearMap '' {f₁, f₂} := by
      ext h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro (rfl | rfl)
        · refine ⟨f₁, Or.inl rfl, ?_⟩
          ext x
          change f₁Equiv (f₁Equiv.symm x) = x
          exact f₁Equiv.apply_symm_apply x
        · exact ⟨f₂, Or.inr rfl, rfl⟩
      · rintro ⟨f, (rfl | rfl), rfl⟩
        · left
          ext x
          change f₁Equiv (f₁Equiv.symm x) = x
          exact f₁Equiv.apply_symm_apply x
        · right; rfl
    rw [hspan, Submodule.map_span]
    exact congrArg (Submodule.span E) hset
  have hequiv : AreEquivLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) := by
    rw [hC'_map]
    exact areEquivLinPolyCodes_comp_right_equiv C f₁Equiv
  have hdimC' : Module.finrank E C' = 2 := by
    rw [hC'_map, LinearEquiv.finrank_map_eq]
    exact hdim
  have hg_not_smul : ∀ a : E, g ≠ a • (LinearMap.id : E →ₗ[F] E) := by
    intro a ha
    have hsub : C' ≤ Submodule.span E ({LinearMap.id} : Set (E →ₗ[F] E)) := by
      rw [Submodule.span_le]
      intro f hf
      rcases hf with rfl | rfl
      · exact Submodule.subset_span rfl
      · rw [ha]
        exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
    have hle : Module.finrank E C' ≤
        Module.finrank E (Submodule.span E ({LinearMap.id} : Set (E →ₗ[F] E))) :=
      Submodule.finrank_mono hsub
    have hid_ne : (LinearMap.id : E →ₗ[F] E) ≠ 0 := by
      intro h0
      have := DFunLike.congr_fun h0 (1 : E)
      simp at this
    rw [finrank_span_singleton hid_ne] at hle
    omega
  obtain ⟨f₀, hf₀C, hf₀_ne, hf₀_rank⟩ := hex
  have hm_pos : 0 < m := Module.finrank_pos
  have hf₀_rank_pos : 0 < linPolyRank f₀ := by
    have hne_bot : LinearMap.range f₀ ≠ ⊥ := by
      intro hbot
      apply hf₀_ne
      ext x
      have hx : f₀ x ∈ LinearMap.range f₀ := ⟨x, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx
      exact hx
    rw [linPolyRank_apply, Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    exact hne_bot
  have he_le_m : e ≤ m := by omega
  have hmin : ∀ a ∈ FiniteField.directionSet g,
      e ≤ Module.finrank F (LinearMap.ker (g - LinearMap.mulLeft F a)) := by
    intro a ha
    have hlt : linPolyRank (g - LinearMap.mulLeft F a) < m :=
      (mem_directionSet_iff_linPolyRank_lt g a).mp ha
    have hmemC' : g - LinearMap.mulLeft F a ∈ C' := by
      rw [mulLeft_eq_smul_id]
      exact C'.sub_mem (Submodule.subset_span (Or.inr rfl))
        (C'.smul_mem a (Submodule.subset_span (Or.inl rfl)))
    have hmemC : (g - LinearMap.mulLeft F a).comp f₁ ∈ C := by
      rw [hC'_map] at hmemC'
      obtain ⟨f, hfC, hfeq⟩ := hmemC'
      have hcomp : (g - LinearMap.mulLeft F a).comp f₁ = f := by
        rw [← hfeq]
        ext x
        change (φ f) (f₁ x) = f x
        exact congrArg f (f₁Equiv.symm_apply_apply x)
      rwa [hcomp]
    have hrank_eq : linPolyRank ((g - LinearMap.mulLeft F a).comp f₁) =
        linPolyRank (g - LinearMap.mulLeft F a) :=
      linPolyRank_comp_equiv_right (g - LinearMap.mulLeft F a) f₁Equiv
    have hle_me : linPolyRank (g - LinearMap.mulLeft F a) ≤ m - e := by
      rw [← hrank_eq]
      exact hmax _ hmemC (hrank_eq ▸ hlt)
    have hnull := linPolyRank_add_finrank_ker (g - LinearMap.mulLeft F a)
    omega
  have hmax_d : ∀ d' : ℕ,
      (∀ a ∈ FiniteField.directionSet g,
        d' ≤ Module.finrank F (LinearMap.ker (g - LinearMap.mulLeft F a))) → d' ≤ e := by
    intro d' hd'
    let f₀' : E →ₗ[F] E := φ f₀
    have hf₀'C' : f₀' ∈ C' := by
      rw [hC'_map]
      exact ⟨f₀, hf₀C, rfl⟩
    have hf₀'_ne : f₀' ≠ 0 := by
      intro h0
      apply hf₀_ne
      ext x
      have hx := DFunLike.congr_fun h0 (f₁ x)
      change f₀ (f₁Equiv.symm (f₁Equiv x)) = 0 at hx
      rwa [f₁Equiv.symm_apply_apply] at hx
    have hf₀'_rank : linPolyRank f₀' = m - e := by
      rw [← hf₀_rank]
      exact linPolyRank_comp_equiv_right f₀ f₁Equiv.symm
    have hspan' : f₀' ∈ Submodule.span E ({LinearMap.id, g} : Set (E →ₗ[F] E)) := hf₀'C'
    rw [Submodule.mem_span_pair] at hspan'
    obtain ⟨c₁, c₂, hc⟩ := hspan'
    have hc₂ : c₂ ≠ 0 := by
      intro hc20
      rw [hc20, zero_smul, add_zero] at hc
      have hc₁ : c₁ ≠ 0 := by
        intro hc10
        rw [hc10, zero_smul] at hc
        exact hf₀'_ne hc.symm
      let mulC₁ : E ≃ₗ[F] E :=
        { toFun := fun x ↦ c₁ * x
          invFun := fun x ↦ c₁⁻¹ * x
          left_inv := fun x ↦ by simp [hc₁]
          right_inv := fun x ↦ by simp [hc₁]
          map_add' := fun x y ↦ mul_add c₁ x y
          map_smul' := fun a x ↦ by simp [Algebra.smul_def, mul_left_comm] }
      have hfull : linPolyRank f₀' = m := by
        rw [← hc]
        have hcomp : c₁ • (LinearMap.id : E →ₗ[F] E) = mulC₁.toLinearMap := by
          ext x; rfl
        rw [hcomp, linPolyRank_apply, LinearEquiv.range, finrank_top]
      omega
    let a₀ : E := -(c₂⁻¹ * c₁)
    have hdiff : g - LinearMap.mulLeft F a₀ = c₂⁻¹ • f₀' := by
      rw [← hc, mulLeft_eq_smul_id, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc₂,
        one_smul]
      ext x
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, a₀, smul_eq_mul]
      ring
    have hrank_a₀ : linPolyRank (g - LinearMap.mulLeft F a₀) = m - e := by
      rw [hdiff, linPolyRank_smul_ne_zero (inv_ne_zero hc₂) f₀', hf₀'_rank]
    have ha₀_dir : a₀ ∈ FiniteField.directionSet g := by
      rw [mem_directionSet_iff_linPolyRank_lt, hrank_a₀]
      omega
    have hker_a₀ : Module.finrank F (LinearMap.ker (g - LinearMap.mulLeft F a₀)) = e := by
      have hnull := linPolyRank_add_finrank_ker (g - LinearMap.mulLeft F a₀)
      omega
    exact hker_a₀ ▸ hd' a₀ ha₀_dir
  obtain ⟨he_dvd, hg_lin⟩ := FiniteField.isLinearOver_of_linearMap_minWeight g he1 hmin hmax_d
  have hdivC' : IsDivisibleLinPolyCode e (C'.restrictScalars F) := by
    rw [isDivisibleLinPolyCode_iff]
    intro f hf
    have hfC' : f ∈ Submodule.span E ({LinearMap.id, g} : Set (E →ₗ[F] E)) := hf
    rw [Submodule.mem_span_pair] at hfC'
    obtain ⟨c₁, c₂, rfl⟩ := hfC'
    refine dvd_linPolyRank_of_frobeniusPow_linear he_dvd _ fun c hc x ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [hg_lin c hc x]
    ring
  have hdivC : IsDivisibleLinPolyCode e (C.restrictScalars F) :=
    (AreEquivLinPolyCodes.isDivisibleLinPolyCode_iff hequiv).mpr hdivC'
  exact ⟨he_dvd, hdivC, hequiv, hg_lin⟩

end PropositionCase2

/-! ### 3. Theorem 4.2 -/

section TheoremSquare

/-- **Theorem 4.2** (`\label{th:mxmqelinear}`, `main.tex:505-514`): let `E / F` be a finite
extension of finite fields of degree `m = Module.finrank F E`, and let `C : Submodule E (E →ₗ[F] E)`
be an `e`-divisible `E`-linear rank metric code containing a bijective (invertible) element
`f₁ ∈ C`. Then `1 ≤ e`, `e ∣ m`, and letting `C' = C.map (LinearMap.lcomp E E f₁⁻¹)`:
1. `AreEquivLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F)`,
2. `LinearMap.id ∈ C'`, and
3. every `g ∈ C'` is linear over `IntermediateField.frobeniusPow F E e`. -/
theorem square_linPoly_eDivisible_frobPow {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {C : Submodule E (E →ₗ[F] E)}
    {f₁ : E →ₗ[F] E} {e : ℕ} (hf₁C : f₁ ∈ C) (hf₁ : Function.Bijective f₁)
    (hdiv : IsDivisibleLinPolyCode e (C.restrictScalars F)) :
    let f₁Equiv := LinearEquiv.ofBijective f₁ hf₁
    let C' : Submodule E (E →ₗ[F] E) := C.map (LinearMap.lcomp E E f₁Equiv.symm.toLinearMap)
    1 ≤ e ∧ e ∣ Module.finrank F E ∧
      AreEquivLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) ∧
      LinearMap.id ∈ C' ∧
      ∀ g ∈ C', ∀ c ∈ IntermediateField.frobeniusPow F E e, ∀ x : E, g (c * x) = c * g x := by
  classical
  intro f₁Equiv C'
  set m := Module.finrank F E
  have hequiv : AreEquivLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) :=
    areEquivLinPolyCodes_comp_right_equiv C f₁Equiv
  have hdivC' : ∀ f ∈ C'.restrictScalars F, e ∣ linPolyRank f :=
    isDivisibleLinPolyCode_iff.mp ((AreEquivLinPolyCodes.isDivisibleLinPolyCode_iff hequiv).mp hdiv)
  have hid_mem : (LinearMap.id : E →ₗ[F] E) ∈ C' := by
    refine ⟨f₁, hf₁C, ?_⟩
    ext x
    change f₁Equiv (f₁Equiv.symm x) = x
    exact f₁Equiv.apply_symm_apply x
  have hid_rank : linPolyRank (LinearMap.id : E →ₗ[F] E) = m := by
    rw [linPolyRank_apply, LinearMap.range_id, finrank_top]
  have he_dvd_m : e ∣ m := by
    rw [← hid_rank]
    exact hdivC' LinearMap.id hid_mem
  have hm_pos : 0 < m := Module.finrank_pos
  have he1 : 1 ≤ e := by
    by_contra hlt
    have he0 : e = 0 := by omega
    rw [he0, zero_dvd_iff] at he_dvd_m
    omega
  refine ⟨he1, he_dvd_m, hequiv, hid_mem, ?_⟩
  intro g hg c hc x
  by_cases hg_span : g ∈ Submodule.span E ({LinearMap.id} : Set (E →ₗ[F] E))
  · rw [Submodule.mem_span_singleton] at hg_span
    obtain ⟨α, rfl⟩ := hg_span
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring
  · let C₀ : Submodule E (E →ₗ[F] E) := Submodule.span E {LinearMap.id, g}
    have hli : LinearIndependent E ![LinearMap.id, g] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      by_cases hb : b = 0
      · subst hb
        rw [zero_smul, add_zero] at hab
        have ha0 : a = 0 := by
          have := DFunLike.congr_fun hab 1
          simpa using this
        exact ⟨ha0, rfl⟩
      · exfalso
        apply hg_span
        rw [Submodule.mem_span_singleton]
        refine ⟨-(b⁻¹ * a), ?_⟩
        have hg_eq : g = -(b⁻¹ * a) • (LinearMap.id : E →ₗ[F] E) := by
          have h1 := congrArg (fun h : E →ₗ[F] E ↦ b⁻¹ • h) hab
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at h1
          ext y
          have hy := DFunLike.congr_fun h1 y
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
            LinearMap.zero_apply, smul_eq_mul] at hy ⊢
          linear_combination hy
        exact hg_eq.symm
    have hspan_range : Submodule.span E (Set.range ![(LinearMap.id : E →ₗ[F] E), g]) = C₀ := by
      congr 1
      ext f
      simp [or_comm]
    have hdimC₀ : Module.finrank E C₀ = 2 := by
      rw [← hspan_range, finrank_span_eq_card hli]
      simp
    let S : Set ℕ :=
      {r : ℕ | ∃ f ∈ C₀, f ≠ 0 ∧ linPolyRank f < m ∧ linPolyRank f = r}
    have hS_ne : S.Nonempty := by
      let h₀ : E →ₗ[F] E := (g 1) • LinearMap.id - g
      have hh₀C₀ : h₀ ∈ C₀ :=
        C₀.sub_mem (C₀.smul_mem (g 1) (Submodule.subset_span (Or.inl rfl)))
          (Submodule.subset_span (Or.inr rfl))
      have hh₀_ne : h₀ ≠ 0 := by
        intro h0
        apply hg_span
        rw [Submodule.mem_span_singleton]
        refine ⟨g 1, sub_eq_zero.mp h0⟩
      have hh₀_ker : LinearMap.ker h₀ ≠ ⊥ := by
        intro hbot
        have h1mem : (1 : E) ∈ LinearMap.ker h₀ := by
          rw [LinearMap.mem_ker]
          simp [h₀]
        rw [hbot, Submodule.mem_bot] at h1mem
        exact one_ne_zero h1mem
      have hh₀_lt : linPolyRank h₀ < m := by
        have hnull := linPolyRank_add_finrank_ker h₀
        have hker_pos : 0 < Module.finrank F (LinearMap.ker h₀) := by
          rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
          exact hh₀_ker
        omega
      exact ⟨linPolyRank h₀, h₀, hh₀C₀, hh₀_ne, hh₀_lt, rfl⟩
    have hS_bdd : BddAbove S := ⟨m, fun r ⟨_, _, _, hlt, hr⟩ ↦ hr ▸ hlt.le⟩
    set r_max := sSup S
    have hr_max_mem : r_max ∈ S := Nat.sSup_mem hS_ne hS_bdd
    obtain ⟨f₀, hf₀C₀, hf₀_ne, hf₀_lt, hf₀_eq⟩ := hr_max_mem
    set d' := m - r_max
    have hd'1 : 1 ≤ d' := by omega
    have hr_max_eq : r_max = m - d' := by omega
    have hmax_C₀ : ∀ f ∈ C₀, linPolyRank f < m → linPolyRank f ≤ m - d' := by
      intro f hfC₀ hflt
      rw [← hr_max_eq]
      by_cases hf0 : f = 0
      · subst hf0
        have : linPolyRank (0 : E →ₗ[F] E) = 0 := by simp [linPolyRank_apply]
        omega
      · exact le_csSup hS_bdd ⟨f, hfC₀, hf0, hflt, rfl⟩
    have hf₀_eq' : linPolyRank f₀ = m - d' := hf₀_eq.trans hr_max_eq
    have hid_bij : Function.Bijective (LinearMap.id : E →ₗ[F] E) := Function.bijective_id
    have hprop := prop_case2 hdimC₀ rfl hid_bij hd'1 ⟨f₀, hf₀C₀, hf₀_ne, hf₀_eq'⟩ hmax_C₀
    have hg_d' : ∀ c' ∈ IntermediateField.frobeniusPow F E d', ∀ x' : E,
        g (c' * x') = c' * g x' := by
      have hid_comp :
          g.comp (LinearEquiv.ofBijective LinearMap.id hid_bij).symm.toLinearMap = g := by
        ext y
        change g ((LinearEquiv.ofBijective LinearMap.id hid_bij).symm y) = g y
        exact congrArg g ((LinearEquiv.ofBijective LinearMap.id hid_bij).apply_symm_apply y)
      simpa [hid_comp] using hprop.2.2.2
    have hC₀_le : C₀ ≤ C' := by
      rw [Submodule.span_le]
      intro f hf
      rcases hf with rfl | rfl
      · exact hid_mem
      · exact hg
    have he_dvd_r : e ∣ r_max := by
      rw [← hf₀_eq]
      exact hdivC' f₀ (hC₀_le hf₀C₀)
    have he_dvd_d' : e ∣ d' := Nat.dvd_sub he_dvd_m he_dvd_r
    exact hg_d' c (IntermediateField.frobeniusPow_le_of_dvd he_dvd_d' hc) x

/-- Indexed-basis version of **Theorem 4.2** (`\label{th:mxmqelinear}`, `main.tex:505-514`):
if `C = Submodule.span E (Set.range f)` has `Module.finrank E C = k` (`NeZero k`), `f 0` is
bijective, and `IsDivisibleLinPolyCode e (C.restrictScalars F)`, then `1 ≤ e`, `e ∣ m`, and
letting `g i = (f i).comp f₀⁻¹` and `C' = Submodule.span E (Set.range g)`, we have `g 0 = id`,
`Module.finrank E C' = k`, `AreEquivLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F)`,
and every `g i` is `IntermediateField.frobeniusPow F E e`-linear. -/
theorem square_linPoly_eDivisible_frobPow_basis {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {k : ℕ} [NeZero k] (f : Fin k → (E →ₗ[F] E))
    {C : Submodule E (E →ₗ[F] E)} {e : ℕ} (hspan : C = Submodule.span E (Set.range f))
    (hdim : Module.finrank E C = k) (hf0 : Function.Bijective (f 0))
    (hdiv : IsDivisibleLinPolyCode e (C.restrictScalars F)) :
    let f₀Equiv := LinearEquiv.ofBijective (f 0) hf0
    let g : Fin k → (E →ₗ[F] E) := fun i ↦ (f i).comp f₀Equiv.symm.toLinearMap
    let C' : Submodule E (E →ₗ[F] E) := Submodule.span E (Set.range g)
    1 ≤ e ∧ e ∣ Module.finrank F E ∧ g 0 = LinearMap.id ∧ Module.finrank E C' = k ∧
      AreEquivLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) ∧
      ∀ i : Fin k, ∀ c ∈ IntermediateField.frobeniusPow F E e, ∀ x : E,
        g i (c * x) = c * g i x := by
  intro f₀Equiv g C'
  have hf0C : f 0 ∈ C := hspan ▸ Submodule.subset_span ⟨0, rfl⟩
  have hthm := square_linPoly_eDivisible_frobPow hf0C hf0 hdiv
  let φ : (E →ₗ[F] E) ≃ₗ[E] (E →ₗ[F] E) :=
    { toLinearMap := LinearMap.lcomp E E f₀Equiv.symm.toLinearMap
      invFun := fun h ↦ h.comp (f 0)
      left_inv := fun h ↦ by ext x; change h (f₀Equiv.symm (f₀Equiv x)) = h x; simp
      right_inv := fun h ↦ by ext x; change h (f₀Equiv (f₀Equiv.symm x)) = h x; simp }
  have hC'_eq : C' = C.map (LinearMap.lcomp E E f₀Equiv.symm.toLinearMap) := by
    rw [hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  have hg0 : g 0 = LinearMap.id := by
    ext x
    change f₀Equiv (f₀Equiv.symm x) = x
    exact f₀Equiv.apply_symm_apply x
  have hdimC' : Module.finrank E C' = k := by
    have hmap : C' = C.map φ.toLinearMap := hC'_eq
    rw [hmap, LinearEquiv.finrank_map_eq, hdim]
  refine ⟨hthm.1, hthm.2.1, hg0, hdimC', ?_, ?_⟩
  · rw [hC'_eq]
    exact hthm.2.2.1
  · intro i
    have hgi : g i ∈ C' := Submodule.subset_span ⟨i, rfl⟩
    rw [hC'_eq] at hgi
    exact hthm.2.2.2.2 (g i) hgi

end TheoremSquare

/-! ### 4. Remark 4.3 — Centralizer Uniqueness of `𝔽_{q^e}` -/

section CentralizerRemark

/-- The **centralizer** `Cent(C) = {h ∈ End_F(E) | ∀ f ∈ C, h ∘ f = f ∘ h}` of a linearized
polynomial code `C : Submodule F (E →ₗ[F] E)` (`main.tex:523`). -/
def linPolyCentralizer {F E : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule F (E →ₗ[F] E)) : Subring (Module.End F E) where
  carrier := {h : Module.End F E | ∀ f ∈ C, h.comp f = f.comp h}
  mul_mem' {h₁ h₂} hh₁ hh₂ f hf := by
    change (h₁.comp h₂).comp f = f.comp (h₁.comp h₂)
    rw [LinearMap.comp_assoc, hh₂ f hf, ← LinearMap.comp_assoc, hh₁ f hf, LinearMap.comp_assoc]
  one_mem' f _ := by
    change LinearMap.id.comp f = f.comp LinearMap.id
    simp
  add_mem' {h₁ h₂} hh₁ hh₂ f hf := by
    rw [LinearMap.add_comp, LinearMap.comp_add, hh₁ f hf, hh₂ f hf]
  zero_mem' _ _ := by
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  neg_mem' {h} hh f hf := by
    rw [LinearMap.neg_comp, LinearMap.comp_neg, hh f hf]

/-- Definitional unfolding of `linPolyCentralizer`. -/
theorem linPolyCentralizer_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule F (E →ₗ[F] E)) :
    (linPolyCentralizer C : Set (Module.End F E)) =
      {h : Module.End F E | ∀ f ∈ C, h.comp f = f.comp h} := by rfl

/-- Membership characterization for `linPolyCentralizer`. -/
@[simp, grind =]
theorem mem_linPolyCentralizer_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {C : Submodule F (E →ₗ[F] E)} {h : Module.End F E} :
    h ∈ linPolyCentralizer C ↔ ∀ f ∈ C, h.comp f = f.comp h := by rfl

/-- `linPolyCentralizer` is antitone under inclusion of codes (`main.tex:524`). -/
theorem linPolyCentralizer_antitone {F E : Type*} [Field F] [Field E] [Algebra F E]
    {C₁ C₂ : Submodule F (E →ₗ[F] E)} (h : C₁ ≤ C₂) :
    linPolyCentralizer C₂ ≤ linPolyCentralizer C₁ :=
  fun _ hh f hf ↦ hh f (h hf)

/-- If `LinearMap.id ∈ C`, then `linPolyLeftIdealizer C` is contained in `C` (`main.tex:525`). -/
theorem linPolyLeftIdealizer_le_of_id_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    {C : Submodule F (E →ₗ[F] E)} (hid : LinearMap.id ∈ C) :
    (linPolyLeftIdealizer C : Set (E →ₗ[F] E)) ⊆ C := by
  intro g hg
  have hcomp : g.comp LinearMap.id ∈ C := mem_linPolyLeftIdealizer_iff.mp hg LinearMap.id hid
  rwa [LinearMap.comp_id] at hcomp

/-- The centralizer of the scalar multiplication subring `ℱ = {α x | α ∈ E}` equals `ℱ` itself
(`Cent(ℱ) = ℱ`, `main.tex:528`). -/
theorem linPolyCentralizer_mulLeftRange {F E : Type*} [Field F] [Field E] [Algebra F E] :
    linPolyCentralizer (LinearMap.range (Algebra.lmul F E).toLinearMap) =
      (Algebra.lmul F E).toRingHom.range := by
  ext h
  rw [mem_linPolyCentralizer_iff, RingHom.mem_range]
  constructor
  · intro hh
    refine ⟨h 1, ?_⟩
    ext x
    have hx := DFunLike.congr_fun (hh (Algebra.lmul F E x) ⟨x, rfl⟩) 1
    have hcomm : h (x * 1) = x * h 1 := hx
    rw [mul_one] at hcomm
    change h 1 * x = h x
    rw [hcomm, mul_comm]
  · rintro ⟨β, rfl⟩ f ⟨α, rfl⟩
    ext x
    change β * (α * x) = α * (β * x)
    ring

/-- If `LinearMap.id ∈ C` and the scalar multiplication ring `(Algebra.lmul F E).toRingHom.range`
is contained in `linPolyLeftIdealizer C`, then `linPolyCentralizer C` is contained in
`(Algebra.lmul F E).toRingHom.range` (`main.tex:525-528`). -/
theorem linPolyCentralizer_le_mulLeftRange {F E : Type*} [Field F] [Field E] [Algebra F E]
    {C : Submodule F (E →ₗ[F] E)} (hid : LinearMap.id ∈ C)
    (hscalar : (Algebra.lmul F E).toRingHom.range ≤ linPolyLeftIdealizer C) :
    linPolyCentralizer C ≤ (Algebra.lmul F E).toRingHom.range := by
  have hsub : LinearMap.range (Algebra.lmul F E).toLinearMap ≤ C := by
    rintro f ⟨α, rfl⟩
    have hmem : Algebra.lmul F E α ∈ linPolyLeftIdealizer C := hscalar ⟨α, rfl⟩
    exact linPolyLeftIdealizer_le_of_id_mem hid hmem
  calc linPolyCentralizer C
      ≤ linPolyCentralizer (LinearMap.range (Algebra.lmul F E).toLinearMap) :=
          linPolyCentralizer_antitone hsub
    _ = (Algebra.lmul F E).toRingHom.range := linPolyCentralizer_mulLeftRange

/-- Inside `E` over a finite field `F` with `[FiniteDimensional F E]`, any two subrings of the
centralizer `linPolyCentralizer C` (with `id ∈ C` and `ℱ ≤ L(C)`) having the same cardinality
must coincide (`main.tex:528`: unique copy of `𝔽_{q^e}`). -/
theorem subring_eq_of_le_linPolyCentralizer_of_natCard_eq {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {C : Submodule F (E →ₗ[F] E)}
    (hid : LinearMap.id ∈ C)
    (hscalar : (Algebra.lmul F E).toRingHom.range ≤ linPolyLeftIdealizer C)
    {R₁ R₂ : Subring (Module.End F E)}
    (hR₁ : R₁ ≤ linPolyCentralizer C) (hR₂ : R₂ ≤ linPolyCentralizer C)
    (hcard : Nat.card R₁ = Nat.card R₂) : R₁ = R₂ := by
  classical
  let _ : Finite E := Module.finite_of_finite F
  have hle₁ : R₁ ≤ (Algebra.lmul F E).toRingHom.range :=
    hR₁.trans (linPolyCentralizer_le_mulLeftRange hid hscalar)
  have hle₂ : R₂ ≤ (Algebra.lmul F E).toRingHom.range :=
    hR₂.trans (linPolyCentralizer_le_mulLeftRange hid hscalar)
  let eScal : E ≃+* (Algebra.lmul F E).toRingHom.range :=
    RingEquiv.ofBijective (Algebra.lmul F E).toRingHom.rangeRestrict
      ⟨fun x y h ↦ (Algebra.lmul F E).toRingHom.injective (congrArg Subtype.val h),
        (Algebra.lmul F E).toRingHom.rangeRestrict_surjective⟩
  let S₁ : Subring E :=
    { carrier := {x : E | Algebra.lmul F E x ∈ R₁}
      mul_mem' := fun {x y} hx hy ↦ by
        change Algebra.lmul F E (x * y) ∈ R₁
        rw [map_mul]
        exact R₁.mul_mem hx hy
      one_mem' := by
        change Algebra.lmul F E 1 ∈ R₁
        rw [map_one]
        exact R₁.one_mem
      add_mem' := fun {x y} hx hy ↦ by
        change Algebra.lmul F E (x + y) ∈ R₁
        rw [map_add]
        exact R₁.add_mem hx hy
      zero_mem' := by
        change Algebra.lmul F E 0 ∈ R₁
        rw [map_zero]
        exact R₁.zero_mem
      neg_mem' := fun {x} hx ↦ by
        change Algebra.lmul F E (-x) ∈ R₁
        rw [map_neg]
        exact R₁.neg_mem hx }
  let S₂ : Subring E :=
    { carrier := {x : E | Algebra.lmul F E x ∈ R₂}
      mul_mem' := fun {x y} hx hy ↦ by
        change Algebra.lmul F E (x * y) ∈ R₂
        rw [map_mul]
        exact R₂.mul_mem hx hy
      one_mem' := by
        change Algebra.lmul F E 1 ∈ R₂
        rw [map_one]
        exact R₂.one_mem
      add_mem' := fun {x y} hx hy ↦ by
        change Algebra.lmul F E (x + y) ∈ R₂
        rw [map_add]
        exact R₂.add_mem hx hy
      zero_mem' := by
        change Algebra.lmul F E 0 ∈ R₂
        rw [map_zero]
        exact R₂.zero_mem
      neg_mem' := fun {x} hx ↦ by
        change Algebra.lmul F E (-x) ∈ R₂
        rw [map_neg]
        exact R₂.neg_mem hx }
  have hcardS₁ : Nat.card S₁ = Nat.card R₁ := by
    refine Nat.card_congr ⟨fun x ↦ ⟨Algebra.lmul F E x.1, x.2⟩,
      fun y ↦ ⟨eScal.symm ⟨y.1, hle₁ y.2⟩, ?_⟩, ?_, ?_⟩
    · have hy : Algebra.lmul F E (eScal.symm ⟨y.1, hle₁ y.2⟩) = y.1 := by
        have happly := eScal.apply_symm_apply ⟨y.1, hle₁ y.2⟩
        exact congrArg Subtype.val happly
      change Algebra.lmul F E _ ∈ R₁
      rw [hy]
      exact y.2
    · intro x
      ext
      apply (Algebra.lmul F E).toRingHom.injective
      have happly := eScal.apply_symm_apply ⟨Algebra.lmul F E x.1, hle₁ x.2⟩
      exact congrArg Subtype.val happly
    · intro y
      apply Subtype.ext
      change (eScal (eScal.symm ⟨y.1, hle₁ y.2⟩)).1 = y.1
      exact congrArg Subtype.val (eScal.apply_symm_apply ⟨y.1, hle₁ y.2⟩)
  have hcardS₂ : Nat.card S₂ = Nat.card R₂ := by
    refine Nat.card_congr ⟨fun x ↦ ⟨Algebra.lmul F E x.1, x.2⟩,
      fun y ↦ ⟨eScal.symm ⟨y.1, hle₂ y.2⟩, ?_⟩, ?_, ?_⟩
    · have hy : Algebra.lmul F E (eScal.symm ⟨y.1, hle₂ y.2⟩) = y.1 := by
        have happly := eScal.apply_symm_apply ⟨y.1, hle₂ y.2⟩
        exact congrArg Subtype.val happly
      change Algebra.lmul F E _ ∈ R₂
      rw [hy]
      exact y.2
    · intro x
      ext
      apply (Algebra.lmul F E).toRingHom.injective
      have happly := eScal.apply_symm_apply ⟨Algebra.lmul F E x.1, hle₂ x.2⟩
      exact congrArg Subtype.val happly
    · intro y
      apply Subtype.ext
      change (eScal (eScal.symm ⟨y.1, hle₂ y.2⟩)).1 = y.1
      exact congrArg Subtype.val (eScal.apply_symm_apply ⟨y.1, hle₂ y.2⟩)
  have hcardS : Nat.card S₁ = Nat.card S₂ := hcardS₁.trans (hcard.trans hcardS₂.symm)
  set d := Nat.card S₁
  have hd_gt1 : 1 < d := by
    have : Nontrivial S₁ := ⟨⟨0, S₁.zero_mem⟩, ⟨1, S₁.one_mem⟩, by simp⟩
    exact Finite.one_lt_card
  have hS_pow : ∀ (S : Subring E), Nat.card S = d → ∀ x ∈ S, x ^ d = x := by
    intro S hd x hx
    by_cases hx0 : x = 0
    · subst hx0; exact zero_pow (by omega)
    · have _ : Finite S := Subtype.finite
      have hsub : ∀ s : S, s ≠ 0 → ∃ y : S, s * y = 1 := by
        intro s hs
        let _ : Fintype S := Fintype.ofFinite S
        have hs0 : (s : E) ≠ 0 := fun h ↦ hs (Subtype.ext h)
        have hinj : Function.Injective (fun y : S ↦ s * y) :=
          fun y₁ y₂ h ↦ Subtype.ext (mul_left_cancel₀ hs0 (congrArg Subtype.val h))
        obtain ⟨y, hy⟩ := (Fintype.bijective_iff_injective_and_card (fun y : S ↦ s * y)).mpr
          ⟨hinj, rfl⟩ |>.2 1
        exact ⟨y, hy⟩
      have hu : IsUnit (⟨x, hx⟩ : S) := by
        obtain ⟨y, hy⟩ := hsub ⟨x, hx⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
        exact ⟨⟨⟨x, hx⟩, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩
      obtain ⟨u, hu⟩ := hu
      let _ : Fintype S := Fintype.ofFinite S
      let _ : Fintype Sˣ := Fintype.ofFinite Sˣ
      have hcard_units : Fintype.card Sˣ = d - 1 := by
        have h1 : Fintype.card S = d := by rw [← Nat.card_eq_fintype_card]; exact hd
        have hinv : ∀ a : S, a ≠ 0 → IsUnit a := fun a ha ↦ by
          obtain ⟨y, hy⟩ := hsub a ha
          exact ⟨⟨a, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩
        have hcard_u : Fintype.card Sˣ + Fintype.card {a : S // a = 0} = Fintype.card S := by
          have heq : Fintype.card Sˣ = Fintype.card {a : S // ¬ a = 0} := by
            refine Fintype.card_congr ⟨fun v ↦ ⟨v.1, v.ne_zero⟩,
              fun a ↦ (hinv a.1 a.2).unit, fun v ↦ by ext; rfl, fun a ↦ by ext; rfl⟩
          rw [heq, Fintype.card_subtype_compl]
          have : Fintype.card {a : S // a = 0} ≤ Fintype.card S := Fintype.card_subtype_le _
          omega
        have hcard0 : Fintype.card {a : S // a = 0} = 1 := by
          have _ : Unique {a : S // a = 0} := ⟨⟨⟨0, rfl⟩⟩, fun ⟨_, ha⟩ ↦ Subtype.ext ha⟩
          exact Fintype.card_unique
        omega
      have hpow_u : u ^ (d - 1) = 1 := by
        rw [← hcard_units]
        exact pow_card_eq_one
      have hpow_s : (u : S) ^ (d - 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, hpow_u, Units.val_one]
      rw [hu] at hpow_s
      have hpow_x : x ^ (d - 1) = 1 := congrArg Subtype.val hpow_s
      have hdm : d - 1 + 1 = d := by omega
      calc x ^ d = x ^ (d - 1 + 1) := by rw [hdm]
        _ = x ^ (d - 1) * x := pow_succ x (d - 1)
        _ = 1 * x := by rw [hpow_x]
        _ = x := one_mul x
  have hpoly_ne : (Polynomial.X ^ d - Polynomial.X : Polynomial E) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hd_gt1
  let Rfin : Finset E := (Polynomial.X ^ d - Polynomial.X : Polynomial E).roots.toFinset
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype S₁ := Fintype.ofFinite S₁
  let _ : Fintype S₂ := Fintype.ofFinite S₂
  have hRfin_le : Rfin.card ≤ d := by
    calc Rfin.card ≤ (Polynomial.X ^ d - Polynomial.X : Polynomial E).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ d - Polynomial.X : Polynomial E).natDegree := Polynomial.card_roots' _
      _ ≤ d := (Polynomial.natDegree_sub_le _ _).trans (by simp; omega)
  let F₁ : Finset E := Finset.univ.filter fun x : E ↦ x ∈ S₁
  let F₂ : Finset E := Finset.univ.filter fun x : E ↦ x ∈ S₂
  have hF₁_sub : F₁ ⊆ Rfin := by
    intro x hx
    simp only [Rfin, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero]
    exact hS_pow S₁ rfl x (Finset.mem_filter.mp hx).2
  have hF₂_sub : F₂ ⊆ Rfin := by
    intro x hx
    simp only [Rfin, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero]
    exact hS_pow S₂ hcardS.symm x (Finset.mem_filter.mp hx).2
  have hF₁_card : F₁.card = d := by
    rw [← Set.ncard_coe_finset]
    have hset : (F₁ : Set E) = (S₁ : Set E) := by ext x; simp [F₁]
    rw [hset, ← Nat.card_coe_set_eq (S₁ : Set E)]
    rfl
  have hF₂_card : F₂.card = d := by
    rw [← Set.ncard_coe_finset]
    have hset : (F₂ : Set E) = (S₂ : Set E) := by ext x; simp [F₂]
    rw [hset, ← Nat.card_coe_set_eq (S₂ : Set E)]
    exact hcardS.symm
  have hS_eq : S₁ = S₂ := by
    have h1 : F₁ = Rfin := Finset.eq_of_subset_of_card_le hF₁_sub (by omega)
    have h2 : F₂ = Rfin := Finset.eq_of_subset_of_card_le hF₂_sub (by omega)
    ext x
    have hx : x ∈ F₁ ↔ x ∈ F₂ := by rw [h1, h2]
    simpa [F₁, F₂] using hx
  ext f
  constructor
  · intro hf
    obtain ⟨x, hx⟩ := hle₁ hf
    change Algebra.lmul F E x = f at hx
    have hxS₁ : x ∈ S₁ := by change Algebra.lmul F E x ∈ R₁; rw [hx]; exact hf
    have hxS₂ : x ∈ S₂ := hS_eq ▸ hxS₁
    change Algebra.lmul F E x ∈ R₂ at hxS₂
    exact hx ▸ hxS₂
  · intro hf
    obtain ⟨x, hx⟩ := hle₂ hf
    change Algebra.lmul F E x = f at hx
    have hxS₂ : x ∈ S₂ := by change Algebra.lmul F E x ∈ R₂; rw [hx]; exact hf
    have hxS₁ : x ∈ S₁ := hS_eq.symm ▸ hxS₂
    change Algebra.lmul F E x ∈ R₁ at hxS₁
    exact hx ▸ hxS₁

end CentralizerRemark

/-! ### 5. Corollary 4.4 -/

section CorollarySquareMatrix

/-- **Corollary 4.4, Direct Form** (`\label{cor:matrixmmFqe}`, `main.tex:533-539`): let `E / F`
and `K / F` be extensions over a finite field `F` with `m = Module.finrank F E` and
`e = Module.finrank F K`, and let `C : Submodule F (Matrix (Fin m) (Fin m) F)` be an `E`-linear
matrix rank metric code containing at least one invertible matrix. Then `C` is `e`-divisible if
and only if `C` directly arises from a rank metric code over `K`. -/
theorem square_matrixCode_divisible_iff_arisesFromExtension_direct
    {F E K : Type*} [Field F] [Finite F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    {m e : ℕ} (hm : m = Module.finrank F E) (he : e = Module.finrank F K)
    {C : Submodule F (Matrix (Fin m) (Fin m) F)}
    (hlin : IsFqMLinearMatrixCode E C) (hunit : ∃ A ∈ C, IsUnit A) :
    IsDivisibleMatrixCode e C ↔ ArisesFromExtensionMatrixCode K C := by
  subst hm
  subst he
  constructor
  · intro hdiv
    classical
    have hm_pos : 0 < Module.finrank F E := by
      by_contra h0
      have hm0 : Module.finrank F E = 0 := by omega
      obtain ⟨R, _, ⟨eR⟩⟩ := isFqMLinearMatrixCode_iff.mp hlin
      let _ : Nontrivial R := eR.symm.injective.nontrivial
      obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne R
      have hsub : Subsingleton (Matrix (Fin (Module.finrank F E))
          (Fin (Module.finrank F E)) F) :=
        ⟨fun A B ↦ by ext i; exact Fin.elim0 (hm0 ▸ i)⟩
      exact hr (Subtype.ext (Subsingleton.elim r₁.1 r₂.1))
    let _ : FiniteDimensional F E := Module.finite_of_finrank_pos hm_pos
    let _ : Finite E := Module.finite_of_finite F
    obtain ⟨A₀, hA₀C, hA₀_unit⟩ := hunit
    have hA₀_rank : A₀.rank = Module.finrank F E := by
      obtain ⟨uA₀, huA₀⟩ := hA₀_unit
      have hrange : LinearMap.range (Matrix.mulVecLin A₀) = ⊤ := by
        rw [eq_top_iff]
        intro w _
        refine ⟨(uA₀⁻¹).1 *ᵥ w, ?_⟩
        change A₀ *ᵥ ((uA₀⁻¹).1 *ᵥ w) = w
        rw [Matrix.mulVec_mulVec, ← huA₀, Units.mul_inv, Matrix.one_mulVec]
      rw [Matrix.rank, hrange, finrank_top, Module.finrank_fin_fun]
    have he_dvd_m_raw : Module.finrank F K ∣ Module.finrank F E := by
      rw [← hA₀_rank]
      exact isDivisibleMatrixCode_iff.mp hdiv A₀ hA₀C
    have he_pos : 0 < Module.finrank F K := by
      by_contra h0
      have he0 : Module.finrank F K = 0 := by omega
      rw [he0, zero_dvd_iff] at he_dvd_m_raw
      omega
    let _ : FiniteDimensional F K := Module.finite_of_finrank_pos he_pos
    let _ : Finite K := Module.finite_of_finite F
    let b : Module.Basis (Fin (Module.finrank F E)) F E := Module.finBasis F E
    let toMat : Module.End F E ≃ₐ[F]
        Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F :=
      LinearMap.toMatrixAlgEquiv b
    let γ := RankMetric.basisCoordMatrixLinearEquiv (ν := Fin (Module.finrank F E)) b
    have hexp_evB : ∀ f : E →ₗ[F] E, γ (evalBasisEquiv b f) = toMat f := fun f ↦ by
      ext j i
      simp [γ, toMat, LinearMap.toMatrixAlgEquiv_apply]
    have hrank_toMat : ∀ f : E →ₗ[F] E, (toMat f).rank = linPolyRank f := fun f ↦ by
      rw [← hexp_evB f, RankMetric.basisCoordMatrixLinearEquiv_apply,
        RankMetric.rank_basisCoordMatrix, vectorRankWeight_evalBasisEquiv]
    let C_lp : Submodule F (E →ₗ[F] E) := C.map toMat.symm.toLinearMap
    have hdiv_lp : IsDivisibleLinPolyCode (Module.finrank F K) C_lp := by
      rw [isDivisibleLinPolyCode_iff]
      rintro _ ⟨A, hAC, rfl⟩
      have hr : linPolyRank (toMat.symm A) = A.rank := by
        have := hrank_toMat (toMat.symm A)
        simpa using this.symm
      change Module.finrank F K ∣ linPolyRank (toMat.symm A)
      rw [hr]
      exact isDivisibleMatrixCode_iff.mp hdiv A hAC
    have hlin_lp : IsFqMLinearLinPolyCode E C_lp := by
      obtain ⟨R, hR, ⟨φ₀⟩⟩ := isFqMLinearMatrixCode_iff.mp hlin
      rw [isFqMLinearLinPolyCode_iff]
      refine ⟨R.map toMat.symm.toRingHom, ?_,
        ⟨(RingEquiv.subringMap toMat.symm.toRingEquiv).symm.trans φ₀⟩⟩
      rintro _ ⟨M, hMR, rfl⟩
      rw [mem_linPolyLeftIdealizer_iff]
      rintro _ ⟨A, hAC, rfl⟩
      change toMat.symm M * toMat.symm A ∈ C_lp
      rw [← map_mul]
      exact ⟨M * A, mem_leftIdealizer_iff.mp (hR hMR) A hAC, rfl⟩
    obtain ⟨g, C_lp', hC_lp'_set, hequiv_lp⟩ := exists_equiv_linPoly_submodule hlin_lp
    have hdiv_lp' : IsDivisibleLinPolyCode (Module.finrank F K) (C_lp'.restrictScalars F) :=
      (AreEquivLinPolyCodes.isDivisibleLinPolyCode_iff hequiv_lp).mp hdiv_lp
    let f₀ : E →ₗ[F] E := toMat.symm A₀
    have hf₀_mem : f₀ ∈ C_lp := ⟨A₀, hA₀C, rfl⟩
    have hf₀_bij : Function.Bijective f₀ := by
      obtain ⟨uA₀, huA₀⟩ := hA₀_unit
      let f₀_inv : E →ₗ[F] E := toMat.symm (uA₀⁻¹).1
      have hleft : ∀ x : E, f₀_inv (f₀ x) = x := fun x ↦ by
        change (f₀_inv * f₀) x = x
        have hmul : f₀_inv * f₀ = 1 := by
          dsimp only [f₀_inv, f₀]
          rw [← map_mul, ← huA₀, Units.inv_mul, map_one]
        rw [hmul]; rfl
      have hright : ∀ x : E, f₀ (f₀_inv x) = x := fun x ↦ by
        change (f₀ * f₀_inv) x = x
        have hmul : f₀ * f₀_inv = 1 := by
          dsimp only [f₀_inv, f₀]
          rw [← map_mul, ← huA₀, Units.mul_inv, map_one]
        rw [hmul]; rfl
      exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
    let f₁ : E →ₗ[F] E := g.symm.toLinearMap.comp f₀
    have hf₁_mem : f₁ ∈ C_lp' := by
      change f₁ ∈ (C_lp'.restrictScalars F : Set (E →ₗ[F] E))
      rw [hC_lp'_set]
      exact ⟨f₀, hf₀_mem, rfl⟩
    have hf₁_bij : Function.Bijective f₁ := g.symm.bijective.comp hf₀_bij
    obtain ⟨_, he_dvd_m, _, _, hlin_C_lp''⟩ :=
      square_linPoly_eDivisible_frobPow hf₁_mem hf₁_bij hdiv_lp'
    let f₁Equiv := LinearEquiv.ofBijective f₁ hf₁_bij
    let C_lp'' : Submodule E (E →ₗ[F] E) :=
      C_lp'.map (LinearMap.lcomp E E f₁Equiv.symm.toLinearMap)
    let K₀ : IntermediateField F E := IntermediateField.frobeniusPow F E (Module.finrank F K)
    have hfinK₀ : Module.finrank F K₀ = Module.finrank F K :=
      IntermediateField.finrank_frobeniusPow_of_dvd he_dvd_m
    obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := K) (L := K₀)
      (by rw [hfinK₀])
    have hφ_bij : Function.Bijective φ := by
      refine ⟨φ.injective, ?_⟩
      let _ : Fintype K := Fintype.ofFinite K
      let _ : Fintype K₀ := Fintype.ofFinite K₀
      have hcard : Fintype.card K = Fintype.card K₀ := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Module.natCard_eq_pow_finrank (K := F) (V := K),
          Module.natCard_eq_pow_finrank (K := F) (V := K₀), hfinK₀]
      exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, hcard⟩ |>.2
    let eK : K ≃ₐ[F] K₀ := AlgEquiv.ofBijective φ hφ_bij
    let ι : K →+* E := K₀.val.toRingHom.comp eK.toRingHom
    let _ : Algebra K E := RingHom.toAlgebra ι
    let _ : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap F E c = K₀.val (eK (algebraMap F K c))
      rw [eK.commutes]
      rfl
    obtain ⟨m₀, hm₀⟩ := he_dvd_m
    have hfinKE : Module.finrank K E = m₀ := by
      have hmul := (Module.finrank_mul_finrank F K E).symm
      rw [hm₀] at hmul
      exact Nat.eq_of_mul_eq_mul_left he_pos hmul.symm
    let bK : Module.Basis (Fin m₀) K E := Module.finBasisOfFinrankEq K E hfinKE
    let bK_vec : Module.Basis (Fin (Module.finrank F E)) F (Fin m₀ → K) :=
      b.map (bK.equivFun.restrictScalars F)
    let C_K_lin : Submodule K (E →ₗ[K] E) :=
      { carrier := {hK : E →ₗ[K] E | hK.restrictScalars F ∈ C_lp''}
        add_mem' := fun {h₁ h₂} hh₁ hh₂ ↦ C_lp''.add_mem hh₁ hh₂
        zero_mem' := C_lp''.zero_mem
        smul_mem' := fun k {hK} hhK ↦ by
          have hsmul : (k • hK).restrictScalars F = (ι k) • hK.restrictScalars F := by
            ext x
            change k • hK x = ι k * hK x
            rfl
          change (k • hK).restrictScalars F ∈ C_lp''
          rw [hsmul]
          exact C_lp''.smul_mem (ι k) hhK }
    let toMatK : Module.End K E ≃ₐ[K] Matrix (Fin m₀) (Fin m₀) K :=
      LinearMap.toMatrixAlgEquiv bK
    let C_K : Submodule K (Matrix (Fin m₀) (Fin m₀) K) := C_K_lin.map toMatK.toLinearMap
    have h_embed_eq : ∀ hK : E →ₗ[K] E,
        embedMatrix bK_vec bK_vec (toMatK hK) = toMat (hK.restrictScalars F) := by
      intro hK
      have hmulVec : ∀ v : Fin (Module.finrank F E) → F,
          embedMatrix bK_vec bK_vec (toMatK hK) *ᵥ v = toMat (hK.restrictScalars F) *ᵥ v := by
        intro v
        let x : E := b.equivFun.symm v
        have hv_b : v = ⇑(b.repr x) := by
          ext r
          change v r = b.equivFun (b.equivFun.symm v) r
          rw [b.equivFun.apply_symm_apply]
        have hv_bK : v = ⇑(bK_vec.repr (bK.equivFun x)) := by
          rw [hv_b]
          ext i
          simp [bK_vec]
        have hLHS : embedMatrix bK_vec bK_vec (toMatK hK) *ᵥ v =
            bK_vec.equivFun ((Matrix.mulVecLin (toMatK hK)).restrictScalars F
              (bK.equivFun x)) := by
          rw [embedMatrix_def]
          conv_lhs => rw [hv_bK]
          rw [LinearMap.toMatrix_mulVec_repr]
          rfl
        have hmid : (Matrix.mulVecLin (toMatK hK)).restrictScalars F (bK.equivFun x) =
            bK.equivFun (hK x) := by
          change LinearMap.toMatrix bK bK hK *ᵥ ⇑(bK.repr x) = bK.equivFun (hK x)
          rw [LinearMap.toMatrix_mulVec_repr]
          rfl
        have hRHS : toMat (hK.restrictScalars F) *ᵥ v = b.equivFun (hK x) := by
          conv_lhs => rw [hv_b]
          change LinearMap.toMatrix b b (hK.restrictScalars F) *ᵥ ⇑(b.repr x) = b.equivFun (hK x)
          rw [LinearMap.toMatrix_mulVec_repr]
          rfl
        rw [hLHS, hmid, hRHS]
        ext i
        simp [bK_vec]
      ext i j
      have hcol := congr_fun (hmulVec (Pi.single j 1)) i
      simpa [Matrix.mulVec] using hcol
    let C_mat'' : Submodule F (Matrix (Fin (Module.finrank F E))
        (Fin (Module.finrank F E)) F) :=
      (C_lp''.restrictScalars F).map toMat.toLinearMap
    have hC_mat''_ar : ArisesFromExtensionMatrixCode K C_mat'' := by
      rw [arisesFromExtensionMatrixCode_iff]
      refine ⟨m₀, m₀, bK_vec, bK_vec, C_K, ?_⟩
      ext M
      simp only [C_mat'', mem_embedMatrixCode_iff, C_K, Submodule.mem_map,
        Submodule.restrictScalars_mem]
      constructor
      · rintro ⟨h, hh, rfl⟩
        have hh_lin : ∀ c ∈ K₀, ∀ x : E, h (c * x) = c * h x := hlin_C_lp'' h hh
        let hK : E →ₗ[K] E :=
          { toFun := h
            map_add' := h.map_add
            map_smul' := fun k x ↦ hh_lin (ι k) (by
              change K₀.val (eK k) ∈ K₀
              exact (eK k).2) x }
        refine ⟨toMatK hK, ⟨hK, hh, rfl⟩, h_embed_eq hK⟩
      · rintro ⟨_, ⟨hK, hhK, rfl⟩, rfl⟩
        exact ⟨hK.restrictScalars F, hhK, (h_embed_eq hK).symm⟩
    let Gmat := toMat g.toLinearMap
    let Ginv := toMat g.symm.toLinearMap
    have hGG : Gmat * Ginv = 1 := by
      rw [← map_mul, show g.toLinearMap * g.symm.toLinearMap = 1 from by ext x; simp, map_one]
    have hGG' : Ginv * Gmat = 1 := by
      rw [← map_mul, show g.symm.toLinearMap * g.toLinearMap = 1 from by ext x; simp, map_one]
    let G_gl : Matrix.GeneralLinearGroup (Fin (Module.finrank F E)) F :=
      ⟨Gmat, Ginv, hGG, hGG'⟩
    let F₁mat := toMat f₁Equiv.toLinearMap
    let F₁inv := toMat f₁Equiv.symm.toLinearMap
    have hFF : F₁mat * F₁inv = 1 := by
      rw [← map_mul, show f₁Equiv.toLinearMap * f₁Equiv.symm.toLinearMap = 1 from by ext x; simp,
        map_one]
    have hFF' : F₁inv * F₁mat = 1 := by
      rw [← map_mul, show f₁Equiv.symm.toLinearMap * f₁Equiv.toLinearMap = 1 from by ext x; simp,
        map_one]
    let F₁_gl : Matrix.GeneralLinearGroup (Fin (Module.finrank F E)) F :=
      ⟨F₁mat, F₁inv, hFF, hFF'⟩
    have hC_map_eq : C = C_mat''.map
        ({ toFun := fun B ↦ G_gl.1 * B * F₁_gl.1
           map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun c A ↦ by simp } :
          Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F →ₗ[F]
          Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F) := by
      ext A
      simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk, C_mat'',
        Submodule.restrictScalars_mem]
      constructor
      · intro hAC
        let f : E →ₗ[F] E := toMat.symm A
        have hfC : f ∈ C_lp := ⟨A, hAC, rfl⟩
        let h : E →ₗ[F] E := (g.symm.toLinearMap.comp f).comp f₁Equiv.symm.toLinearMap
        have hhC'' : h ∈ C_lp'' := by
          refine ⟨g.symm.toLinearMap.comp f, ?_, rfl⟩
          change g.symm.toLinearMap.comp f ∈ (C_lp'.restrictScalars F : Set (E →ₗ[F] E))
          rw [hC_lp'_set]
          exact ⟨f, hfC, rfl⟩
        refine ⟨toMat h, ⟨h, hhC'', rfl⟩, ?_⟩
        change Gmat * toMat (g.symm.toLinearMap * (f * f₁Equiv.symm.toLinearMap)) * F₁mat = A
        rw [map_mul, map_mul, show toMat f = A from toMat.apply_symm_apply A]
        change Gmat * (Ginv * (A * F₁inv)) * F₁mat = A
        calc Gmat * (Ginv * (A * F₁inv)) * F₁mat
            = (Gmat * Ginv) * A * (F₁inv * F₁mat) := by simp only [Matrix.mul_assoc]
          _ = A := by rw [hGG, hFF', Matrix.one_mul, Matrix.mul_one]
      · rintro ⟨_, ⟨h, hhC'', rfl⟩, rfl⟩
        obtain ⟨h', hh', rfl⟩ := hhC''
        have hh'_set : h' ∈ (C_lp'.restrictScalars F : Set (E →ₗ[F] E)) := hh'
        rw [hC_lp'_set] at hh'_set
        obtain ⟨f, ⟨A, hAC, rfl⟩, rfl⟩ := hh'_set
        change Gmat * toMat ((g.symm.toLinearMap * toMat.symm A) * f₁Equiv.symm.toLinearMap) *
            F₁mat ∈ C
        rw [map_mul, map_mul, toMat.apply_symm_apply]
        change Gmat * ((Ginv * A) * F₁inv) * F₁mat ∈ C
        have heqA : Gmat * ((Ginv * A) * F₁inv) * F₁mat = A := by
          calc Gmat * ((Ginv * A) * F₁inv) * F₁mat
              = (Gmat * Ginv) * A * (F₁inv * F₁mat) := by simp only [Matrix.mul_assoc]
            _ = A := by rw [hGG, hFF', Matrix.one_mul, Matrix.mul_one]
        rwa [heqA]
    rw [hC_map_eq]
    exact arisesFromExtensionMatrixCode_mul_equiv G_gl F₁_gl hC_mat''_ar
  · intro har
    exact (arisesFromExtensionMatrixCode_dvd_and_divisible har).2.2

/-- **Corollary 4.4** (`\label{cor:matrixmmFqe}`, `main.tex:533-539`): let `E / F` and `K / F` be
extensions over a finite field `F` with `m = Module.finrank F E` and `e = Module.finrank F K`, and
let `C : Submodule F (Matrix (Fin m) (Fin m) F)` be an `E`-linear matrix rank metric code
containing at least one invertible matrix. Then `C` is `e`-divisible if and only if `C` is
equivalent to a matrix code `C'` arising from a rank metric code over `K`. -/
theorem square_matrixCode_divisible_iff_arisesFromExtension
    {F E K : Type*} [Field F] [Finite F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    {m e : ℕ} (hm : m = Module.finrank F E) (he : e = Module.finrank F K)
    {C : Submodule F (Matrix (Fin m) (Fin m) F)}
    (hlin : IsFqMLinearMatrixCode E C) (hunit : ∃ A ∈ C, IsUnit A) :
    IsDivisibleMatrixCode e C ↔
      ∃ C' : Submodule F (Matrix (Fin m) (Fin m) F),
        AreEquivMatrixCodes C C' ∧ ArisesFromExtensionMatrixCode K C' := by
  constructor
  · intro hdiv
    exact ⟨C, areEquivMatrixCodes_refl C,
      (square_matrixCode_divisible_iff_arisesFromExtension_direct hm he hlin hunit).mp hdiv⟩
  · rintro ⟨C', hequiv, har⟩
    have hdiv' : IsDivisibleMatrixCode e C' := by
      rw [he]
      exact (arisesFromExtensionMatrixCode_dvd_and_divisible har).2.2
    exact hequiv.isDivisibleMatrixCode_iff.mpr hdiv'

end CorollarySquareMatrix

end Papers.arxiv_2211_08180
