module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikken Prima Puspita, Indah Emilia
   Wijayanti, Budi Surodjo, "Continuous Comodules", arXiv:2204.03220,
   https://arxiv.org/abs/2204.03220v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_03220.EssentialMonomorphisms
public import Papers.arxiv_2204_03220.CleanPairs

/-!
# Clean Continuous Comodules (`arXiv:2204.03220v1`)

Culmination of Section 4 (*Clean Continuous Comodules*, lines 613–771) of Nikken Prima Puspita,
Indah Emilia Wijayanti, and Budi Surodjo, *Continuous Comodules* (`arXiv:2204.03220v1`,
`Continuous_Comodules.tex`), formalized under standard Lean axioms
strictly inside `namespace Papers.arxiv_2204_03220`:

1. **Maximal clean pairs and global clean extensions (Theorem 1(A)–(B),
   lines 616–618 & 647–762)**: `CleanPair.isMax_of_subcomodule_eq_top`,
   `CleanPair.isSummand_subcomodule_of_isMax` (Step 1), `CleanPair.eq_top_of_isMax_of_isSummand`
   (Steps 2–3), `CleanPair.isMax_iff_subcomodule_eq_top`, and `CleanPair.exists_clean_extension`.
2. **Prescribed clean decompositions (Theorem 1(C), lines 619–621 & 626–646)**:
   `exists_clean_decomposition_zero_on_id_on`, `exists_clean_decomposition_zero_on_id_on_of_equiv`,
   and `exists_clean_decomposition_zero_on_id_on_of_bijOn`.
3. **Main cleanness theorems (lines 618 & 764–770)**:
   `isCleanComodule_of_isCompletelyReducible_or_isContinuousComodule`,
   `isCleanComodule_of_isCompletelyReducible`, `isCleanComodule_of_isContinuousComodule`,
   `isCleanComodule_of_isCompletelyReducible_of_field`, and
   `isCleanComodule_of_isContinuousComodule_of_field`.

## Main declarations

* `Papers.arxiv_2204_03220.CleanPair.isMax_of_subcomodule_eq_top`,
  `Papers.arxiv_2204_03220.CleanPair.isSummand_subcomodule_of_isMax`,
  `Papers.arxiv_2204_03220.CleanPair.eq_top_of_isMax_of_isSummand`,
  `Papers.arxiv_2204_03220.CleanPair.isMax_iff_subcomodule_eq_top`,
  `Papers.arxiv_2204_03220.CleanPair.exists_clean_extension`.
* `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on`,
  `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on_of_equiv`,
  `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on_of_bijOn`.
* `Papers.arxiv_2204_03220.isCleanComodule_of_isCompletelyReducible_or_isContinuousComodule`,
  `Papers.arxiv_2204_03220.isCleanComodule_of_isCompletelyReducible`,
  `Papers.arxiv_2204_03220.isCleanComodule_of_isContinuousComodule`,
  `Papers.arxiv_2204_03220.isCleanComodule_of_isCompletelyReducible_of_field`,
  `Papers.arxiv_2204_03220.isCleanComodule_of_isContinuousComodule_of_field`.

## Source correspondence

* Theorem 1(A) (`\label{37}`, lines 616 & 648–762) —
  `Papers.arxiv_2204_03220.CleanPair.isMax_of_subcomodule_eq_top`,
  `Papers.arxiv_2204_03220.CleanPair.isSummand_subcomodule_of_isMax`,
  `Papers.arxiv_2204_03220.CleanPair.eq_top_of_isMax_of_isSummand`,
  `Papers.arxiv_2204_03220.CleanPair.isMax_iff_subcomodule_eq_top`.
* Theorem 1(B) (`\label{37}`, lines 617–618 & 647) —
  `Papers.arxiv_2204_03220.CleanPair.exists_clean_extension`.
* Theorem 1(C) (`\label{37}`, lines 619–621 & 626–646) —
  `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on`,
  `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on_of_equiv`,
  `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on_of_bijOn`.
* Section 4 cleanness theorem (lines 618 & 764–770) —
  `Papers.arxiv_2204_03220.isCleanComodule_of_isCompletelyReducible_or_isContinuousComodule`,
  `Papers.arxiv_2204_03220.isCleanComodule_of_isCompletelyReducible`,
  `Papers.arxiv_2204_03220.isCleanComodule_of_isContinuousComodule`,
  `Papers.arxiv_2204_03220.isCleanComodule_of_isCompletelyReducible_of_field`,
  `Papers.arxiv_2204_03220.isCleanComodule_of_isContinuousComodule_of_field`.

## Statement notes

* On line 614 (and line 679), the annihilator hypothesis omits `"essential"` before `"left ideal
  of C*"`, whereas lines 650, 655–656, and 767–768 state `"an essential left ideal of C*"`
  (`Papers.arxiv_2204_03220.IsConvNonsingular`), with no `C*`-nonsingularity assumption needed
  in the semisimple branch (lines 650 & 766).
* In `\label{37}`(C) (lines 620–621 and 643–645), the text states that the unit `u` restricts to
  `0` on `W₁` and to `id` on `W₂`, whereas the proof constructs the projection idempotent
  `e₀ : W₁ ⊕ W₂ → W₂` (lines 627–634), so it is the idempotent `e` that restricts to `0` on `W₁`
  and `id` on `W₂` (while `u = f - e` restricts to `f` on `W₁` and `-(1 - f)` on `W₂`); see
  `exists_clean_decomposition_zero_on_id_on`, `exists_clean_decomposition_zero_on_id_on_of_equiv`,
  and `exists_clean_decomposition_zero_on_id_on_of_bijOn`.
  (On line 767, `"an essential left ideal C* m of the dual algebra C*"` has a stray symbol
  `C* m` for an arbitrary essential left ideal `I` of `C*`.)
-/

public section

namespace Papers.arxiv_2204_03220

open TauCeti
open scoped DirectSum TensorProduct

universe u v w

/-! ### 1. Maximal Clean Pairs and Global Clean Extensions (Theorem 1(A)–(B)) -/

namespace CleanPair

section MaxAndSteps
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- Any clean pair `(W, e) ∈ ξ_f` with `W = ⊤` is maximal in `CleanPair f`. -/
theorem isMax_of_subcomodule_eq_top {f : Comodule.End R C M} {p : CleanPair f}
    (htop : p.subcomodule = ⊤) : IsMax p := fun q hpq ↦ by
  have hsub : q.subcomodule ≤ p.subcomodule := htop ▸ le_top
  exact ⟨hsub, fun x ↦ (hpq.2 ⟨x.1, hsub x.2⟩).symm⟩

private noncomputable def homComapSubtypeOfLe {W E : Subcomodule R C M} (hWE : W ≤ E) :
    Comodule.Hom R C W (W.comap E.subtype) :=
  (W.subtype.codRestrict E fun w ↦ by rw [W.subtype_apply]; exact hWE w.2).codRestrict
    (W.comap E.subtype) fun w ↦ by
      rw [Subcomodule.mem_comap, E.subtype_apply, Comodule.Hom.codRestrict_apply, W.subtype_apply]
      exact w.2

private theorem bijective_homComapSubtypeOfLe {W E : Subcomodule R C M} (hWE : W ≤ E) :
    Function.Bijective (homComapSubtypeOfLe hWE) :=
  ⟨fun x y hxy ↦ Subtype.ext <| by
      simpa only [homComapSubtypeOfLe, Comodule.Hom.codRestrict_apply, W.subtype_apply] using
        congrArg (fun z : W.comap E.subtype ↦ z.1.1) hxy,
    fun z ↦ ⟨⟨z.1.1, by simpa only [Subcomodule.mem_comap, E.subtype_apply] using z.2⟩,
      Subtype.ext <| Subtype.ext <| by
        dsimp only [homComapSubtypeOfLe]
        rw [Comodule.Hom.codRestrict_apply, Comodule.Hom.codRestrict_apply, W.subtype_apply]⟩⟩

private noncomputable def equivComapSubtypeOfLe {W E : Subcomodule R C M} (hWE : W ≤ E) :
    Comodule.Equiv R C W (W.comap E.subtype) :=
  Comodule.Equiv.ofBijective (homComapSubtypeOfLe hWE) (bijective_homComapSubtypeOfLe hWE)

private theorem coe_equivComapSubtypeOfLe_apply {W E : Subcomodule R C M} (hWE : W ≤ E) (w : W) :
    ((equivComapSubtypeOfLe hWE w : W.comap E.subtype) : E) = ⟨w.1, hWE w.2⟩ := by
  apply Subtype.ext; dsimp only [equivComapSubtypeOfLe]; rw [Comodule.Equiv.ofBijective_apply]
  dsimp only [homComapSubtypeOfLe]
  rw [Comodule.Hom.codRestrict_apply, Comodule.Hom.codRestrict_apply, W.subtype_apply]

private theorem coe_equivComapSubtypeOfLe_symm_apply {W E : Subcomodule R C M} (hWE : W ≤ E)
    (z : W.comap E.subtype) : ((equivComapSubtypeOfLe hWE).symm z : M) = z.1.1 := by
  have h := congrArg (fun u : E ↦ (u : M))
    (coe_equivComapSubtypeOfLe_apply hWE ((equivComapSubtypeOfLe hWE).symm z))
  rw [(equivComapSubtypeOfLe hWE).apply_symm_apply z] at h
  exact h.symm

/-- **Step 1 of the maximal clean-pair theorem**: over a flat coalgebra `C` with
`[HasAlphaStar R C M]`, if `M` is either completely reducible or continuous and left
`C*`-nonsingular, then for every maximal `p : CleanPair f` the underlying subcomodule
`p.subcomodule` is a direct summand of `M`. -/
theorem isSummand_subcomodule_of_isMax [HasAlphaStar R C M]
    (hM : Comodule.IsCompletelyReducible R C M ∨
      (Comodule.IsContinuousComodule R C M ∧ IsConvNonsingular R C M))
    {f : Comodule.End R C M} {p : CleanPair f} (hp : IsMax p) :
    p.subcomodule.IsSummand := by
  rcases hM with hCR | ⟨hCont, hNS⟩
  · exact Subcomodule.isSummand_iff.mpr (hCR.exists_isCompl p.subcomodule)
  · set W := p.subcomodule
    obtain ⟨E, hE_sum, hWE⟩ := hCont.hasCM1 W
    have hWE_le : W ≤ E := (Subcomodule.isEssentialIn_iff.mp hWE).1
    obtain ⟨X, hEX⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp hE_sum
    have hInvE : IsInvariant f E := isInvariant_iff.mpr fun y hyE ↦ by
      obtain ⟨z, hzE, x, hxX, hfy⟩ :=
        Subcomodule.mem_sup.mp (hEX.codisjoint.eq_top ▸ Subcomodule.mem_top (f y))
      have hx0 : x = 0 := hNS.eq_zero_of_isEssential_annihilator x (residualLeftIdeal W y)
        (isEssential_residualLeftIdeal hWE hyE) fun α hα ↦ by
          have hαy := mem_residualLeftIdeal_iff.mp hα
          have hact :
              f (Comodule.convolutionAction (R := R) (C := C) (M := M) α y) =
                Comodule.convolutionAction (R := R) (C := C) (M := M) α z +
                  Comodule.convolutionAction (R := R) (C := C) (M := M) α x := by
            rw [f.map_convolutionAction α y, ← hfy, map_add]
          have hαxE : Comodule.convolutionAction (R := R) (C := C) (M := M) α x ∈ E := by
            rw [eq_sub_of_add_eq' hact.symm]
            exact sub_mem (hWE_le (isInvariant_iff.mp p.isInvariant _ hαy))
              (Comodule.convOrbit_le_of_mem hzE (Comodule.mem_convOrbit_iff.mpr ⟨α.ofConv,
                by rw [Comodule.coactComponent_apply, ← Comodule.convolutionAction_apply]⟩))
          have hαxX : Comodule.convolutionAction (R := R) (C := C) (M := M) α x ∈ X :=
            Comodule.convOrbit_le_of_mem hxX (Comodule.mem_convOrbit_iff.mpr ⟨α.ofConv,
              by rw [Comodule.coactComponent_apply, ← Comodule.convolutionAction_apply]⟩)
          exact Subcomodule.mem_bot.mp
            (disjoint_iff.mp hEX.disjoint ▸ Subcomodule.mem_inf.mpr ⟨hαxE, hαxX⟩)
      rw [← hfy, hx0, add_zero]; exact hzE
    let _ : Comodule.IsContinuousComodule R C M := hCont
    let _ : Comodule.IsContinuousComodule R C E :=
      Comodule.IsContinuousComodule.of_isSummand hE_sum
    set W' : Subcomodule R C E := W.comap E.subtype
    have hWE' : W'.IsEssential := (Subcomodule.isEssentialIn_iff_comap_subtype hWE_le).mp hWE
    set fE : Comodule.End R C E := restrict f hInvE
    have hfW' : IsInvariant fE W' := isInvariant_iff.mpr fun z hz ↦ by
      rw [Subcomodule.mem_comap, E.subtype_apply] at hz ⊢
      rw [coe_restrict_apply]; exact isInvariant_iff.mp p.isInvariant z.1 hz
    let φW : Comodule.Equiv R C W W' := equivComapSubtypeOfLe hWE_le
    have hConjF : endRingEquiv φW (restrict f p.isInvariant) = restrict fE hfW' :=
      Comodule.Hom.ext fun z ↦ Subtype.ext <| by
        rw [endRingEquiv_apply, coe_equivComapSubtypeOfLe_apply]
        apply Subtype.ext
        rw [coe_restrict_apply, coe_equivComapSubtypeOfLe_symm_apply, coe_restrict_apply,
          coe_restrict_apply]
    let eW' : Comodule.End R C W' := endRingEquiv φW p.idem
    have heW' : IsIdempotentElem eW' := p.isIdempotent.map (endRingEquiv φW)
    have huW' : IsUnit (restrict fE hfW' - eW') := by
      rw [← hConjF, ← map_sub]; exact p.isUnit_sub.map (endRingEquiv φW)
    obtain ⟨eE, heE, -, heE_apply, huE⟩ :=
      exists_isIdempotentElem_extension_isUnit_sub_of_isContinuous hWE' hfW' heW' huW'
    let q : CleanPair f := ⟨E, eE, hInvE, heE, huE⟩
    have hpq : p ≤ q := ⟨hWE_le, fun w ↦ by
      have hw_eq : (⟨w.1, hWE_le w.2⟩ : E) = (φW w).1 :=
        (coe_equivComapSubtypeOfLe_apply hWE_le w).symm
      change (eE ⟨w.1, hWE_le w.2⟩ : M) = (p.idem w : M)
      rw [hw_eq, heE_apply (φW w)]; dsimp only [eW']
      rw [endRingEquiv_apply, φW.symm_apply_apply, coe_equivComapSubtypeOfLe_apply]⟩
    have hEW : E = W := le_antisymm (subcomodule_mono (hp hpq)) hWE_le
    exact hEW ▸ hE_sum

section StepsTwoAndThree
attribute [local instance] Comodule.Prod

private theorem isCleanElem_iff_exists_isUnit_sub {S : Type*} [Ring S] {a : S} :
    Ring.IsCleanElem a ↔ ∃ e : S, IsIdempotentElem e ∧ IsUnit (a - e) :=
  Ring.isCleanElem_iff.trans
    ⟨fun ⟨e, u, he, hu, h⟩ ↦ ⟨e, he, by rw [h, add_sub_cancel_left]; exact hu⟩,
      fun ⟨e, he, hu⟩ ↦ ⟨e, a - e, he, hu, (add_sub_cancel e a).symm⟩⟩

omit [Module.Flat R C] in
private theorem directSum_exists_range_sum {V₀ : Subcomodule R C M} (x : ⨁ _ : ℕ, V₀) :
    ∃ N : ℕ, x = ∑ i ∈ Finset.range N,
      DirectSum.lof R ℕ (fun _ : ℕ ↦ V₀) i
        (DirectSum.component R ℕ (fun _ : ℕ ↦ V₀) i x) := by
  have hbound : ∃ N : ℕ, ∀ j ≥ N, DirectSum.component R ℕ (fun _ : ℕ ↦ V₀) j x = 0 := by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, fun _ _ ↦ map_zero _⟩
    | of k a =>
      refine ⟨k + 1, fun j hj ↦ ?_⟩
      rw [← DirectSum.lof_eq_of R, DirectSum.component.of]
      split_ifs with h
      · omega
      · rfl
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨N₁, h₁⟩ := hx₁; obtain ⟨N₂, h₂⟩ := hx₂
      exact ⟨max N₁ N₂, fun j hj ↦ by
        rw [map_add, h₁ j (le_of_max_le_left hj), h₂ j (le_of_max_le_right hj), add_zero]⟩
  obtain ⟨N, hN⟩ := hbound
  refine ⟨N, DirectSum.ext_component R fun j ↦ ?_⟩
  rw [map_sum]
  by_cases hj : j < N
  · rw [Finset.sum_eq_single j]
    · simp only [DirectSum.component.of, ↓reduceDIte]
    · intro i _ hij; rw [DirectSum.component.of, dite_eq_right_iff]; exact fun h ↦ absurd h hij
    · exact fun hjmem ↦ absurd (Finset.mem_range.mpr hj) hjmem
  · rw [hN j (Nat.le_of_not_lt hj), Finset.sum_eq_zero]
    intro i hi; rw [DirectSum.component.of, dite_eq_right_iff]
    rintro rfl; exact absurd (Finset.mem_range.mp hi) hj

/-- **Steps 2 and 3 of the maximal clean-pair theorem**: over a flat coalgebra `C` with
`[HasAlphaStar R C M]`, if `M` is a continuous right `C`-comodule and `p : CleanPair f` is maximal
with `p.subcomodule` a direct summand of `M`, then `p.subcomodule = ⊤`. -/
theorem eq_top_of_isMax_of_isSummand [HasAlphaStar R C M]
    [hCont : Comodule.IsContinuousComodule R C M]
    {f : Comodule.End R C M} {p : CleanPair f} (hp : IsMax p) (hW_sum : p.subcomodule.IsSummand) :
    p.subcomodule = ⊤ := by
  set W := p.subcomodule
  obtain ⟨X, hWX⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp hW_sum
  have hXW : Disjoint X W := hWX.disjoint.symm
  have hfX_zero : ∀ x ∈ X, f x ∈ W → x = 0 := fun _ hx hfx ↦
    p.eq_zero_of_isMax_of_disjoint_of_apply_mem hp hXW hx hfx
  let gXf : Comodule.Hom R C X (X.map f) := (f.comp X.subtype).codRestrict (X.map f) fun x ↦ by
    rw [Comodule.Hom.comp_apply, X.subtype_apply]; exact Subcomodule.mem_map_of_mem f x.2
  have hbijXf : Function.Bijective gXf :=
    ⟨fun x₁ x₂ h12 ↦ Subtype.ext <| sub_eq_zero.mp <| hfX_zero (x₁.1 - x₂.1) (sub_mem x₁.2 x₂.2)
        (by
          have hval : f x₁.1 = f x₂.1 := by
            simpa only [gXf, Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
              X.subtype_apply] using congrArg Subtype.val h12
          rw [map_sub, hval, sub_self]; exact zero_mem W),
      fun y ↦ let ⟨x, hx, hxy⟩ := Subcomodule.mem_map.mp y.2
        ⟨⟨x, hx⟩, Subtype.ext <| by
          simpa only [gXf, Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
            X.subtype_apply] using hxy⟩⟩
  let eXf : Comodule.Equiv R C X (X.map f) := Comodule.Equiv.ofBijective gXf hbijXf
  have hDisjWXf : Disjoint W (X.map f) := disjoint_iff.mpr <| eq_bot_iff.mpr fun m hm ↦ by
    obtain ⟨hmW, hmXf⟩ := Subcomodule.mem_inf.mp hm
    obtain ⟨x, hxX, rfl⟩ := Subcomodule.mem_map.mp hmXf
    exact Subcomodule.mem_bot.mpr (by rw [hfX_zero x hxX hmW, map_zero])
  have hf_range : f.range ≤ W ⊔ X.map f := fun y hy ↦ by
    obtain ⟨m, rfl⟩ := Comodule.Hom.mem_range.mp hy
    obtain ⟨w, hw, x, hx, rfl⟩ :=
      Subcomodule.mem_sup.mp (hWX.codisjoint.eq_top ▸ Subcomodule.mem_top m)
    rw [map_add]
    exact add_mem (Subcomodule.le_def.mp le_sup_left (isInvariant_iff.mp p.isInvariant w hw))
      (Subcomodule.le_def.mp le_sup_right (Subcomodule.mem_map_of_mem f hx))
  by_cases hSupTop : W ⊔ X.map f = ⊤
  · have hWXf : IsCompl W (X.map f) := ⟨hDisjWXf, codisjoint_iff.mpr hSupTop⟩
    let φ₁ : Comodule.Equiv R C M (W × X) := Subcomodule.equivProdOfIsCompl hWX
    let φ₂ : Comodule.Equiv R C M (W × X.map f) := Subcomodule.equivProdOfIsCompl hWXf
    let eProd : Comodule.End R C (W × X) :=
      Comodule.prodLift (p.idem.comp Comodule.prodFst)
        ((0 : Comodule.End R C X).comp Comodule.prodSnd)
    have heProd : IsIdempotentElem eProd :=
      Comodule.Hom.ext fun z ↦ Prod.ext (Comodule.Hom.ext_iff.mp p.isIdempotent.eq z.1) rfl
    let e' : Comodule.End R C M := endRingEquiv φ₁.symm eProd
    have he' : IsIdempotentElem e' := heProd.map (endRingEquiv φ₁.symm)
    have he'_symm (w : W) (x : X) : e' (φ₁.symm (w, x)) = (p.idem w : M) := by
      dsimp only [e', eProd]
      rw [endRingEquiv_apply, Comodule.Equiv.symm_symm, φ₁.apply_symm_apply,
        Comodule.prodLift_apply, Comodule.Hom.comp_apply, Comodule.Hom.comp_apply,
        Comodule.prodFst_apply, Comodule.prodSnd_apply, Comodule.Hom.zero_apply,
        Subcomodule.equivProdOfIsCompl_symm_apply, ZeroMemClass.coe_zero, add_zero]
    set uW : Comodule.End R C W := restrict f p.isInvariant - p.idem
    have hbijW : Function.Bijective uW := Comodule.End.isUnit_iff_bijective.mp p.isUnit_sub
    have hfe'_symm (w : W) (x : X) : (f - e') (φ₁.symm (w, x)) = φ₂.symm (uW w, eXf x) := by
      rw [Comodule.End.sub_apply, he'_symm, Subcomodule.equivProdOfIsCompl_symm_apply, map_add,
        Subcomodule.equivProdOfIsCompl_symm_apply]
      have huW : (uW w : M) = f w.1 - (p.idem w : M) := by
        rw [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply]
      have heXf : (eXf x : M) = f x.1 := by
        dsimp only [eXf, gXf]
        rw [Comodule.Equiv.ofBijective_apply, Comodule.Hom.codRestrict_apply,
          Comodule.Hom.comp_apply, X.subtype_apply]
      rw [huW, heXf]; abel
    have hu' : IsUnit (f - e') := Comodule.End.isUnit_iff_bijective.mpr ⟨fun m₁ m₂ hm ↦ by
        have h1 : (f - e') (φ₁.symm (φ₁ m₁)) = (f - e') (φ₁.symm (φ₁ m₂)) := by
          simpa only [φ₁.symm_apply_apply] using hm
        rw [hfe'_symm (φ₁ m₁).1 (φ₁ m₁).2, hfe'_symm (φ₁ m₂).1 (φ₁ m₂).2] at h1
        have hpair := EquivLike.injective φ₂.symm h1
        exact EquivLike.injective φ₁ (Prod.ext (hbijW.1 (congrArg Prod.fst hpair))
          (EquivLike.injective eXf (congrArg Prod.snd hpair))),
      fun y ↦ by
        obtain ⟨w, hw⟩ := hbijW.2 (φ₂ y).1
        exact ⟨φ₁.symm (w, eXf.symm (φ₂ y).2), by
          rw [hfe'_symm, hw, eXf.apply_symm_apply, Prod.mk.eta, φ₂.symm_apply_apply]⟩⟩
    have heTop : IsIdempotentElem (restrict e' (isInvariant_top e')) :=
      Comodule.Hom.ext fun z ↦ Subtype.ext <| by
        rw [Comodule.End.mul_apply, coe_restrict_apply, coe_restrict_apply]
        exact Comodule.Hom.ext_iff.mp he'.eq z.1
    have huTop :
        IsUnit (restrict f (isInvariant_top f) - restrict e' (isInvariant_top e')) := by
      have hb := Comodule.End.isUnit_iff_bijective.mp hu'
      refine Comodule.End.isUnit_iff_bijective.mpr ⟨fun z₁ z₂ hz ↦ Subtype.ext (hb.1 ?_),
        fun y ↦ ⟨⟨(hb.2 y.1).choose, Subcomodule.mem_top _⟩, Subtype.ext ?_⟩⟩
      · have h := congrArg Subtype.val hz
        simpa only [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply] using h
      · rw [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply,
          coe_restrict_apply, ← Comodule.End.sub_apply]
        exact (hb.2 y.1).choose_spec
    let q : CleanPair f := ⟨⊤, restrict e' (isInvariant_top e'), isInvariant_top f, heTop, huTop⟩
    have hpq : p ≤ q := ⟨le_top, fun w ↦ by
      change (restrict e' (isInvariant_top e') ⟨w.1, Subcomodule.mem_top w.1⟩ : M) = (p.idem w : M)
      rw [coe_restrict_apply]
      have hw_eq : w.1 = φ₁.symm (w, 0) := by
        rw [Subcomodule.equivProdOfIsCompl_symm_apply, ZeroMemClass.coe_zero, add_zero]
      rw [hw_eq, he'_symm]⟩
    exact top_unique (subcomodule_mono (hp hpq))
  · exfalso
    have hX_sum : X.IsSummand := Subcomodule.isSummand_iff_exists_isCompl.mpr ⟨W, hWX.symm⟩
    have hWXf_sum : (W ⊔ X.map f).IsSummand := hCont.toIsQuasiContinuousComodule.hasCM3 W (X.map f)
      hW_sum (hCont.hasCM2 (X.map f) X hX_sum ⟨eXf.symm⟩) hDisjWXf
    obtain ⟨V, hComplV⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp hWXf_sum
    obtain ⟨v, hvV, hv0⟩ := Subcomodule.ne_bot_iff.mp fun hV0 : V = ⊥ ↦ hSupTop <| by
      simpa only [hV0, sup_bot_eq] using hComplV.codisjoint.eq_top
    set V₀ : Subcomodule R C M := orbitSubcomodule R C v
    have hDisjV₀ : Disjoint V₀ (W ⊔ X.map f) :=
      hComplV.symm.disjoint.mono_left (orbitSubcomodule_le_iff.mpr hvV)
    have hDisj_V₀Xf_W : Disjoint (V₀ ⊔ X.map f) W :=
      disjoint_iff.mpr <| eq_bot_iff.mpr fun m hm ↦ by
        obtain ⟨hm₁, hmW⟩ := Subcomodule.mem_inf.mp hm
        obtain ⟨u, huV₀, y, hyXf, rfl⟩ := Subcomodule.mem_sup.mp hm₁
        have hu_mem : u ∈ W ⊔ X.map f := (add_sub_cancel_right u y) ▸
          sub_mem (Subcomodule.le_def.mp le_sup_left hmW) (Subcomodule.le_def.mp le_sup_right hyXf)
        have hu0 : u = 0 := Subcomodule.mem_bot.mp
          (disjoint_iff.mp hDisjV₀ ▸ Subcomodule.mem_inf.mpr ⟨huV₀, hu_mem⟩)
        rw [hu0, zero_add] at hmW ⊢
        exact disjoint_iff.mp hDisjWXf ▸ Subcomodule.mem_inf.mpr ⟨hmW, hyXf⟩
    have hpow_mem (k : ℕ) {u : M} (hu : u ∈ V₀) : (f ^ k) u ∈ W ⊔ (V₀ ⊔ X.map f) := by
      cases k with
      | zero =>
        rw [pow_zero, Comodule.End.one_apply]
        exact Subcomodule.le_def.mp le_sup_right (Subcomodule.le_def.mp le_sup_left hu)
      | succ k =>
        rw [pow_succ', Comodule.End.mul_apply]
        obtain ⟨w', hw', y', hy', hsum⟩ :=
          Subcomodule.mem_sup.mp (hf_range (Comodule.Hom.mem_range_self f ((f ^ k) u)))
        exact hsum ▸ add_mem (Subcomodule.le_def.mp le_sup_left hw')
          (Subcomodule.le_def.mp le_sup_right (Subcomodule.le_def.mp le_sup_right hy'))
    have hClaim1 : ∀ (n : ℕ) {w : M} (_ : w ∈ W) (z : ℕ → M) (_ : ∀ i, z i ∈ V₀),
        w + ∑ i ∈ Finset.range n, (f ^ i) (z i) = 0 → w = 0 ∧ ∀ i < n, z i = 0 := by
      intro n; induction n with
      | zero =>
        intro w _ _ _ hsum; rw [Finset.range_zero, Finset.sum_empty, add_zero] at hsum
        exact ⟨hsum, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ n ih =>
        intro w hw z hz hsum; rw [Finset.sum_range_succ'] at hsum
        set m := ∑ i ∈ Finset.range n, (f ^ i) (z (i + 1))
        have hfm_eq : ∑ i ∈ Finset.range n, (f ^ (i + 1)) (z (i + 1)) = f m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', Comodule.End.mul_apply]
        rw [hfm_eq, pow_zero, Comodule.End.one_apply, ← add_assoc] at hsum
        have hz0_WXf : z 0 ∈ W ⊔ X.map f := (eq_neg_of_add_eq_zero_right hsum) ▸
          neg_mem (add_mem (Subcomodule.le_def.mp le_sup_left hw)
            (hf_range (Comodule.Hom.mem_range_self f m)))
        have hz0 : z 0 = 0 := Subcomodule.mem_bot.mp
          (disjoint_iff.mp hDisjV₀ ▸ Subcomodule.mem_inf.mpr ⟨hz 0, hz0_WXf⟩)
        rw [hz0, add_zero] at hsum
        have hfm_W : f m ∈ W := (eq_neg_of_add_eq_zero_right hsum) ▸ neg_mem hw
        have hmW : m ∈ W := p.mem_of_isMax_of_disjoint_of_apply_mem hp hDisj_V₀Xf_W
          (sum_mem fun i _ ↦ hpow_mem i (hz (i + 1))) hfm_W
        obtain ⟨hneg_m, hz_succ⟩ := ih (neg_mem hmW) (fun i ↦ z (i + 1)) (fun i ↦ hz (i + 1))
          (neg_add_cancel m)
        rw [neg_eq_zero.mp hneg_m, map_zero, add_zero] at hsum
        exact ⟨hsum, fun j hj ↦ by cases j with
          | zero => exact hz0
          | succ i => exact hz_succ i (Nat.lt_of_succ_lt_succ hj)⟩
    let ψ : Comodule.Hom R C (⨁ _ : ℕ, V₀) M :=
      DirectSum.toComodHom fun i ↦ (f ^ i).comp V₀.subtype
    set L : Subcomodule R C M := ψ.range
    have hDirect : ∀ {w : M} (_ : w ∈ W) (x : ⨁ _ : ℕ, V₀), w + ψ x = 0 → w = 0 ∧ x = 0 := by
      intro w hw x hwx; obtain ⟨N, hxN⟩ := directSum_exists_range_sum x
      let c : ℕ → V₀ := fun i ↦ DirectSum.component R ℕ (fun _ : ℕ ↦ V₀) i x
      have hψx : ψ x = ∑ i ∈ Finset.range N, (f ^ i) (c i).1 := by
        conv_lhs => rw [hxN]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [ψ, DirectSum.toComodHom_lof, Comodule.Hom.comp_apply, V₀.subtype_apply, c]
      rw [hψx] at hwx
      obtain ⟨hw0, hc0⟩ := hClaim1 N hw (fun i ↦ (c i).1) (fun i ↦ (c i).2) hwx
      refine ⟨hw0, ?_⟩
      rw [hxN]; exact Finset.sum_eq_zero fun i hi ↦ by
        have hci : c i = 0 := Subtype.ext (hc0 i (Finset.mem_range.mp hi))
        change DirectSum.lof R ℕ (fun _ : ℕ ↦ V₀) i (c i) = 0; rw [hci, map_zero]
    have hψ_inj : Function.Injective ψ := fun x₁ x₂ h12 ↦ sub_eq_zero.mp <|
      (hDirect (zero_mem W) (x₁ - x₂) (by rw [zero_add, map_sub, h12, sub_self])).2
    have hDisjWL : Disjoint W L := disjoint_iff.mpr <| eq_bot_iff.mpr fun m hm ↦ by
      obtain ⟨hmW, hmL⟩ := Subcomodule.mem_inf.mp hm
      obtain ⟨x, rfl⟩ := Comodule.Hom.mem_range.mp hmL
      exact Subcomodule.mem_bot.mpr <| neg_eq_zero.mp
        (hDirect (neg_mem hmW) x (neg_add_cancel (ψ x))).1
    have hfψ : f.comp ψ = ψ.comp (DirectSum.comodShift R C V₀) :=
      DirectSum.comoduleHom_ext fun i a ↦ by
        simp only [ψ, Comodule.Hom.comp_apply, DirectSum.toComodHom_lof, DirectSum.comodShift_lof,
          V₀.subtype_apply, pow_succ', Comodule.End.mul_apply]
    have hInvL : IsInvariant f L := isInvariant_iff.mpr fun m hm ↦ by
      obtain ⟨x, rfl⟩ := Comodule.Hom.mem_range.mp hm
      rw [show f (ψ x) = ψ (DirectSum.comodShift R C V₀ x) from Comodule.Hom.ext_iff.mp hfψ x]
      exact Comodule.Hom.mem_range_self ψ _
    have hbijL : Function.Bijective (ψ.codRestrict L (Comodule.Hom.mem_range_self ψ)) :=
      ⟨fun x₁ x₂ h12 ↦ hψ_inj <| by
          simpa only [Comodule.Hom.codRestrict_apply] using congrArg Subtype.val h12,
        fun y ↦ let ⟨x, hx⟩ := Comodule.Hom.mem_range.mp y.2
          ⟨x, Subtype.ext (by rw [Comodule.Hom.codRestrict_apply]; exact hx)⟩⟩
    let φL : Comodule.Equiv R C (⨁ _ : ℕ, V₀) L := Comodule.Equiv.ofBijective _ hbijL
    have hConjShift : endRingEquiv φL (DirectSum.comodShift R C V₀) = restrict f hInvL := by
      ext y; rw [endRingEquiv_apply, coe_restrict_apply]
      dsimp only [φL]
      rw [Comodule.Equiv.ofBijective_apply, Comodule.Hom.codRestrict_apply,
        ← Comodule.Hom.comp_apply ψ, ← hfψ, Comodule.Hom.comp_apply]
      exact congrArg f (by
        simpa only [φL, Comodule.Equiv.ofBijective_apply, Comodule.Hom.codRestrict_apply] using
          congrArg Subtype.val (φL.apply_symm_apply y))
    have hCleanRestr : Ring.IsCleanElem (restrict f hInvL) := by
      obtain ⟨e, u, he, hu, hshift⟩ := Ring.isCleanElem_iff.mp
        (DirectSum.isCleanElem_comodShift (R := R) (C := C) (M := V₀))
      exact Ring.isCleanElem_iff.mpr
        ⟨endRingEquiv φL e, endRingEquiv φL u, he.map _, hu.map _,
          by rw [← hConjShift, hshift, map_add]⟩
    obtain ⟨eL, heL, huL⟩ := isCleanElem_iff_exists_isUnit_sub.mp hCleanRestr
    have hLW : L ≤ W := le_sup_right.trans
      (supOfDisjoint_subcomodule p hDisjWL hInvL heL huL ▸
        subcomodule_mono (hp (p.le_supOfDisjoint hDisjWL hInvL heL huL)))
    have hvL : v ∈ L := Comodule.Hom.mem_range.mpr
      ⟨DirectSum.lof R ℕ (fun _ : ℕ ↦ V₀) 0 ⟨v, self_mem_orbitSubcomodule v⟩, by
        simp only [ψ, DirectSum.toComodHom_lof, Comodule.Hom.comp_apply, V₀.subtype_apply,
          pow_zero, Comodule.End.one_apply]⟩
    exact hv0 (Subcomodule.mem_bot.mp
      (disjoint_iff.mp hDisjWL ▸ Subcomodule.mem_inf.mpr ⟨hLW hvL, hvL⟩))

end StepsTwoAndThree

/-- **Characterization of maximal clean pairs**: over a flat `R`-coalgebra `C` under
`[HasAlphaStar R C M]`, if `M` is either completely reducible or continuous and left
`C*`-nonsingular, then `(W, e) ∈ ξ_f` is maximal in `CleanPair f` if and only if `W = ⊤`. -/
theorem isMax_iff_subcomodule_eq_top [HasAlphaStar R C M]
    (hM : Comodule.IsCompletelyReducible R C M ∨
      (Comodule.IsContinuousComodule R C M ∧ IsConvNonsingular R C M))
    {f : Comodule.End R C M} {p : CleanPair f} :
    IsMax p ↔ p.subcomodule = ⊤ := by
  refine ⟨fun hp ↦ ?_, isMax_of_subcomodule_eq_top⟩
  have hW_sum : p.subcomodule.IsSummand := p.isSummand_subcomodule_of_isMax hM hp
  let _ : Comodule.IsContinuousComodule R C M :=
    hM.elim (fun h ↦ h.isContinuousComodule) (fun h ↦ h.1)
  exact p.eq_top_of_isMax_of_isSummand hp hW_sum

/-- **Global clean extension from any clean pair**: over a flat `R`-coalgebra `C` under
`[HasAlphaStar R C M]`, if `M` is either completely reducible or continuous and left
`C*`-nonsingular, then every `p₀ : CleanPair f` extends to a clean decomposition `f = e + u` in
`Comodule.End R C M` with `e` restricting to `p₀.idem` on `p₀.subcomodule`. -/
theorem exists_clean_extension [HasAlphaStar R C M]
    (hM : Comodule.IsCompletelyReducible R C M ∨
      (Comodule.IsContinuousComodule R C M ∧ IsConvNonsingular R C M))
    {f : Comodule.End R C M} (p₀ : CleanPair f) :
    ∃ e u : Comodule.End R C M, IsIdempotentElem e ∧ IsUnit u ∧ f = e + u ∧
      ∀ w : p₀.subcomodule, e w.1 = (p₀.idem w).1 := by
  obtain ⟨p, hp₀p, hp_max⟩ := p₀.exists_le_isMax
  have htop : p.subcomodule = ⊤ := (p.isMax_iff_subcomodule_eq_top hM).mp hp_max
  obtain ⟨e, he, hu, he_apply⟩ := p.exists_isIdempotentElem_isUnit_sub_of_subcomodule_eq_top htop
  exact ⟨e, f - e, he, hu, (add_sub_cancel e f).symm,
    fun w ↦ (he_apply ⟨w.1, hp₀p.1 w.2⟩).trans (hp₀p.2 w)⟩

end MaxAndSteps
end CleanPair

/-! ### 2. Prescribed Clean Decompositions and Main Cleanness Theorems (Theorem 1(C)) -/

section MainCleanComoduleTheorems
attribute [local instance] Comodule.Prod

variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

private theorem supEquivProdOfDisjoint_apply_left {A B : Subcomodule R C M} (hDisj : Disjoint A B)
    (a : A) : Subcomodule.supEquivProdOfDisjoint hDisj
      ⟨a.1, Subcomodule.le_def.mp le_sup_left a.2⟩ = (a, 0) := by
  apply EquivLike.injective (Subcomodule.supEquivProdOfDisjoint hDisj).symm
  rw [(Subcomodule.supEquivProdOfDisjoint hDisj).symm_apply_apply]; apply Subtype.ext
  rw [Subcomodule.supEquivProdOfDisjoint_symm_apply, ZeroMemClass.coe_zero, add_zero]

private theorem supEquivProdOfDisjoint_apply_right {A B : Subcomodule R C M} (hDisj : Disjoint A B)
    (b : B) : Subcomodule.supEquivProdOfDisjoint hDisj
      ⟨b.1, Subcomodule.le_def.mp le_sup_right b.2⟩ = (0, b) := by
  apply EquivLike.injective (Subcomodule.supEquivProdOfDisjoint hDisj).symm
  rw [(Subcomodule.supEquivProdOfDisjoint hDisj).symm_apply_apply]; apply Subtype.ext
  rw [Subcomodule.supEquivProdOfDisjoint_symm_apply, ZeroMemClass.coe_zero, zero_add]

private noncomputable def cleanPairZeroId {f : Comodule.End R C M} {W₁ W₂ : Subcomodule R C M}
    (hDisj : Disjoint W₁ W₂) (hInv₁ : IsInvariant f W₁) (hu₁ : IsUnit (restrict f hInv₁))
    (hInv₂ : IsInvariant (1 - f) W₂) (hu₂ : IsUnit (restrict (1 - f) hInv₂)) :
    CleanPair f :=
  let φ := Subcomodule.supEquivProdOfDisjoint hDisj
  let eProd : Comodule.End R C (W₁ × W₂) :=
    Comodule.prodLift ((0 : Comodule.End R C W₁).comp Comodule.prodFst)
      ((1 : Comodule.End R C W₂).comp Comodule.prodSnd)
  { subcomodule := W₁ ⊔ W₂
    idem := endRingEquiv φ.symm eProd
    isInvariant := hInv₁.sup (isInvariant_one_sub_iff.mp hInv₂)
    isIdempotent := by
      have heProd : IsIdempotentElem eProd :=
        Comodule.Hom.ext fun z ↦ Prod.ext rfl (by
          rw [Comodule.End.mul_apply]
          dsimp only [eProd]
          rw [Comodule.prodLift_apply]
          dsimp only
          rw [Comodule.Hom.comp_apply, Comodule.prodSnd_apply, Comodule.End.one_apply])
      exact heProd.map (endRingEquiv φ.symm)
    isUnit_sub := by
      have hInv₂' : IsInvariant f W₂ := isInvariant_one_sub_iff.mp hInv₂
      have hsub₂ :
          restrict f hInv₂' - (1 : Comodule.End R C W₂) = -(restrict (1 - f) hInv₂) := by
        ext w
        rw [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply,
          Comodule.End.one_apply, Comodule.End.neg_apply, NegMemClass.coe_neg, coe_restrict_apply,
          Comodule.End.sub_apply, Comodule.End.one_apply, neg_sub]
      have hu₁' : IsUnit (restrict f hInv₁ - (0 : Comodule.End R C W₁)) := by
        simpa only [sub_zero] using hu₁
      have hu₂' : IsUnit (restrict f hInv₂' - (1 : Comodule.End R C W₂)) := hsub₂ ▸ hu₂.neg
      have hb₁ := Comodule.End.isUnit_iff_bijective.mp hu₁'
      have hb₂ := Comodule.End.isUnit_iff_bijective.mp hu₂'
      have huProd : IsUnit (Comodule.prodLift
          ((restrict f hInv₁ - 0).comp Comodule.prodFst)
          ((restrict f hInv₂' - 1).comp Comodule.prodSnd)) :=
        Comodule.End.isUnit_iff_bijective.mpr
          ⟨fun x y hxy ↦ Prod.ext (hb₁.1 (congrArg Prod.fst hxy)) (hb₂.1 (congrArg Prod.snd hxy)),
            fun z ↦ let ⟨a, ha⟩ := hb₁.2 z.1; let ⟨b, hb⟩ := hb₂.2 z.2
              ⟨(a, b), Prod.ext ha hb⟩⟩
      have hRestr : restrict f (hInv₁.sup hInv₂') = endRingEquiv φ.symm
          (Comodule.prodLift ((restrict f hInv₁).comp Comodule.prodFst)
            ((restrict f hInv₂').comp Comodule.prodSnd)) := by
        ext z
        rw [coe_restrict_apply, endRingEquiv_apply, Comodule.Equiv.symm_symm,
          Subcomodule.supEquivProdOfDisjoint_symm_apply, Comodule.prodLift_apply,
          Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, Comodule.prodFst_apply,
          Comodule.prodSnd_apply, coe_restrict_apply, coe_restrict_apply, ← map_add,
          Subcomodule.supEquivProdOfDisjoint_fst_add_snd]
      have hDiff : Comodule.prodLift ((restrict f hInv₁).comp Comodule.prodFst)
            ((restrict f hInv₂').comp Comodule.prodSnd) - eProd =
          Comodule.prodLift ((restrict f hInv₁ - 0).comp Comodule.prodFst)
            ((restrict f hInv₂' - 1).comp Comodule.prodSnd) :=
        Comodule.Hom.ext fun _ ↦ Prod.ext rfl rfl
      rw [hRestr, ← map_sub, hDiff]
      exact huProd.map (endRingEquiv φ.symm) }

private theorem cleanPairZeroId_apply_left {f : Comodule.End R C M} {W₁ W₂ : Subcomodule R C M}
    (hDisj : Disjoint W₁ W₂) (hInv₁ : IsInvariant f W₁) (hu₁ : IsUnit (restrict f hInv₁))
    (hInv₂ : IsInvariant (1 - f) W₂) (hu₂ : IsUnit (restrict (1 - f) hInv₂)) (w₁ : W₁) :
    ((cleanPairZeroId hDisj hInv₁ hu₁ hInv₂ hu₂).idem
      ⟨w₁.1, Subcomodule.le_def.mp le_sup_left w₁.2⟩ : M) = 0 := by
  let φ := Subcomodule.supEquivProdOfDisjoint hDisj
  change (endRingEquiv φ.symm
    (Comodule.prodLift ((0 : Comodule.End R C W₁).comp Comodule.prodFst)
      ((1 : Comodule.End R C W₂).comp Comodule.prodSnd))
    ⟨w₁.1, Subcomodule.le_def.mp le_sup_left w₁.2⟩ : M) = 0
  rw [endRingEquiv_apply, Comodule.Equiv.symm_symm,
    supEquivProdOfDisjoint_apply_left hDisj w₁, Comodule.prodLift_apply,
    Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, Comodule.prodFst_apply,
    Comodule.prodSnd_apply, Comodule.Hom.zero_apply, Comodule.End.one_apply,
    Subcomodule.supEquivProdOfDisjoint_symm_apply, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
    add_zero]

private theorem cleanPairZeroId_apply_right {f : Comodule.End R C M} {W₁ W₂ : Subcomodule R C M}
    (hDisj : Disjoint W₁ W₂) (hInv₁ : IsInvariant f W₁) (hu₁ : IsUnit (restrict f hInv₁))
    (hInv₂ : IsInvariant (1 - f) W₂) (hu₂ : IsUnit (restrict (1 - f) hInv₂)) (w₂ : W₂) :
    ((cleanPairZeroId hDisj hInv₁ hu₁ hInv₂ hu₂).idem
      ⟨w₂.1, Subcomodule.le_def.mp le_sup_right w₂.2⟩ : M) = w₂.1 := by
  let φ := Subcomodule.supEquivProdOfDisjoint hDisj
  change (endRingEquiv φ.symm
    (Comodule.prodLift ((0 : Comodule.End R C W₁).comp Comodule.prodFst)
      ((1 : Comodule.End R C W₂).comp Comodule.prodSnd))
    ⟨w₂.1, Subcomodule.le_def.mp le_sup_right w₂.2⟩ : M) = w₂.1
  rw [endRingEquiv_apply, Comodule.Equiv.symm_symm,
    supEquivProdOfDisjoint_apply_right hDisj w₂, Comodule.prodLift_apply,
    Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, Comodule.prodFst_apply,
    Comodule.prodSnd_apply, Comodule.Hom.zero_apply, Comodule.End.one_apply,
    Subcomodule.supEquivProdOfDisjoint_symm_apply, ZeroMemClass.coe_zero, zero_add]

/-- **Prescribed clean decomposition along disjoint `f`-unit and `(1 - f)`-unit subcomodules**:
over a flat `R`-coalgebra `C` under `[HasAlphaStar R C M]`, if `M` is completely reducible or
continuous and left `C*`-nonsingular, and `W₁, W₂` are disjoint subcomodules on which `f` and
`1 - f` respectively restrict to units, then `f = u + e` for a unit `u` and an idempotent `e` in
`Comodule.End R C M` such that `e = 0` on `W₁`, `e = id` on `W₂`, `u = f` on `W₁`, and
`u = -(1 - f)` on `W₂`. -/
theorem exists_clean_decomposition_zero_on_id_on [HasAlphaStar R C M]
    (hM : Comodule.IsCompletelyReducible R C M ∨
      (Comodule.IsContinuousComodule R C M ∧ IsConvNonsingular R C M))
    (f : Comodule.End R C M) {W₁ W₂ : Subcomodule R C M} (hDisj : Disjoint W₁ W₂)
    (hInv₁ : IsInvariant f W₁) (hu₁ : IsUnit (restrict f hInv₁))
    (hInv₂ : IsInvariant (1 - f) W₂) (hu₂ : IsUnit (restrict (1 - f) hInv₂)) :
    ∃ u e : Comodule.End R C M, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e ∧
      (∀ w₁ ∈ W₁, e w₁ = 0) ∧ (∀ w₂ ∈ W₂, e w₂ = w₂) ∧
      (∀ w₁ ∈ W₁, u w₁ = f w₁) ∧ (∀ w₂ ∈ W₂, u w₂ = -(1 - f) w₂) := by
  let p₀ : CleanPair f := cleanPairZeroId hDisj hInv₁ hu₁ hInv₂ hu₂
  obtain ⟨e, u, he, hu, hfeu, he_ext⟩ := p₀.exists_clean_extension hM
  have he_w₁ : ∀ w₁ ∈ W₁, e w₁ = 0 := fun w₁ hw₁ ↦
    (he_ext ⟨w₁, Subcomodule.le_def.mp le_sup_left hw₁⟩).trans
      (cleanPairZeroId_apply_left hDisj hInv₁ hu₁ hInv₂ hu₂ ⟨w₁, hw₁⟩)
  have he_w₂ : ∀ w₂ ∈ W₂, e w₂ = w₂ := fun w₂ hw₂ ↦
    (he_ext ⟨w₂, Subcomodule.le_def.mp le_sup_right hw₂⟩).trans
      (cleanPairZeroId_apply_right hDisj hInv₁ hu₁ hInv₂ hu₂ ⟨w₂, hw₂⟩)
  have hu_eq : u = f - e := eq_sub_of_add_eq' hfeu.symm
  refine ⟨u, e, hu, he, hfeu.trans (add_comm e u), he_w₁, he_w₂, fun w₁ hw₁ ↦ ?_, fun w₂ hw₂ ↦ ?_⟩
  · rw [hu_eq, Comodule.End.sub_apply, he_w₁ w₁ hw₁, sub_zero]
  · rw [hu_eq, Comodule.End.sub_apply, he_w₂ w₂ hw₂, Comodule.End.sub_apply,
      Comodule.End.one_apply, neg_sub]

/-- **Automorphism formulation of prescribed clean decomposition (`Comodule.Equiv` form)**:
over a flat `R`-coalgebra `C` under `[HasAlphaStar R C M]`, if `M` is completely reducible or
continuous and left `C*`-nonsingular, and `W₁, W₂` are disjoint subcomodules on which `f` and
`1 - f` restrict to right `C`-comodule automorphisms `e₁ : Comodule.Equiv R C W₁ W₁` and
`e₂ : Comodule.Equiv R C W₂ W₂`, then `f = u + e` for a unit `u` and an idempotent `e` in
`Comodule.End R C M` such that `e = 0` on `W₁`, `e = id` on `W₂`, `u = f` on `W₁`, and
`u = -(1 - f)` on `W₂`. -/
theorem exists_clean_decomposition_zero_on_id_on_of_equiv [HasAlphaStar R C M]
    (hM : Comodule.IsCompletelyReducible R C M ∨
      (Comodule.IsContinuousComodule R C M ∧ IsConvNonsingular R C M))
    (f : Comodule.End R C M) {W₁ W₂ : Subcomodule R C M} (hDisj : Disjoint W₁ W₂)
    (e₁ : Comodule.Equiv R C W₁ W₁) (he₁ : ∀ w₁ : W₁, (e₁ w₁ : M) = f w₁.1)
    (e₂ : Comodule.Equiv R C W₂ W₂) (he₂ : ∀ w₂ : W₂, (e₂ w₂ : M) = (1 - f) w₂.1) :
    ∃ u e : Comodule.End R C M, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e ∧
      (∀ w₁ ∈ W₁, e w₁ = 0) ∧ (∀ w₂ ∈ W₂, e w₂ = w₂) ∧
      (∀ w₁ ∈ W₁, u w₁ = f w₁) ∧ (∀ w₂ ∈ W₂, u w₂ = -(1 - f) w₂) := by
  have hInv₁ : IsInvariant f W₁ := isInvariant_iff.mpr fun w₁ hw₁ ↦
    he₁ ⟨w₁, hw₁⟩ ▸ (e₁ ⟨w₁, hw₁⟩).2
  have hInv₂ : IsInvariant (1 - f) W₂ := isInvariant_iff.mpr fun w₂ hw₂ ↦
    he₂ ⟨w₂, hw₂⟩ ▸ (e₂ ⟨w₂, hw₂⟩).2
  have hu₁ : IsUnit (restrict f hInv₁) := by
    have hEq : restrict f hInv₁ = e₁.toHom := Comodule.Hom.ext fun w₁ ↦ Subtype.ext <| by
      rw [coe_restrict_apply, Comodule.Equiv.toHom_apply, he₁ w₁]
    rw [hEq]
    exact ⟨Comodule.Equiv.endUnitsEquiv.symm e₁, Comodule.Equiv.endUnitsEquiv_symm_val e₁⟩
  have hu₂ : IsUnit (restrict (1 - f) hInv₂) := by
    have hEq : restrict (1 - f) hInv₂ = e₂.toHom := Comodule.Hom.ext fun w₂ ↦ Subtype.ext <| by
      rw [coe_restrict_apply, Comodule.Equiv.toHom_apply, he₂ w₂]
    rw [hEq]
    exact ⟨Comodule.Equiv.endUnitsEquiv.symm e₂, Comodule.Equiv.endUnitsEquiv_symm_val e₂⟩
  exact exists_clean_decomposition_zero_on_id_on hM f hDisj hInv₁ hu₁ hInv₂ hu₂

/-- **Set-bijection formulation of prescribed clean decomposition (`Set.BijOn` form)**:
over a flat `R`-coalgebra `C` under `[HasAlphaStar R C M]`, if `M` is completely reducible or
continuous and left `C*`-nonsingular, and `W₁, W₂` are disjoint subcomodules on which `f` and
`1 - f` induce bijections `Set.BijOn f W₁ W₁` and `Set.BijOn (1 - f) W₂ W₂`, then
`f = u + e` for a unit `u` and an idempotent `e` in `Comodule.End R C M` such that `e = 0` on
`W₁`, `e = id` on `W₂`, `u = f` on `W₁`, and `u = -(1 - f)` on `W₂`. -/
theorem exists_clean_decomposition_zero_on_id_on_of_bijOn [HasAlphaStar R C M]
    (hM : Comodule.IsCompletelyReducible R C M ∨
      (Comodule.IsContinuousComodule R C M ∧ IsConvNonsingular R C M))
    (f : Comodule.End R C M) {W₁ W₂ : Subcomodule R C M} (hDisj : Disjoint W₁ W₂)
    (hBij₁ : Set.BijOn f W₁ W₁)
    (hBij₂ : Set.BijOn (1 - f : Comodule.End R C M) W₂ W₂) :
    ∃ u e : Comodule.End R C M, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e ∧
      (∀ w₁ ∈ W₁, e w₁ = 0) ∧ (∀ w₂ ∈ W₂, e w₂ = w₂) ∧
      (∀ w₁ ∈ W₁, u w₁ = f w₁) ∧ (∀ w₂ ∈ W₂, u w₂ = -(1 - f) w₂) := by
  have hInv₁ : IsInvariant f W₁ := isInvariant_iff.mpr fun w₁ hw₁ ↦ hBij₁.mapsTo hw₁
  have hInv₂ : IsInvariant (1 - f) W₂ := isInvariant_iff.mpr fun w₂ hw₂ ↦ hBij₂.mapsTo hw₂
  have hu₁ : IsUnit (restrict f hInv₁) := Comodule.End.isUnit_iff_bijective.mpr
    ⟨fun x y hxy ↦ Subtype.ext <| hBij₁.injOn x.2 y.2 <| by
        have h := congrArg Subtype.val hxy
        rwa [coe_restrict_apply, coe_restrict_apply] at h,
      fun y ↦ let ⟨x, hx, hxy⟩ := hBij₁.surjOn y.2
        ⟨⟨x, hx⟩, Subtype.ext (by rw [coe_restrict_apply]; exact hxy)⟩⟩
  have hu₂ : IsUnit (restrict (1 - f) hInv₂) := Comodule.End.isUnit_iff_bijective.mpr
    ⟨fun x y hxy ↦ Subtype.ext <| hBij₂.injOn x.2 y.2 <| by
        have h := congrArg Subtype.val hxy
        rwa [coe_restrict_apply, coe_restrict_apply] at h,
      fun y ↦ let ⟨x, hx, hxy⟩ := hBij₂.surjOn y.2
        ⟨⟨x, hx⟩, Subtype.ext (by rw [coe_restrict_apply]; exact hxy)⟩⟩
  exact exists_clean_decomposition_zero_on_id_on hM f hDisj hInv₁ hu₁ hInv₂ hu₂

/-- **Main clean comodule theorem**: over a flat `R`-coalgebra `C` under `[HasAlphaStar R C M]`,
every right `C`-comodule `M` that is either completely reducible or continuous and left
`C*`-nonsingular is a clean `C`-comodule (`IsCleanComodule R C M`). -/
theorem isCleanComodule_of_isCompletelyReducible_or_isContinuousComodule [HasAlphaStar R C M]
    (hM : Comodule.IsCompletelyReducible R C M ∨
      (Comodule.IsContinuousComodule R C M ∧ IsConvNonsingular R C M)) :
    IsCleanComodule R C M := by
  rw [isCleanComodule_iff, Ring.isCleanRing_iff]; intro f
  obtain ⟨e, u, he, hu, hfeu, -⟩ := (⊥ : CleanPair f).exists_clean_extension hM
  exact ⟨e, u, he, hu, hfeu⟩

/-- **Semisimple comodules are clean**: over a flat `R`-coalgebra `C` under
`[HasAlphaStar R C M]`, every completely reducible right `C`-comodule `M` is clean. -/
theorem isCleanComodule_of_isCompletelyReducible [HasAlphaStar R C M]
    (h : Comodule.IsCompletelyReducible R C M) : IsCleanComodule R C M :=
  isCleanComodule_of_isCompletelyReducible_or_isContinuousComodule (Or.inl h)

/-- **Left `C*`-nonsingular continuous comodules are clean**: over a flat `R`-coalgebra `C` under
`[HasAlphaStar R C M]`, every continuous left `C*`-nonsingular right `C`-comodule `M` is clean. -/
theorem isCleanComodule_of_isContinuousComodule [HasAlphaStar R C M]
    [hCont : Comodule.IsContinuousComodule R C M] [hNS : IsConvNonsingular R C M] :
    IsCleanComodule R C M :=
  isCleanComodule_of_isCompletelyReducible_or_isContinuousComodule (Or.inr ⟨hCont, hNS⟩)

end MainCleanComoduleTheorems

section FieldSpecializations
variable {k : Type u} {C : Type v} {M : Type w} [Field k] [AddCommGroup C] [Module k C]
  [Coalgebra k C] [AddCommGroup M] [Module k M] [Comodule k C M]

/-- Over a field `k`, every completely reducible right `C`-comodule is clean (flatness of `C` and
`HasAlphaStar k C M` hold automatically). -/
theorem isCleanComodule_of_isCompletelyReducible_of_field
    (h : Comodule.IsCompletelyReducible k C M) : IsCleanComodule k C M :=
  isCleanComodule_of_isCompletelyReducible h

/-- Over a field `k`, every continuous left `C*`-nonsingular right `C`-comodule is clean (flatness
of `C` and `HasAlphaStar k C M` hold automatically). -/
theorem isCleanComodule_of_isContinuousComodule_of_field
    [Comodule.IsContinuousComodule k C M] [IsConvNonsingular k C M] :
    IsCleanComodule k C M :=
  isCleanComodule_of_isContinuousComodule
end FieldSpecializations

end Papers.arxiv_2204_03220
