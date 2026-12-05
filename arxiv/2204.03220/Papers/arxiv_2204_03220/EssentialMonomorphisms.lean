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

public import Papers.arxiv_2204_03220.Defs

/-!
# Essential Monomorphisms, Invariant Subcomodules, and Lifting (`arXiv:2204.03220v1`)

First part of Section 4 (*Clean Continuous Comodules*, lines 419–526, together with the
`C*`-nonsingularity definitions from lines 614 and 650) of Nikken Prima Puspita, Indah Emilia
Wijayanti, and Budi Surodjo, *Continuous Comodules* (`arXiv:2204.03220v1`,
`Continuous_Comodules.tex`), formalized under standard Lean axioms
strictly inside `namespace Papers.arxiv_2204_03220`:

1. **Shift lemma (lines 423–482)**: cleanness and explicit parity clean decomposition of the
   unilateral forward shift `DirectSum.comodShift R C M` on `⨁ _ : ℕ, M`.
2. **`f`-invariant subcomodules and restrictions (lines 483–485)**: map/image characterizations,
   power and `1 - f` invariance, and restriction identities for `restrict`.
3. **Essential monomorphisms and co-Hopfian comodules (lines 486–493 & 680)**: unit-to-essential
   implications, co-Hopfian and essentially co-Hopfian unit characterizations, continuous comodules
   are essentially co-Hopfian, and `ℚ` vs. `ℤ` benchmarks.
4. **The `α*`-condition, cyclic orbits, and left `C*`-nonsingularity (lines 495–504 & 614/650)**:
   quotient `alphaMap` evaluation, convolution-action carrier identification, `orbitSubcomodule`
   API, and `IsConvNonsingular` benchmarks over domains, `ℤ`, and `ZMod 2`.
5. **Essential-monomorphism lifting (Proposition 2, lines 505–526)**: lifting
   idempotents with `restrict f hfW - e` essential mono on quasi-continuous comodules, plus the
   essentially co-Hopfian, cleanness, and continuous corollaries.

## Main declarations

* `Papers.arxiv_2204_03220.isCleanElem_comodShift`,
  `Papers.arxiv_2204_03220.exists_comodShift_parity_clean_decomposition`.
* `Papers.arxiv_2204_03220.isInvariant_iff_map_le`,
  `Papers.arxiv_2204_03220.isInvariant_iff_image_subset`,
  `Papers.arxiv_2204_03220.IsInvariant.pow`,
  `Papers.arxiv_2204_03220.isInvariant_one_sub_iff`,
  `Papers.arxiv_2204_03220.subtype_comp_restrict`,
  `Papers.arxiv_2204_03220.restrict_one_sub`.
* `Papers.arxiv_2204_03220.isEssentialMono_of_isUnit`,
  `Papers.arxiv_2204_03220.isUnit_iff_injective_of_isCoHopfian`,
  `Papers.arxiv_2204_03220.isUnit_iff_isEssentialMono_of_isEssentiallyCoHopfian`,
  `Papers.arxiv_2204_03220.instIsEssentiallyCoHopfianOfIsContinuousComodule`,
  `Papers.arxiv_2204_03220.isEssentiallyCoHopfian_of_isContinuousComodule`,
  `Papers.arxiv_2204_03220.isCoHopfian_rat`,
  `Papers.arxiv_2204_03220.not_isEssentiallyCoHopfian_int`.
* `Papers.arxiv_2204_03220.alphaMap_quotient_convOrbit_tmul_apply`,
  `Papers.arxiv_2204_03220.coe_convOrbit_eq_setOf_convolutionAction`,
  `Papers.arxiv_2204_03220.self_mem_orbitSubcomodule`,
  `Papers.arxiv_2204_03220.orbitSubcomodule_zero`,
  `Papers.arxiv_2204_03220.orbitSubcomodule_eq_bot_iff`,
  `Papers.arxiv_2204_03220.orbitSubcomodule_le_iff`,
  `Papers.arxiv_2204_03220.map_orbitSubcomodule`,
  `Papers.arxiv_2204_03220.isConvNonsingular_self_of_isTorsionFree`,
  `Papers.arxiv_2204_03220.isConvNonsingular_int`,
  `Papers.arxiv_2204_03220.not_isConvNonsingular_zmod2`.
* `Papers.arxiv_2204_03220.exists_isIdempotentElem_extension_isEssentialMono_sub`,
  `Papers.arxiv_2204_03220.isCleanElem_of_isEssentialMono_sub`,
  `Papers.arxiv_2204_03220.exists_isIdempotentElem_extension_isUnit_sub_of_isContinuous`, and
  `exists_isIdempotentElem_extension_isUnit_sub_of_isEssentiallyCoHopfian`.

## Source correspondence

* Section 4, lines 423–482 (shift lemma) — `Papers.arxiv_2204_03220.isCleanElem_comodShift`,
  `Papers.arxiv_2204_03220.exists_comodShift_parity_clean_decomposition`.
* Section 4, lines 483–485 (`f`-invariant subcomodules) —
  `Papers.arxiv_2204_03220.isInvariant_iff_map_le`,
  `Papers.arxiv_2204_03220.isInvariant_iff_image_subset`,
  `Papers.arxiv_2204_03220.IsInvariant.pow`,
  `Papers.arxiv_2204_03220.isInvariant_one_sub_iff`,
  `Papers.arxiv_2204_03220.subtype_comp_restrict`,
  `Papers.arxiv_2204_03220.restrict_one_sub`.
* Section 4, lines 486–493 & 680 (essential monomorphisms and co-Hopfian comodules) —
  `Papers.arxiv_2204_03220.isEssentialMono_of_isUnit`,
  `Papers.arxiv_2204_03220.isUnit_iff_injective_of_isCoHopfian`,
  `Papers.arxiv_2204_03220.isUnit_iff_isEssentialMono_of_isEssentiallyCoHopfian`,
  `Papers.arxiv_2204_03220.instIsEssentiallyCoHopfianOfIsContinuousComodule`,
  `Papers.arxiv_2204_03220.isEssentiallyCoHopfian_of_isContinuousComodule`.
* Section 4, lines 495–504 & 614/650 (`\label{starset}`, `α*`, `C*`-nonsingular)
  — `Papers.arxiv_2204_03220.coe_convOrbit_eq_setOf_convolutionAction`,
  `Papers.arxiv_2204_03220.alphaMap_quotient_convOrbit_tmul_apply`,
  `Papers.arxiv_2204_03220.self_mem_orbitSubcomodule`,
  `Papers.arxiv_2204_03220.orbitSubcomodule_zero`,
  `Papers.arxiv_2204_03220.orbitSubcomodule_eq_bot_iff`,
  `Papers.arxiv_2204_03220.orbitSubcomodule_le_iff`,
  `Papers.arxiv_2204_03220.map_orbitSubcomodule`,
  `Papers.arxiv_2204_03220.isConvNonsingular_self_of_isTorsionFree`.
* Proposition 2 (`\label{essenmono}`, lines 505–526) —
  `Papers.arxiv_2204_03220.exists_isIdempotentElem_extension_isEssentialMono_sub`,
  `Papers.arxiv_2204_03220.isCleanElem_of_isEssentialMono_sub`,
  `Papers.arxiv_2204_03220.exists_isIdempotentElem_extension_isUnit_sub_of_isContinuous`, and
  `exists_isIdempotentElem_extension_isUnit_sub_of_isEssentiallyCoHopfian`.
-/

public section

namespace Papers.arxiv_2204_03220

open TauCeti
open scoped DirectSum TensorProduct

universe u v w x

/-! ### 1. Explicit Parity Clean Decomposition of the Countable Forward Shift -/

section ShiftParityClean
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup M] [Module R M] [Comodule R C M]

private noncomputable def shiftParityIdem : Comodule.End R C (⨁ _ : ℕ, M) :=
  DirectSum.toComodHom fun n : ℕ ↦
    if n % 2 = 0 then DirectSum.lofComodHom R C (fun _ : ℕ ↦ M) n
    else DirectSum.lofComodHom R C (fun _ : ℕ ↦ M) (n + 1) -
      DirectSum.lofComodHom R C (fun _ : ℕ ↦ M) (n - 1)

private theorem shiftParityIdem_even (k : ℕ) (m : M) :
    shiftParityIdem (R := R) (C := C) (M := M) (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) =
      DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
  simp only [shiftParityIdem, DirectSum.toComodHom_lof, Nat.mul_mod_right, ↓reduceIte,
    DirectSum.lofComodHom_apply]

private theorem shiftParityIdem_odd (k : ℕ) (m : M) :
    shiftParityIdem (R := R) (C := C) (M := M)
        (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m) =
      DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 2) m -
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
  rw [shiftParityIdem, DirectSum.toComodHom_lof]
  split_ifs with h
  · omega
  · rw [sub_eq_add_neg, Comodule.Hom.add_apply, DirectSum.lofComodHom_apply]
    have hneg : (-DirectSum.lofComodHom R C (fun _ : ℕ ↦ M) (2 * k + 1 - 1)) m =
        -DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
      change (-1 : R) • DirectSum.lofComodHom R C (fun _ : ℕ ↦ M) (2 * k) m = _
      rw [DirectSum.lofComodHom_apply, neg_one_smul]
    rw [hneg, ← sub_eq_add_neg]

/-- **Shift lemma**: for any right `C`-comodule `M` over a commutative ring `R`, the unilateral
forward shift `DirectSum.comodShift R C M` is a clean element of
`Comodule.End R C (⨁ _ : ℕ, M)`. -/
theorem isCleanElem_comodShift : Ring.IsCleanElem (DirectSum.comodShift R C M) :=
  DirectSum.isCleanElem_comodShift

/-- **Explicit parity clean decomposition of the countable forward shift**: on `⨁ _ : ℕ, M`,
`DirectSum.comodShift R C M` decomposes as `e + u` for an explicit idempotent `e` and unit `u` in
`Comodule.End R C (⨁ _ : ℕ, M)` with two-sided inverse `u + 1`. -/
theorem exists_comodShift_parity_clean_decomposition :
    ∃ e u : Comodule.End R C (⨁ _ : ℕ, M),
      IsIdempotentElem e ∧ IsUnit u ∧ u * (u + 1) = 1 ∧ (u + 1) * u = 1 ∧
      DirectSum.comodShift R C M = e + u ∧
      (∀ k m, e (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) =
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) ∧
      (∀ k m, e (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m) =
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 2) m -
          DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) ∧
      (∀ k m, u (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) =
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m -
          DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) ∧
      (∀ k m, u (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m) =
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) := by
  let s := DirectSum.comodShift R C M
  let e := shiftParityIdem (R := R) (C := C) (M := M)
  let u := s - e
  have he : IsIdempotentElem e := DirectSum.comoduleHom_ext fun n m ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [e, Comodule.End.mul_apply, shiftParityIdem_even]
    · have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
      simp only [e, Comodule.End.mul_apply, shiftParityIdem_odd, map_sub, h2, shiftParityIdem_even]
  have hu_even (k : ℕ) (m : M) : u (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) =
      DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m -
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
    simp only [u, e, Comodule.End.sub_apply, s, DirectSum.comodShift_lof, shiftParityIdem_even]
  have hu_odd (k : ℕ) (m : M) : u (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m) =
      DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
    simp only [u, e, Comodule.End.sub_apply, s, DirectSum.comodShift_lof, shiftParityIdem_odd]
    abel
  have hu_right : u * (u + 1) = 1 := DirectSum.comoduleHom_ext fun n m ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [Comodule.End.mul_apply, Comodule.Hom.add_apply, Comodule.End.one_apply,
        hu_even, sub_add_cancel, hu_odd]
    · simp only [Comodule.End.mul_apply, Comodule.Hom.add_apply, Comodule.End.one_apply,
        hu_odd, map_add, hu_even]
      abel
  have hu_left : (u + 1) * u = 1 := DirectSum.comoduleHom_ext fun n m ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [Comodule.End.mul_apply, map_sub, Comodule.Hom.add_apply, Comodule.End.one_apply,
        hu_even, hu_odd]
      abel
    · simp only [Comodule.End.mul_apply, Comodule.Hom.add_apply, Comodule.End.one_apply,
        hu_odd, hu_even]
      abel
  exact ⟨e, u, he, ⟨⟨u, u + 1, hu_right, hu_left⟩, rfl⟩, hu_right, hu_left,
    (add_sub_cancel e s).symm, shiftParityIdem_even, shiftParityIdem_odd, hu_even, hu_odd⟩
end ShiftParityClean

/-! ### 2. `f`-Invariant Subcomodules and Restricted Endomorphisms -/

section InvariantSemiring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- `W` is `f`-invariant iff `W.map f ≤ W`. -/
theorem isInvariant_iff_map_le {f : Comodule.End R C M} {W : Subcomodule R C M} :
    IsInvariant f W ↔ W.map f ≤ W :=
  isInvariant_iff.trans Subcomodule.map_le_iff.symm

/-- `W` is `f`-invariant iff `f '' (W : Set M) ⊆ (W : Set M)`. -/
theorem isInvariant_iff_image_subset {f : Comodule.End R C M} {W : Subcomodule R C M} :
    IsInvariant f W ↔ f '' (W : Set M) ⊆ (W : Set M) :=
  isInvariant_iff.trans Set.image_subset_iff.symm

/-- An `f`-invariant subcomodule is `(f ^ n)`-invariant for every `n : ℕ`. -/
theorem IsInvariant.pow {f : Comodule.End R C M} {W : Subcomodule R C M}
    (hW : IsInvariant f W) : ∀ n : ℕ, IsInvariant (f ^ n) W
  | 0 => isInvariant_iff.mpr fun _ hw ↦ hw
  | n + 1 => isInvariant_iff.mpr fun w hw ↦ by
    rw [pow_succ', Comodule.End.mul_apply]
    exact isInvariant_iff.mp hW _ (isInvariant_iff.mp (hW.pow n) w hw)
end InvariantSemiring

section InvariantRing
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup M] [Module R M] [Comodule R C M]

@[simp] theorem isInvariant_one_sub_iff {f : Comodule.End R C M} {W : Subcomodule R C M} :
    IsInvariant (1 - f) W ↔ IsInvariant f W := by
  rw [isInvariant_iff, isInvariant_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hsub : (1 - f) w ∈ W := h w hw
    rw [Comodule.End.sub_apply, Comodule.End.one_apply] at hsub
    simpa only [sub_sub_cancel] using sub_mem hw hsub
  · rw [Comodule.End.sub_apply, Comodule.End.one_apply]
    exact sub_mem hw (h w hw)
end InvariantRing

section RestrictSemiring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Composing `W.subtype` with `restrict f hW` equals `f.comp W.subtype`. -/
theorem subtype_comp_restrict (f : Comodule.End R C M) {W : Subcomodule R C M}
    (hW : IsInvariant f W) : W.subtype.comp (restrict f hW) = f.comp W.subtype := by
  ext w
  rw [Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, W.subtype_apply, W.subtype_apply,
    coe_restrict_apply]
end RestrictSemiring

section RestrictRing
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- Restricting `1 - f` to an `f`-invariant subcomodule `W` yields `1 - restrict f hW`. -/
theorem restrict_one_sub (f : Comodule.End R C M) {W : Subcomodule R C M}
    (hW : IsInvariant f W) :
    restrict (1 - f) (isInvariant_one_sub_iff.mpr hW) = 1 - restrict f hW := by
  ext w
  rw [coe_restrict_apply, Comodule.End.sub_apply, Comodule.End.one_apply,
    Comodule.End.sub_apply, AddSubgroupClass.coe_sub, Comodule.End.one_apply, coe_restrict_apply]
end RestrictRing

/-! ### 3. Essential Monomorphisms and Co-Hopfian / Essentially Co-Hopfian Comodules -/

section CoHopfianSemiring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Every unit in `Comodule.End R C M` is an essential monomorphism. -/
theorem isEssentialMono_of_isUnit {f : Comodule.End R C M} (hf : IsUnit f) :
    IsEssentialMono f := by
  have hbij := Comodule.End.isUnit_iff_bijective.mp hf
  have htop : f.range = ⊤ := eq_top_iff.mpr fun m _ ↦ Comodule.Hom.mem_range.mpr (hbij.2 m)
  exact isEssentialMono_iff.mpr ⟨hbij.1, htop ▸ Subcomodule.isEssential_top⟩

/-- On a co-Hopfian right `C`-comodule, `f : Comodule.End R C M` is a unit iff `f` is injective.
-/
theorem isUnit_iff_injective_of_isCoHopfian [IsCoHopfian R C M] {f : Comodule.End R C M} :
    IsUnit f ↔ Function.Injective f :=
  Comodule.End.isUnit_iff_bijective.trans
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, IsCoHopfian.surjective_of_injective f h⟩⟩

/-- On an essentially co-Hopfian right `C`-comodule, `f` is a unit iff `IsEssentialMono f`. -/
theorem isUnit_iff_isEssentialMono_of_isEssentiallyCoHopfian [IsEssentiallyCoHopfian R C M]
    {f : Comodule.End R C M} : IsUnit f ↔ IsEssentialMono f :=
  ⟨isEssentialMono_of_isUnit, fun hf ↦
    Comodule.End.isUnit_iff_bijective.mpr
      ⟨(isEssentialMono_iff.mp hf).1,
        IsEssentiallyCoHopfian.surjective_of_isEssentialMono f hf⟩⟩
end CoHopfianSemiring

section ContinuousCoHopfian
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

private noncomputable def subtypeEquivOfEqTop {S : Subcomodule R C M} (hS : S = ⊤) :
    Comodule.Equiv R C S M :=
  Comodule.Equiv.ofBijective S.subtype
    ⟨fun _ _ h ↦ Subtype.ext (by simpa only [Subcomodule.subtype_apply] using h),
      fun m ↦ ⟨⟨m, hS.symm ▸ Subcomodule.mem_top m⟩, Subcomodule.subtype_apply S _⟩⟩

/-- **Every continuous right comodule over a flat coalgebra is essentially co-Hopfian**: if
`f : Comodule.End R C M` is injective with `f.range.IsEssential`, then `f.range` is a direct summand
by `(CM₂)`, hence closed, forcing `f.range = ⊤`. -/
instance instIsEssentiallyCoHopfianOfIsContinuousComodule
    [hM : Comodule.IsContinuousComodule R C M] : IsEssentiallyCoHopfian R C M where
  surjective_of_isEssentialMono f hf := by
    obtain ⟨hinj, hess⟩ := isEssentialMono_iff.mp hf
    let eRange : Comodule.Equiv R C M f.range :=
      Comodule.Equiv.ofBijective (f.codRestrict f.range (Comodule.Hom.mem_range_self f))
        ⟨fun x y hxy ↦
            hinj (by simpa only [Comodule.Hom.codRestrict_apply] using congrArg Subtype.val hxy),
          fun z ↦ let ⟨x, hx⟩ := Comodule.Hom.mem_range.mp z.2
            ⟨x, Subtype.ext (by rw [Comodule.Hom.codRestrict_apply]; exact hx)⟩⟩
    have hSum : f.range.IsSummand := hM.hasCM2 f.range ⊤ Subcomodule.isSummand_top
      ⟨eRange.symm.trans (subtypeEquivOfEqTop (R := R) (C := C) (M := M) rfl).symm⟩
    have hTop : f.range = ⊤ := hSum.isClosed ⊤ (Subcomodule.isEssentialIn_top_iff.mpr hess)
    exact fun m ↦ Comodule.Hom.mem_range.mp (hTop ▸ Subcomodule.mem_top m)

/-- Theorem form of `instIsEssentiallyCoHopfianOfIsContinuousComodule`. -/
theorem isEssentiallyCoHopfian_of_isContinuousComodule [Comodule.IsContinuousComodule R C M] :
    IsEssentiallyCoHopfian R C M :=
  inferInstance
end ContinuousCoHopfian

section CoHopfianBenchmarks
section RatCoHopfian
attribute [local instance] Comodule.trivial

/-- `ℚ` equipped with `Comodule.trivial` over `ℤ` is a co-Hopfian right `ℤ`-comodule. -/
theorem isCoHopfian_rat : IsCoHopfian ℤ ℤ ℚ where
  surjective_of_injective f hf := by
    let _ : Comodule.IsContinuousComodule ℤ ℤ ℚ := Comodule.isContinuousComodule_rat
    have hne : f.range ≠ ⊥ := Subcomodule.ne_bot_iff.mpr
      ⟨f 1, Comodule.Hom.mem_range_self f 1, fun h0 ↦ one_ne_zero (hf (h0.trans (map_zero f).symm))⟩
    exact IsEssentiallyCoHopfian.surjective_of_isEssentialMono f
      (isEssentialMono_iff.mpr ⟨hf,
        Comodule.isUniformComodule_rat.isEssential_of_ne_bot f.range hne⟩)
end RatCoHopfian

/-- `ℤ` as a regular right `ℤ`-comodule is **not** essentially co-Hopfian (`2 • 1` is not onto). -/
theorem not_isEssentiallyCoHopfian_int : ¬ IsEssentiallyCoHopfian ℤ ℤ ℤ := by
  intro hECH
  let f : Comodule.End ℤ ℤ ℤ := (2 : ℤ) • (1 : Comodule.End ℤ ℤ ℤ)
  have hinj : Function.Injective f := fun x y hxy ↦ by
    change (2 : ℤ) • (1 : Comodule.End ℤ ℤ ℤ) x = (2 : ℤ) • (1 : Comodule.End ℤ ℤ ℤ) y at hxy
    simp only [Comodule.End.one_apply, zsmul_eq_mul, Int.cast_ofNat] at hxy
    omega
  have hne : f.range ≠ ⊥ := Subcomodule.ne_bot_iff.mpr ⟨f 1, Comodule.Hom.mem_range_self f 1, by
    change (2 : ℤ) • (1 : ℤ) ≠ 0; decide⟩
  obtain ⟨n, hn⟩ := hECH.surjective_of_isEssentialMono f
    (isEssentialMono_iff.mpr
      ⟨hinj, Comodule.isUniformComodule_int.isEssential_of_ne_bot f.range hne⟩) 1
  change (2 : ℤ) • (1 : Comodule.End ℤ ℤ ℤ) n = 1 at hn
  simp only [Comodule.End.one_apply, zsmul_eq_mul, Int.cast_ofNat] at hn
  omega
end CoHopfianBenchmarks

/-! ### 4. The `α*`-Condition, Cyclic Orbit Subcomodules, and `C*`-Nonsingularity -/

section AlphaQuotientBridge
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup M] [Module R M] [Comodule R C M]

variable (R C) in
/-- Evaluation of Wisbauer's map `α_{M / (C* ⇀ m)}` on pure tensors `(x + C* ⇀ m) ⊗ₜ c`. -/
theorem alphaMap_quotient_convOrbit_tmul_apply (m x : M) (c : C) (f : C →ₗ[R] R) :
    Coalgebra.alphaMap R C (M ⧸ Comodule.convOrbit R C m)
        (Submodule.Quotient.mk x ⊗ₜ[R] c) f =
      f c • (Submodule.Quotient.mk x : M ⧸ Comodule.convOrbit R C m) :=
  Coalgebra.alphaMap_tmul_apply (Submodule.Quotient.mk x) c f
end AlphaQuotientBridge

section ConvOrbitSetBridge
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

variable (R C) in
/-- Carrier identification `(Comodule.convOrbit R C m : Set M) = {f ⇀ m | f ∈ C*}`. -/
theorem coe_convOrbit_eq_setOf_convolutionAction (m : M) :
    (Comodule.convOrbit R C m : Set M) =
      {x : M | ∃ f : WithConv (C →ₗ[R] R),
        Comodule.convolutionAction (R := R) (C := C) (M := M) f m = x} := by
  ext x
  simp only [SetLike.mem_coe, Comodule.mem_convOrbit_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨WithConv.toConv f, by
      rwa [Comodule.convolutionAction_apply, WithConv.ofConv_toConv,
        ← Comodule.coactComponent_apply]⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.ofConv, by
      rwa [Comodule.coactComponent_apply, ← Comodule.convolutionAction_apply]⟩⟩
end ConvOrbitSetBridge

section OrbitSubcomoduleAPI
variable {R : Type u} {C : Type v} {M : Type w} {P : Type x} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M] [AddCommGroup P] [Module R P] [Comodule R C P]

/-- Every `m : M` belongs to `orbitSubcomodule R C m`. -/
theorem self_mem_orbitSubcomodule [HasAlphaStar R C M] (m : M) : m ∈ orbitSubcomodule R C m :=
  mem_orbitSubcomodule_iff.mpr (Comodule.self_mem_convOrbit m)

@[simp] theorem orbitSubcomodule_zero [HasAlphaStar R C M] :
    orbitSubcomodule R C (0 : M) = ⊥ := by
  ext x
  rw [mem_orbitSubcomodule_iff, Comodule.mem_convOrbit_iff, Subcomodule.mem_bot]
  exact ⟨fun ⟨f, hf⟩ ↦ by rw [← hf, map_zero], fun hx ↦ ⟨0, by simp [hx]⟩⟩

@[simp] theorem orbitSubcomodule_eq_bot_iff [HasAlphaStar R C M] {m : M} :
    orbitSubcomodule R C m = ⊥ ↔ m = 0 :=
  ⟨fun h ↦ Subcomodule.mem_bot.mp (h ▸ self_mem_orbitSubcomodule m),
    fun hm ↦ hm ▸ orbitSubcomodule_zero⟩

@[simp] theorem orbitSubcomodule_le_iff [HasAlphaStar R C M] {m : M} {S : Subcomodule R C M} :
    orbitSubcomodule R C m ≤ S ↔ m ∈ S :=
  ⟨fun h ↦ h (self_mem_orbitSubcomodule m), fun hm ↦
    Subcomodule.toSubmodule_le_toSubmodule.mp
      (by rw [orbitSubcomodule_toSubmodule]; exact Comodule.convOrbit_le_of_mem hm)⟩

/-- Right `C`-comodule morphisms map cyclic orbit subcomodules to cyclic orbit subcomodules. -/
@[simp] theorem map_orbitSubcomodule [HasAlphaStar R C M] [HasAlphaStar R C P]
    (h : Comodule.Hom R C M P) (m : M) :
    (orbitSubcomodule R C m).map h = orbitSubcomodule R C (h m) := by
  ext p
  rw [← Subcomodule.mem_toSubmodule, Subcomodule.map_toSubmodule,
    orbitSubcomodule_toSubmodule, h.map_convOrbit m, ← orbitSubcomodule_toSubmodule,
    Subcomodule.mem_toSubmodule]
end OrbitSubcomoduleAPI

section ConvNonsingularBenchmarks
private theorem ofConv_apply_one_ne_zero {R : Type u} [CommRing R]
    {α : WithConv (R →ₗ[R] R)} (hα : α ≠ 0) : α.ofConv 1 ≠ 0 := fun h1 ↦
  hα <| WithConv.ext <| LinearMap.ext fun r ↦ by
    have hr : α.ofConv r = r • α.ofConv 1 := by
      simpa only [smul_eq_mul, mul_one] using α.ofConv.map_smul r 1
    rw [hr, h1, smul_zero, WithConv.ofConv_zero, LinearMap.zero_apply]

/-- Over a domain `R` as self-coalgebra, every torsion-free right `R`-comodule is `R*`-nonsingular.
-/
theorem isConvNonsingular_self_of_isTorsionFree {R : Type u} {M : Type w}
    [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    [Comodule R R M] : IsConvNonsingular R R M where
  eq_zero_of_isEssential_annihilator m I hI hAnn := by
    have h1_ne : (1 : WithConv (R →ₗ[R] R)) ≠ 0 := fun h0 ↦ one_ne_zero (α := R) <| by
      have hc : (Coalgebra.counit (R := R) (1 : R)) = 1 := rfl
      have hval := LinearMap.congr_fun (congrArg WithConv.ofConv h0) 1
      rwa [LinearMap.ofConv_one_eq_counit, WithConv.ofConv_zero, LinearMap.zero_apply, hc] at hval
    obtain ⟨α, hαI, hα0⟩ := (Submodule.ne_bot_iff I).mp fun hbot ↦
      h1_ne ((TauCeti.isEssential_bot_iff.mp (hbot ▸ hI)).elim 1 0)
    have hsmul : (α.ofConv 1) • m = 0 := by
      simpa only [Comodule.convolutionAction_apply, Comodule.coact_self_eq_tmul_one,
        LinearMap.tensorComponent_tmul] using hAnn α hαI
    exact (smul_eq_zero.mp hsmul).resolve_left (ofConv_apply_one_ne_zero hα0)

/-- `ℤ` is left `ℤ*`-nonsingular as a regular right `ℤ`-comodule. -/
theorem isConvNonsingular_int : IsConvNonsingular ℤ ℤ ℤ :=
  isConvNonsingular_self_of_isTorsionFree

section ZMod2NonsingularCounterexample
attribute [local instance] Comodule.trivial

/-- `ZMod 2` (with `Comodule.trivial` over `ℤ`) is **not** left `ℤ*`-nonsingular. -/
theorem not_isConvNonsingular_zmod2 : ¬ IsConvNonsingular ℤ ℤ (ZMod 2) := by
  intro hNS
  let twoDual : WithConv (ℤ →ₗ[ℤ] ℤ) := (2 : ℤ) • (1 : WithConv (ℤ →ₗ[ℤ] ℤ))
  let I := Submodule.span (WithConv (ℤ →ₗ[ℤ] ℤ)) {twoDual}
  have hEss : TauCeti.IsEssential I :=
    TauCeti.isEssential_iff_forall_exists_smul.mpr fun β hβ0 ↦ by
      refine ⟨twoDual, ?_, fun hmul0 ↦ ?_⟩
      · change twoDual * β ∈ I
        rw [mul_comm]
        exact I.smul_mem β (Submodule.subset_span (Set.mem_singleton twoDual))
      · have hval := LinearMap.congr_fun (congrArg WithConv.ofConv hmul0) 1
        change ((2 : ℤ) • (1 : WithConv (ℤ →ₗ[ℤ] ℤ)) * β).ofConv 1 = 0 at hval
        rw [Algebra.smul_def, mul_assoc, one_mul, ← Algebra.smul_def] at hval
        exact ofConv_apply_one_ne_zero hβ0 (by change 2 * β.ofConv 1 = 0 at hval; omega)
  have hAnn : ∀ α ∈ I,
      Comodule.convolutionAction (R := ℤ) (C := ℤ) (M := ZMod 2) α (1 : ZMod 2) = 0 := by
    intro α hα
    obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hα
    change (Comodule.convolutionAction (R := ℤ) (C := ℤ) (M := ZMod 2) (γ * twoDual)) 1 = 0
    rw [map_mul, mul_apply_eq_comp]
    have htwo0 :
        Comodule.convolutionAction (R := ℤ) (C := ℤ) (M := ZMod 2) twoDual (1 : ZMod 2) = 0 := by
      rw [Comodule.convolutionAction_apply, Comodule.coact_self_eq_tmul_one,
        LinearMap.tensorComponent_tmul]
      change (2 : ℤ) • (1 : ZMod 2) = 0
      decide
    rw [htwo0, map_zero]
  exact absurd (hNS.eq_zero_of_isEssential_annihilator (1 : ZMod 2) I hEss hAnn) (by decide)
end ZMod2NonsingularCounterexample
end ConvNonsingularBenchmarks

/-! ### 5. Lifting Essential Monomorphisms on Quasi-Continuous Comodules -/

section LiftEssentialMono
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- **Essential-monomorphism lifting on quasi-continuous comodules**: over a flat coalgebra `C`, an
idempotent `e : Comodule.End R C W` on an essential `f`-invariant subcomodule `W` with
`IsEssentialMono (restrict f hfW - e)` extends to an idempotent `e' : Comodule.End R C M` with
`IsEssentialMono (f - e')`. -/
theorem exists_isIdempotentElem_extension_isEssentialMono_sub
    [Comodule.IsQuasiContinuousComodule R C M] {W : Subcomodule R C M} (hW : W.IsEssential)
    {f : Comodule.End R C M} (hfW : IsInvariant f W) {e : Comodule.End R C W}
    (he : IsIdempotentElem e) (hmono : IsEssentialMono (restrict f hfW - e)) :
    ∃ e' : Comodule.End R C M, IsIdempotentElem e' ∧ e'.comp W.subtype = W.subtype.comp e ∧
      (∀ w : W, e' w.1 = (e w).1) ∧ IsEssentialMono (f - e') := by
  obtain ⟨e', he', hcomp⟩ :=
    Comodule.IsQuasiContinuousComodule.exists_isIdempotentElem_comp_subtype W he
  have he'_apply : ∀ w : W, e' w.1 = (e w).1 := fun w ↦ by
    simpa only [Comodule.Hom.comp_apply, Subcomodule.subtype_apply] using
      Comodule.Hom.ext_iff.mp hcomp w
  refine ⟨e', he', hcomp, he'_apply, isEssentialMono_iff.mpr ⟨?_, ?_⟩⟩
  · have hker_inf : (f - e').ker ⊓ W = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      obtain ⟨hxk, hxW⟩ := Subcomodule.mem_inf.mp hx
      have h0 : (restrict f hfW - e) ⟨x, hxW⟩ = 0 := Subtype.ext <| by
        rw [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply,
          ← he'_apply ⟨x, hxW⟩, ZeroMemClass.coe_zero, ← Comodule.End.sub_apply,
          Comodule.Hom.mem_ker.mp hxk]
      exact Subcomodule.mem_bot.mpr
        (congrArg Subtype.val
          ((isEssentialMono_iff.mp hmono).1 (h0.trans (map_zero (restrict f hfW - e)).symm)))
    have hker_bot := (Subcomodule.isEssential_iff_inf_eq_bot.mp hW) (f - e').ker hker_inf
    intro x y hxy
    have hsub : x - y ∈ (f - e').ker := Comodule.Hom.mem_ker.mpr (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp (Subcomodule.mem_bot.mp (hker_bot ▸ hsub))
  · have hMapEss : ((restrict f hfW - e).range.map W.subtype).IsEssential :=
      (Subcomodule.isEssential_iff_comap_subtype_and_isEssential
        (W.map_subtype_le (restrict f hfW - e).range)).mpr
        ⟨by rw [W.comap_map_subtype]; exact (isEssentialMono_iff.mp hmono).2, hW⟩
    refine hMapEss.mono (Subcomodule.map_le_iff.mpr fun z hz ↦ ?_)
    obtain ⟨w, rfl⟩ := Comodule.Hom.mem_range.mp hz
    rw [W.subtype_apply, Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply,
      ← he'_apply w, ← Comodule.End.sub_apply]
    exact Comodule.Hom.mem_range_self (f - e') w.1

/-- On a quasi-continuous, essentially co-Hopfian right `C`-comodule over flat `C`,
`e : Comodule.End R C W` with `IsEssentialMono (restrict f hfW - e)` extends to an idempotent
`e'` with `IsUnit (f - e')`. -/
theorem exists_isIdempotentElem_extension_isUnit_sub_of_isEssentiallyCoHopfian
    [Comodule.IsQuasiContinuousComodule R C M] [IsEssentiallyCoHopfian R C M]
    {W : Subcomodule R C M} (hW : W.IsEssential) {f : Comodule.End R C M} (hfW : IsInvariant f W)
    {e : Comodule.End R C W} (he : IsIdempotentElem e)
    (hmono : IsEssentialMono (restrict f hfW - e)) :
    ∃ e' : Comodule.End R C M, IsIdempotentElem e' ∧ e'.comp W.subtype = W.subtype.comp e ∧
      (∀ w : W, e' w.1 = (e w).1) ∧ IsUnit (f - e') := by
  obtain ⟨e', he', hcomp, he'_apply, hmono'⟩ :=
    exists_isIdempotentElem_extension_isEssentialMono_sub hW hfW he hmono
  exact ⟨e', he', hcomp, he'_apply, isUnit_iff_isEssentialMono_of_isEssentiallyCoHopfian.mpr hmono'⟩

/-- Cleanness consequence of
`exists_isIdempotentElem_extension_isUnit_sub_of_isEssentiallyCoHopfian`. -/
theorem isCleanElem_of_isEssentialMono_sub [Comodule.IsQuasiContinuousComodule R C M]
    [IsEssentiallyCoHopfian R C M] {W : Subcomodule R C M} (hW : W.IsEssential)
    {f : Comodule.End R C M} (hfW : IsInvariant f W) {e : Comodule.End R C W}
    (he : IsIdempotentElem e) (hmono : IsEssentialMono (restrict f hfW - e)) :
    Ring.IsCleanElem f := by
  obtain ⟨e', he', -, -, hu⟩ :=
    exists_isIdempotentElem_extension_isUnit_sub_of_isEssentiallyCoHopfian hW hfW he hmono
  exact Ring.isCleanElem_iff.mpr ⟨e', f - e', he', hu, (add_sub_cancel e' f).symm⟩

/-- **Continuous specialization of essential clean-pair lifting**: on a continuous right
`C`-comodule `M` over flat `C`, `IsUnit (restrict f hfW - e)` lifts to `IsUnit (f - e')`. -/
theorem exists_isIdempotentElem_extension_isUnit_sub_of_isContinuous
    [Comodule.IsContinuousComodule R C M] {W : Subcomodule R C M} (hW : W.IsEssential)
    {f : Comodule.End R C M} (hfW : IsInvariant f W) {e : Comodule.End R C W}
    (he : IsIdempotentElem e) (hunit : IsUnit (restrict f hfW - e)) :
    ∃ e' : Comodule.End R C M, IsIdempotentElem e' ∧ e'.comp W.subtype = W.subtype.comp e ∧
      (∀ w : W, e' w.1 = (e w).1) ∧ IsUnit (f - e') :=
  exists_isIdempotentElem_extension_isUnit_sub_of_isEssentiallyCoHopfian
    hW hfW he (isEssentialMono_of_isUnit hunit)
end LiftEssentialMono

end Papers.arxiv_2204_03220
