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

import TauCeti.LinearAlgebra.Submodule.DirectedUnion

/-!
# Clean-Pair Poset, Disjoint Preimage Lemmas, and Residual Left Ideals (`arXiv:2204.03220v1`)

Section 4 (Part 2) of Nikken Prima Puspita, Indah Emilia Wijayanti, and Budi Surodjo, *Continuous
Comodules* (`arXiv:2204.03220v1`, `Continuous_Comodules.tex`):
the residual left ideal `I = {α ∈ C* | α ⇀ y ∈ W}` and its essentiality (lines 659–678), chain
upper bounds, Zorn maximal elements, top/clean characterization, and direct-sum gluing on
`Papers.arxiv_2204_03220.CleanPair` (`\label{remark1}`, lines 527–533), and the disjoint
preimage lemmas for maximal clean pairs (`\label{35}`, lines 538–611).

## Main declarations

* `Papers.arxiv_2204_03220.residualLeftIdeal`,
  `Papers.arxiv_2204_03220.residualLeftIdeal_carrier`,
  `Papers.arxiv_2204_03220.mem_residualLeftIdeal_iff`,
  `Papers.arxiv_2204_03220.isEssential_residualLeftIdeal`.
* `Papers.arxiv_2204_03220.CleanPair.chain_bddAbove`,
  `Papers.arxiv_2204_03220.CleanPair.exists_le_isMax`,
  `Papers.arxiv_2204_03220.CleanPair.topOfIsUnitSub`,
  `Papers.arxiv_2204_03220.CleanPair.topOfIsUnitSub_subcomodule`,
  `Papers.arxiv_2204_03220.CleanPair.exists_isIdempotentElem_isUnit_sub_of_subcomodule_eq_top`,
  `Papers.arxiv_2204_03220.CleanPair.isCleanElem_iff_exists_subcomodule_eq_top`,
  `Papers.arxiv_2204_03220.CleanPair.supOfDisjoint`,
  `Papers.arxiv_2204_03220.CleanPair.supOfDisjoint_subcomodule`,
  `Papers.arxiv_2204_03220.CleanPair.le_supOfDisjoint`.
* `Papers.arxiv_2204_03220.CleanPair.eq_zero_of_isMax_of_disjoint_of_apply_mem` (Lemma 6(A)),
  `Papers.arxiv_2204_03220.CleanPair.mem_of_isMax_of_disjoint_of_apply_mem` (Lemma 6(B)).
-/

public section

namespace Papers.arxiv_2204_03220

open TauCeti
open scoped TensorProduct

universe u v w x

/-! ### 1. Residual Left Ideal in `WithConv (C →ₗ[R] R)` and Essentiality -/

section ResidualLeftIdeal
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

private theorem convolutionAction_mem_of_mem {S : Subcomodule R C M} {m : M} (hm : m ∈ S)
    (α : WithConv (C →ₗ[R] R)) :
    Comodule.convolutionAction (R := R) (C := C) (M := M) α m ∈ S :=
  Comodule.convOrbit_le_of_mem hm <| Comodule.mem_convOrbit_iff.mpr
    ⟨α.ofConv, by rw [Comodule.coactComponent_apply, ← Comodule.convolutionAction_apply]⟩

/-- The residual left ideal `{α ∈ WithConv (C →ₗ[R] R) | α ⇀ y ∈ W}` transporting `y : M` into a
subcomodule `W : Subcomodule R C M` under the left convolution-dual action. -/
noncomputable def residualLeftIdeal (W : Subcomodule R C M) (y : M) :
    Submodule (WithConv (C →ₗ[R] R)) (WithConv (C →ₗ[R] R)) where
  carrier := {α : WithConv (C →ₗ[R] R) |
    Comodule.convolutionAction (R := R) (C := C) (M := M) α y ∈ W}
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, LinearMap.zero_apply, zero_mem]
  add_mem' {α₁ α₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply]; exact add_mem h₁ h₂
  smul_mem' γ {α} hα := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, _root_.mul_apply_eq_comp] at hα ⊢
    exact convolutionAction_mem_of_mem hα γ

/-- Underlying set of `Papers.arxiv_2204_03220.residualLeftIdeal`. -/
theorem residualLeftIdeal_carrier (W : Subcomodule R C M) (y : M) :
    (residualLeftIdeal W y : Set (WithConv (C →ₗ[R] R))) =
      {α : WithConv (C →ₗ[R] R) |
        Comodule.convolutionAction (R := R) (C := C) (M := M) α y ∈ W} := by rfl

/-- Membership criterion for `Papers.arxiv_2204_03220.residualLeftIdeal`. -/
@[simp, grind =] theorem mem_residualLeftIdeal_iff {W : Subcomodule R C M} {y : M}
    {α : WithConv (C →ₗ[R] R)} :
    α ∈ residualLeftIdeal W y ↔
      Comodule.convolutionAction (R := R) (C := C) (M := M) α y ∈ W := by rfl

end ResidualLeftIdeal

section ResidualEssential
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

private theorem self_mem_orbitSubcomodule [HasAlphaStar R C M] (m : M) :
    m ∈ orbitSubcomodule R C m :=
  mem_orbitSubcomodule_iff.mpr (Comodule.self_mem_convOrbit m)

private theorem orbitSubcomodule_eq_bot_iff [HasAlphaStar R C M] {m : M} :
    orbitSubcomodule R C m = ⊥ ↔ m = 0 :=
  ⟨fun h ↦ Subcomodule.mem_bot.mp (h ▸ self_mem_orbitSubcomodule m),
    fun hm ↦ Subcomodule.ext fun x ↦ by
      subst hm; rw [mem_orbitSubcomodule_iff, Comodule.mem_convOrbit_iff, Subcomodule.mem_bot]
      exact ⟨fun ⟨f, hf⟩ ↦ by rw [← hf, map_zero], fun hx ↦ ⟨0, by simp [hx]⟩⟩⟩

private theorem orbitSubcomodule_le_iff [HasAlphaStar R C M] {m : M} {S : Subcomodule R C M} :
    orbitSubcomodule R C m ≤ S ↔ m ∈ S :=
  ⟨fun h ↦ h (self_mem_orbitSubcomodule m),
    fun hm ↦ Subcomodule.toSubmodule_le_toSubmodule.mp
      (by rw [orbitSubcomodule_toSubmodule]; exact Comodule.convOrbit_le_of_mem hm)⟩

private theorem map_orbitSubcomodule {P : Type x} [AddCommGroup P] [Module R P] [Comodule R C P]
    [HasAlphaStar R C M] [HasAlphaStar R C P] (h : Comodule.Hom R C M P) (m : M) :
    (orbitSubcomodule R C m).map h = orbitSubcomodule R C (h m) := by
  ext p; rw [← Subcomodule.mem_toSubmodule, Subcomodule.map_toSubmodule,
    orbitSubcomodule_toSubmodule, h.map_convOrbit m, ← orbitSubcomodule_toSubmodule,
    Subcomodule.mem_toSubmodule]

/-- **Essentiality of the residual left ideal**: under `[HasAlphaStar R C M]`, if `W` is relatively
essential in `E` (`W.IsEssentialIn E`) and `y ∈ E`, then `residualLeftIdeal W y` is an essential
left ideal of `WithConv (C →ₗ[R] R)`. -/
theorem isEssential_residualLeftIdeal [HasAlphaStar R C M] {W E : Subcomodule R C M}
    (hWE : W.IsEssentialIn E) {y : M} (hyE : y ∈ E) :
    TauCeti.IsEssential (residualLeftIdeal W y) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]; intro β hβ0
  set z : M := Comodule.convolutionAction (R := R) (C := C) (M := M) β y
  by_cases hzW : z ∈ W
  · exact ⟨1, by simpa only [one_smul, mem_residualLeftIdeal_iff] using hzW,
      by simpa only [one_smul] using hβ0⟩
  · have hz0 : z ≠ 0 := fun h0 ↦ hzW (h0 ▸ zero_mem W)
    have hzE : z ∈ E := convolutionAction_mem_of_mem hyE β
    set L : Subcomodule R C M := orbitSubcomodule R C z
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp
      (hWE.2 L (orbitSubcomodule_le_iff.mpr hzE) (orbitSubcomodule_eq_bot_iff.not.mpr hz0))
    obtain ⟨g, hg⟩ := Comodule.mem_convOrbit_iff.mp (mem_orbitSubcomodule_iff.mp hw.1)
    let γ : WithConv (C →ₗ[R] R) := WithConv.toConv g
    have hγβ : Comodule.convolutionAction (R := R) (C := C) (M := M) (γ • β) y = w := by
      rw [smul_eq_mul, map_mul, _root_.mul_apply_eq_comp, Comodule.convolutionAction_apply,
        WithConv.ofConv_toConv, ← Comodule.coactComponent_apply]
      exact hg
    refine ⟨γ, mem_residualLeftIdeal_iff.mpr (hγβ ▸ hw.2), fun hmul0 ↦ hw0 ?_⟩
    rw [← hγβ, hmul0, map_zero, LinearMap.zero_apply]

end ResidualEssential

/-! ### 2. Clean-Pair Poset Zorn Bounds, Top Characterization, and Gluing -/

namespace CleanPair
section CleanPairPoset
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M] [Module.Flat R C]

private theorem isCleanElem_iff_exists_isUnit_sub {S : Type*} [Ring S] {a : S} :
    Ring.IsCleanElem a ↔ ∃ e : S, IsIdempotentElem e ∧ IsUnit (a - e) :=
  Ring.isCleanElem_iff.trans
    ⟨fun ⟨e, u, he, hu, h⟩ ↦ ⟨e, he, by rw [h, add_sub_cancel_left]; exact hu⟩,
      fun ⟨e, he, hu⟩ ↦ ⟨e, a - e, he, hu, (add_sub_cancel e a).symm⟩⟩

private noncomputable def subtypeEquivOfEqTop {S : Subcomodule R C M} (hS : S = ⊤) :
    Comodule.Equiv R C S M :=
  Comodule.Equiv.ofBijective S.subtype
    ⟨fun _ _ h ↦ Subtype.ext (by simpa only [Subcomodule.subtype_apply] using h),
      fun m ↦ ⟨⟨m, hS.symm ▸ Subcomodule.mem_top m⟩, Subcomodule.subtype_apply S _⟩⟩

private theorem subtypeEquivOfEqTop_apply {S : Subcomodule R C M} (hS : S = ⊤) (x : S) :
    subtypeEquivOfEqTop hS x = x.1 :=
  (Comodule.Equiv.ofBijective_apply S.subtype _ x).trans (Subcomodule.subtype_apply S x)

private theorem subtypeEquivOfEqTop_symm_coe {S : Subcomodule R C M} (hS : S = ⊤) (m : M) :
    ((subtypeEquivOfEqTop hS).symm m : M) = m :=
  (subtypeEquivOfEqTop_apply hS _).symm.trans ((subtypeEquivOfEqTop hS).apply_symm_apply m)

/-- Every chain in `CleanPair f` has an upper bound in `CleanPair f`. -/
theorem chain_bddAbove {f : Comodule.End R C M} {c : Set (CleanPair f)}
    (hc : IsChain (· ≤ ·) c) : BddAbove c := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, fun _ hx ↦ False.elim hx⟩
  · let _ : Nonempty ↥c := hne.to_subtype
    let N : Subcomodule R C M := ⨆ p : ↥c, p.1.subcomodule
    have hle_N (p : ↥c) : p.1.subcomodule ≤ N := le_sSup (Set.mem_range_self p)
    have hdir_sub : Directed (· ≤ ·) (fun p : ↥c ↦ p.1.subcomodule) := fun p₁ p₂ ↦
      (hc.total p₁.2 p₂.2).elim (fun h ↦ ⟨p₂, h.1, le_rfl⟩) (fun h ↦ ⟨p₁, le_rfl, h.1⟩)
    have hdir_mod : Directed (· ≤ ·) (fun p : ↥c ↦ p.1.subcomodule.carrier) := fun p₁ p₂ ↦
      let ⟨q, h1, h2⟩ := hdir_sub p₁ p₂
      ⟨q, Subcomodule.toSubmodule_le_toSubmodule.mpr h1,
        Subcomodule.toSubmodule_le_toSubmodule.mpr h2⟩
    have hInvN : IsInvariant f N := isInvariant_iff.mpr fun x hx ↦
      let ⟨p, hxp⟩ := (Subcomodule.mem_iSup_of_directed _ hdir_sub).mp hx
      Subcomodule.le_def.mp (hle_N p) (isInvariant_iff.mp p.1.isInvariant x hxp)
    let ι (p : ↥c) : Comodule.Hom R C p.1.subcomodule N :=
      p.1.subcomodule.subtype.codRestrict N fun x ↦ by
        rw [Subcomodule.subtype_apply]; exact Subcomodule.le_def.mp (hle_N p) x.2
    have hι_coe (p : ↥c) (x : p.1.subcomodule) : ((ι p x : N) : M) = x.1 := by
      rw [Comodule.Hom.codRestrict_apply, Subcomodule.subtype_apply]
    let g (p : ↥c) : p.1.subcomodule.carrier →ₗ[R] N := ((ι p).comp p.1.idem).toLinearMap
    have hg : ∀ (p₁ p₂ : ↥c) (h : p₁.1.subcomodule.carrier ≤ p₂.1.subcomodule.carrier),
        g p₁ = (g p₂).comp (Submodule.inclusion h) := fun p₁ p₂ h ↦ by
      ext x; change ((ι p₁ (p₁.1.idem x) : N) : M) = ((ι p₂ (p₂.1.idem ⟨x.1, h x.2⟩) : N) : M)
      rw [hι_coe, hι_coe]
      exact (hc.total p₁.2 p₂.2).elim (fun h12 ↦ (h12.2 x).symm) (fun h21 ↦ h21.2 ⟨x.1, h x.2⟩)
    have hN_le : N.carrier ≤ ⨆ p : ↥c, p.1.subcomodule.carrier :=
      (Subcomodule.iSup_toSubmodule _).le
    let eLin : N →ₗ[R] N :=
      Submodule.iSupLift (fun p : ↥c ↦ p.1.subcomodule.carrier) hdir_mod g hg N.carrier hN_le
    have heLin_ι (p : ↥c) (x : p.1.subcomodule) : eLin (ι p x) = ι p (p.1.idem x) := by
      have hm : ((ι p x : N) : M) ∈ p.1.subcomodule.carrier := by rw [hι_coe p x]; exact x.2
      exact (Submodule.iSupLift_of_mem (K := fun q : ↥c ↦ q.1.subcomodule.carrier)
        (dir := hdir_mod) (f := g) (hf := hg) (T := N.carrier) (hT := hN_le) (i := p)
        (ι p x) hm).trans (congrArg (g p) (Subtype.ext (hι_coe p x)))
    have hcomp_lin (p : ↥c) :
        eLin ∘ₗ (ι p).toLinearMap = (ι p).toLinearMap ∘ₗ p.1.idem.toLinearMap :=
      LinearMap.ext (heLin_ι p)
    let eN : Comodule.End R C N :=
      { toLinearMap := eLin
        map_coact := LinearMap.ext fun z ↦ by
          obtain ⟨p, hzp⟩ := (Subcomodule.mem_iSup_of_directed _ hdir_sub).mp z.2
          set x : p.1.subcomodule := ⟨z.1, hzp⟩
          rw [show z = ι p x from Subtype.ext (hι_coe p x).symm, LinearMap.comp_apply,
            LinearMap.comp_apply]
          change TensorProduct.map eLin LinearMap.id (Comodule.coact (ι p x)) =
            Comodule.coact (eLin (ι p x))
          rw [← (ι p).map_coact_apply x, TensorProduct.map_map, LinearMap.comp_id, hcomp_lin p,
            ← LinearMap.comp_id (LinearMap.id : C →ₗ[R] C), ← TensorProduct.map_map,
            p.1.idem.map_coact_apply x, (ι p).map_coact_apply (p.1.idem x), heLin_ι p] }
    have heN_idem : IsIdempotentElem eN := Comodule.Hom.ext fun z ↦ by
      obtain ⟨p, hzp⟩ := (Subcomodule.mem_iSup_of_directed _ hdir_sub).mp z.2
      rw [show z = ι p ⟨z.1, hzp⟩ from Subtype.ext (hι_coe p ⟨z.1, hzp⟩).symm,
        Comodule.End.mul_apply]
      change eLin (eLin (ι p ⟨z.1, hzp⟩)) = eLin (ι p ⟨z.1, hzp⟩)
      rw [heLin_ι p, heLin_ι p, ← Comodule.End.mul_apply, p.1.isIdempotent.eq]
    have hu_ι (p : ↥c) (x : p.1.subcomodule) :
        (restrict f hInvN - eN) (ι p x) = ι p ((restrict f p.1.isInvariant - p.1.idem) x) := by
      apply Subtype.ext
      rw [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply, hι_coe, hι_coe,
        Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply]
      have he_coe : (eN (ι p x) : M) = (p.1.idem x : M) :=
        (congrArg Subtype.val (heLin_ι p x)).trans (hι_coe p (p.1.idem x))
      rw [he_coe]
    have huN : IsUnit (restrict f hInvN - eN) := Comodule.End.isUnit_iff_bijective.mpr
      ⟨fun z₁ z₂ hz ↦ by
        have hd0 : (restrict f hInvN - eN) (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
        obtain ⟨p, hdp⟩ := (Subcomodule.mem_iSup_of_directed _ hdir_sub).mp (z₁ - z₂).2
        have hd_eq : z₁ - z₂ = ι p ⟨(z₁ - z₂).1, hdp⟩ :=
          Subtype.ext (hι_coe p ⟨(z₁ - z₂).1, hdp⟩).symm
        rw [hd_eq, hu_ι p] at hd0
        have hx0 : (restrict f p.1.isInvariant - p.1.idem) ⟨(z₁ - z₂).1, hdp⟩ = 0 :=
          Subtype.ext ((hι_coe p _).symm.trans (congrArg Subtype.val hd0))
        have hx_eq :=
          (Comodule.End.isUnit_iff_bijective.mp p.1.isUnit_sub).1 (hx0.trans (map_zero _).symm)
        exact sub_eq_zero.mp (by rw [hd_eq, hx_eq, map_zero]),
      fun z ↦ by
        obtain ⟨p, hzp⟩ := (Subcomodule.mem_iSup_of_directed _ hdir_sub).mp z.2
        obtain ⟨x, hx⟩ := (Comodule.End.isUnit_iff_bijective.mp p.1.isUnit_sub).2 ⟨z.1, hzp⟩
        exact ⟨ι p x, (hu_ι p x).trans
          (Subtype.ext ((hι_coe p _).trans (congrArg Subtype.val hx)))⟩⟩
    refine ⟨⟨N, eN, hInvN, heN_idem, huN⟩, fun p hp ↦ ⟨hle_N ⟨p, hp⟩, fun x ↦ ?_⟩⟩
    rw [show (⟨x.1, Subcomodule.le_def.mp (hle_N ⟨p, hp⟩) x.2⟩ : N) = ι ⟨p, hp⟩ x from
      Subtype.ext (hι_coe ⟨p, hp⟩ x).symm]
    exact (congrArg Subtype.val (heLin_ι ⟨p, hp⟩ x)).trans (hι_coe ⟨p, hp⟩ (p.idem x))

/-- **Zorn's lemma for `CleanPair f`**: every `p₀` is bounded above by a maximal clean pair. -/
theorem exists_le_isMax {f : Comodule.End R C M} (p₀ : CleanPair f) :
    ∃ p : CleanPair f, p₀ ≤ p ∧ IsMax p := by
  obtain ⟨p, -, hp_max⟩ := zorn_le_nonempty₀ {p : CleanPair f | p₀ ≤ p}
    (fun c hcS hc y hy ↦ let ⟨q, hq⟩ := chain_bddAbove hc; ⟨q, (hcS hy).trans (hq hy), hq⟩)
    p₀ (le_rfl : p₀ ≤ p₀)
  exact ⟨p, hp_max.prop, fun q hpq ↦ (hp_max.eq_of_le (hp_max.prop.trans hpq) hpq).ge⟩

private theorem subtypeEquivOfEqTop_symm_endRingEquiv (g : Comodule.End R C M) :
    endRingEquiv (subtypeEquivOfEqTop (R := R) (C := C) (M := M) (S := ⊤) rfl).symm g =
      restrict g (isInvariant_top g) := by
  ext x; rw [endRingEquiv_apply, Comodule.Equiv.symm_symm, subtypeEquivOfEqTop_apply,
    subtypeEquivOfEqTop_symm_coe, coe_restrict_apply]

/-- Construct `p : CleanPair f` with `p.subcomodule = ⊤` from `IsIdempotentElem e` and
`IsUnit (f - e)`. -/
noncomputable def topOfIsUnitSub {f : Comodule.End R C M} (e : Comodule.End R C M)
    (he : IsIdempotentElem e) (hu : IsUnit (f - e)) : CleanPair f where
  subcomodule := ⊤
  idem := restrict e (isInvariant_top e)
  isInvariant := isInvariant_top f
  isIdempotent := by
    exact subtypeEquivOfEqTop_symm_endRingEquiv e ▸
      he.map (endRingEquiv (subtypeEquivOfEqTop (R := R) (C := C) (M := M) rfl).symm)
  isUnit_sub := by
    rw [← subtypeEquivOfEqTop_symm_endRingEquiv f, ← subtypeEquivOfEqTop_symm_endRingEquiv e,
      ← map_sub]
    exact hu.map (endRingEquiv (subtypeEquivOfEqTop (R := R) (C := C) (M := M) rfl).symm)

@[simp] theorem topOfIsUnitSub_subcomodule {f : Comodule.End R C M} (e : Comodule.End R C M)
    (he : IsIdempotentElem e) (hu : IsUnit (f - e)) :
    (topOfIsUnitSub e he hu).subcomodule = ⊤ := by rfl

/-- Extract `e : Comodule.End R C M` with `IsIdempotentElem e` and `IsUnit (f - e)` when
`p.subcomodule = ⊤`. -/
theorem exists_isIdempotentElem_isUnit_sub_of_subcomodule_eq_top {f : Comodule.End R C M}
    (p : CleanPair f) (htop : p.subcomodule = ⊤) :
    ∃ e : Comodule.End R C M, IsIdempotentElem e ∧ IsUnit (f - e) ∧
      ∀ x : p.subcomodule, e x.1 = (p.idem x).1 := by
  let eSub := subtypeEquivOfEqTop htop
  have hf_eq : endRingEquiv eSub (restrict f p.isInvariant) = f := by
    ext m; rw [endRingEquiv_apply, subtypeEquivOfEqTop_apply, coe_restrict_apply,
      subtypeEquivOfEqTop_symm_coe]
  have hsub_eq : endRingEquiv eSub (restrict f p.isInvariant - p.idem) =
      f - endRingEquiv eSub p.idem := by rw [map_sub, hf_eq]
  refine ⟨endRingEquiv eSub p.idem, p.isIdempotent.map (endRingEquiv eSub), ?_, fun x ↦ ?_⟩
  · rw [← hsub_eq]; exact p.isUnit_sub.map (endRingEquiv eSub)
  · rw [← subtypeEquivOfEqTop_apply htop x, endRingEquiv_apply, eSub.symm_apply_apply,
      subtypeEquivOfEqTop_apply]

/-- `f : Comodule.End R C M` is clean iff `CleanPair f` contains an element with
`subcomodule = ⊤`. -/
theorem isCleanElem_iff_exists_subcomodule_eq_top {f : Comodule.End R C M} :
    Ring.IsCleanElem f ↔ ∃ p : CleanPair f, p.subcomodule = ⊤ :=
  isCleanElem_iff_exists_isUnit_sub.trans
    ⟨fun ⟨e, he, hu⟩ ↦ ⟨topOfIsUnitSub e he hu, rfl⟩,
      fun ⟨p, hp⟩ ↦ let ⟨e, he, hu, _⟩ :=
        p.exists_isIdempotentElem_isUnit_sub_of_subcomodule_eq_top hp; ⟨e, he, hu⟩⟩

end CleanPairPoset

/-! ### 3. Direct-Sum Gluing and Maximal Clean-Pair Disjoint Preimage Lemmas -/

section DirectSumPair
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

attribute [local instance] Comodule.Prod

private theorem isIdempotentElem_prodLift {A B : Type*} [AddCommGroup A] [Module R A]
    [Comodule R C A] [AddCommGroup B] [Module R B] [Comodule R C B]
    {e₁ : Comodule.End R C A} {e₂ : Comodule.End R C B}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) :
    IsIdempotentElem (Comodule.prodLift (e₁.comp Comodule.prodFst) (e₂.comp Comodule.prodSnd)) :=
  Comodule.Hom.ext fun x ↦ Prod.ext (Comodule.Hom.ext_iff.mp h₁.eq x.1)
    (Comodule.Hom.ext_iff.mp h₂.eq x.2)

private theorem isUnit_prodLift {A B : Type*} [AddCommGroup A] [Module R A]
    [Comodule R C A] [AddCommGroup B] [Module R B] [Comodule R C B]
    {u₁ : Comodule.End R C A} {u₂ : Comodule.End R C B}
    (h₁ : IsUnit u₁) (h₂ : IsUnit u₂) :
    IsUnit (Comodule.prodLift (u₁.comp Comodule.prodFst) (u₂.comp Comodule.prodSnd)) := by
  have hb₁ := Comodule.End.isUnit_iff_bijective.mp h₁
  have hb₂ := Comodule.End.isUnit_iff_bijective.mp h₂
  exact Comodule.End.isUnit_iff_bijective.mpr
    ⟨fun x y hxy ↦ Prod.ext (hb₁.1 (congrArg Prod.fst hxy)) (hb₂.1 (congrArg Prod.snd hxy)),
      fun z ↦ let ⟨a, ha⟩ := hb₁.2 z.1; let ⟨b, hb⟩ := hb₂.2 z.2; ⟨(a, b), Prod.ext ha hb⟩⟩

variable [Module.Flat R C]

private theorem supEquivProdOfDisjoint_apply_left {A B : Subcomodule R C M} (hDisj : Disjoint A B)
    (a : A) : Subcomodule.supEquivProdOfDisjoint hDisj
      ⟨a.1, Subcomodule.le_def.mp le_sup_left a.2⟩ = (a, 0) := by
  apply EquivLike.injective (Subcomodule.supEquivProdOfDisjoint hDisj).symm
  rw [(Subcomodule.supEquivProdOfDisjoint hDisj).symm_apply_apply]; apply Subtype.ext
  rw [Subcomodule.supEquivProdOfDisjoint_symm_apply, ZeroMemClass.coe_zero, add_zero]

private theorem restrict_sup_eq_symm_endRingEquiv {f : Comodule.End R C M}
    {A B : Subcomodule R C M} (hDisj : Disjoint A B)
    (hInvA : IsInvariant f A) (hInvB : IsInvariant f B) :
    restrict f (hInvA.sup hInvB) =
      endRingEquiv (Subcomodule.supEquivProdOfDisjoint hDisj).symm
        (Comodule.prodLift ((restrict f hInvA).comp Comodule.prodFst)
          ((restrict f hInvB).comp Comodule.prodSnd)) := by
  ext z; rw [coe_restrict_apply, endRingEquiv_apply, Comodule.Equiv.symm_symm,
    Subcomodule.supEquivProdOfDisjoint_symm_apply, Comodule.prodLift_apply,
    Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, Comodule.prodFst_apply,
    Comodule.prodSnd_apply, coe_restrict_apply, coe_restrict_apply, ← map_add,
    Subcomodule.supEquivProdOfDisjoint_fst_add_snd]

/-- Direct-sum constructor on `CleanPair f`: gluing `p` with a disjoint `f`-invariant subcomodule
`L` carrying an idempotent `eL : Comodule.End R C L` with `IsUnit (restrict f hInvL - eL)`. -/
noncomputable def supOfDisjoint {f : Comodule.End R C M} (p : CleanPair f)
    {L : Subcomodule R C M} (hDisj : Disjoint p.subcomodule L) (hInvL : IsInvariant f L)
    {eL : Comodule.End R C L} (heL : IsIdempotentElem eL)
    (huL : IsUnit (restrict f hInvL - eL)) : CleanPair f where
  subcomodule := p.subcomodule ⊔ L
  idem := endRingEquiv (Subcomodule.supEquivProdOfDisjoint hDisj).symm
    (Comodule.prodLift (p.idem.comp Comodule.prodFst) (eL.comp Comodule.prodSnd))
  isInvariant := p.isInvariant.sup hInvL
  isIdempotent := by
    exact (isIdempotentElem_prodLift p.isIdempotent heL).map
      (endRingEquiv (Subcomodule.supEquivProdOfDisjoint hDisj).symm)
  isUnit_sub := by
    rw [restrict_sup_eq_symm_endRingEquiv hDisj p.isInvariant hInvL, ← map_sub]
    have hsub : Comodule.prodLift ((restrict f p.isInvariant).comp Comodule.prodFst)
          ((restrict f hInvL).comp Comodule.prodSnd) -
        Comodule.prodLift (p.idem.comp Comodule.prodFst) (eL.comp Comodule.prodSnd) =
        Comodule.prodLift ((restrict f p.isInvariant - p.idem).comp Comodule.prodFst)
          ((restrict f hInvL - eL).comp Comodule.prodSnd) :=
      Comodule.Hom.ext fun _ ↦ Prod.ext rfl rfl
    rw [hsub]
    exact (isUnit_prodLift p.isUnit_sub huL).map
      (endRingEquiv (Subcomodule.supEquivProdOfDisjoint hDisj).symm)

@[simp] theorem supOfDisjoint_subcomodule {f : Comodule.End R C M} (p : CleanPair f)
    {L : Subcomodule R C M} (hDisj : Disjoint p.subcomodule L) (hInvL : IsInvariant f L)
    {eL : Comodule.End R C L} (heL : IsIdempotentElem eL)
    (huL : IsUnit (restrict f hInvL - eL)) :
    (p.supOfDisjoint hDisj hInvL heL huL).subcomodule = p.subcomodule ⊔ L := by rfl

/-- `p` is bounded above by `p.supOfDisjoint hDisj hInvL heL huL` in `CleanPair f`. -/
theorem le_supOfDisjoint {f : Comodule.End R C M} (p : CleanPair f)
    {L : Subcomodule R C M} (hDisj : Disjoint p.subcomodule L) (hInvL : IsInvariant f L)
    {eL : Comodule.End R C L} (heL : IsIdempotentElem eL)
    (huL : IsUnit (restrict f hInvL - eL)) :
    p ≤ p.supOfDisjoint hDisj hInvL heL huL := by
  let φ := Subcomodule.supEquivProdOfDisjoint hDisj; refine ⟨le_sup_left, fun x ↦ ?_⟩
  change (endRingEquiv φ.symm (Comodule.prodLift (p.idem.comp Comodule.prodFst)
    (eL.comp Comodule.prodSnd)) ⟨x.1, Subcomodule.le_def.mp le_sup_left x.2⟩ : M) =
    (p.idem x : M)
  rw [endRingEquiv_apply, Comodule.Equiv.symm_symm, supEquivProdOfDisjoint_apply_left hDisj x,
    Comodule.prodLift_apply, Comodule.Hom.comp_apply, Comodule.Hom.comp_apply,
    Comodule.prodFst_apply, Comodule.prodSnd_apply, map_zero,
    Subcomodule.supEquivProdOfDisjoint_symm_apply, ZeroMemClass.coe_zero, add_zero]

/-- **Maximal clean-pair disjoint kernel lemma (Part A)**: over a flat coalgebra `C` under
`[HasAlphaStar R C M]`, if `p : CleanPair f` is maximal and `Disjoint X p.subcomodule`, then every
`x ∈ X` with `f x ∈ p.subcomodule` satisfies `x = 0`. -/
theorem eq_zero_of_isMax_of_disjoint_of_apply_mem [HasAlphaStar R C M] {f : Comodule.End R C M}
    {p : CleanPair f} (hp : IsMax p) {X : Subcomodule R C M} (hXW : Disjoint X p.subcomodule)
    {x : M} (hx : x ∈ X) (hfx : f x ∈ p.subcomodule) : x = 0 := by
  let W := p.subcomodule; let X' : Subcomodule R C M := orbitSubcomodule R C x
  have hDisj : Disjoint W X' := hXW.symm.mono_right (orbitSubcomodule_le_iff.mpr hx)
  have hfX' : ∀ z ∈ X', f z ∈ W := fun z hz ↦ Subcomodule.map_le_iff.mp
    (by rw [map_orbitSubcomodule]; exact orbitSubcomodule_le_iff.mpr hfx) hz
  have hInvSup : IsInvariant f (W ⊔ X') := isInvariant_iff.mpr fun m hm ↦ by
    obtain ⟨w, hw, z, hz, rfl⟩ := Subcomodule.mem_sup.mp hm; rw [map_add]
    exact add_mem (Subcomodule.le_def.mp le_sup_left (isInvariant_iff.mp p.isInvariant w hw))
      (Subcomodule.le_def.mp le_sup_left (hfX' z hz))
  let φ := Subcomodule.supEquivProdOfDisjoint hDisj
  let eProd : Comodule.End R C (W × X') := Comodule.prodLift (p.idem.comp Comodule.prodFst)
    ((1 : Comodule.End R C X').comp Comodule.prodSnd)
  let eTilde : Comodule.End R C ↥(W ⊔ X') := (endRingEquiv φ).symm eProd
  have heTilde : IsIdempotentElem eTilde :=
    (isIdempotentElem_prodLift p.isIdempotent IsIdempotentElem.one).map (endRingEquiv φ).symm
  let g : Comodule.Hom R C X' W := (f.comp X'.subtype).codRestrict W fun z ↦ by
    rw [Comodule.Hom.comp_apply, X'.subtype_apply]; exact hfX' z.1 z.2
  let u₀ := p.isUnit_sub.unit
  have hConj : endRingEquiv φ (restrict f hInvSup - eTilde) =
      Comodule.prodLift (u₀.val.comp Comodule.prodFst + g.comp Comodule.prodSnd)
        ((-1 : Comodule.End R C X').comp Comodule.prodSnd) := Comodule.Hom.ext fun ⟨w₁, z⟩ ↦ by
    have hf_symm : restrict f hInvSup (φ.symm (w₁, z)) =
        φ.symm (restrict f p.isInvariant w₁ + g z, 0) := Subtype.ext <| by
      rw [coe_restrict_apply, Subcomodule.supEquivProdOfDisjoint_symm_apply,
        Subcomodule.supEquivProdOfDisjoint_symm_apply, map_add, ZeroMemClass.coe_zero, add_zero,
        AddMemClass.coe_add, coe_restrict_apply, Comodule.Hom.codRestrict_apply,
        Comodule.Hom.comp_apply, X'.subtype_apply]
    rw [map_sub, (endRingEquiv φ).apply_symm_apply eProd, Comodule.End.sub_apply,
      endRingEquiv_apply, hf_symm, φ.apply_symm_apply]
    dsimp only [eProd]
    rw [Comodule.prodLift_apply, Comodule.prodLift_apply, Comodule.Hom.comp_apply,
      Comodule.Hom.comp_apply, Comodule.prodFst_apply, Comodule.prodSnd_apply,
      Comodule.End.one_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Comodule.Hom.add_apply, Comodule.Hom.comp_apply,
        Comodule.prodFst_apply, Comodule.prodSnd_apply]
      rw [p.isUnit_sub.unit_spec, Comodule.End.sub_apply]; abel
    · simp only [Prod.snd_sub, zero_sub, Comodule.Hom.comp_apply, Comodule.prodSnd_apply,
        Comodule.End.neg_apply, Comodule.End.one_apply]
  have hBij : Function.Bijective (endRingEquiv φ (restrict f hInvSup - eTilde)) := by
    rw [hConj]; refine ⟨fun ⟨w₁, z₁⟩ ⟨w₂, z₂⟩ h12 ↦ ?_, fun ⟨w', z'⟩ ↦ ?_⟩
    · simp only [Comodule.prodLift_apply, Comodule.Hom.add_apply, Comodule.Hom.comp_apply,
        Comodule.prodFst_apply, Comodule.prodSnd_apply, Comodule.End.neg_apply,
        Comodule.End.one_apply, Prod.mk.injEq, neg_inj] at h12
      obtain ⟨hw, rfl⟩ := h12
      have hw_eq : w₁ = w₂ := by
        simpa only [← Comodule.End.mul_apply, u₀.inv_val, Comodule.End.one_apply] using
          congrArg u₀.inv (add_right_cancel hw)
      exact Prod.ext hw_eq rfl
    · refine ⟨(u₀.inv (w' + g z'), -z'), ?_⟩
      simp only [Comodule.prodLift_apply, Comodule.Hom.add_apply, Comodule.Hom.comp_apply,
        Comodule.prodFst_apply, Comodule.prodSnd_apply, Comodule.End.neg_apply,
        Comodule.End.one_apply, map_neg, neg_neg]
      have hval_inv : u₀.val (u₀.inv (w' + g z')) = w' + g z' := by
        simpa only [Comodule.End.mul_apply, Comodule.End.one_apply] using
          Comodule.Hom.ext_iff.mp u₀.val_inv (w' + g z')
      rw [hval_inv, add_neg_cancel_right]
  have huTilde : IsUnit (restrict f hInvSup - eTilde) := by
    simpa only [RingEquiv.symm_apply_apply] using
      (Comodule.End.isUnit_iff_bijective.mpr hBij).map (endRingEquiv φ).symm
  let q : CleanPair f := ⟨W ⊔ X', eTilde, hInvSup, heTilde, huTilde⟩
  have hpq : p ≤ q := ⟨le_sup_left, fun w ↦ by
    change (eTilde ⟨w.1, Subcomodule.le_def.mp le_sup_left w.2⟩ : M) = (p.idem w : M)
    dsimp only [eTilde, eProd]
    rw [endRingEquiv_symm_apply, supEquivProdOfDisjoint_apply_left hDisj w,
      Comodule.prodLift_apply, Comodule.Hom.comp_apply, Comodule.Hom.comp_apply,
      Comodule.prodFst_apply, Comodule.prodSnd_apply, map_zero,
      Subcomodule.supEquivProdOfDisjoint_symm_apply, ZeroMemClass.coe_zero, add_zero]⟩
  exact Subcomodule.mem_bot.mp (disjoint_iff.mp hXW ▸ Subcomodule.mem_inf.mpr
    ⟨hx, (le_sup_right.trans (subcomodule_mono (hp hpq))) (self_mem_orbitSubcomodule x)⟩)

/-- **Maximal clean-pair disjoint preimage lemma (Part B)**: over a flat coalgebra `C` under
`[HasAlphaStar R C M]`, if `p : CleanPair f` is maximal and `Disjoint X p.subcomodule`, then every
`m ∈ p.subcomodule ⊔ X` with `f m ∈ p.subcomodule` already lies in `p.subcomodule`. -/
theorem mem_of_isMax_of_disjoint_of_apply_mem [HasAlphaStar R C M] {f : Comodule.End R C M}
    {p : CleanPair f} (hp : IsMax p) {X : Subcomodule R C M} (hXW : Disjoint X p.subcomodule)
    {m : M} (hm : m ∈ p.subcomodule ⊔ X) (hfm : f m ∈ p.subcomodule) : m ∈ p.subcomodule := by
  obtain ⟨w, hw, x, hx, rfl⟩ := Subcomodule.mem_sup.mp hm
  have hfx : f x ∈ p.subcomodule := by
    have hsub : f (w + x) - f w ∈ p.subcomodule :=
      sub_mem hfm (isInvariant_iff.mp p.isInvariant w hw)
    rwa [map_add, add_sub_cancel_left] at hsub
  rw [eq_zero_of_isMax_of_disjoint_of_apply_mem hp hXW hx hfx, add_zero]; exact hw

end DirectSumPair
end CleanPair

end Papers.arxiv_2204_03220
