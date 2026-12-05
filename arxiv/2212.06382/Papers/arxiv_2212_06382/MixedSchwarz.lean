module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "New
   Orders Among Hilbert Space Operators", arXiv:2212.06382 (v2),
   https://arxiv.org/abs/2212.06382. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Polar CFC Conjugation, Mixed Schwarz Inequalities, and AM–GM Norm Bound

This module establishes the continuous-functional-calculus conjugation identities under the polar
factor `U |T| = T`, Kittaneh's generalized mixed Schwarz inequality, Kato's mixed Schwarz
inequality, and the introductory arithmetic-geometric mean norm inequality `\eqref{eq_amgm_norm}`
for Mohammad Sababheh and Hamid Reza Moradi, *"New orders among Hilbert space operators"*,
`arXiv:2212.06382v2`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard Lean axioms.

## Main declarations

* `spectrum_subset_Ici_of_nonneg`, `quasispectrum_subset_Ici_of_nonneg`,
  `rpow_add_of_nonneg`, `cfc_eq_smul_one_add_cfcₙ_sub`, `cfc_sq_eq`.
* `polarFactor_comp_cfcₙ_comp_adjoint_polarFactor`,
  `polarFactor_comp_cfc_comp_adjoint_polarFactor_le`,
  `polarFactor_comp_rpow_comp_adjoint_polarFactor`,
  `polarFactor_comp_rpow_comp_adjoint_polarFactor_le`.
* `norm_inner_le_of_generalizedMixedSchwarz`, `sq_norm_inner_le_of_generalizedMixedSchwarz`,
  `sq_norm_inner_le_cfc_sq`, `sq_norm_inner_le_modulus`.
* `norm_comp_adjoint_le_half_norm_modulus_sq_add` (`\eqref{eq_amgm_norm}`).

## Source correspondence

* `\eqref{eq_amgm_norm}` (`main.tex:60-62`): `norm_comp_adjoint_le_half_norm_modulus_sq_add`.
* Kato mixed Schwarz (`[7]`, `main.tex:235-236`): `sq_norm_inner_le_modulus`.
* Kittaneh generalized mixed Schwarz (`[3]`, `main.tex:493-498`):
  `norm_inner_le_of_generalizedMixedSchwarz`, `sq_norm_inner_le_cfc_sq`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexConjugate ContinuousMapZero InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2212_06382

section PolarAndSchwarz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a positive operator `A ≥ 0`, its real spectrum is contained in `[0, ∞)`. -/
theorem spectrum_subset_Ici_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    spectrum ℝ A ⊆ Set.Ici (0 : ℝ) :=
  fun _ hx ↦ spectrum_nonneg_of_nonneg hA hx

/-- For a positive operator `A ≥ 0`, its real quasispectrum is contained in `[0, ∞)`. -/
theorem quasispectrum_subset_Ici_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    quasispectrum ℝ A ⊆ Set.Ici (0 : ℝ) :=
  fun x hx ↦ quasispectrum_nonneg_of_nonneg A hA x hx

/-- Real power additivity `A^{x+y} = A^x A^y` for `0 ≤ A` and nonnegative exponents `x, y ≥ 0`
(requiring no invertibility of `A`). -/
theorem rpow_add_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A ^ (x + y) = (A ^ x) ∘L (A ^ y) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [CFC.rpow_zero A hA, one_def, id_comp]
  by_cases hy0 : y = 0
  · subst hy0
    simp [CFC.rpow_zero A hA, one_def, comp_id]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  have hx' : (0 : ℝ≥0) < x := hxpos
  have hy' : (0 : ℝ≥0) < y := hypos
  have hxy' : (0 : ℝ≥0) < x + y := add_pos hx' hy'
  have heq : (x : ℝ) + (y : ℝ) = ((x + y : ℝ≥0) : ℝ) := by simp
  rw [heq, ← CFC.nnrpow_eq_rpow hxy', ← CFC.nnrpow_eq_rpow hx', ← CFC.nnrpow_eq_rpow hy']
  exact CFC.nnrpow_add hx' hy'

/-- Decomposition of unital `cfc h A` into `(h 0) • 1 + cfcₙ (h - h 0) A` for `A ≥ 0` and
`h` continuous on `[0, ∞)`. -/
theorem cfc_eq_smul_one_add_cfcₙ_sub {A : H →L[ℂ] H} (hA : 0 ≤ A) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Ici 0)) :
    cfc h A = (h 0 : ℝ) • (1 : H →L[ℂ] H) + cfcₙ (fun t ↦ h t - h 0) A := by
  have hcs : ContinuousOn h (spectrum ℝ A) := hh.mono (spectrum_subset_Ici_of_nonneg hA)
  have hcq : ContinuousOn (fun t ↦ h t - h 0) (quasispectrum ℝ A) :=
    (hh.sub continuousOn_const).mono (quasispectrum_subset_Ici_of_nonneg hA)
  have h0 : h 0 - h 0 = 0 := sub_self (h 0)
  have hAsa : IsSelfAdjoint A := hA.isSelfAdjoint
  rw [cfcₙ_eq_cfc (a := A) (hf := hcq) (hf0 := h0)]
  have hc0 : ContinuousOn (fun _ : ℝ ↦ h 0) (spectrum ℝ A) := continuousOn_const
  have hc_eq : (h 0 : ℝ) • (1 : H →L[ℂ] H) = cfc (fun _ : ℝ ↦ h 0) A := by
    rw [cfc_const (h 0) A, Algebra.algebraMap_eq_smul_one]
  rw [hc_eq, ← cfc_add A (fun _ : ℝ ↦ h 0) (fun t ↦ h t - h 0) hc0 (hcq.mono (by
    exact fun t ht ↦ quasispectrum_eq_spectrum_union_zero ℝ A ▸ Set.mem_union_left _ ht))]
  refine cfc_congr fun t _ ↦ by ring

/-- Functional calculus `cfc f A ^ 2 = cfc (fun t ↦ f t ^ 2) A` for `IsSelfAdjoint A`. -/
theorem cfc_sq_eq {A : H →L[ℂ] H} (_hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A)) :
    cfc f A ^ 2 = cfc (fun t ↦ f t ^ 2) A := by
  rw [pow_two]
  change cfc f A * cfc f A = cfc (fun t ↦ f t ^ 2) A
  rw [← cfc_mul f f A hf hf]
  exact cfc_congr fun t _ ↦ (sq (f t)).symm

/-- Non-unital functional calculus conjugation under the polar factor:
`U cfcₙ(h, |T|) U^* = cfcₙ(h, |T^*|)` for any `h` continuous on `[0, ∞)` with `h 0 = 0`. -/
theorem polarFactor_comp_cfcₙ_comp_adjoint_polarFactor (T : H →L[ℂ] H) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Ici 0)) (hh0 : h 0 = 0) :
    T.polarFactor ∘L cfcₙ h T.modulus ∘L T.polarFactor† = cfcₙ h (T†).modulus := by
  have hmod : IsSelfAdjoint T.modulus := T.isSelfAdjoint_modulus
  have hmodAdj : IsSelfAdjoint (T†).modulus := (T†).isSelfAdjoint_modulus
  let P : H →L[ℂ] H := T.polarFactor† ∘L T.polarFactor
  have hPT : P ∘L T.modulus = T.modulus := by
    dsimp [P]
    rw [comp_assoc, T.polarFactor_comp_modulus, T.adjoint_polarFactor_comp]
  have hTP : T.modulus ∘L P = T.modulus := by
    have hadj : (P ∘L T.modulus)† = T.modulus† := congrArg ContinuousLinearMap.adjoint hPT
    have hP_sa : P† = P := by
      dsimp [P]
      rw [adjoint_comp, adjoint_adjoint]
    rwa [adjoint_comp, hP_sa, hmod.adjoint_eq] at hadj
  have hcommP : Commute T.modulus P := hTP.trans hPT.symm
  have hPidem : P ∘L P = P := by
    dsimp [P]
    rw [T.adjoint_polarFactor_comp_polarFactor]
    simpa only [← mul_def] using (T.kerᗮ).isIdempotentElem_starProjection.eq
  have hPsa : IsSelfAdjoint P := by
    change P† = P
    dsimp [P]
    rw [adjoint_comp, adjoint_adjoint]
  have hP_cfc : ∀ f : C(quasispectrum ℝ T.modulus, ℝ)₀,
      P ∘L cfcₙHom hmod f = cfcₙHom hmod f := by
    let φ : C(quasispectrum ℝ T.modulus, ℝ)₀ →⋆ₙₐ[ℝ] (H →L[ℂ] H) :=
      { toFun := fun f ↦ P * cfcₙHom hmod f
        map_zero' := by simp
        map_add' := fun f g ↦ by simp [map_add, mul_add]
        map_smul' := fun r f ↦ by simp [map_smul, Algebra.mul_smul_comm]
        map_mul' := fun f g ↦ by
          have hcf : Commute (cfcₙHom hmod f) P :=
            Commute.cfcₙHom hmod hcommP (by simpa [hmod.star_eq] using hcommP) f
          calc
            P * cfcₙHom hmod (f * g) = P * (cfcₙHom hmod f * cfcₙHom hmod g) := by
              rw [map_mul]
            _ = (P * P) * (cfcₙHom hmod f * cfcₙHom hmod g) := by
              rw [mul_def P P, hPidem]
            _ = P * (P * (cfcₙHom hmod f * cfcₙHom hmod g)) := by simp [mul_assoc]
            _ = P * (cfcₙHom hmod f * P * cfcₙHom hmod g) := by
              rw [← mul_assoc P (cfcₙHom hmod f), hcf.eq, mul_assoc]
            _ = (P * cfcₙHom hmod f) * (P * cfcₙHom hmod g) := by simp [mul_assoc]
        map_star' := fun f ↦ by
          have hcf : Commute (cfcₙHom hmod (star f)) P :=
            Commute.cfcₙHom hmod hcommP (by simpa [hmod.star_eq] using hcommP) (star f)
          rw [star_mul, hPsa.star_eq, ← map_star, hcf.eq] }
    have hcontφ : Continuous φ :=
      continuous_const.mul (cfcₙHom_continuous hmod)
    have hid : φ (.id (quasispectrum ℝ T.modulus)) = T.modulus := by
      change P ∘L cfcₙHom hmod (.id _) = T.modulus
      rw [cfcₙHom_id hmod]
      exact hPT
    have heq := cfcₙHom_eq_of_continuous_of_map_id hmod φ hcontφ hid
    intro f
    exact (DFunLike.congr_fun heq f).symm
  let s : Set ℝ := quasispectrum ℝ T.modulus ∪ quasispectrum ℝ (T†).modulus
  have : CompactSpace s := isCompact_iff_compactSpace.mp
    ((quasispectrum.isCompact (𝕜 := ℝ) T.modulus).union
      (quasispectrum.isCompact (𝕜 := ℝ) (T†).modulus))
  have : Fact (0 ∈ s) := ⟨Or.inl Fact.out⟩
  have hs_sub : s ⊆ Set.Ici 0 := Set.union_subset
    (quasispectrum_subset_Ici_of_nonneg T.modulus_nonneg)
    (quasispectrum_subset_Ici_of_nonneg (T†).modulus_nonneg)
  let ι₁ : C(quasispectrum ℝ T.modulus, s)₀ :=
    ⟨⟨Set.inclusion Set.subset_union_left, continuous_id.subtype_map Set.subset_union_left⟩, rfl⟩
  let ι₂ : C(quasispectrum ℝ (T†).modulus, s)₀ :=
    ⟨⟨Set.inclusion Set.subset_union_right, continuous_id.subtype_map Set.subset_union_right⟩,
      rfl⟩
  let ξ : C(s, ℝ)₀ →⋆ₙₐ[ℝ] (H →L[ℂ] H) :=
    { toFun := fun f ↦
        T.polarFactor ∘L cfcₙHom hmod (f.comp ι₁) ∘L T.polarFactor†
      map_zero' := by
        have h0 : ((0 : C(s, ℝ)₀).comp ι₁) = 0 := by ext; rfl
        rw [h0, map_zero]
        simp
      map_add' := fun f g ↦ by
        have hadd : ((f + g).comp ι₁) = f.comp ι₁ + g.comp ι₁ := by ext; rfl
        rw [hadd, map_add]
        simp [comp_add, add_comp]
      map_smul' := fun r f ↦ by
        have hsmul : ((r • f).comp ι₁) = r • f.comp ι₁ := by ext; rfl
        rw [hsmul, map_smul]
        ext x
        simp [Algebra.smul_def]
      map_mul' := fun f g ↦ by
        have hmul : ((f * g).comp ι₁) = f.comp ι₁ * g.comp ι₁ := by ext; rfl
        rw [hmul, map_mul]
        change T.polarFactor ∘L (cfcₙHom hmod (f.comp ι₁) ∘L cfcₙHom hmod (g.comp ι₁)) ∘L
            T.polarFactor† =
          (T.polarFactor ∘L cfcₙHom hmod (f.comp ι₁) ∘L T.polarFactor†) ∘L
            (T.polarFactor ∘L cfcₙHom hmod (g.comp ι₁) ∘L T.polarFactor†)
        have hmid : (T.polarFactor† ∘L T.polarFactor) ∘L cfcₙHom hmod (g.comp ι₁) =
            cfcₙHom hmod (g.comp ι₁) := hP_cfc (g.comp ι₁)
        calc
          T.polarFactor ∘L (cfcₙHom hmod (f.comp ι₁) ∘L cfcₙHom hmod (g.comp ι₁)) ∘L
              T.polarFactor†
            = T.polarFactor ∘L (cfcₙHom hmod (f.comp ι₁) ∘L
                ((T.polarFactor† ∘L T.polarFactor) ∘L cfcₙHom hmod (g.comp ι₁))) ∘L
                T.polarFactor† := by rw [hmid]
          _ = _ := by simp only [comp_assoc]
      map_star' := fun f ↦ by
        have hstar : ((star f).comp ι₁) = star (f.comp ι₁) := by ext; rfl
        rw [hstar, map_star]
        symm
        change (T.polarFactor ∘L cfcₙHom hmod (f.comp ι₁) ∘L T.polarFactor†)† =
          T.polarFactor ∘L (cfcₙHom hmod (f.comp ι₁))† ∘L T.polarFactor†
        rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc] }
  let ζ : C(s, ℝ)₀ →⋆ₙₐ[ℝ] (H →L[ℂ] H) :=
    (cfcₙHom hmodAdj).comp (ContinuousMapZero.nonUnitalStarAlgHom_precomp ℝ ι₂)
  have hcontξ : Continuous ξ := by
    have h1 : Continuous (fun f : C(s, ℝ)₀ ↦ f.comp ι₁) :=
      ContinuousMapZero.continuous_precomp ι₁
    have h2 : Continuous (fun f : C(s, ℝ)₀ ↦ cfcₙHom hmod (f.comp ι₁)) :=
      (cfcₙHom_continuous hmod).comp h1
    have h3 : Continuous (fun A : H →L[ℂ] H ↦ T.polarFactor ∘L A ∘L T.polarFactor†) := by
      change Continuous (fun A : H →L[ℂ] H ↦ (T.polarFactor * A) * T.polarFactor†)
      fun_prop
    exact h3.comp h2
  have hcontζ : Continuous ζ := by
    change Continuous (fun f : C(s, ℝ)₀ ↦ cfcₙHom hmodAdj (f.comp ι₂))
    exact (cfcₙHom_continuous hmodAdj).comp (ContinuousMapZero.continuous_precomp ι₂)
  have hid : ξ (.id s) = ζ (.id s) := by
    change T.polarFactor ∘L cfcₙHom hmod ((ContinuousMapZero.id s).comp ι₁) ∘L
        T.polarFactor† =
      cfcₙHom hmodAdj ((ContinuousMapZero.id s).comp ι₂)
    have hid1 : (ContinuousMapZero.id s).comp ι₁ = .id (quasispectrum ℝ T.modulus) := by
      ext; rfl
    have hid2 : (ContinuousMapZero.id s).comp ι₂ = .id (quasispectrum ℝ (T†).modulus) := by
      ext; rfl
    rw [hid1, hid2, cfcₙHom_id hmod, cfcₙHom_id hmodAdj, ← comp_assoc, T.polarFactor_comp_modulus,
      ← T.modulus_adjoint]
  have heq : ξ = ζ :=
    @ContinuousMapZero.UniqueHom.eq_of_continuous_of_map_id ℝ (H →L[ℂ] H)
      _ _ _ _ _ _ _ _ _ inferInstance inferInstance _ s _ _ ξ ζ hcontξ hcontζ hid
  let fh : C(s, ℝ)₀ := ⟨⟨s.domRestrict h, (hh.mono hs_sub).domRestrict⟩, hh0⟩
  have h1 : cfcₙ h T.modulus = cfcₙHom hmod (fh.comp ι₁) := by
    have hcon : ContinuousOn h (quasispectrum ℝ T.modulus) :=
      hh.mono (quasispectrum_subset_Ici_of_nonneg T.modulus_nonneg)
    rw [cfcₙ_apply h T.modulus hcon hh0 hmod]
    congr 1
  have h2 : cfcₙ h (T†).modulus = cfcₙHom hmodAdj (fh.comp ι₂) := by
    have hcon : ContinuousOn h (quasispectrum ℝ (T†).modulus) :=
      hh.mono (quasispectrum_subset_Ici_of_nonneg (T†).modulus_nonneg)
    rw [cfcₙ_apply h (T†).modulus hcon hh0 hmodAdj]
    congr 1
  rw [h1, h2]
  exact DFunLike.congr_fun heq fh

private lemma polarFactor_comp_adjoint_polarFactor_le_one (T : H →L[ℂ] H) :
    T.polarFactor ∘L T.polarFactor† ≤ (1 : H →L[ℂ] H) := by
  set Q := T.polarFactor ∘L T.polarFactor†
  have hQsa : Q† = Q := by
    dsimp [Q]
    rw [adjoint_comp, adjoint_adjoint]
  have hQidem : Q ∘L Q = Q := by
    dsimp [Q]
    rw [T.polarFactor_comp_adjoint_polarFactor]
    simpa only [← mul_def] using T.range.topologicalClosure.isIdempotentElem_starProjection.eq
  have hsub_eq : (1 - Q)† ∘L (1 - Q) = 1 - Q := by
    rw [map_sub, adjoint_one, hQsa, sub_comp, comp_sub, comp_sub, one_def, id_comp, comp_id,
      hQidem]
    abel
  rw [ContinuousLinearMap.le_def, ← hsub_eq]
  exact isPositive_adjoint_comp_self (1 - Q)

/-- Unital functional calculus conjugation inequality `U cfc(h, |T|) U^* ≤ cfc(h, |T^*|)` for
nonnegative continuous `h` on `[0, ∞)`. -/
theorem polarFactor_comp_cfc_comp_adjoint_polarFactor_le (T : H →L[ℂ] H) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Ici 0)) (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    T.polarFactor ∘L cfc h T.modulus ∘L T.polarFactor† ≤ cfc h (T†).modulus := by
  rw [cfc_eq_smul_one_add_cfcₙ_sub T.modulus_nonneg hh,
    cfc_eq_smul_one_add_cfcₙ_sub (T†).modulus_nonneg hh]
  have hsub : ContinuousOn (fun t ↦ h t - h 0) (Set.Ici 0) := hh.sub continuousOn_const
  have hsub0 : h 0 - h 0 = 0 := sub_self (h 0)
  have hcfcₙ := polarFactor_comp_cfcₙ_comp_adjoint_polarFactor T hsub hsub0
  have hdecomp : T.polarFactor ∘L
      ((h 0 : ℝ) • (1 : H →L[ℂ] H) + cfcₙ (fun t ↦ h t - h 0) T.modulus) ∘L T.polarFactor† =
      (h 0 : ℝ) • (T.polarFactor ∘L T.polarFactor†) +
        cfcₙ (fun t ↦ h t - h 0) (T†).modulus := by
    simp only [add_comp, comp_add, smul_comp, comp_smul, one_def, id_comp, hcfcₙ]
  rw [hdecomp]
  have hU : T.polarFactor ∘L T.polarFactor† ≤ 1 := polarFactor_comp_adjoint_polarFactor_le_one T
  have hsmul : (h 0 : ℝ) • (T.polarFactor ∘L T.polarFactor†) ≤ (h 0 : ℝ) • (1 : H →L[ℂ] H) :=
    smul_le_smul_of_nonneg_left hU (hh_nonneg 0 le_rfl)
  exact add_le_add_left hsmul _

/-- Exact polar conjugation for positive powers `0 < p`: `U |T|^p U^* = |T^*|^p`. -/
theorem polarFactor_comp_rpow_comp_adjoint_polarFactor (T : H →L[ℂ] H) {p : ℝ} (hp : 0 < p) :
    T.polarFactor ∘L (T.modulus ^ p) ∘L T.polarFactor† = (T†).modulus ^ p := by
  have hc : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ici 0) :=
    fun t _ ↦ ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const t p (Or.inr hp.le))
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  lift p to ℝ≥0 using hp.le
  have hp' : (0 : ℝ≥0) < p := hp
  rw [← CFC.nnrpow_eq_rpow hp', ← CFC.nnrpow_eq_rpow hp',
    CFC.nnrpow_eq_cfcₙ_real T.modulus p T.modulus_nonneg,
    CFC.nnrpow_eq_cfcₙ_real (T†).modulus p (T†).modulus_nonneg]
  exact polarFactor_comp_cfcₙ_comp_adjoint_polarFactor T hc h0

/-- Polar conjugation inequality for nonnegative powers `0 ≤ p`: `U |T|^p U^* ≤ |T^*|^p`. -/
theorem polarFactor_comp_rpow_comp_adjoint_polarFactor_le (T : H →L[ℂ] H) {p : ℝ} (hp : 0 ≤ p) :
    T.polarFactor ∘L (T.modulus ^ p) ∘L T.polarFactor† ≤ (T†).modulus ^ p := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [CFC.rpow_zero _ T.modulus_nonneg, CFC.rpow_zero _ (T†).modulus_nonneg, one_def, id_comp]
    exact polarFactor_comp_adjoint_polarFactor_le_one T
  · exact le_of_eq (polarFactor_comp_rpow_comp_adjoint_polarFactor T
      (lt_of_le_of_ne hp (Ne.symm hp0)))

/-- **Generalized mixed Schwarz inequality** (norm form): for `f, g : [0, ∞) → [0, ∞)` continuous
with `f(t) g(t) = t`, `|\langle T x, y\rangle| \le \|f(|T|) x\| \|g(|T^*|) y\|`. -/
theorem norm_inner_le_of_generalizedMixedSchwarz (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (_hf0 : ∀ t ≥ 0, 0 ≤ f t) (_hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t)
    (x y : H) :
    ‖⟪T x, y⟫_ℂ‖ ≤ ‖cfc f T.modulus x‖ * ‖cfc g (T†).modulus y‖ := by
  have hmod : IsSelfAdjoint T.modulus := T.isSelfAdjoint_modulus
  have hmodAdj : IsSelfAdjoint (T†).modulus := (T†).isSelfAdjoint_modulus
  have hfs : ContinuousOn f (spectrum ℝ T.modulus) :=
    hf.mono (spectrum_subset_Ici_of_nonneg T.modulus_nonneg)
  have hgs : ContinuousOn g (spectrum ℝ T.modulus) :=
    hg.mono (spectrum_subset_Ici_of_nonneg T.modulus_nonneg)
  have hgsAdj : ContinuousOn g (spectrum ℝ (T†).modulus) :=
    hg.mono (spectrum_subset_Ici_of_nonneg (T†).modulus_nonneg)
  have hfg_op : cfc g T.modulus ∘L cfc f T.modulus = T.modulus := by
    change cfc g T.modulus * cfc f T.modulus = T.modulus
    rw [← cfc_mul g f T.modulus hgs hfs]
    have hmul : cfc (fun t ↦ g t * f t) T.modulus = cfc (id : ℝ → ℝ) T.modulus := by
      refine cfc_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg T.modulus_nonneg ht
      rw [mul_comm, hfg t ht0, id_eq]
    rw [hmul, cfc_id ℝ T.modulus]
  have hTfac : T = T.polarFactor ∘L cfc g T.modulus ∘L cfc f T.modulus := by
    rw [hfg_op, T.polarFactor_comp_modulus]
  have hg_sa : (cfc g T.modulus)† = cfc g T.modulus :=
    IsSelfAdjoint.adjoint_eq (cfc_predicate g T.modulus)
  have hgAdj_sa : (cfc g (T†).modulus)† = cfc g (T†).modulus :=
    IsSelfAdjoint.adjoint_eq (cfc_predicate g (T†).modulus)
  have hinner : ⟪T x, y⟫_ℂ = ⟪cfc f T.modulus x, cfc g T.modulus ((T.polarFactor†) y)⟫_ℂ := by
    conv_lhs => rw [hTfac]
    simp only [comp_apply]
    rw [← adjoint_inner_right, ← adjoint_inner_right, hg_sa]
  have hcs : ‖⟪T x, y⟫_ℂ‖ ≤ ‖cfc f T.modulus x‖ * ‖cfc g T.modulus ((T.polarFactor†) y)‖ := by
    rw [hinner]
    exact norm_inner_le_norm _ _
  have hg2_norm : ‖cfc g T.modulus ((T.polarFactor†) y)‖ ≤ ‖cfc g (T†).modulus y‖ := by
    have hgsq : ContinuousOn (fun t ↦ g t ^ 2) (Set.Ici 0) := hg.pow 2
    have hgsq0 : ∀ t ≥ 0, 0 ≤ g t ^ 2 := fun t _ ↦ sq_nonneg (g t)
    have hconj := polarFactor_comp_cfc_comp_adjoint_polarFactor_le T hgsq hgsq0
    have hleft :
        (⟪y, (T.polarFactor ∘L cfc (fun t ↦ g t ^ 2) T.modulus ∘L T.polarFactor†) y⟫_ℂ).re =
          ‖cfc g T.modulus ((T.polarFactor†) y)‖ ^ 2 := by
      rw [comp_apply, comp_apply, ← adjoint_inner_left, ← cfc_sq_eq hmod hgs, pow_two]
      change (⟪(T.polarFactor†) y,
        cfc g T.modulus (cfc g T.modulus ((T.polarFactor†) y))⟫_ℂ).re = _
      rw [← adjoint_inner_left (cfc g T.modulus), hg_sa, ← RCLike.re_to_complex]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (cfc g T.modulus ((T.polarFactor†) y))
    have hright : (⟪y, cfc (fun t ↦ g t ^ 2) (T†).modulus y⟫_ℂ).re =
        ‖cfc g (T†).modulus y‖ ^ 2 := by
      rw [← cfc_sq_eq hmodAdj hgsAdj, pow_two]
      change (⟪y, cfc g (T†).modulus (cfc g (T†).modulus y)⟫_ℂ).re = _
      rw [← adjoint_inner_left (cfc g (T†).modulus), hgAdj_sa, ← RCLike.re_to_complex]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (cfc g (T†).modulus y)
    have hre_le :
        (⟪y, (T.polarFactor ∘L cfc (fun t ↦ g t ^ 2) T.modulus ∘L T.polarFactor†) y⟫_ℂ).re ≤
          (⟪y, cfc (fun t ↦ g t ^ 2) (T†).modulus y⟫_ℂ).re :=
      ContinuousLinearMap.re_inner_right_le_of_le hconj y
    have hsq : ‖cfc g T.modulus ((T.polarFactor†) y)‖ ^ 2 ≤ ‖cfc g (T†).modulus y‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (cfc g T.modulus ((T.polarFactor†) y)),
      norm_nonneg (cfc g (T†).modulus y)]
  calc
    ‖⟪T x, y⟫_ℂ‖ ≤ ‖cfc f T.modulus x‖ * ‖cfc g T.modulus ((T.polarFactor†) y)‖ := hcs
    _ ≤ ‖cfc f T.modulus x‖ * ‖cfc g (T†).modulus y‖ := by gcongr

/-- **Generalized mixed Schwarz inequality** (squared norm form). -/
theorem sq_norm_inner_le_of_generalizedMixedSchwarz (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t)
    (x y : H) :
    ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤ ‖cfc f T.modulus x‖ ^ 2 * ‖cfc g (T†).modulus y‖ ^ 2 := by
  have h := norm_inner_le_of_generalizedMixedSchwarz T hf hg hf0 hg0 hfg x y
  calc
    ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤ (‖cfc f T.modulus x‖ * ‖cfc g (T†).modulus y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖cfc f T.modulus x‖ ^ 2 * ‖cfc g (T†).modulus y‖ ^ 2 := mul_pow _ _ 2

/-- **Generalized mixed Schwarz inequality** (inner-product form):
`|\langle T x, y\rangle|^2 \le \langle f(|T|)^2 x, x\rangle \langle g(|T^*|)^2 y, y\rangle`. -/
theorem sq_norm_inner_le_cfc_sq (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t)
    (x y : H) :
    ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤
      (⟪cfc (fun t ↦ f t ^ 2) T.modulus x, x⟫_ℂ).re *
        (⟪cfc (fun t ↦ g t ^ 2) (T†).modulus y, y⟫_ℂ).re := by
  have hfs : ContinuousOn f (spectrum ℝ T.modulus) :=
    hf.mono (spectrum_subset_Ici_of_nonneg T.modulus_nonneg)
  have hgs : ContinuousOn g (spectrum ℝ (T†).modulus) :=
    hg.mono (spectrum_subset_Ici_of_nonneg (T†).modulus_nonneg)
  have hf_sa : (cfc f T.modulus)† = cfc f T.modulus :=
    IsSelfAdjoint.adjoint_eq (cfc_predicate f T.modulus)
  have hg_sa : (cfc g (T†).modulus)† = cfc g (T†).modulus :=
    IsSelfAdjoint.adjoint_eq (cfc_predicate g (T†).modulus)
  have hx : (⟪cfc (fun t ↦ f t ^ 2) T.modulus x, x⟫_ℂ).re = ‖cfc f T.modulus x‖ ^ 2 := by
    rw [← cfc_sq_eq T.isSelfAdjoint_modulus hfs, pow_two]
    change (⟪cfc f T.modulus (cfc f T.modulus x), x⟫_ℂ).re = _
    rw [← adjoint_inner_right (cfc f T.modulus), hf_sa, ← RCLike.re_to_complex]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (cfc f T.modulus x)
  have hy : (⟪cfc (fun t ↦ g t ^ 2) (T†).modulus y, y⟫_ℂ).re =
      ‖cfc g (T†).modulus y‖ ^ 2 := by
    rw [← cfc_sq_eq (T†).isSelfAdjoint_modulus hgs, pow_two]
    change (⟪cfc g (T†).modulus (cfc g (T†).modulus y), y⟫_ℂ).re = _
    rw [← adjoint_inner_right (cfc g (T†).modulus), hg_sa, ← RCLike.re_to_complex]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (cfc g (T†).modulus y)
  rw [hx, hy]
  exact sq_norm_inner_le_of_generalizedMixedSchwarz T hf hg hf0 hg0 hfg x y

/-- **Kato's mixed Schwarz inequality** `[7]`:
`|\langle T x, y\rangle|^2 \le \langle |T| x, x\rangle \langle |T^*| y, y\rangle`. -/
theorem sq_norm_inner_le_modulus (T : H →L[ℂ] H) (x y : H) :
    ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤ (⟪T.modulus x, x⟫_ℂ).re * (⟪(T†).modulus y, y⟫_ℂ).re := by
  have hcont : ContinuousOn Real.sqrt (Set.Ici 0) := Real.continuous_sqrt.continuousOn
  have h0 : ∀ t ≥ 0, 0 ≤ Real.sqrt t := fun t _ ↦ Real.sqrt_nonneg t
  have hmul : ∀ t ≥ 0, Real.sqrt t * Real.sqrt t = t := fun t ht ↦ Real.mul_self_sqrt ht
  have hmain := sq_norm_inner_le_cfc_sq T hcont hcont h0 h0 hmul x y
  have heq1 : cfc (fun t ↦ Real.sqrt t ^ 2) T.modulus = T.modulus := by
    conv_rhs => rw [← cfc_id ℝ T.modulus T.isSelfAdjoint_modulus]
    refine cfc_congr fun t ht ↦ ?_
    exact Real.sq_sqrt (spectrum_nonneg_of_nonneg T.modulus_nonneg ht)
  have heq2 : cfc (fun t ↦ Real.sqrt t ^ 2) (T†).modulus = (T†).modulus := by
    conv_rhs => rw [← cfc_id ℝ (T†).modulus (T†).isSelfAdjoint_modulus]
    refine cfc_congr fun t ht ↦ ?_
    exact Real.sq_sqrt (spectrum_nonneg_of_nonneg (T†).modulus_nonneg ht)
  rwa [heq1, heq2] at hmain

private lemma norm_le_half_norm_of_blockOp_nonneg {P C Q : H →L[ℂ] H}
    (hblk : 0 ≤ ContinuousLinearMap.blockOp P (C†) C Q) :
    ‖C‖ ≤ (2 : ℝ)⁻¹ * ‖ContinuousLinearMap.blockOp P (C†) C Q‖ := by
  set M := ContinuousLinearMap.blockOp P (C†) C Q
  rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro u
  have hu : ∀ v : H, ‖⟪C u, v⟫_ℂ‖ ≤ ((2 : ℝ)⁻¹ * ‖M‖) * ‖u‖ * ‖v‖ := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    by_cases hu0 : u = 0
    · subst hu0; simp
    let u₀ : H := (‖u‖⁻¹ : ℂ) • u
    let v₀ : H := (‖v‖⁻¹ : ℂ) • v
    have hu₀ : ‖u₀‖ = 1 := norm_smul_inv_norm hu0
    have hv₀ : ‖v₀‖ = 1 := norm_smul_inv_norm hv
    obtain ⟨ω, hω_norm, hω_mul⟩ :
        ∃ ω : ℂ, ‖ω‖ = 1 ∧ ⟪C u₀, ω • v₀⟫_ℂ = (‖⟪C u₀, v₀⟫_ℂ‖ : ℂ) := by
      by_cases hc : ⟪C u₀, v₀⟫_ℂ = 0
      · exact ⟨1, by simp, by simp [hc]⟩
      · refine ⟨(‖⟪C u₀, v₀⟫_ℂ‖ : ℂ) / ⟪C u₀, v₀⟫_ℂ, ?_, ?_⟩
        · simp [hc]
        · rw [inner_smul_right, div_mul_cancel₀ _ hc]
    let z₁ : WithLp 2 (H × H) := WithLp.toLp 2 (u₀, ω • v₀)
    let z₂ : WithLp 2 (H × H) := WithLp.toLp 2 (u₀, -(ω • v₀))
    have hz₁_norm : ‖z₁‖ ^ 2 = 2 := by
      have hsq : ‖z₁‖ ^ 2 = ‖u₀‖ ^ 2 + ‖ω • v₀‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        rfl
      rw [hsq, hu₀, norm_smul, hω_norm, hv₀]
      norm_num
    have hpos1 : (⟪z₁, M z₁⟫_ℂ).re ≤ ‖M‖ * 2 := by
      calc
        (⟪z₁, M z₁⟫_ℂ).re ≤ ‖⟪z₁, M z₁⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖z₁‖ * ‖M z₁‖ := norm_inner_le_norm _ _
        _ ≤ ‖z₁‖ * (‖M‖ * ‖z₁‖) := by
          gcongr
          exact M.le_opNorm z₁
        _ = ‖M‖ * ‖z₁‖ ^ 2 := by ring
        _ = ‖M‖ * 2 := by rw [hz₁_norm]
    have hnonneg2 : 0 ≤ (⟪z₂, M z₂⟫_ℂ).re := by
      simpa [RCLike.re_to_complex] using
        ContinuousLinearMap.re_inner_right_le_of_le hblk z₂
    have heq1 : (⟪z₁, M z₁⟫_ℂ).re =
        (⟪u₀, P u₀⟫_ℂ).re + 2 * ‖⟪C u₀, v₀⟫_ℂ‖ + (⟪ω • v₀, Q (ω • v₀)⟫_ℂ).re := by
      have h := ContinuousLinearMap.re_inner_blockOp_adjoint_self P Q C z₁
      simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.re_to_complex] at h
      rw [h, hω_mul]
      simp
    have heq2 : (⟪z₂, M z₂⟫_ℂ).re =
        (⟪u₀, P u₀⟫_ℂ).re - 2 * ‖⟪C u₀, v₀⟫_ℂ‖ + (⟪ω • v₀, Q (ω • v₀)⟫_ℂ).re := by
      have h := ContinuousLinearMap.re_inner_blockOp_adjoint_self P Q C z₂
      simp only [z₂, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.re_to_complex] at h
      have hneg1 : ⟪C u₀, -(ω • v₀)⟫_ℂ = -(‖⟪C u₀, v₀⟫_ℂ‖ : ℂ) := by
        rw [inner_neg_right, hω_mul]
      have hneg2 : ⟪-(ω • v₀), Q (-(ω • v₀))⟫_ℂ = ⟪ω • v₀, Q (ω • v₀)⟫_ℂ := by
        simp [map_neg, inner_neg_left, inner_neg_right]
      rw [h, hneg1, hneg2]
      simp only [Complex.neg_re, Complex.ofReal_re]
      ring
    have hdiff : 4 * ‖⟪C u₀, v₀⟫_ℂ‖ ≤ ‖M‖ * 2 := by linarith
    have hunit : ‖⟪C u₀, v₀⟫_ℂ‖ ≤ (2 : ℝ)⁻¹ * ‖M‖ := by linarith
    have hscale : ‖⟪C u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ * ‖⟪C u₀, v₀⟫_ℂ‖ := by
      simp only [u₀, v₀, map_smul, inner_smul_left, inner_smul_right,
        norm_mul, norm_inv, norm_conj, Complex.norm_real, norm_norm]
      have hne1 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      have hne2 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      calc
        ‖⟪C u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ * (‖u‖⁻¹ * (‖v‖⁻¹ * ‖⟪C u, v⟫_ℂ‖)) := by
          field_simp [hne1, hne2]
        _ = _ := by ring
    rw [hscale]
    calc
      ‖u‖ * ‖v‖ * ‖⟪C u₀, v₀⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ * ((2 : ℝ)⁻¹ * ‖M‖) := by gcongr
      _ = ((2 : ℝ)⁻¹ * ‖M‖) * ‖u‖ * ‖v‖ := by ring
  by_cases hCu : C u = 0
  · rw [hCu, norm_zero]
    positivity
  have h1 := hu (C u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq] at h1
  have hpos : 0 < ‖C u‖ := norm_pos_iff.mpr hCu
  exact le_of_mul_le_mul_right h1 hpos

/-- Operator arithmetic-geometric mean norm inequality (`\eqref{eq_amgm_norm}`):
`\|S T^*\| \le \frac{1}{2} \| |S|^2 + |T|^2 \|`. -/
theorem norm_comp_adjoint_le_half_norm_modulus_sq_add (S T : H →L[ℂ] H) :
    ‖S ∘L T†‖ ≤ (2 : ℝ)⁻¹ * ‖S.modulus ^ 2 + T.modulus ^ 2‖ := by
  have hnorm_eq : ‖S ∘L T†‖ = ‖S.modulus ∘L T.modulus‖ := by
    calc
      ‖S ∘L T†‖ = ‖(S ∘L T†)†‖ := (adjoint.norm_map _).symm
      _ = ‖T ∘L S†‖ := by rw [adjoint_comp, adjoint_adjoint]
      _ = ‖T ∘L S.modulus‖ := (S.norm_comp_modulus T).symm
      _ = ‖(T ∘L S.modulus)†‖ := (adjoint.norm_map _).symm
      _ = ‖S.modulus ∘L T†‖ := by rw [adjoint_comp, S.adjoint_modulus]
      _ = ‖S.modulus ∘L T.modulus‖ := (T.norm_comp_modulus S.modulus).symm
  let X : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp T.modulus S.modulus 0 0
  have hXX_nonneg : 0 ≤ X† ∘L X :=
    nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self X)
  have hXX_eq : X† ∘L X = ContinuousLinearMap.blockOp (T.modulus ^ 2)
      (T.modulus ∘L S.modulus) (S.modulus ∘L T.modulus) (S.modulus ^ 2) := by
    dsimp [X]
    rw [ContinuousLinearMap.adjoint_blockOp, ContinuousLinearMap.blockOp_comp_blockOp]
    simp only [map_zero, T.adjoint_modulus, S.adjoint_modulus, comp_zero,
      add_zero, pow_two]
    rfl
  have hblk_nonneg : 0 ≤ ContinuousLinearMap.blockOp (T.modulus ^ 2)
      ((S.modulus ∘L T.modulus)†) (S.modulus ∘L T.modulus) (S.modulus ^ 2) := by
    have hadj : (S.modulus ∘L T.modulus)† = T.modulus ∘L S.modulus := by
      rw [adjoint_comp, S.adjoint_modulus, T.adjoint_modulus]
    rw [hadj, ← hXX_eq]
    exact hXX_nonneg
  have hXX_adj : X ∘L X† =
      ContinuousLinearMap.blockOp (T.modulus ^ 2 + S.modulus ^ 2) 0 0 0 := by
    dsimp [X]
    rw [ContinuousLinearMap.adjoint_blockOp, ContinuousLinearMap.blockOp_comp_blockOp]
    simp only [map_zero, T.adjoint_modulus, S.adjoint_modulus, zero_comp, comp_zero,
      add_zero, pow_two]
    rfl
  have hnorm_blk : ‖X† ∘L X‖ = ‖S.modulus ^ 2 + T.modulus ^ 2‖ := by
    have h1 : ‖X† ∘L X‖ = ‖X‖ ^ 2 := by
      rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
    have h2 : ‖X ∘L X†‖ = ‖X‖ ^ 2 := by
      calc ‖X ∘L X†‖ = ‖(X†)† ∘L X†‖ := by rw [adjoint_adjoint]
        _ = ‖X†‖ * ‖X†‖ := ContinuousLinearMap.norm_adjoint_comp_self (X†)
        _ = ‖X‖ ^ 2 := by rw [adjoint.norm_map, sq]
    have h3 : ‖X ∘L X†‖ = ‖S.modulus ^ 2 + T.modulus ^ 2‖ := by
      rw [hXX_adj, add_comm (T.modulus ^ 2) (S.modulus ^ 2)]
      apply le_antisymm
      · have hle := ContinuousLinearMap.opNorm_le_sum_blockEntries
          (ContinuousLinearMap.blockOp (S.modulus ^ 2 + T.modulus ^ 2)
            (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H))
        simpa using hle
      · simpa using ContinuousLinearMap.opNorm_blockEntry11_le
          (ContinuousLinearMap.blockOp (S.modulus ^ 2 + T.modulus ^ 2)
            (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H))
    rw [h1, ← h2, h3]
  have hhadj : (S.modulus ∘L T.modulus)† = T.modulus ∘L S.modulus := by
    rw [adjoint_comp, S.adjoint_modulus, T.adjoint_modulus]
  have hC := norm_le_half_norm_of_blockOp_nonneg hblk_nonneg
  rw [hhadj, ← hXX_eq, hnorm_blk] at hC
  rwa [hnorm_eq]

end PolarAndSchwarz

end Papers.arxiv_2212_06382

end
