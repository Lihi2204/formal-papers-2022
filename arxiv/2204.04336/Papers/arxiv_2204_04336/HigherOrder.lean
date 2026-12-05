module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04336.Regularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arbitrary-Order Partial Derivatives of `C_f` up to Order `d - 1` (Remark 2)

This module formalizes Remark 2 of Lalancette and Zimmerman (`arXiv:2204.04336`, lines 286–288):
for every $f \in \mathcal{F}_{[0, 1]}$ and every coordinate sequence
`coords : List (Fin d)` of order `coords.length < d`, the iterated partial derivative
$\partial_{\mathrm{coords}} C_f$ exists on the domain
`partialDomain coords = {u ∈ [0, 1]^d : ∀ i ∈ coords, u_i ∈ (0, 1)}`, equals an explicit signed
sum of slice box integrals `higherOrderPartialCopula f coords u`, is continuous on
`partialDomain coords`, and is uniformly bounded by `2 ^ coords.length`.

## Main declarations

* `Papers.arxiv_2204_04336.partialDomain`: domain `{u ∈ [0, 1]^d : ∀ i ∈ coords, u_i ∈ (0, 1)}`.
* `Papers.arxiv_2204_04336.sliceTerm`,
  `Papers.arxiv_2204_04336.partialCopulaTerms`,
  `Papers.arxiv_2204_04336.higherOrderPartialCopula`: symbolic representation of iterated
  partial derivatives of `C_f` as signed sums of slice box integrals with pinned zero coordinates.
* `Papers.arxiv_2204_04336.iteratedPartialCopulaFun`: literal iterated `deriv` partial
  derivative along `coords : List (Fin d)`.
* `Papers.arxiv_2204_04336.hasDerivAt_iteratedPartialCopulaFun`,
  `Papers.arxiv_2204_04336.iteratedPartialCopulaFun_eq_higherOrderPartialCopula`,
  `Papers.arxiv_2204_04336.continuousOn_iteratedPartialCopulaFun`,
  `Papers.arxiv_2204_04336.abs_iteratedPartialCopulaFun_le`: Remark 2 existence, continuity,
  and uniform boundedness for all partial derivatives of `C_f` of order `< d`.

## Source correspondence

Corresponds to `copula_density.tex`, Section 2.2, Remark 2
(lines 286–288).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

private lemma continuous_update_coord_ho {d : ℕ} (u : Fin d → ℝ) (i r : Fin d) :
    Continuous (fun t : ℝ ↦ Function.update u i t r) := by
  by_cases hr : r = i
  · subst hr
    have h : (fun t : ℝ ↦ Function.update u r t r) = id := funext fun t ↦ Function.update_self r t u
    rw [h]
    exact continuous_id
  · have h : (fun t : ℝ ↦ Function.update u i t r) = fun _ ↦ u r :=
      funext fun t ↦ Function.update_of_ne hr t u
    rw [h]
    exact continuous_const

/-! ### 1. Slice Terms and Symbolic Partial Differentiation -/

/-- Domain `{u ∈ [0, 1]^d : ∀ i ∈ coords, u_i ∈ (0, 1)}` for iterated partial derivatives along
`coords : List (Fin d)`. When `coords ≠ []`, this equals `⋂ i ∈ coords, vSet d i`. -/
def partialDomain {d : ℕ} (coords : List (Fin d)) : Set (Fin d → ℝ) :=
  {u : Fin d → ℝ | (∀ r : Fin d, u r ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i ∈ coords, u i ∈ Set.Ioo (0 : ℝ) 1}

/-- Membership characterization for `partialDomain`. -/
@[simp, grind =]
theorem mem_partialDomain {d : ℕ} {coords : List (Fin d)} {u : Fin d → ℝ} :
    u ∈ partialDomain coords ↔
      (∀ r : Fin d, u r ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i ∈ coords, u i ∈ Set.Ioo (0 : ℝ) 1 :=
  Iff.rfl

private lemma update_mem_partialDomain {d : ℕ} {i : Fin d} {tail : List (Fin d)} {u : Fin d → ℝ}
    (hu : u ∈ partialDomain (i :: tail)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Function.update u i t ∈ partialDomain tail := by
  refine ⟨fun r ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hr : r = i
    · subst hr; simp [ht.1.le, ht.2.le]
    · rw [Function.update_of_ne hr]; exact hu.1 r
  · by_cases hk_i : k = i
    · subst hk_i; simp [ht]
    · rw [Function.update_of_ne hk_i]; exact hu.2 k (List.mem_cons_of_mem i hk)

/-- A single slice box integral term `∫_{v ∈ [0, u_J]} c_f(mergeSlice J v (maskZero Z u)) dv`
in which coordinates `Z` have been pinned to `0`. -/
def sliceTerm {d : ℕ} (f : ℝ → ℝ) (J Z : Finset (Fin d)) (u : Fin d → ℝ) : ℝ :=
  sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ if k.1 ∈ Z then 0 else u k.1)

/-- Continuity of `sliceTerm f J Z` on all of `ℝ^d` whenever `J.Nonempty`. -/
theorem continuous_sliceTerm {d : ℕ} {J : Finset (Fin d)} (hJ : J.Nonempty) (Z : Finset (Fin d))
    {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    Continuous (sliceTerm f J Z) := by
  have hleft : Continuous (fun u : Fin d → ℝ ↦ fun r : J ↦ u r.1) :=
    continuous_pi fun r ↦ continuous_apply r.1
  have hright : Continuous (fun u : Fin d → ℝ ↦
      fun k : {i : Fin d // i ∉ J} ↦ if k.1 ∈ Z then 0 else u k.1) := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k.1 ∈ Z
    · refine (continuous_const (y := (0 : ℝ))).congr fun u ↦ ?_; rw [ite_eq_left hk]
    · refine (continuous_apply k.1).congr fun u ↦ ?_; rw [ite_eq_right hk]
  exact (continuous_sliceBoxIntegral hJ hf).comp (hleft.prodMk hright)

/-- Uniform `[0, 1]` bound for `sliceTerm f J Z` whenever `J.Nonempty` and `u ∈ [0, 1]^d`. -/
theorem sliceTerm_mem_Icc {d : ℕ} {J : Finset (Fin d)} (hJ : J.Nonempty) (Z : Finset (Fin d))
    {f : ℝ → ℝ} (hf : IsUnitDensity f) {u : Fin d → ℝ}
    (hu : ∀ r : Fin d, u r ∈ Set.Icc (0 : ℝ) 1) :
    sliceTerm f J Z u ∈ Set.Icc (0 : ℝ) 1 := by
  refine sliceBoxIntegral_mem_Icc hJ hf u (fun r ↦ if r ∈ Z then 0 else u r) fun r _ ↦ hu r

private lemma sliceTerm_eq_maskZero {d : ℕ} {f : ℝ → ℝ} {J Z : Finset (Fin d)}
    (hdisj : Disjoint J Z) (u : Fin d → ℝ) :
    let w : Fin d → ℝ := fun r ↦ if r ∈ Z then 0 else u r
    sliceTerm f J Z u = sliceBoxIntegral J f (fun r ↦ w r.1) (fun k ↦ w k.1) := by
  intro w
  dsimp only [sliceTerm]
  congr 1
  ext r
  have hr : r.1 ∉ Z := Finset.disjoint_left.mp hdisj r.2
  simp [w, hr]

private lemma sliceTerm_eq_copulaOfDensity {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) {u : Fin d → ℝ} (hu : ∀ r : Fin d, u r ∈ Set.Icc (0 : ℝ) 1) :
    sliceTerm f Finset.univ ∅ u =
      copulaOfDensity d hd f hf (fun r ↦ Set.projIcc 0 1 zero_le_one (u r)) := by
  have hm : NeZero d := ⟨by omega⟩
  rw [copulaOfDensity_eq_setIntegral, sliceTerm, sliceBoxIntegral_def]
  let U : Finset (Fin d) := Finset.univ
  let e0 : U ≃ Fin d :=
    { toFun r := r.1
      invFun i := ⟨i, Finset.mem_univ i⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let ψ : (U → ℝ) ≃ᵐ (Fin d → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e0
  have hmp : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) e0
  have hψ_apply : ∀ v : U → ℝ, ∀ i : Fin d, ψ v i = v ⟨i, Finset.mem_univ i⟩ := by
    intro v i
    have hi : i = e0 ⟨i, Finset.mem_univ i⟩ := rfl
    conv_lhs => rw [hi]
    change Equiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e0 v (e0 ⟨i, Finset.mem_univ i⟩) = _
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin d ↦ ℝ) e0 v ⟨i, Finset.mem_univ i⟩
  have hpre : ψ ⁻¹' (Set.univ.pi fun r : Fin d ↦
        Set.Icc (0 : ℝ) ((Set.projIcc 0 1 zero_le_one (u r) : unitInterval) : ℝ)) =
      Set.univ.pi fun r : U ↦ Set.Icc (0 : ℝ) (u r.1) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, hψ_apply]
    refine ⟨fun h r ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h r.1
      rwa [Set.projIcc_of_mem zero_le_one (hu r.1)] at hi
    · have hr := h ⟨i, Finset.mem_univ i⟩
      rwa [Set.projIcc_of_mem zero_le_one (hu i)]
  rw [← hmp.setIntegral_preimage_emb ψ.measurableEmbedding (copulaDensityReal f) _, hpre]
  congr 1 with v
  congr 1
  ext i
  rw [hψ_apply]
  exact mergeSlice_of_mem U v (fun k ↦ if k.1 ∈ ∅ then 0 else u k.1) (Finset.mem_univ i)

/-- Symbolic differentiation step on one `(coeff, J, Z)` term with respect to coordinate `i`. -/
def diffSliceStep {d : ℕ} (i : Fin d) (t : ℤ × Finset (Fin d) × Finset (Fin d)) :
    List (ℤ × Finset (Fin d) × Finset (Fin d)) :=
  if i ∈ t.2.2 then []
  else if i ∈ t.2.1 then [(t.1, t.2.1.erase i, t.2.2)]
  else if hJ : t.2.1.Nonempty then
    let k₀ := t.2.1.min' hJ
    [(t.1, t.2.1.erase k₀, t.2.2), (-t.1, t.2.1.erase k₀, insert k₀ t.2.2)]
  else []

/-- Symbolic partial-derivative expansion of `C_f` along `coords : List (Fin d)`. -/
def partialCopulaTerms (d : ℕ) : List (Fin d) → List (ℤ × Finset (Fin d) × Finset (Fin d))
  | [] => [(1, Finset.univ, ∅)]
  | i :: tail => (partialCopulaTerms d tail).flatMap (diffSliceStep i)

/-- Evaluates a symbolic linear combination of `sliceTerm`s at `u : Fin d → ℝ`. -/
def evalPartialTerms {d : ℕ} (f : ℝ → ℝ) (ts : List (ℤ × Finset (Fin d) × Finset (Fin d)))
    (u : Fin d → ℝ) : ℝ :=
  (ts.map fun t ↦ (t.1 : ℝ) * sliceTerm f t.2.1 t.2.2 u).sum

/-- Explicit formula for the iterated partial derivative of `C_f` along `coords : List (Fin d)`. -/
def higherOrderPartialCopula {d : ℕ} (f : ℝ → ℝ) (coords : List (Fin d)) (u : Fin d → ℝ) : ℝ :=
  evalPartialTerms f (partialCopulaTerms d coords) u

/-- Definitional unfolding of `higherOrderPartialCopula`. -/
theorem higherOrderPartialCopula_def {d : ℕ} (f : ℝ → ℝ) (coords : List (Fin d))
    (u : Fin d → ℝ) :
    higherOrderPartialCopula f coords u = evalPartialTerms f (partialCopulaTerms d coords) u :=
  (rfl)

/-- Literal iterated partial derivative of `C_f` along `coords : List (Fin d)`, defined by nested
single-coordinate `deriv`. -/
def iteratedPartialCopulaFun {d : ℕ} (hd : 2 ≤ d) (f : ℝ → ℝ) (hf : IsUnitDensity f) :
    List (Fin d) → (Fin d → ℝ) → ℝ
  | [], u => copulaOfDensity d hd f hf (fun r ↦ Set.projIcc 0 1 zero_le_one (u r))
  | i :: tail, u =>
      deriv (fun t ↦ iteratedPartialCopulaFun hd f hf tail (Function.update u i t)) (u i)

/-! ### 2. Term Invariants, Differentiability, Continuity, and Uniform Bounds -/

private lemma sliceTerm_hasDerivAt_step {d : ℕ} {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (i : Fin d) (c : ℤ) (J Z : Finset (Fin d)) (hJ2 : 2 ≤ J.card) (hdisj : Disjoint J Z)
    {u : Fin d → ℝ} (hu : ∀ r : Fin d, u r ∈ Set.Icc (0 : ℝ) 1) (hui : u i ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (c : ℝ) * sliceTerm f J Z (Function.update u i t))
      (evalPartialTerms f (diffSliceStep i (c, J, Z)) u) (u i) := by
  by_cases hiZ : i ∈ Z
  · have hconst : (fun t : ℝ ↦ (c : ℝ) * sliceTerm f J Z (Function.update u i t)) =
        fun _ ↦ (c : ℝ) * sliceTerm f J Z u := by
      ext t
      dsimp only [sliceTerm]
      congr 2
      · ext r
        have hri : r.1 ≠ i := fun h ↦ Finset.disjoint_left.mp hdisj r.2 (h ▸ hiZ)
        rw [Function.update_of_ne hri]
      · ext k
        by_cases hk : k.1 ∈ Z
        · simp [hk]
        · have hki : k.1 ≠ i := fun h ↦ hk (h ▸ hiZ)
          simp [hk, Function.update_of_ne hki]
    rw [hconst]
    simpa [diffSliceStep, hiZ, evalPartialTerms] using hasDerivAt_const (u i) _
  · by_cases hiJ : i ∈ J
    · have hJ1 : (J.erase i).Nonempty := by
        have hc : (J.erase i).card = J.card - 1 := Finset.card_erase_of_mem hiJ
        exact Finset.card_pos.mp (by omega)
      have hdisj' : Disjoint (J.erase i) Z := hdisj.mono_left (Finset.erase_subset i J)
      let G : ℝ → ℝ := fun s ↦ sliceTerm f (J.erase i) Z (Function.update u i s)
      have hG_upd : Continuous (fun s : ℝ ↦ Function.update u i s) :=
        continuous_pi fun r ↦ continuous_update_coord_ho u i r
      have hG_cont : Continuous G := (continuous_sliceTerm hJ1 Z hf).comp hG_upd
      have hderiv := intervalIntegral.integral_hasDerivAt_right
        (hG_cont.intervalIntegrable (μ := volume) 0 (u i))
        (hG_cont.stronglyMeasurableAtFilter volume (𝓝 (u i))) hG_cont.continuousAt
      have hGu : G (u i) = sliceTerm f (J.erase i) Z u := by
        simp [G, Function.update_eq_self]
      rw [hGu] at hderiv
      have hev : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, G s) =ᶠ[𝓝 (u i)]
          fun t : ℝ ↦ sliceTerm f J Z (Function.update u i t) := by
        filter_upwards [Ioo_mem_nhds hui.1 hui.2] with t ht
        let wt : Fin d → ℝ := fun r ↦ if r ∈ Z then 0 else Function.update u i t r
        have hterm : sliceTerm f J Z (Function.update u i t) =
            sliceBoxIntegral J f (fun r ↦ wt r.1) (fun k ↦ wt k.1) :=
          sliceTerm_eq_maskZero hdisj (Function.update u i t)
        have hwt_i : wt i = t := by simp [wt, hiZ]
        have hwt_pos : 0 ≤ wt i := by rw [hwt_i]; exact ht.1.le
        rw [hterm, sliceBoxIntegral_split_one J hf i hiJ wt hwt_pos, hwt_i]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hupd_eq : Function.update wt i s =
            fun r ↦ if r ∈ Z then 0 else Function.update u i s r := by
          ext r
          by_cases hr : r = i
          · subst hr; simp [hiZ]
          · simp [wt, hr]
        rw [hupd_eq]
        dsimp only [G]
        exact (sliceTerm_eq_maskZero (f := f) hdisj' (Function.update u i s))
      have hderiv' := (hderiv.congr_of_eventuallyEq hev.symm).const_mul (c : ℝ)
      simpa [diffSliceStep, hiZ, hiJ, evalPartialTerms] using hderiv'
    · have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
      let k₀ : Fin d := J.min' hJ_ne
      have hk₀_mem : k₀ ∈ J := Finset.min'_mem J hJ_ne
      have hk₀_ne : k₀ ≠ i := fun h ↦ hiJ (h ▸ hk₀_mem)
      have hk₀_notZ : k₀ ∉ Z := Finset.disjoint_left.mp hdisj hk₀_mem
      have hJ1 : (J.erase k₀).Nonempty := by
        have hc : (J.erase k₀).card = J.card - 1 := Finset.card_erase_of_mem hk₀_mem
        exact Finset.card_pos.mp (by omega)
      have hdisj1 : Disjoint (J.erase k₀) Z := hdisj.mono_left (Finset.erase_subset k₀ J)
      have hdisj2 : Disjoint (J.erase k₀) (insert k₀ Z) :=
        Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase k₀ J, hdisj1⟩
      let w : Fin d → ℝ := fun r ↦ if r ∈ Z then 0 else u r
      have hwk₀ : w k₀ = u k₀ := by simp [w, hk₀_notZ]
      have hwk₀_nonneg : 0 ≤ w k₀ := by rw [hwk₀]; exact (hu k₀).1
      let g : ℝ → ℝ := fun s ↦
        sliceBoxIntegral (J.erase k₀) f (fun r ↦ w r.1) (fun k ↦ Function.update w k₀ s k.1)
      have hg_cont : Continuous g :=
        (continuous_sliceBoxIntegral hJ1 hf).comp
          (continuous_const.prodMk (continuous_pi fun k ↦ continuous_update_coord_ho w k₀ k.1))
      have hderiv_top : HasDerivAt (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..(w k₀ + δ), g s) (g (w k₀)) 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (g (w k₀ + 0)) (w k₀ + 0) :=
          intervalIntegral.integral_hasDerivAt_right
            (hg_cont.intervalIntegrable (μ := volume) 0 (w k₀ + 0))
            (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (w k₀ + 0))) hg_cont.continuousAt
        let addWk : ℝ → ℝ := fun δ ↦ w k₀ + δ
        have h2 : HasDerivAt addWk 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (w k₀)
        have hc := h1.comp 0 h2
        have heq : (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..(w k₀ + δ), g s) =
            (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) ∘ addWk := rfl
        rw [heq]
        simpa [addWk, add_zero, mul_one] using hc
      have hderiv_bot : HasDerivAt (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..δ, g s) (g 0) 0 :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (μ := volume) 0 0)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hg_cont.continuousAt
      have hderiv_diff : HasDerivAt (fun δ : ℝ ↦ ∫ s in δ..(w k₀ + δ), g s) (g (w k₀) - g 0) 0 := by
        have heq : (fun δ : ℝ ↦ ∫ s in δ..(w k₀ + δ), g s) =
            fun δ : ℝ ↦ (∫ s in (0 : ℝ)..(w k₀ + δ), g s) - ∫ s in (0 : ℝ)..δ, g s := by
          ext δ
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (μ := volume) 0 δ)
            (hg_cont.intervalIntegrable (μ := volume) δ (w k₀ + δ))
          linarith
        rw [heq]
        exact hderiv_top.sub hderiv_bot
      have hk₀_not_J1 : k₀ ∉ J.erase k₀ := Finset.notMem_erase k₀ _
      have hi_not_J1 : i ∉ J.erase k₀ := fun h ↦ hiJ (Finset.mem_of_mem_erase h)
      have hcongr_val : (fun δ : ℝ ↦ sliceTerm f J Z (Function.update u i (u i + δ))) =
          fun δ : ℝ ↦ ∫ s in δ..(w k₀ + δ), g s := by
        ext δ
        have hmask_upd : (fun r ↦ if r ∈ Z then 0 else Function.update u i (u i + δ) r) =
            Function.update w i (w i + δ) := by
          ext r
          by_cases hri : r = i
          · subst hri; simp [w, hiZ]
          · simp [w, hri]
        rw [sliceTerm_eq_maskZero hdisj, hmask_upd]
        let w_δ : Fin d → ℝ := Function.update w i (w i + δ)
        have hw_δ_k₀ : w_δ k₀ = w k₀ := Function.update_of_ne hk₀_ne _ w
        have hsplit := sliceBoxIntegral_split_one J hf k₀ hk₀_mem w_δ (hw_δ_k₀ ▸ hwk₀_nonneg)
        rw [hw_δ_k₀] at hsplit
        rw [hsplit]
        have hinner_eq : ∀ s : ℝ,
            sliceBoxIntegral (J.erase k₀) f (fun r ↦ Function.update w_δ k₀ s r.1)
                (fun m ↦ Function.update w_δ k₀ s m.1) = g (s + δ) := by
          intro s
          have hupd_comm : Function.update w_δ k₀ s =
              Function.update (Function.update w k₀ s) i (Function.update w k₀ s i + δ) := by
            ext r
            by_cases hrk : r = k₀
            · rw [hrk, Function.update_self, Function.update_of_ne hk₀_ne, Function.update_self]
            · by_cases hri : r = i
              · rw [hri, Function.update_of_ne hk₀_ne.symm, Function.update_self]
                dsimp only [w_δ]
                rw [Function.update_self, Function.update_of_ne hk₀_ne.symm]
              · simp [w_δ, hrk, hri]
          rw [hupd_comm, sliceBoxIntegral_shift_outside (J.erase k₀) f k₀ i hk₀_not_J1 hi_not_J1
            (Function.update w k₀ s) δ]
          have hupd_s : Function.update (Function.update w k₀ s) k₀
              (Function.update w k₀ s k₀ + δ) = Function.update w k₀ (s + δ) := by
            ext r; by_cases hrk : r = k₀ <;> simp [hrk]
          rw [hupd_s]
          dsimp only [g]
          congr 1 with r
          have hr : r.1 ≠ k₀ := fun h ↦ hk₀_not_J1 (by simpa [h] using r.2)
          simp [Function.update_of_ne hr]
        change (∫ s in (0 : ℝ)..(w k₀),
            sliceBoxIntegral (J.erase k₀) f (fun r ↦ Function.update w_δ k₀ s r.1)
              (fun m ↦ Function.update w_δ k₀ s m.1)) =
          ∫ s in δ..(w k₀ + δ), g s
        simp_rw [hinner_eq]
        have htr := intervalIntegral.integral_comp_add_right g δ (a := 0) (b := w k₀)
        simp only [zero_add] at htr
        exact htr
      have hg_u : g (w k₀) = sliceTerm f (J.erase k₀) Z u := by
        rw [sliceTerm_eq_maskZero hdisj1 u]
        dsimp only [g]
        rw [Function.update_eq_self]
      have hg_0 : g 0 = sliceTerm f (J.erase k₀) (insert k₀ Z) u := by
        rw [sliceTerm_eq_maskZero hdisj2 u]
        dsimp only [g]
        have hupd0 : Function.update w k₀ 0 = fun r ↦ if r ∈ insert k₀ Z then 0 else u r := by
          ext r
          by_cases hrk : r = k₀
          · subst hrk; simp
          · simp [w, hrk]
        rw [hupd0]
        congr 1 with r
        have hr : r.1 ≠ k₀ := fun h ↦ hk₀_not_J1 (by simpa [h] using r.2)
        simp [w, hr]
      have hshift : HasDerivAt (fun δ : ℝ ↦ sliceTerm f J Z (Function.update u i (u i + δ)))
          (sliceTerm f (J.erase k₀) Z u - sliceTerm f (J.erase k₀) (insert k₀ Z) u) 0 := by
        rw [hcongr_val]
        rwa [hg_u, hg_0] at hderiv_diff
      let subUi : ℝ → ℝ := fun t ↦ t - u i
      have hsub2 : HasDerivAt subUi 1 (u i) := (hasDerivAt_id (u i)).sub_const (u i)
      have hshift' : HasDerivAt (fun δ : ℝ ↦ sliceTerm f J Z (Function.update u i (u i + δ)))
          (sliceTerm f (J.erase k₀) Z u - sliceTerm f (J.erase k₀) (insert k₀ Z) u)
          (subUi (u i)) := by
        dsimp only [subUi]; rw [sub_self]; exact hshift
      have hcomb := (HasDerivAt.comp (u i) hshift' hsub2).const_mul (c : ℝ)
      have heq_fun : ((fun δ : ℝ ↦ sliceTerm f J Z (Function.update u i (u i + δ))) ∘ subUi) =
          fun x : ℝ ↦ sliceTerm f J Z (Function.update u i x) := by
        ext x; simp [subUi, Function.comp_apply]
      rw [heq_fun] at hcomb
      have heq_rhs : evalPartialTerms f (diffSliceStep i (c, J, Z)) u =
          (c : ℝ) * ((sliceTerm f (J.erase k₀) Z u -
            sliceTerm f (J.erase k₀) (insert k₀ Z) u) * 1) := by
        simp [diffSliceStep, hiZ, hiJ, hJ_ne, k₀, evalPartialTerms]; ring
      rw [heq_rhs]
      exact hcomb

private lemma evalPartialTerms_flatMap_hasDerivAt {d : ℕ} {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (i : Fin d) (ts : List (ℤ × Finset (Fin d) × Finset (Fin d)))
    (hts : ∀ t ∈ ts, 2 ≤ t.2.1.card ∧ Disjoint t.2.1 t.2.2)
    {u : Fin d → ℝ} (hu : ∀ r : Fin d, u r ∈ Set.Icc (0 : ℝ) 1) (hui : u i ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ evalPartialTerms f ts (Function.update u i x))
      (evalPartialTerms f (ts.flatMap (diffSliceStep i)) u) (u i) := by
  induction ts with
  | nil =>
    simp only [evalPartialTerms, List.map_nil, List.sum_nil, List.flatMap_nil]
    exact hasDerivAt_const (u i) (0 : ℝ)
  | cons t rest ih =>
    have ht := hts t (List.mem_cons_self)
    have hrest : ∀ s ∈ rest, 2 ≤ s.2.1.card ∧ Disjoint s.2.1 s.2.2 :=
      fun s hs ↦ hts s (List.mem_cons_of_mem t hs)
    have h1 := sliceTerm_hasDerivAt_step hf i t.1 t.2.1 t.2.2 ht.1 ht.2 hu hui
    have h2 := ih hrest
    have hadd := h1.add h2
    have hcongr_lhs : (fun x : ℝ ↦ evalPartialTerms f (t :: rest) (Function.update u i x)) =
        fun x : ℝ ↦ (t.1 : ℝ) * sliceTerm f t.2.1 t.2.2 (Function.update u i x) +
          evalPartialTerms f rest (Function.update u i x) := by
      ext x; simp [evalPartialTerms]
    have hcongr_rhs : evalPartialTerms f ((t :: rest).flatMap (diffSliceStep i)) u =
        evalPartialTerms f (diffSliceStep i t) u +
          evalPartialTerms f (rest.flatMap (diffSliceStep i)) u := by
      simp [evalPartialTerms, List.flatMap_cons]
    rw [hcongr_lhs, hcongr_rhs]
    exact hadd

private lemma partialCopulaTerms_inv {d : ℕ} (coords : List (Fin d)) (hcoords : coords.length < d) :
    ∀ t ∈ partialCopulaTerms d coords,
      t.2.1.card + coords.length = d ∧ Disjoint t.2.1 t.2.2 := by
  induction coords with
  | nil =>
    intro t ht
    simp only [partialCopulaTerms, List.mem_singleton] at ht
    subst ht
    simp
  | cons i tail ih =>
    intro t ht
    have htail : tail.length < d := by simp only [List.length_cons] at hcoords; omega
    simp only [partialCopulaTerms, List.mem_flatMap] at ht
    obtain ⟨s, hs, hts⟩ := ht
    obtain ⟨hcard_s, hdisj_s⟩ := ih htail s hs
    have hcard_pos : 1 ≤ s.2.1.card := by simp only [List.length_cons] at hcoords; omega
    dsimp only [diffSliceStep] at hts
    split_ifs at hts with hiZ hiJ hne
    · simp at hts
    · simp only [List.mem_singleton] at hts
      subst hts
      refine ⟨?_, hdisj_s.mono_left (Finset.erase_subset i s.2.1)⟩
      rw [Finset.card_erase_of_mem hiJ, List.length_cons]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
      have hmin := Finset.min'_mem s.2.1 hne
      rcases hts with rfl | rfl
      · refine ⟨?_, hdisj_s.mono_left (Finset.erase_subset _ s.2.1)⟩
        rw [Finset.card_erase_of_mem hmin, List.length_cons]
        omega
      · refine ⟨?_, Finset.disjoint_insert_right.mpr
            ⟨Finset.notMem_erase _ s.2.1, hdisj_s.mono_left (Finset.erase_subset _ s.2.1)⟩⟩
        rw [Finset.card_erase_of_mem hmin, List.length_cons]
        omega
    · simp at hts

private lemma partialCopulaTerms_abs_sum_le {d : ℕ} (coords : List (Fin d)) :
    ((partialCopulaTerms d coords).map fun t ↦ (|t.1| : ℝ)).sum ≤ 2 ^ coords.length := by
  induction coords with
  | nil => simp [partialCopulaTerms]
  | cons i tail ih =>
    rw [partialCopulaTerms, List.length_cons, pow_succ']
    have hstep : ∀ (ts : List (ℤ × Finset (Fin d) × Finset (Fin d))),
        ((ts.flatMap (diffSliceStep i)).map fun t ↦ (|t.1| : ℝ)).sum ≤
          2 * (ts.map fun t ↦ (|t.1| : ℝ)).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons s rest ihr =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          mul_add]
        have hs : ((diffSliceStep i s).map fun t ↦ (|t.1| : ℝ)).sum ≤ 2 * (|s.1| : ℝ) := by
          dsimp only [diffSliceStep]
          split_ifs <;> simp <;> linarith [abs_nonneg (s.1 : ℝ)]
        linarith
    exact (hstep (partialCopulaTerms d tail)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- **Remark 2 (`copula_density.tex`, lines 286–288), derivative existence and equality**:
for every univariate density `f` and coordinate list `i :: tail` with `(i :: tail).length < d`,
the partial derivative of `iteratedPartialCopulaFun hd f hf tail` along coordinate `i` exists on
`partialDomain (i :: tail)` and equals `higherOrderPartialCopula f (i :: tail) u`. -/
theorem hasDerivAt_iteratedPartialCopulaFun {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    ∀ (coords : List (Fin d)) (_ : coords.length < d),
      (∀ u ∈ partialDomain coords,
        (coords ≠ [] → iteratedPartialCopulaFun hd f hf coords u =
          higherOrderPartialCopula f coords u) ∧
        (∀ a : Fin d, ∀ tail : List (Fin d), coords = a :: tail →
          HasDerivAt (fun t : ℝ ↦ iteratedPartialCopulaFun hd f hf tail (Function.update u a t))
            (higherOrderPartialCopula f (a :: tail) u) (u a))) := by
  intro coords hlen
  induction coords with
  | nil =>
    intro u _
    refine ⟨fun hne ↦ absurd rfl hne, fun a tail heq ↦ nomatch heq⟩
  | cons a tail ih =>
    intro u hu
    have htail_len : tail.length < d := by simp only [List.length_cons] at hlen; omega
    have hih := ih htail_len
    have hev :
        (fun t : ℝ ↦ iteratedPartialCopulaFun hd f hf tail (Function.update u a t)) =ᶠ[𝓝 (u a)]
          fun t : ℝ ↦ higherOrderPartialCopula f tail (Function.update u a t) := by
      have hua : u a ∈ Set.Ioo (0 : ℝ) 1 := hu.2 a List.mem_cons_self
      filter_upwards [Ioo_mem_nhds hua.1 hua.2] with t ht
      have hut : Function.update u a t ∈ partialDomain tail := update_mem_partialDomain hu ht
      cases tail with
      | nil =>
        simp only [iteratedPartialCopulaFun, higherOrderPartialCopula, partialCopulaTerms,
          evalPartialTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
          one_mul, add_zero]
        exact (sliceTerm_eq_copulaOfDensity hd hf hut.1).symm
      | cons b tail' =>
        exact (hih (Function.update u a t) hut).1 (List.cons_ne_nil b tail')
    have hts : ∀ t ∈ partialCopulaTerms d tail, 2 ≤ t.2.1.card ∧ Disjoint t.2.1 t.2.2 := by
      intro t ht
      obtain ⟨hcard, hdisj⟩ := partialCopulaTerms_inv tail htail_len t ht
      simp only [List.length_cons] at hlen
      exact ⟨by omega, hdisj⟩
    have hderiv_poly := evalPartialTerms_flatMap_hasDerivAt hf a (partialCopulaTerms d tail) hts
      hu.1 (hu.2 a List.mem_cons_self)
    change HasDerivAt (fun x : ℝ ↦ higherOrderPartialCopula f tail (Function.update u a x))
      (higherOrderPartialCopula f (a :: tail) u) (u a) at hderiv_poly
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ iteratedPartialCopulaFun hd f hf tail (Function.update u a t))
        (higherOrderPartialCopula f (a :: tail) u) (u a) :=
      hderiv_poly.congr_of_eventuallyEq hev
    refine ⟨fun _ ↦ hderiv.deriv, fun a' tail' heq ↦ ?_⟩
    cases heq
    exact hderiv

/-- Exact formula for `iteratedPartialCopulaFun` on `partialDomain coords` for every order
`coords.length < d`. -/
theorem iteratedPartialCopulaFun_eq_higherOrderPartialCopula {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : IsUnitDensity f) {coords : List (Fin d)} (hlen : coords.length < d)
    {u : Fin d → ℝ} (hu : u ∈ partialDomain coords) :
    iteratedPartialCopulaFun hd f hf coords u = higherOrderPartialCopula f coords u := by
  cases coords with
  | nil =>
    simp only [iteratedPartialCopulaFun, higherOrderPartialCopula, partialCopulaTerms,
      evalPartialTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
      one_mul, add_zero]
    exact (sliceTerm_eq_copulaOfDensity hd hf hu.1).symm
  | cons a tail =>
    exact ((hasDerivAt_iteratedPartialCopulaFun hd hf (a :: tail) hlen u hu).1
      (List.cons_ne_nil a tail))

/-- **Remark 2 (`copula_density.tex`, lines 286–288), global continuity**: for any `coords` with
`coords.length < d`, `higherOrderPartialCopula f coords` is continuous on all of `ℝ^d`. -/
theorem continuous_higherOrderPartialCopula {d : ℕ} {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {coords : List (Fin d)} (hlen : coords.length < d) :
    Continuous (higherOrderPartialCopula f coords) := by
  have hinv := partialCopulaTerms_inv coords hlen
  have hcont_list : ∀ ts : List (ℤ × Finset (Fin d) × Finset (Fin d)),
      (∀ t ∈ ts, t.2.1.Nonempty) → Continuous (evalPartialTerms f ts) := by
    intro ts hts
    induction ts with
    | nil =>
      have hzero : evalPartialTerms (d := d) f [] = fun _ ↦ (0 : ℝ) := by
        ext u; simp [evalPartialTerms]
      rw [hzero]
      exact continuous_const
    | cons t rest ih =>
      have ht_ne : t.2.1.Nonempty := hts t List.mem_cons_self
      have hrest : ∀ s ∈ rest, s.2.1.Nonempty := fun s hs ↦ hts s (List.mem_cons_of_mem t hs)
      have hsum : evalPartialTerms f (t :: rest) =
          fun u ↦ (t.1 : ℝ) * sliceTerm f t.2.1 t.2.2 u + evalPartialTerms f rest u := by
        ext u; simp [evalPartialTerms]
      rw [hsum]
      exact (continuous_const.mul (continuous_sliceTerm ht_ne t.2.2 hf)).add (ih hrest)
  refine hcont_list (partialCopulaTerms d coords) fun t ht ↦ ?_
  have hcard := (hinv t ht).1
  exact Finset.card_pos.mp (by omega)

/-- **Remark 2 (`copula_density.tex`, lines 286–288), continuity**: every iterated partial
derivative of `C_f` of order `< d` is continuous on `partialDomain coords`. -/
theorem continuousOn_iteratedPartialCopulaFun {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) {coords : List (Fin d)} (hlen : coords.length < d) :
    ContinuousOn (iteratedPartialCopulaFun hd f hf coords) (partialDomain coords) :=
  (continuous_higherOrderPartialCopula hf hlen).continuousOn.congr fun _ hu ↦
    iteratedPartialCopulaFun_eq_higherOrderPartialCopula hd hf hlen hu

/-- **Remark 2 (`copula_density.tex`, lines 286–288), uniform boundedness**: for every
`coords` with `coords.length < d` and every `u ∈ partialDomain coords`,
`|iteratedPartialCopulaFun hd f hf coords u| ≤ 2 ^ coords.length`. -/
theorem abs_iteratedPartialCopulaFun_le {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) {coords : List (Fin d)} (hlen : coords.length < d)
    {u : Fin d → ℝ} (hu : u ∈ partialDomain coords) :
    |iteratedPartialCopulaFun hd f hf coords u| ≤ (2 : ℝ) ^ coords.length := by
  rw [iteratedPartialCopulaFun_eq_higherOrderPartialCopula hd hf hlen hu,
    higherOrderPartialCopula_def]
  have hinv := partialCopulaTerms_inv coords hlen
  have hterm_le : ∀ ts : List (ℤ × Finset (Fin d) × Finset (Fin d)),
      (∀ t ∈ ts, t.2.1.Nonempty) →
      |evalPartialTerms f ts u| ≤ (ts.map fun t ↦ (|t.1| : ℝ)).sum := by
    intro ts hts
    induction ts with
    | nil => simp [evalPartialTerms]
    | cons t rest ih =>
      have ht_ne : t.2.1.Nonempty := hts t List.mem_cons_self
      have hrest : ∀ s ∈ rest, s.2.1.Nonempty := fun s hs ↦ hts s (List.mem_cons_of_mem t hs)
      simp only [evalPartialTerms, List.map_cons, List.sum_cons]
      have hslice := sliceTerm_mem_Icc ht_ne t.2.2 hf hu.1
      have hslice_abs : |sliceTerm f t.2.1 t.2.2 u| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hslice.1], hslice.2⟩
      have h1 : |(t.1 : ℝ) * sliceTerm f t.2.1 t.2.2 u| ≤ (|t.1| : ℝ) := by
        have hmul : |(t.1 : ℝ) * sliceTerm f t.2.1 t.2.2 u| ≤ |(t.1 : ℝ)| := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hslice_abs (abs_nonneg _)).trans_eq (mul_one _)
        simpa only [Int.cast_abs] using hmul
      exact (abs_add_le _ _).trans (add_le_add h1 (ih hrest))
  refine (hterm_le (partialCopulaTerms d coords) fun t ht ↦ ?_).trans
    (partialCopulaTerms_abs_sum_le coords)
  exact Finset.card_pos.mp (by have := (hinv t ht).1; omega)

end Papers.arxiv_2204_04336
