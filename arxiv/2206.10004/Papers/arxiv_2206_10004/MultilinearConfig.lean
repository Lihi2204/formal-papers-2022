module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2206_10004.HeatTelescoping
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Multilinear Forms Configuration Splitting, Definitions, and Heat Telescoping

This module splits `ConfigSpace k l` at a distinguished vertex `(v, w.succ)`, defines the
auxiliary weight `muWeightDensity` and the multilinear forms `thetaTildeForm`, `thetaForm`, and
`xiForm`, and proves the uniform bounds and heat-equation telescoping identity
`sum_thetaForm_eq_xiForm_sub` under standard Lean axioms.

## Main declarations

- `ConfigRest`, `configSplitEquiv`, `volume_preserving_configSplitEquiv`, `restOrigin`
- `muWeightDensity`, `thetaTildeForm`, `thetaForm`, `xiForm`
- `xiForm_nonneg`, `xiForm_le_one`, `exists_bound_thetaForm_summand_of_Icc`
- `exists_bound_thetaForm_integrand_of_Icc`, `integrable_thetaForm_s_Ioc`
- `sum_thetaForm_eq_xiForm_sub`

## Source correspondence

Formalizes the definitions and telescoping identity of Section 4 in
`main.tex` (Polona Durcik and Mario Stipčić, arXiv:2206.10004v1).

## Formalization Notes

None for the definitions and telescoping identity in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set
open scoped BigOperators ENNReal

/-! ### Measure-Preserving & Basic Helpers -/

section Helpers

private lemma mp_prodAssoc_vol (α β γ : Type*) [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
    [SigmaFinite (volume : Measure β)] [SigmaFinite (volume : Measure γ)] :
    MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)) volume volume :=
  measurePreserving_prodAssoc volume volume volume

private lemma mp_prodComm_vol (α β : Type*) [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)] :
    MeasurePreserving (MeasurableEquiv.prodComm (α := α) (β := β)) volume volume :=
  Measure.measurePreserving_swap

/-- Measurable equivalence `(α × β) × γ ≃ᵐ α × (γ × β)` reordering factors for Fubini steps. -/
def reorgEquiv (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    (α × β) × γ ≃ᵐ α × (γ × β) :=
  (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).trans
    ((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.prodComm (α := β) (β := γ)))

/-- Definitional unfolding of `reorgEquiv`. -/
lemma reorgEquiv_def (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] :
    reorgEquiv α β γ =
      (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).trans
        ((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.prodComm (α := β) (β := γ))) := by
  rfl

/-- Evaluation formula for `reorgEquiv`. -/
@[simp]
lemma reorgEquiv_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (x : (α × β) × γ) :
    reorgEquiv α β γ x = (x.1.1, (x.2, x.1.2)) := by rfl

/-- Evaluation formula for `(reorgEquiv α β γ).symm`. -/
@[simp]
lemma reorgEquiv_symm_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (x : α × (γ × β)) :
    (reorgEquiv α β γ).symm x = ((x.1, x.2.2), x.2.1) := by rfl

/-- `reorgEquiv α β γ` preserves product Lebesgue measure. -/
lemma mp_reorgEquiv_vol (α β γ : Type*) [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    [SigmaFinite (volume : Measure γ)] :
    MeasurePreserving (reorgEquiv α β γ) volume volume :=
  ((MeasurePreserving.id volume).prod (mp_prodComm_vol β γ)).comp (mp_prodAssoc_vol α β γ)

/-- Absolute value commutes with positive-scale rescaling `rescaledKernel`. -/
lemma abs_rescaledKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |rescaledKernel d t φ x| = rescaledKernel d t (fun u ↦ |φ u|) x := by
  rw [rescaledKernel_apply, rescaledKernel_apply, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht _)]

/-- The indicator of `EuclideanSpace.unitCube d` is integrable. -/
lemma integrable_unitCube_ind (d : ℕ) :
    Integrable ((EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ))) := by
  rw [integrable_indicator_iff (EuclideanSpace.measurableSet_unitCube d)]
  exact integrableOn_const (by rw [EuclideanSpace.volume_unitCube]; exact ENNReal.one_ne_top)

/-- The integral of the indicator of `EuclideanSpace.unitCube d` is `1`. -/
lemma integral_unitCube_ind (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
  rw [integral_indicator (EuclideanSpace.measurableSet_unitCube d), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, EuclideanSpace.volume_unitCube, ENNReal.toReal_one]

/-- Measurability of `x ↦ rescaledKernel d t φ x` for continuous `φ`. -/
lemma measurable_rescaledKernel_cont {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (t : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ rescaledKernel d t φ x) :=
  ((hφ.comp (continuous_const_smul _)).const_mul _).measurable

/-- Joint measurability of `(s, x) ↦ rescaledKernel d (s * lam) φ x` for continuous `φ`. -/
lemma measurable_rescaledKernel_scale_cont {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (lam : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ rescaledKernel d (p.1 * lam) φ p.2) := by
  simp_rw [rescaledKernel_apply]
  exact ((measurable_fst.mul measurable_const).pow_const _).mul
    (hφ.measurable.comp (((measurable_fst.mul measurable_const).inv).smul measurable_snd))

end Helpers

/-! ### Configuration Splitting at a Distinguished Vertex `(v, w.succ)` -/

section ConfigSplit

/-- Complementary configuration coordinates to vertex `(v, w.succ)` in `ConfigSpace k l`:
`p.1.1` is the base vertex `x_v^0`, `p.1.2` gives `(x_v^{r.succ})_{r ≠ w}`, and `p.2` gives
`(x_i)_{i ≠ v}`. -/
abbrev ConfigRest {n : ℕ} (k l : Fin n → ℕ) (v : Fin n) (w : Fin (l v)) : Type :=
  (EuclideanSpace ℝ (Fin (k v + 1)) ×
    ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)))) ×
  ((i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)))

/-- Definitional unfolding of `ConfigRest`. -/
lemma ConfigRest_def {n : ℕ} (k l : Fin n → ℕ) (v : Fin n) (w : Fin (l v)) :
    ConfigRest k l v w =
      ((EuclideanSpace ℝ (Fin (k v + 1)) ×
        ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)))) ×
      ((i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)))) :=
  rfl

/-- Product Lebesgue measure on `ConfigRest k l v w` is sigma-finite. -/
lemma sigmaFinite_configRest {n : ℕ} (k l : Fin n → ℕ) (v : Fin n) (w : Fin (l v)) :
    SigmaFinite (volume : Measure (ConfigRest k l v w)) := by
  have h1 : SigmaFinite (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) ×
      ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1))))) := inferInstance
  have h2 : SigmaFinite (volume : Measure ((i : {i : Fin n // i ≠ v}) →
      Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)))) := inferInstance
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Measurable equivalence identifying `EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w`
with `ConfigSpace k l` by inserting the first component at slot `(v, w.succ)`. -/
def configSplitEquiv {n : ℕ} (k l : Fin n → ℕ) (v : Fin n) (w : Fin (l v)) :
    EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ≃ᵐ ConfigSpace k l :=
  let E_v := EuclideanSpace ℝ (Fin (k v + 1))
  let R_v := {r : Fin (l v) // r ≠ w} → E_v
  let O := (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))
  let e_reassoc : E_v × ((E_v × R_v) × O) ≃ᵐ (E_v × (E_v × R_v)) × O :=
    (MeasurableEquiv.prodAssoc (α := E_v) (β := E_v × R_v) (γ := O)).symm.trans
      (MeasurableEquiv.prodCongr
        ((MeasurableEquiv.prodAssoc (α := E_v) (β := E_v) (γ := R_v)).symm.trans
          ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl R_v)).trans
            (MeasurableEquiv.prodAssoc (α := E_v) (β := E_v) (γ := R_v))))
        (MeasurableEquiv.refl O))
  let e_w : E_v × R_v ≃ᵐ (Fin (l v) → E_v) :=
    (Homeomorph.piSplitAt (i := w) (fun _ : Fin (l v) ↦ E_v)).symm.toMeasurableEquiv
  let e_0 : E_v × (Fin (l v) → E_v) ≃ᵐ (Fin (l v + 1) → E_v) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l v + 1) ↦ E_v) 0).symm
  let e_v : (Fin (l v + 1) → E_v) × O ≃ᵐ ConfigSpace k l :=
    (Homeomorph.piSplitAt (i := v)
      (fun i : Fin n ↦ Fin (l i + 1) → EuclideanSpace ℝ (Fin (k i + 1)))).symm.toMeasurableEquiv
  e_reassoc.trans
    (((MeasurableEquiv.refl E_v).prodCongr e_w |>.trans e_0).prodCongr (MeasurableEquiv.refl O)
      |>.trans e_v)

private lemma configSplitEquiv_eq {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (z : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    configSplitEquiv k l v w (z, p) =
      (Equiv.piSplitAt v
        (fun i : Fin n ↦ Fin (l i + 1) → EuclideanSpace ℝ (Fin (k i + 1)))).symm
        (Fin.cons p.1.1
          ((Equiv.piSplitAt w (fun _ : Fin (l v) ↦ EuclideanSpace ℝ (Fin (k v + 1)))).symm
            (z, p.1.2)), p.2) := by
  change (Equiv.piSplitAt v
      (fun i : Fin n ↦ Fin (l i + 1) → EuclideanSpace ℝ (Fin (k i + 1)))).symm
      ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (l v + 1) ↦ EuclideanSpace ℝ (Fin (k v + 1))) 0).symm
        (p.1.1, (Equiv.piSplitAt w _).symm (z, p.1.2)), p.2) = _
  rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]

/-- Evaluating `configSplitEquiv` at `(v, 0)` yields `p.1.1`. -/
@[simp]
lemma configSplitEquiv_apply_self_zero {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (z : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    configSplitEquiv k l v w (z, p) v 0 = p.1.1 := by
  rw [configSplitEquiv_eq]; simp [Equiv.piSplitAt]

/-- Evaluating `configSplitEquiv` at `(v, w.succ)` yields `z`. -/
@[simp]
lemma configSplitEquiv_apply_self_succ_self {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    {w : Fin (l v)} (z : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    configSplitEquiv k l v w (z, p) v w.succ = z := by
  rw [configSplitEquiv_eq]; simp [Equiv.piSplitAt]

/-- Evaluating `configSplitEquiv` at `(v, r.succ)` for `r ≠ w` yields `p.1.2 ⟨r, hr⟩`. -/
@[simp]
lemma configSplitEquiv_apply_self_succ_ne {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (z : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w)
    {r : Fin (l v)} (hr : r ≠ w) :
    configSplitEquiv k l v w (z, p) v r.succ = p.1.2 ⟨r, hr⟩ := by
  rw [configSplitEquiv_eq]; simp [Equiv.piSplitAt, hr]

/-- Evaluating `configSplitEquiv` at `i ≠ v` yields `p.2 ⟨i, hi⟩`. -/
@[simp]
lemma configSplitEquiv_apply_ne {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (z : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w)
    {i : Fin n} (hi : i ≠ v) :
    configSplitEquiv k l v w (z, p) i = p.2 ⟨i, hi⟩ := by
  rw [configSplitEquiv_eq]; simp [Equiv.piSplitAt, hi]

/-- The coordinate split `configSplitEquiv k l v w` preserves Lebesgue measure. -/
theorem volume_preserving_configSplitEquiv {n : ℕ} (k l : Fin n → ℕ) (v : Fin n)
    (w : Fin (l v)) :
    MeasurePreserving (configSplitEquiv k l v w) volume volume := by
  let E_v := EuclideanSpace ℝ (Fin (k v + 1))
  let R_v := {r : Fin (l v) // r ≠ w} → E_v
  let O := (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))
  have mp_inner : MeasurePreserving
      ((MeasurableEquiv.prodAssoc (α := E_v) (β := E_v) (γ := R_v)).symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl R_v)).trans
          (MeasurableEquiv.prodAssoc (α := E_v) (β := E_v) (γ := R_v)))) volume volume :=
    (mp_prodAssoc_vol E_v E_v R_v).comp
      (((mp_prodComm_vol E_v E_v).prod (MeasurePreserving.id volume)).comp
        (mp_prodAssoc_vol E_v E_v R_v).symm)
  have mp_reassoc : MeasurePreserving
      ((MeasurableEquiv.prodAssoc (α := E_v) (β := E_v × R_v) (γ := O)).symm.trans
        (MeasurableEquiv.prodCongr
          ((MeasurableEquiv.prodAssoc (α := E_v) (β := E_v) (γ := R_v)).symm.trans
            ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl R_v)).trans
              (MeasurableEquiv.prodAssoc (α := E_v) (β := E_v) (γ := R_v))))
          (MeasurableEquiv.refl O))) volume volume :=
    (mp_inner.prod (MeasurePreserving.id volume)).comp (mp_prodAssoc_vol E_v (E_v × R_v) O).symm
  have mp_w : MeasurePreserving
      ((Homeomorph.piSplitAt (i := w) (fun _ : Fin (l v) ↦ E_v)).symm.toMeasurableEquiv)
      volume volume :=
    (show MeasurePreserving
        ((Homeomorph.piSplitAt (i := w) (fun _ : Fin (l v) ↦ E_v)).toMeasurableEquiv)
        volume volume
      from TauCeti.measurePreserving_piSplitAt
        (fun _ : Fin (l v) ↦ (volume : Measure E_v)) w).symm
  have mp_0 : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l v + 1) ↦ E_v) 0).symm) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (l v + 1) ↦ E_v) 0).symm
  have mp_v : MeasurePreserving
      ((Homeomorph.piSplitAt (i := v)
        (fun i : Fin n ↦ Fin (l i + 1) →
          EuclideanSpace ℝ (Fin (k i + 1)))).symm.toMeasurableEquiv) volume volume :=
    (show MeasurePreserving
        ((Homeomorph.piSplitAt (i := v)
          (fun i : Fin n ↦ Fin (l i + 1) →
            EuclideanSpace ℝ (Fin (k i + 1)))).toMeasurableEquiv) volume volume
      from TauCeti.measurePreserving_piSplitAt
        (fun i : Fin n ↦ (volume : Measure (Fin (l i + 1) → EuclideanSpace ℝ (Fin (k i + 1)))))
        v).symm
  exact mp_v.comp
    (((mp_0.comp ((MeasurePreserving.id volume).prod mp_w)).prod (MeasurePreserving.id volume)).comp
      mp_reassoc)

/-- Change of variables in Bochner integrals over `ConfigSpace k l` to `(z, p)` via
`configSplitEquiv`. -/
theorem integral_configSpace_eq_configSplit {n : ℕ} (k l : Fin n → ℕ) (v : Fin n)
    (w : Fin (l v)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ConfigSpace k l → E) :
    ∫ x : ConfigSpace k l, f x =
      ∫ zp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
        f (configSplitEquiv k l v w zp) :=
  ((volume_preserving_configSplitEquiv k l v w).integral_comp' f).symm

/-- Base-vertex tuple `(x_1^0, ..., x_n^0)` extracted from `p : ConfigRest k l v w`. -/
def restOrigin {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (p : ConfigRest k l v w) : TargetSpace k :=
  fun i ↦ configSplitEquiv k l v w (0, p) i 0

/-- Definitional unfolding of `restOrigin`. -/
lemma restOrigin_def {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (p : ConfigRest k l v w) :
    restOrigin p = fun i ↦ configSplitEquiv k l v w (0, p) i 0 := by rfl

/-- Evaluating `restOrigin p` at `v` yields `p.1.1`. -/
@[simp]
lemma restOrigin_apply_self {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (p : ConfigRest k l v w) : restOrigin p v = p.1.1 := by simp [restOrigin_def]

/-- Evaluating `restOrigin p` at `i ≠ v` yields `p.2 ⟨i, hi⟩ 0`. -/
@[simp]
lemma restOrigin_apply_ne {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (p : ConfigRest k l v w) {i : Fin n} (hi : i ≠ v) :
    restOrigin p i = p.2 ⟨i, hi⟩ 0 := by simp [restOrigin_def, hi]

/-- `restOrigin p` agrees with the `0`-th vertex of `configSplitEquiv k l v w (z, p)` for every
`z`. -/
lemma configSplitEquiv_origin_eq_restOrigin {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    {w : Fin (l v)} (z : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    (fun i ↦ configSplitEquiv k l v w (z, p) i 0) = restOrigin p := by
  ext i j; by_cases hi : i = v
  · subst hi; simp
  · simp [hi]

/-- Measurability of `restOrigin : ConfigRest k l v w → TargetSpace k`. -/
lemma measurable_restOrigin {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)} :
    Measurable (restOrigin (k := k) (l := l) (v := v) (w := w)) := by
  rw [show restOrigin = fun p : ConfigRest k l v w ↦ fun i ↦ configSplitEquiv k l v w (0, p) i 0 by
    ext p i j; rfl]
  exact Measurable.of_eval fun i ↦ (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp
    ((configSplitEquiv k l v w).measurable.comp (measurable_const.prodMk measurable_id)))

end ConfigSplit

/-! ### Multilinear Forms `thetaTildeForm`, `thetaForm`, and `xiForm` -/

section Definitions

/-- Spatial density of the auxiliary weight `dμ^{(v,w)}_{L,φ,α}` at scale `s`, auxiliary variable
`q`, and complementary configuration `p : ConfigRest k l v w`. -/
def muWeightDensity {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (v : Fin n) (w : Fin (l v))
    (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ) (s : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ)
    (q : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) : ℝ :=
  rescaledKernel (k v + 1) (s * α v 0) φ (p.1.1 - q) *
    (∏ r : {r : Fin (l v) // r ≠ w},
      rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
        (p.1.2 r - p.1.1)) *
    (∏ i : {i : Fin n // i ≠ v},
      prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
        (fun r ↦ p.2 i r.succ - p.2 i 0))

/-- Definitional unfolding of `muWeightDensity`. -/
lemma muWeightDensity_def {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (v : Fin n) (w : Fin (l v))
    (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ) (s : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) :
    muWeightDensity l v w φ s α = fun q p ↦
      rescaledKernel (k v + 1) (s * α v 0) φ (p.1.1 - q) *
        (∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
            (p.1.2 r - p.1.1)) *
        (∏ i : {i : Fin n // i ≠ v},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ p.2 i r.succ - p.2 i 0)) := by rfl

/-- Evaluation formula for `muWeightDensity`. -/
@[grind =]
lemma muWeightDensity_apply {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (v : Fin n) (w : Fin (l v))
    (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ) (s : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ)
    (q : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    muWeightDensity l v w φ s α q p =
      rescaledKernel (k v + 1) (s * α v 0) φ (p.1.1 - q) *
        (∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
            (p.1.2 r - p.1.1)) *
        (∏ i : {i : Fin n // i ≠ v},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ p.2 i r.succ - p.2 i 0)) := by rfl

/-- The multilinear singular oscillatory form `\widetilde{Θ}^{(v,w,m)}_{L,φ,a,b,α}(A)`. -/
def thetaTildeForm {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ) (a b : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) (A : Set (TargetSpace k)) : ℝ :=
  ∫ s in a..b, s⁻¹ *
    ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
      |∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
        (∏ h ∈ Finset.univ.filter (fun h : HypergraphIndex l ↦ h v = w.succ),
          A.indicator (fun _ ↦ (1 : ℝ))
            (simplexProj h (configSplitEquiv k l v w (z, qp.2)))) *
        rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianPartial (k v + 1) m)
          (z - qp.1)| *
      muWeightDensity l v w φ s α qp.1 qp.2

/-- Definitional unfolding of `thetaTildeForm`. -/
lemma thetaTildeForm_def {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ) (a b : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) (A : Set (TargetSpace k)) :
    thetaTildeForm l v w m φ a b α A =
      ∫ s in a..b, s⁻¹ *
        ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
          (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
          |∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
            (∏ h ∈ Finset.univ.filter (fun h : HypergraphIndex l ↦ h v = w.succ),
              A.indicator (fun _ ↦ (1 : ℝ))
                (simplexProj h (configSplitEquiv k l v w (z, qp.2)))) *
            rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianPartial (k v + 1) m)
              (z - qp.1)| *
          muWeightDensity l v w φ s α qp.1 qp.2 := by rfl

/-- The multilinear Laplacian cancellation form `Θ^{(v)}_{L,a,b,α}(A)`. -/
def thetaForm {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (v : Fin n) (a b : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) (A : Set (TargetSpace k)) : ℝ :=
  -∫ s in a..b, s⁻¹ * ∫ x : ConfigSpace k l, hypergraphProdInd A x *
    (prodRescaledGaussianLaplacian (k v + 1) (l v) (fun r ↦ α v r.succ) s (diffConfig x v) *
      ∏ i ∈ Finset.univ.erase v,
        prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))

/-- Definitional unfolding of `thetaForm`. -/
lemma thetaForm_def {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (v : Fin n) (a b : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) (A : Set (TargetSpace k)) :
    thetaForm l v a b α A =
      -∫ s in a..b, s⁻¹ * ∫ x : ConfigSpace k l, hypergraphProdInd A x *
        (prodRescaledGaussianLaplacian (k v + 1) (l v) (fun r ↦ α v r.succ) s (diffConfig x v) *
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i)) := by
  rfl

/-- The Gaussian-smoothed hypergraph counting form `Ξ_{L,a,α}(A)`. -/
def xiForm {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (a : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) (A : Set (TargetSpace k)) : ℝ :=
  ∫ x : ConfigSpace k l, hypergraphProdInd A x *
    ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (diffConfig x i)

/-- Definitional unfolding of `xiForm`. -/
lemma xiForm_def {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (a : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) (A : Set (TargetSpace k)) :
    xiForm l a α A =
      ∫ x : ConfigSpace k l, hypergraphProdInd A x *
        ∏ i : Fin n,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (diffConfig x i) := by rfl

end Definitions

/-! ### Bounds on `xiForm` and Heat-Equation Telescoping for `thetaForm` -/

section XiAndTelescoping

/-- `xiForm l a α A` is nonnegative whenever `0 ≤ a` and all scale weights `α i r` are
nonnegative. -/
theorem xiForm_nonneg {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) {a : ℝ} (ha : 0 ≤ a)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 ≤ α i r) (A : Set (TargetSpace k)) :
    0 ≤ xiForm l a α A := by
  rw [xiForm_def]
  exact integral_nonneg fun x ↦ mul_nonneg (hypergraphProdInd_nonneg A x)
    (Finset.prod_nonneg fun i _ ↦
      prodRescaledGaussian_nonneg (fun r ↦ hα i r.succ) ha (diffConfig x i))

private lemma integrable_originCube_mul_prodGaussian {n : ℕ} (k l : Fin n → ℕ) (a : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) :
    Integrable
      (fun p : TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (p.2 i)) := by
  have h1 : Integrable ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff (measurableSet_unitCubeProd k)]
    exact integrableOn_const (by rw [volume_unitCubeProd]; exact ENNReal.one_ne_top)
  have h2 : Integrable
      (fun y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)) ↦
        ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (y i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod_dep fun i ↦
      integrable_prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a
  exact h1.mul_prod h2

/-- Integrability of the `xiForm` integrand in origin-difference coordinates. -/
lemma integrable_xiForm_originDiff {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) {a : ℝ}
    (ha : 0 < a) {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    Integrable
      (fun p : TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
        hypergraphProdInd A (configOfOriginDiff p.1 p.2) *
          ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (p.2 i)) := by
  have hm1 : Measurable
      (fun p : TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
        hypergraphProdInd A (configOfOriginDiff p.1 p.2)) :=
    (measurable_hypergraphProdInd hAm).comp (measurable_configOfOriginDiff k l)
  have hm2 : Measurable
      (fun p : TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
        ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (p.2 i)) := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    simp_rw [prodRescaledGaussian_apply]
    exact Finset.measurable_prod Finset.univ fun r _ ↦
      (measurable_rescaledKernel_cont (continuous_unitGaussian _) _).comp
        ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp measurable_snd))
  refine (integrable_originCube_mul_prodGaussian k l a α).mono' (hm1.mul hm2).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  have hpg : 0 ≤ ∏ i : Fin n,
      prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (p.2 i) :=
    Finset.prod_nonneg fun i _ ↦
      prodRescaledGaussian_nonneg (fun r ↦ (hα i r.succ).le) ha.le (p.2 i)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hypergraphProdInd_nonneg A _) hpg)]
  have hind := hypergraphProdInd_le_unitCubeProd_origin hA (configOfOriginDiff p.1 p.2)
  simp only [configOfOriginDiff_apply_zero] at hind
  exact mul_le_mul_of_nonneg_right hind hpg

/-- For `0 < a`, positive weights `α`, and measurable `A ⊆ unitCubeProd k`, `xiForm l a α A ≤ 1`. -/
theorem xiForm_le_one {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) {a : ℝ} (ha : 0 < a)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    xiForm l a α A ≤ 1 := by
  rw [xiForm_def, integral_configSpace_eq_integral_originDiff k l]
  simp only [diffConfig_configOfOriginDiff]
  have hle : ∫ p : TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))),
      hypergraphProdInd A (configOfOriginDiff p.1 p.2) *
        ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (p.2 i) ≤
      ∫ p : TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))),
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (p.2 i) := by
    refine integral_mono (integrable_xiForm_originDiff l ha hα hA hAm)
      (integrable_originCube_mul_prodGaussian k l a α) fun p ↦ ?_
    have hind := hypergraphProdInd_le_unitCubeProd_origin hA (configOfOriginDiff p.1 p.2)
    simp only [configOfOriginDiff_apply_zero] at hind
    exact mul_le_mul_of_nonneg_right hind (Finset.prod_nonneg fun i _ ↦
      prodRescaledGaussian_nonneg (fun r ↦ (hα i r.succ).le) ha.le (p.2 i))
  refine hle.trans ?_
  rw [Measure.volume_eq_prod,
    integral_prod_mul (f := (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)))
      (g := fun y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)) ↦
        ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) a (y i)),
    integral_indicator (measurableSet_unitCubeProd k), setIntegral_const, smul_eq_mul, mul_one,
    volume_real_unitCubeProd, integral_fintype_prod_volume_eq_prod]
  rw [Finset.prod_eq_one fun i _ ↦ integral_prodRescaledGaussian (fun r ↦ hα i r.succ) ha, mul_one]

private lemma exists_bound_thetaForm_summand_uniform {n : ℕ} (k l : Fin n → ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) (v : Fin n) :
    ∃ C > 0, ∀ (w : Fin (l v)) {s : ℝ}, s ∈ Set.Icc a b →
      ∀ y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)),
        |(2 * Real.pi * s)⁻¹ *
          ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1)) (y v w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (y v r)) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i))| ≤
          C * ∏ i : Fin n,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) := by
  have hb : 0 < b := ha.trans_le hab
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have h1_rt : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  let c_s : Fin n → ℝ := fun i ↦ (Real.sqrt 2 * b / a) ^ ((k i + 1 : ℕ) : ℝ)
  have hcs : ∀ i, 0 < c_s i := fun i ↦ by dsimp [c_s]; positivity
  let c_l : ℝ := 2 * Real.pi * ((k v + 1 : ℕ) : ℝ) + 8 * Real.pi
  have hc_l : 0 < c_l := by dsimp [c_l]; positivity
  refine ⟨(2 * Real.pi * a)⁻¹ * (c_l * ∏ i : Fin n, c_s i ^ l i),
    mul_pos (by positivity) (mul_pos hc_l (Finset.prod_pos fun i _ ↦ pow_pos (hcs i) _)), ?_⟩
  intro w s hs y
  have hs_pos : 0 < s := ha.trans_le hs.1
  have hs_max : s ≤ Real.sqrt 2 * b := hs.2.trans (le_mul_of_one_le_left hb.le h1_rt)
  have hker : ∀ (i : Fin n) (r : Fin (l i)),
      rescaledKernel (k i + 1) (s * α i r.succ) (unitGaussian (k i + 1)) (y i r) ≤
        c_s i * rescaledKernel (k i + 1) (Real.sqrt 2 * b * α i r.succ)
          (unitGaussian (k i + 1)) (y i r) := fun i r ↦ by
    have h := rescaledKernel_unitGaussian_le_of_Icc (d := k i + 1) (mul_pos ha (hα i r.succ))
      (mul_le_mul_of_nonneg_right hs.1 (hα i r.succ).le)
      (mul_le_mul_of_nonneg_right hs_max (hα i r.succ).le) (y i r)
    rwa [show Real.sqrt 2 * b * α i r.succ / (a * α i r.succ) = Real.sqrt 2 * b / a by
      field_simp [(hα i r.succ).ne']] at h
  have hw := abs_rescaledKernel_unitGaussianLaplacian_le_of_Icc (d := k v + 1)
    (mul_pos ha (hα v w.succ)) (mul_le_mul_of_nonneg_right hs.1 (hα v w.succ).le)
    (mul_le_mul_of_nonneg_right hs.2 (hα v w.succ).le) (y v w)
  rw [show Real.sqrt 2 * (b * α v w.succ) / (a * α v w.succ) = Real.sqrt 2 * b / a by
    field_simp [(hα v w.succ).ne'], ← mul_assoc (Real.sqrt 2) b] at hw
  have herase : ∏ r ∈ Finset.univ.erase w,
      rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (y v r) ≤
      c_s v ^ (l v - 1) * ∏ r ∈ Finset.univ.erase w,
        rescaledKernel (k v + 1) (Real.sqrt 2 * b * α v r.succ)
          (unitGaussian (k v + 1)) (y v r) := by
    calc _ ≤ ∏ r ∈ Finset.univ.erase w, (c_s v *
          rescaledKernel (k v + 1) (Real.sqrt 2 * b * α v r.succ)
            (unitGaussian (k v + 1)) (y v r)) :=
        Finset.prod_le_prod₀ (fun r _ ↦ rescaledKernel_nonneg
          (mul_pos hs_pos (hα v r.succ)).le unitGaussian_nonneg _) fun r _ ↦ hker v r
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_fin]
  have hpow : c_s v * c_s v ^ (l v - 1) = c_s v ^ l v := by
    have h1 : 1 ≤ l v := Nat.pos_of_ne_zero (Fin.pos w).ne'
    conv_rhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_comm]
  have hpr : rescaledKernel (k v + 1) (Real.sqrt 2 * b * α v w.succ)
        (unitGaussian (k v + 1)) (y v w) *
      ∏ r ∈ Finset.univ.erase w, rescaledKernel (k v + 1) (Real.sqrt 2 * b * α v r.succ)
        (unitGaussian (k v + 1)) (y v r) =
      prodRescaledGaussian (k v + 1) (l v) (fun r ↦ α v r.succ) (Real.sqrt 2 * b) (y v) := by
    rw [prodRescaledGaussian_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
  have hv_bd : |rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1))
        (y v w) *
      ∏ r ∈ Finset.univ.erase w,
        rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (y v r)| ≤
      c_l * c_s v ^ l v *
        prodRescaledGaussian (k v + 1) (l v) (fun r ↦ α v r.succ) (Real.sqrt 2 * b) (y v) := by
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun (r : Fin (l v)) _ ↦
      rescaledKernel_nonneg (mul_pos hs_pos (hα v r.succ)).le unitGaussian_nonneg _)]
    calc _ ≤ (c_l * c_s v * rescaledKernel (k v + 1) (Real.sqrt 2 * b * α v w.succ)
            (unitGaussian (k v + 1)) (y v w)) *
          (c_s v ^ (l v - 1) * ∏ r ∈ Finset.univ.erase w,
            rescaledKernel (k v + 1) (Real.sqrt 2 * b * α v r.succ)
              (unitGaussian (k v + 1)) (y v r)) :=
        mul_le_mul hw herase (Finset.prod_nonneg fun (r : Fin (l v)) _ ↦
          rescaledKernel_nonneg (mul_pos hs_pos (hα v r.succ)).le unitGaussian_nonneg _)
          (mul_nonneg (mul_nonneg hc_l.le (hcs v).le)
            (rescaledKernel_nonneg (mul_pos (mul_pos hrt hb) (hα v w.succ)).le
              unitGaussian_nonneg _))
      _ = c_l * (c_s v * c_s v ^ (l v - 1)) *
            (rescaledKernel (k v + 1) (Real.sqrt 2 * b * α v w.succ)
                (unitGaussian (k v + 1)) (y v w) *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (k v + 1) (Real.sqrt 2 * b * α v r.succ)
                  (unitGaussian (k v + 1)) (y v r)) := by ring
      _ = c_l * c_s v ^ l v *
            prodRescaledGaussian (k v + 1) (l v) (fun r ↦ α v r.succ)
              (Real.sqrt 2 * b) (y v) := by rw [hpow, hpr]
  have hfac : ∀ i : Fin n,
      prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i) ≤
        c_s i ^ l i *
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) := by
    intro i; simp only [prodRescaledGaussian_apply]
    calc ∏ r : Fin (l i), rescaledKernel (k i + 1) (s * α i r.succ) (unitGaussian (k i + 1)) (y i r)
        ≤ ∏ r : Fin (l i), (c_s i * rescaledKernel (k i + 1) (Real.sqrt 2 * b * α i r.succ)
            (unitGaussian (k i + 1)) (y i r)) :=
          Finset.prod_le_prod₀ (fun r _ ↦ rescaledKernel_nonneg (mul_pos hs_pos (hα i r.succ)).le
            unitGaussian_nonneg _) fun r _ ↦ hker i r
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hoth : ∏ i ∈ Finset.univ.erase v,
        prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i) ≤
      (∏ i ∈ Finset.univ.erase v, c_s i ^ l i) *
        ∏ i ∈ Finset.univ.erase v,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) := by
    calc _ ≤ ∏ i ∈ Finset.univ.erase v, (c_s i ^ l i *
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i)) :=
          Finset.prod_le_prod₀
            (fun i _ ↦ prodRescaledGaussian_nonneg (fun r ↦ (hα i r.succ).le) hs_pos.le _)
            fun i _ ↦ hfac i
      _ = _ := Finset.prod_mul_distrib
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (by positivity)),
    abs_of_nonneg (Finset.prod_nonneg fun (i : Fin n) _ ↦
      prodRescaledGaussian_nonneg (fun r ↦ (hα i r.succ).le) hs_pos.le _)]
  have hinv : (2 * Real.pi * s)⁻¹ ≤ (2 * Real.pi * a)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hs.1 (by positivity))
  calc _ ≤ (2 * Real.pi * a)⁻¹ *
          ((c_l * c_s v ^ l v *
            prodRescaledGaussian (k v + 1) (l v) (fun r ↦ α v r.succ) (Real.sqrt 2 * b) (y v)) *
          ((∏ i ∈ Finset.univ.erase v, c_s i ^ l i) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i))) :=
        mul_le_mul hinv (mul_le_mul hv_bd hoth
          (Finset.prod_nonneg fun (i : Fin n) _ ↦
            prodRescaledGaussian_nonneg (fun r ↦ (hα i r.succ).le) hs_pos.le _)
          (mul_nonneg (mul_nonneg hc_l.le (pow_nonneg (hcs v).le _))
            (prodRescaledGaussian_nonneg (fun r ↦ (hα v r.succ).le) (mul_pos hrt hb).le _)))
          (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun (i : Fin n) _ ↦
            prodRescaledGaussian_nonneg (fun r ↦ (hα i r.succ).le) hs_pos.le _))
          (by positivity)
    _ = (2 * Real.pi * a)⁻¹ * (c_l * (c_s v ^ l v * ∏ i ∈ Finset.univ.erase v, c_s i ^ l i)) *
          (prodRescaledGaussian (k v + 1) (l v) (fun r ↦ α v r.succ) (Real.sqrt 2 * b) (y v) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ)
                (Real.sqrt 2 * b) (y i)) := by ring
    _ = (2 * Real.pi * a)⁻¹ * (c_l * ∏ i : Fin n, c_s i ^ l i) *
          ∏ i : Fin n,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) := by
        rw [Finset.mul_prod_erase Finset.univ (fun i ↦ c_s i ^ l i) (Finset.mem_univ v),
          Finset.mul_prod_erase Finset.univ
            (fun i ↦ prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ)
              (Real.sqrt 2 * b) (y i)) (Finset.mem_univ v)]

/-- Single-`w` uniform bound on the `thetaForm` spatial summand over `s ∈ Icc a b`. -/
lemma exists_bound_thetaForm_summand_of_Icc {n : ℕ} (k l : Fin n → ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (v : Fin n) (w : Fin (l v)) :
    ∃ C > 0, ∀ {s : ℝ}, s ∈ Set.Icc a b →
      ∀ y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)),
        |(2 * Real.pi * s)⁻¹ *
          ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1)) (y v w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (y v r)) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i))| ≤
          C * ∏ i : Fin n,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_thetaForm_summand_uniform k l ha hab hα v
  exact ⟨C, hC, fun hs y ↦ hbd w hs y⟩

/-- Uniform bound on the `thetaForm` spatial integrand over `s ∈ Icc a b`. -/
lemma exists_bound_thetaForm_integrand_of_Icc {n : ℕ} (k l : Fin n → ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) (v : Fin n) :
    ∃ C > 0, ∀ {s : ℝ}, s ∈ Set.Icc a b →
      ∀ y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)),
        |(2 * Real.pi * s)⁻¹ *
          (prodRescaledGaussianLaplacian (k v + 1) (l v) (fun r ↦ α v r.succ) s (y v) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i))| ≤
          C * ∏ i : Fin n,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_thetaForm_summand_uniform k l ha hab hα v
  refine ⟨((l v : ℝ) + 1) * C, mul_pos (by positivity) hC, fun {s} hs y ↦ ?_⟩
  have hsum : (2 * Real.pi * s)⁻¹ *
      (prodRescaledGaussianLaplacian (k v + 1) (l v) (fun r ↦ α v r.succ) s (y v) *
        ∏ i ∈ Finset.univ.erase v,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i)) =
      ∑ w : Fin (l v), (2 * Real.pi * s)⁻¹ *
        ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1)) (y v w) *
          ∏ r ∈ Finset.univ.erase w,
            rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (y v r)) *
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i)) := by
    simp_rw [prodRescaledGaussianLaplacian_apply, Finset.sum_mul, Finset.mul_sum]
  rw [hsum]
  calc |∑ w : Fin (l v), (2 * Real.pi * s)⁻¹ *
          ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1)) (y v w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (y v r)) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i))|
      ≤ ∑ w : Fin (l v), |(2 * Real.pi * s)⁻¹ *
          ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1)) (y v w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (y v r)) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (y i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin (l v), C * ∏ i : Fin n,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) :=
        Finset.sum_le_sum fun w _ ↦ hbd w hs y
    _ = (l v : ℝ) * (C * ∏ i : Fin n,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ ((l v : ℝ) + 1) * C * ∏ i : Fin n,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) := by
        have hnn : 0 ≤ C * ∏ i : Fin n,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) (Real.sqrt 2 * b) (y i) :=
          mul_nonneg hC.le (Finset.prod_nonneg fun i _ ↦
            prodRescaledGaussian_nonneg (fun r ↦ (hα i r.succ).le)
              (mul_pos (Real.sqrt_pos.2 zero_lt_two) (ha.trans_le hab)).le _)
        rw [mul_assoc ((l v : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_right (by linarith) hnn

/-- Joint integrability on `(uIoc a b) × Q` of the `thetaForm` derivative kernel in `(s, q)`. -/
lemma integrable_thetaForm_F_joint {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A)
    (z : Fin n) :
    Integrable
      (fun sq : ℝ × (TargetSpace k ×
          ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)))) ↦
        hypergraphProdInd A (configOfOriginDiff sq.2.1 sq.2.2) *
          ((2 * Real.pi * sq.1)⁻¹ *
            (prodRescaledGaussianLaplacian (k z + 1) (l z) (fun r ↦ α z r.succ) sq.1 (sq.2.2 z) *
              ∏ i ∈ Finset.univ.erase z,
                prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) sq.1 (sq.2.2 i))))
      ((volume.restrict (Set.uIoc a b)).prod volume) := by
  let Q := TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)))
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨C, _, hbd⟩ := exists_bound_thetaForm_integrand_of_Icc k l ha hab hα z
  have hdom_q := (integrable_xiForm_originDiff l (mul_pos (Real.sqrt_pos.2 zero_lt_two) hb)
    hα hA hAm).const_mul C
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hdom : Integrable (fun sq : ℝ × Q ↦
      C * (hypergraphProdInd A (configOfOriginDiff sq.2.1 sq.2.2) *
        ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ)
          (Real.sqrt 2 * b) (sq.2.2 i)))
      ((volume.restrict (Set.uIoc a b)).prod (volume : Measure Q)) :=
    ((integrable_const (1 : ℝ)).mul_prod hdom_q).congr (ae_of_all _ fun _ ↦ one_mul _)
  have hm_F : Measurable (fun sq : ℝ × Q ↦
      hypergraphProdInd A (configOfOriginDiff sq.2.1 sq.2.2) *
        ((2 * Real.pi * sq.1)⁻¹ *
          (prodRescaledGaussianLaplacian (k z + 1) (l z) (fun r ↦ α z r.succ) sq.1 (sq.2.2 z) *
            ∏ i ∈ Finset.univ.erase z,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) sq.1 (sq.2.2 i)))) := by
    refine ((measurable_hypergraphProdInd hAm).comp
      ((measurable_configOfOriginDiff k l).comp measurable_snd)).mul
      (((measurable_const.mul measurable_fst).inv).mul (Measurable.mul ?_ ?_))
    · simp_rw [prodRescaledGaussianLaplacian_apply]
      exact Finset.measurable_sum _ fun w _ ↦
        ((measurable_rescaledKernel_scale_cont (continuous_unitGaussianLaplacian _) _).comp
          (measurable_fst.prodMk ((measurable_pi_apply w).comp
            ((measurable_pi_apply z).comp (measurable_snd.comp measurable_snd))))).mul
          (Finset.measurable_prod _ fun r _ ↦
            (measurable_rescaledKernel_scale_cont (continuous_unitGaussian _) _).comp
              (measurable_fst.prodMk ((measurable_pi_apply r).comp
                ((measurable_pi_apply z).comp (measurable_snd.comp measurable_snd)))))
    · refine Finset.measurable_prod _ fun i _ ↦ ?_
      simp_rw [prodRescaledGaussian_apply]
      exact Finset.measurable_prod _ fun r _ ↦
        (measurable_rescaledKernel_scale_cont (continuous_unitGaussian _) _).comp
          (measurable_fst.prodMk ((measurable_pi_apply r).comp
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  refine hdom.mono' hm_F.aestronglyMeasurable ?_
  have hae_s : ∀ᵐ sq ∂(volume.restrict (Set.uIoc a b)).prod (volume : Measure Q),
      sq.1 ∈ Set.Icc a b := by
    refine Measure.quasiMeasurePreserving_fst.ae ?_
    rw [ae_iff, Measure.restrict_apply' measurableSet_uIoc, Set.uIoc_of_le hab]
    have hemp : {s | ¬s ∈ Set.Icc a b} ∩ Set.Ioc a b = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ioc, mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2 h3
      exact h1 h2.le h3
    rw [hemp, measure_empty]
  filter_upwards [hae_s] with ⟨s, q⟩ hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hypergraphProdInd_nonneg A _)]
  calc _ ≤ hypergraphProdInd A (configOfOriginDiff q.1 q.2) *
          (C * ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ)
            (Real.sqrt 2 * b) (q.2 i)) :=
        mul_le_mul_of_nonneg_left (hbd hs q.2) (hypergraphProdInd_nonneg A _)
    _ = _ := by ring

/-- Integrability of the `thetaForm` outer scale integrand over `Set.Ioc a b`. -/
lemma integrable_thetaForm_s_Ioc {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (v : Fin n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    IntegrableOn (fun s : ℝ ↦ -(s⁻¹ * ∫ x : ConfigSpace k l, hypergraphProdInd A x *
      (prodRescaledGaussianLaplacian (k v + 1) (l v) (fun r ↦ α v r.succ) s (diffConfig x v) *
        ∏ i ∈ Finset.univ.erase v,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))))
      (Set.Ioc a b) := by
  have hjoint := integrable_thetaForm_F_joint l ha hab hα hA hAm v
  rw [IntegrableOn, ← Set.uIoc_of_le hab]
  have hint_s := hjoint.integral_prod_left.const_mul (-(2 * Real.pi))
  refine hint_s.congr (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [integral_configSpace_eq_integral_originDiff k l, ← integral_const_mul,
    ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  simp only [diffConfig_configOfOriginDiff, mul_inv]
  field_simp [Real.pi_ne_zero]

/-- **Heat-equation telescoping identity for `thetaForm` and `xiForm`.** For `0 < a ≤ b`, positive
weights `α`, and measurable `A ⊆ unitCubeProd k`,
`∑ z : Fin n, thetaForm l z a b α A = 2 * π * (xiForm l a α A - xiForm l b α A)`. -/
theorem sum_thetaForm_eq_xiForm_sub {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    ∑ z : Fin n, thetaForm l z a b α A =
      2 * Real.pi * (xiForm l a α A - xiForm l b α A) := by
  have hb : 0 < b := ha.trans_le hab
  let Q := TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)))
  let F_z : Fin n → ℝ → Q → ℝ := fun z s q ↦
    hypergraphProdInd A (configOfOriginDiff q.1 q.2) *
      ((2 * Real.pi * s)⁻¹ *
        (prodRescaledGaussianLaplacian (k z + 1) (l z) (fun r ↦ α z r.succ) s (q.2 z) *
          ∏ i ∈ Finset.univ.erase z,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (q.2 i)))
  have hdiff : ∀ (q : Q) (s : ℝ), s ∈ Set.uIcc a b →
      HasDerivAt
        (fun τ ↦ hypergraphProdInd A (configOfOriginDiff q.1 q.2) *
          ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) τ (q.2 i))
        (∑ z : Fin n, F_z z s q) s := by
    intro q s hs
    rw [Set.uIcc_of_le hab] at hs
    refine ((HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i τ ↦ prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) τ (q.2 i))
      (fun i _ ↦ hasDerivAt_prodRescaledGaussian (fun r ↦ hα i r.succ) (ha.trans_le hs.1)
        (q.2 i))).const_mul _).congr_deriv ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [F_z, smul_eq_mul]; ring
  have hcont_rk : ∀ {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous φ →
      ∀ (lam : ℝ), 0 < lam → ∀ x : EuclideanSpace ℝ (Fin d),
        ContinuousOn (fun s : ℝ ↦ rescaledKernel d (s * lam) φ x) (Set.Icc a b) := by
    intro d φ hφ lam hlam x; simp_rw [rescaledKernel_apply]
    have hlin : ContinuousOn (fun s : ℝ ↦ s * lam) (Set.Icc a b) :=
      (continuous_id.mul continuous_const).continuousOn
    exact (hlin.rpow_const fun s hs ↦ Or.inl (mul_pos (ha.trans_le hs.1) hlam).ne').mul
      (hφ.comp_continuousOn ((hlin.inv₀ fun s hs ↦
        (mul_pos (ha.trans_le hs.1) hlam).ne').smul continuousOn_const))
  have hF_int_s : ∀ (z : Fin n) (q : Q), IntervalIntegrable (fun s ↦ F_z z s q) volume a b := by
    intro z q; refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
    have hinv : ContinuousOn (fun s : ℝ ↦ (2 * Real.pi * s)⁻¹) (Set.Icc a b) :=
      (continuous_const.mul continuous_id).continuousOn.inv₀ fun s hs ↦
        (mul_pos (mul_pos zero_lt_two Real.pi_pos) (ha.trans_le hs.1)).ne'
    refine continuousOn_const.mul (hinv.mul (ContinuousOn.mul ?_ ?_))
    · simp_rw [prodRescaledGaussianLaplacian_apply]
      exact continuousOn_finsetSum _ fun w _ ↦
        (hcont_rk (continuous_unitGaussianLaplacian _) _ (hα z w.succ) _).mul
          (continuousOn_finsetProd _ fun r _ ↦
            hcont_rk (continuous_unitGaussian _) _ (hα z r.succ) _)
    · refine continuousOn_finsetProd _ fun i _ ↦ ?_
      simp_rw [prodRescaledGaussian_apply]
      exact continuousOn_finsetProd _ fun r _ ↦
        hcont_rk (continuous_unitGaussian _) _ (hα i r.succ) _
  have hF_joint : ∀ z : Fin n, Integrable (Function.uncurry (F_z z))
      ((volume.restrict (Set.uIoc a b)).prod (volume : Measure Q)) := fun z ↦
    integrable_thetaForm_F_joint l ha hab hα hA hAm z
  have hint_q_int : ∀ z : Fin n, Integrable (fun q : Q ↦ ∫ s in a..b, F_z z s q) := fun z ↦ by
    refine ((hF_joint z).norm.integral_prod_right).mono' ?_ (ae_of_all _ fun q ↦ ?_)
    · simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]
      exact (hF_joint z).aestronglyMeasurable.prod_swap.integral_prod_right'.const_mul _
    · dsimp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
      exact norm_integral_le_integral_norm _
  have hterm_z : ∀ z : Fin n,
      ∫ q : Q, (∫ s in a..b, F_z z s q) = -(2 * Real.pi)⁻¹ * thetaForm l z a b α A := fun z ↦ by
    rw [(intervalIntegral_integral_swap (hF_joint z)).symm, thetaForm_def]
    have heq_s : ∀ s : ℝ, ∫ q : Q, F_z z s q =
        (2 * Real.pi)⁻¹ * (s⁻¹ * ∫ x : ConfigSpace k l, hypergraphProdInd A x *
          (prodRescaledGaussianLaplacian (k z + 1) (l z) (fun r ↦ α z r.succ) s (diffConfig x z) *
            ∏ i ∈ Finset.univ.erase z,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))) := by
      intro s
      rw [integral_configSpace_eq_integral_originDiff k l, ← integral_const_mul,
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun q ↦ by
        simp only [F_z, diffConfig_configOfOriginDiff, mul_inv]; ring)
    simp_rw [heq_s, intervalIntegral.integral_const_mul]; ring
  have hxi_sub : xiForm l b α A - xiForm l a α A =
      ∑ z : Fin n, -(2 * Real.pi)⁻¹ * thetaForm l z a b α A := by
    rw [xiForm_def, xiForm_def, integral_configSpace_eq_integral_originDiff k l,
      integral_configSpace_eq_integral_originDiff k l]
    simp only [diffConfig_configOfOriginDiff]
    rw [← integral_sub (integrable_xiForm_originDiff l hb hα hA hAm)
      (integrable_xiForm_originDiff l ha hα hA hAm)]
    calc _ = ∫ q : Q, ∑ z : Fin n, ∫ s in a..b, F_z z s q := by
            refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
            dsimp only
            rw [← intervalIntegral.integral_finsetSum (f := fun z s ↦ F_z z s q)
              (fun z _ ↦ hF_int_s z q),
              intervalIntegral.integral_eq_sub_of_hasDerivAt (hdiff q) ?_]
            convert IntervalIntegrable.sum Finset.univ fun z _ ↦ hF_int_s z q using 1
            ext s; simp only [Finset.sum_apply]
      _ = ∑ z : Fin n, ∫ q : Q, ∫ s in a..b, F_z z s q :=
            integral_finsetSum Finset.univ fun z _ ↦ hint_q_int z
      _ = _ := Finset.sum_congr rfl fun z _ ↦ hterm_z z
  rw [← Finset.mul_sum] at hxi_sub
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  calc ∑ z : Fin n, thetaForm l z a b α A
      = (-2 * Real.pi) * (-(2 * Real.pi)⁻¹ * ∑ z : Fin n, thetaForm l z a b α A) := by
        field_simp [hpi]
    _ = (-2 * Real.pi) * (xiForm l b α A - xiForm l a α A) := by rw [← hxi_sub]
    _ = 2 * Real.pi * (xiForm l a α A - xiForm l b α A) := by ring

end XiAndTelescoping

end Papers.arxiv_2206_10004

end
end
