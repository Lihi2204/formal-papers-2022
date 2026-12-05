/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaratheodoryPropagator
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Strict.Basic

/-!
# Continuous-Time Periodic Floquet Skew-Product Flow and Time Reversal

Defines the phase shift on `AddCircle T`, the period-invariant propagator `propagatorAt`,
the monodromy operator `monodromyAt`, the linear skew-product flow `skewFlow` (`\eqref{aug_hom}`),
and the time-reversed generator `timeReverse` with its propagator and monodromy identities.

## Main declarations

- `Papers.arxiv_2212_05308.phaseShift`, `Papers.arxiv_2212_05308.phaseShift_def`,
  `Papers.arxiv_2212_05308.phaseShift_add`, `Papers.arxiv_2212_05308.continuous_phaseShift`
- `Papers.arxiv_2212_05308.timeReverse`, `Papers.arxiv_2212_05308.timeReverse_apply`,
  `Papers.arxiv_2212_05308.locallyIntegrable_timeReverse`,
  `Papers.arxiv_2212_05308.periodic_timeReverse`
- `Papers.arxiv_2212_05308.propagatorAt`, `Papers.arxiv_2212_05308.propagatorAt_add`,
  `Papers.arxiv_2212_05308.continuous_propagatorAt`,
  `Papers.arxiv_2212_05308.continuous_propagatorAt_symm`
- `Papers.arxiv_2212_05308.monodromyAt`, `Papers.arxiv_2212_05308.continuous_monodromyAt`,
  `Papers.arxiv_2212_05308.continuous_monodromyAt_symm`,
  `Papers.arxiv_2212_05308.monodromyAt_eq_conj`,
  `Papers.arxiv_2212_05308.monodromyAt_equiv_eq_conj`,
  `Papers.arxiv_2212_05308.monodromyAt_conj_propagator`
- `Papers.arxiv_2212_05308.skewFlow`, `Papers.arxiv_2212_05308.skewFlow_add`,
  `Papers.arxiv_2212_05308.continuous_skewFlow`
- `Papers.arxiv_2212_05308.l1LinearPropagator_timeReverse`,
  `Papers.arxiv_2212_05308.monodromyAt_timeReverse`,
  `Papers.arxiv_2212_05308.monodromyAt_timeReverse_zero`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 3 (`lines 499–526`, `\eqref{aug_hom}`): `phaseShift`, `propagatorAt`, `monodromyAt`,
    `skewFlow`, `monodromyAt_eq_conj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter MeasureTheory Set Topology
open scoped Topology

/-! ### Phase shift on `AddCircle T` -/

section PhaseShift

/-- The phase shift flow `\theta(t; \tau) = \tau + (t \bmod T)` on `AddCircle T`. -/
def phaseShift (T t : ℝ) (τ : AddCircle T) : AddCircle T := τ + (t : AddCircle T)

theorem phaseShift_def (T t : ℝ) (τ : AddCircle T) :
    phaseShift T t τ = τ + (t : AddCircle T) := by rfl

@[simp] theorem phaseShift_zero (T : ℝ) (τ : AddCircle T) : phaseShift T 0 τ = τ := by
  rw [phaseShift_def, AddCircle.coe_zero, add_zero]

@[simp] theorem phaseShift_coe (T t s : ℝ) :
    phaseShift T t (s : AddCircle T) = ((t + s : ℝ) : AddCircle T) := by
  rw [phaseShift_def, ← AddCircle.coe_add, add_comm]

/-- Group law for `phaseShift`. -/
theorem phaseShift_add (T t₁ t₂ : ℝ) (τ : AddCircle T) :
    phaseShift T (t₁ + t₂) τ = phaseShift T t₁ (phaseShift T t₂ τ) := by
  rw [phaseShift_def, phaseShift_def, phaseShift_def, AddCircle.coe_add,
    add_comm (t₁ : AddCircle T), ← add_assoc]

@[simp] theorem phaseShift_period (T : ℝ) (τ : AddCircle T) : phaseShift T T τ = τ := by
  rw [phaseShift_def, AddCircle.coe_period, add_zero]

@[simp] theorem phaseShift_int_mul (T : ℝ) (k : ℤ) (τ : AddCircle T) :
    phaseShift T (k * T) τ = τ := by
  rw [phaseShift_def, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
    add_zero]

/-- Joint continuity of `phaseShift T` on `ℝ × AddCircle T`. -/
theorem continuous_phaseShift (T : ℝ) :
    Continuous (fun p : ℝ × AddCircle T ↦ phaseShift T p.1 p.2) :=
  continuous_snd.add ((AddCircle.continuous_mk' T).comp continuous_fst)

end PhaseShift

/-! ### Time-reversed generator -/

section TimeReverseGen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-reversed generator `t ↦ -A (-t)`. -/
def timeReverse (A : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := -A (-t)

@[simp] theorem timeReverse_apply (A : ℝ → E →L[ℝ] E) (t : ℝ) :
    timeReverse A t = -A (-t) := by rfl

/-- Time reversal preserves local integrability on `ℝ`. -/
theorem locallyIntegrable_timeReverse {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume) :
    LocallyIntegrable (timeReverse A) volume := by
  have hmap : Measure.map (Homeomorph.neg ℝ) volume = volume :=
    (Measure.measurePreserving_neg volume).map_eq
  exact ((locallyIntegrable_map_homeomorph (Homeomorph.neg ℝ)).mp (hmap.symm ▸ hA)).neg

/-- Time reversal preserves `T`-periodicity. -/
theorem periodic_timeReverse {A : ℝ → E →L[ℝ] E} {T : ℝ} (hper : Function.Periodic A T) :
    Function.Periodic (timeReverse A) T := fun t ↦ by
  simp only [timeReverse_apply, neg_add_rev]
  rw [add_comm (-T) (-t), ← sub_eq_add_neg, hper.sub_eq (-t)]

end TimeReverseGen

/-! ### Skew-product flow and monodromy -/

section SkewProductFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section SkewDefs

variable (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
  (T : ℝ) (hper : Function.Periodic A T)
include A hA T hper

/-- Periodicity of `s ↦ ODE.l1LinearPropagatorEquiv A hA (t + s) s` with period `T`. -/
theorem periodic_l1LinearPropagatorEquiv_add (t : ℝ) :
    Function.Periodic (fun s : ℝ ↦ ODE.l1LinearPropagatorEquiv A hA (t + s) s) T := by
  intro s; ext x
  change ODE.l1LinearPropagator A (t + (s + T)) (s + T) x = ODE.l1LinearPropagator A (t + s) s x
  rw [← add_assoc, ODE.l1LinearPropagator_add_period hA hper (t + s) s]

/-- Period-invariant propagator equivalence `U_A(t + τ, τ) : E ≃L[ℝ] E` on `AddCircle T`. -/
noncomputable def propagatorAt (t : ℝ) (τ : AddCircle T) : E ≃L[ℝ] E :=
  (periodic_l1LinearPropagatorEquiv_add A hA T hper t).lift τ

theorem propagatorAt_def (t : ℝ) (τ : AddCircle T) :
    propagatorAt A hA T hper t τ =
      (periodic_l1LinearPropagatorEquiv_add A hA T hper t).lift τ := by rfl

@[simp] theorem propagatorAt_coe (t s : ℝ) :
    propagatorAt A hA T hper t (s : AddCircle T) = ODE.l1LinearPropagatorEquiv A hA (t + s) s :=
  (periodic_l1LinearPropagatorEquiv_add A hA T hper t).lift_coe s

@[simp] theorem propagatorAt_zero (τ : AddCircle T) : propagatorAt A hA T hper 0 τ = 1 := by
  induction τ using QuotientAddGroup.induction_on with | H s => simp

/-- Cocycle group law for `propagatorAt`. -/
theorem propagatorAt_add (t₁ t₂ : ℝ) (τ : AddCircle T) :
    propagatorAt A hA T hper (t₁ + t₂) τ =
      propagatorAt A hA T hper t₁ (phaseShift T t₂ τ) * propagatorAt A hA T hper t₂ τ := by
  induction τ using QuotientAddGroup.induction_on with
  | H s =>
    rw [propagatorAt_coe, phaseShift_coe, propagatorAt_coe, propagatorAt_coe,
      show t₁ + (t₂ + s) = (t₁ + t₂) + s by ring]
    exact (ODE.l1LinearPropagatorEquiv_mul A hA ((t₁ + t₂) + s) (t₂ + s) s).symm

/-- Joint continuity of `(t, τ) ↦ (propagatorAt A hA T hper t τ : E →L[ℝ] E)`. -/
theorem continuous_propagatorAt :
    Continuous (fun p : ℝ × AddCircle T ↦ (propagatorAt A hA T hper p.1 p.2 : E →L[ℝ] E)) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (QuotientAddGroup.mk : ℝ → AddCircle T)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff]
  exact ((ODE.continuous_l1LinearPropagator hA).comp
    ((continuous_fst.add continuous_snd).prodMk continuous_snd)).congr fun p ↦ by simp [Prod.map]

/-- Joint continuity of `(t, τ) ↦ ((propagatorAt A hA T hper t τ).symm : E →L[ℝ] E)`. -/
theorem continuous_propagatorAt_symm :
    Continuous (fun p : ℝ × AddCircle T ↦
      ((propagatorAt A hA T hper p.1 p.2).symm : E →L[ℝ] E)) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (QuotientAddGroup.mk : ℝ → AddCircle T)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff]
  exact ((ODE.continuous_l1LinearPropagator hA).comp
    (continuous_snd.prodMk (continuous_fst.add continuous_snd))).congr fun p ↦ by simp [Prod.map]

/-- The period-invariant monodromy operator `U_A(T + τ, τ) : E ≃L[ℝ] E` on `AddCircle T`. -/
noncomputable def monodromyAt (τ : AddCircle T) : E ≃L[ℝ] E := propagatorAt A hA T hper T τ

theorem monodromyAt_def (τ : AddCircle T) :
    monodromyAt A hA T hper τ = propagatorAt A hA T hper T τ := by rfl

@[simp] theorem monodromyAt_coe (s : ℝ) :
    monodromyAt A hA T hper (s : AddCircle T) = ODE.l1LinearPropagatorEquiv A hA (T + s) s := by
  rw [monodromyAt_def, propagatorAt_coe]

/-- At phase `0`, `monodromyAt` equals `ODE.l1LinearPropagatorEquiv A hA T 0`. -/
theorem monodromyAt_zero :
    monodromyAt A hA T hper 0 = ODE.l1LinearPropagatorEquiv A hA T 0 := by
  simpa only [AddCircle.coe_zero, add_zero] using monodromyAt_coe A hA T hper 0

/-- Integer-period power law for `propagatorAt` in terms of `monodromyAt`. -/
theorem propagatorAt_int_mul (k : ℤ) (τ : AddCircle T) :
    propagatorAt A hA T hper (k * T) τ = (monodromyAt A hA T hper τ) ^ k := by
  induction τ using QuotientAddGroup.induction_on with
  | H s => rw [propagatorAt_coe, monodromyAt_coe, ODE.l1LinearPropagatorEquiv_int_mul_add hA hper]

/-- Continuity of `τ ↦ (monodromyAt A hA T hper τ : E →L[ℝ] E)` on `AddCircle T`. -/
theorem continuous_monodromyAt :
    Continuous (fun τ : AddCircle T ↦ (monodromyAt A hA T hper τ : E →L[ℝ] E)) :=
  (continuous_propagatorAt A hA T hper).comp (continuous_const.prodMk continuous_id)

/-- Continuity of `τ ↦ ((monodromyAt A hA T hper τ).symm : E →L[ℝ] E)` on `AddCircle T`. -/
theorem continuous_monodromyAt_symm :
    Continuous (fun τ : AddCircle T ↦ ((monodromyAt A hA T hper τ).symm : E →L[ℝ] E)) :=
  (continuous_propagatorAt_symm A hA T hper).comp (continuous_const.prodMk continuous_id)

/-- Monodromy basepoint conjugation `U_A(T + s, s) = U_A(s, 0) ∘ U_A(T, 0) ∘ U_A(0, s)`. -/
theorem monodromyAt_eq_conj (s : ℝ) :
    (monodromyAt A hA T hper (s : AddCircle T) : E →L[ℝ] E) =
      ODE.l1LinearPropagator A s 0 ∘L ODE.l1LinearPropagator A T 0 ∘L
        ODE.l1LinearPropagator A 0 s := by
  rw [monodromyAt_coe, ODE.toContinuousLinearMap_l1LinearPropagatorEquiv]
  exact ODE.l1LinearPropagator_monodromy_conj hA hper s

/-- Equivalence form of monodromy basepoint conjugation at `(s : AddCircle T)`. -/
theorem monodromyAt_equiv_eq_conj (s : ℝ) :
    monodromyAt A hA T hper (s : AddCircle T) =
      (ODE.l1LinearPropagatorEquiv A hA 0 s).trans
        ((monodromyAt A hA T hper 0).trans (ODE.l1LinearPropagatorEquiv A hA s 0)) := by
  ext x
  simpa [monodromyAt_zero, ContinuousLinearEquiv.trans_apply] using
    DFunLike.congr_fun (monodromyAt_eq_conj A hA T hper s) x

/-- Conjugation of `monodromyAt` along `ODE.l1LinearPropagator A (t + s) s` shifts phase by `t`. -/
theorem monodromyAt_conj_propagator (t s : ℝ) :
    (monodromyAt A hA T hper (phaseShift T t (s : AddCircle T)) : E →L[ℝ] E) =
      ODE.l1LinearPropagator A (t + s) s ∘L
        (monodromyAt A hA T hper (s : AddCircle T) : E →L[ℝ] E) ∘L
        ODE.l1LinearPropagator A s (t + s) := by
  rw [phaseShift_coe, monodromyAt_coe, monodromyAt_coe,
    ODE.toContinuousLinearMap_l1LinearPropagatorEquiv,
    ODE.toContinuousLinearMap_l1LinearPropagatorEquiv]
  have hper' : ODE.l1LinearPropagator A (t + s) s =
      ODE.l1LinearPropagator A (T + (t + s)) (T + s) := by
    rw [add_comm T (t + s), add_comm T s, ODE.l1LinearPropagator_add_period hA hper]
  calc ODE.l1LinearPropagator A (T + (t + s)) (t + s)
      = ODE.l1LinearPropagator A (T + (t + s)) (T + s) ∘L
          ODE.l1LinearPropagator A (T + s) (t + s) :=
        (ODE.l1LinearPropagator_comp_of_locallyIntegrable hA _ (T + s) _).symm
    _ = ODE.l1LinearPropagator A (t + s) s ∘L
          (ODE.l1LinearPropagator A (T + s) s ∘L ODE.l1LinearPropagator A s (t + s)) := by
        rw [← hper', ODE.l1LinearPropagator_comp_of_locallyIntegrable hA (T + s) s (t + s)]

/-- The linear skew-product flow `\Psi(t; (\tau_0, x_0))` on `AddCircle T × E`
(`\eqref{aug_hom}`). -/
noncomputable def skewFlow (t : ℝ) (p : AddCircle T × E) : AddCircle T × E :=
  (phaseShift T t p.1, propagatorAt A hA T hper t p.1 p.2)

theorem skewFlow_def (t : ℝ) (p : AddCircle T × E) :
    skewFlow A hA T hper t p =
      (phaseShift T t p.1, propagatorAt A hA T hper t p.1 p.2) := by rfl

@[simp] theorem skewFlow_fst (t : ℝ) (p : AddCircle T × E) :
    (skewFlow A hA T hper t p).1 = phaseShift T t p.1 := by rfl

@[simp] theorem skewFlow_snd (t : ℝ) (p : AddCircle T × E) :
    (skewFlow A hA T hper t p).2 = propagatorAt A hA T hper t p.1 p.2 := by rfl

@[simp] theorem skewFlow_coe (t s : ℝ) (x : E) :
    skewFlow A hA T hper t ((s : AddCircle T), x) =
      (((t + s : ℝ) : AddCircle T), ODE.l1LinearPropagator A (t + s) s x) := by
  simp [skewFlow_def]

/-- Expression of `skewFlow` in terms of the `[0, T)` representative `AddCircle.equivIco T 0`. -/
theorem skewFlow_eq_equivIco [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) :
    skewFlow A hA T hper t p =
      (phaseShift T t p.1, ODE.l1LinearPropagator A (t + (AddCircle.equivIco T 0 p.1).1)
          (AddCircle.equivIco T 0 p.1).1 p.2) := by
  rcases p with ⟨τ, x⟩
  have hs : ((AddCircle.equivIco T 0 τ).1 : AddCircle T) = τ := AddCircle.coe_equivIco
  rw [skewFlow_def]; dsimp only; congr 1; conv_lhs => rw [← hs]
  rw [propagatorAt_coe, ODE.l1LinearPropagatorEquiv_apply]

@[simp] theorem skewFlow_zero (p : AddCircle T × E) : skewFlow A hA T hper 0 p = p := by
  ext <;> simp [skewFlow_def]; rfl

/-- Flow group law for `skewFlow`. -/
theorem skewFlow_add (t₁ t₂ : ℝ) (p : AddCircle T × E) :
    skewFlow A hA T hper (t₁ + t₂) p = skewFlow A hA T hper t₁ (skewFlow A hA T hper t₂ p) := by
  ext <;> simp [skewFlow_def, phaseShift_add, propagatorAt_add]; rfl

/-- Joint continuity of `skewFlow` on `ℝ × (AddCircle T × E)`. -/
theorem continuous_skewFlow :
    Continuous (fun q : ℝ × (AddCircle T × E) ↦ skewFlow A hA T hper q.1 q.2) := by
  have h1 : Continuous (fun q : ℝ × (AddCircle T × E) ↦ phaseShift T q.1 q.2.1) :=
    (continuous_phaseShift T).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous (fun q : ℝ × (AddCircle T × E) ↦
      propagatorAt A hA T hper q.1 q.2.1 q.2.2) :=
    ((continuous_propagatorAt A hA T hper).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
      (continuous_snd.comp continuous_snd)
  exact (h1.prodMk h2).congr fun q ↦ (skewFlow_def A hA T hper q.1 q.2).symm

end SkewDefs

/-- Propagator of the time-reversed generator: `U_{A_rev}(t, s) = U_A(-t, -s)`. -/
theorem l1LinearPropagator_timeReverse {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (t s : ℝ) :
    ODE.l1LinearPropagator (timeReverse A) t s = ODE.l1LinearPropagator A (-t) (-s) := by
  have hA_rev := locallyIntegrable_timeReverse hA
  ext x; let z : ℝ → E := fun τ ↦ ODE.l1LinearPropagator A (-τ) (-s) x
  have hz_cont : ContinuousOn z (Set.uIcc s t) :=
    ((ContinuousLinearMap.apply ℝ E x).continuous.comp
      ((ODE.continuous_l1LinearPropagator_left hA (-s)).comp continuous_neg)).continuousOn
  have hz_int : ∀ r ∈ Set.uIcc s t, z r = z s + ∫ σ in s..r, timeReverse A σ (z σ) := by
    intro r _; rw [show z s = x by simp [z]]
    have hint : (∫ σ in s..r, timeReverse A σ (z σ)) =
        ∫ u in (-s)..(-r), A u (ODE.l1LinearPropagator A u (-s) x) := by
      simp only [timeReverse_apply, neg_apply, intervalIntegral.integral_neg, z]
      rw [intervalIntegral.integral_comp_neg (fun u ↦ A u (ODE.l1LinearPropagator A u (-s) x)),
        intervalIntegral.integral_symm (-s) (-r), neg_neg]
    rw [hint]; exact ODE.l1LinearPropagator_apply_eq_add_intervalIntegral hA (-r) (-s) x
  have hIcc := hA_rev.integrableOn_isCompact (isCompact_Icc (a := min s t) (b := max s t))
  simpa [z] using
    (ODE.eq_l1LinearPropagator_apply hIcc.aestronglyMeasurable hIcc.norm hz_cont hz_int).symm

/-- Monodromy of the time-reversed system at `τ` equals `(monodromyAt A hA T hper (-τ)).symm`. -/
theorem monodromyAt_timeReverse {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hper : Function.Periodic A T) (τ : AddCircle T) :
    monodromyAt (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper) τ =
      (monodromyAt A hA T hper (-τ)).symm := by
  induction τ using QuotientAddGroup.induction_on with
  | H s =>
    ext x
    rw [← AddCircle.coe_neg, monodromyAt_coe, monodromyAt_coe, ODE.l1LinearPropagatorEquiv_symm,
      ODE.l1LinearPropagatorEquiv_apply, ODE.l1LinearPropagatorEquiv_apply,
      l1LinearPropagator_timeReverse hA (T + s) s]
    have hshift : ODE.l1LinearPropagator A (-(T + s)) (-s) =
        ODE.l1LinearPropagator A (-s + (-1 : ℤ) * T) (T + -s + (-1 : ℤ) * T) := by
      congr 1 <;> push_cast <;> ring
    rw [hshift, ODE.l1LinearPropagator_add_int_mul hA hper (-1 : ℤ) (-s) (T + -s)]

/-- At `τ = 0`, the time-reversed monodromy equals `(monodromyAt A hA T hper 0).symm`. -/
theorem monodromyAt_timeReverse_zero {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hper : Function.Periodic A T) :
    monodromyAt (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper) 0 =
      (monodromyAt A hA T hper 0).symm := by
  simpa only [neg_zero] using monodromyAt_timeReverse hA hper 0

end SkewProductFlow

end Papers.arxiv_2212_05308
