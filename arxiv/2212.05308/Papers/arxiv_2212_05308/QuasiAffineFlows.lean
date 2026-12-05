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

public import Papers.arxiv_2212_05308.AutonomizedSystem
public import Papers.arxiv_2212_05308.ControlSetTheory
public import Papers.arxiv_2212_05308.FloquetSpaces

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2212_05308.DiscreteLyapunov

/-!
# Quasi-Affine and Bilinear Control Systems, Shift Flows, and Hyperbolic Periodic Solutions

Formalizes the dynamical, semigroup, periodic-specialization, periodization, and hyperbolic
periodic fixed-point foundations of Section 7 of Colonius, Santana, and Setti (`arXiv:2212.05308v1`)
under standard Lean axioms:

1. **Quasi-affine and bilinear control equations and shift flows**: control-affine drift operator
   `quasiAffineA`, `L^∞` measurability and essential boundedness of `B ∘ v` on compact `V`,
   Carathéodory trajectories `quasiAffineTrajectory` and `bilinearTrajectory`, and shift flows
   `quasiAffineFlow` and `bilinearFlow` with their group laws.
2. **Semigroup properties and small-time Gronwall shrinking**: product admissible controls
   `admissiblePairControls`, transition map `quasiAffineSysPhi`, concatenation, step-shifting,
   state continuity, and uniform forward/backward ball shrinking `quasiAffine_small_time_shrinking`.
3. **Periodic specialization and periodization**: augmented trajectory `quasiAffinePeriodicTraj`
   for periodic `v`, exact equivalence of reachable sets, controllable sets, and control sets with
   `autonomizedTrajectory`, second-factor projection of viability and approximate controllability,
   and `exists_periodic_admissiblePairControls_fixedPoint`.
4. **Hyperbolic periodic fixed-point formula and Lipschitz estimate**: invertibility
   `isUnit_one_sub_propagator_mul_period` of `I - X_v(k T_v, 0)` when `0` is not a Floquet exponent,
   the explicit `d T_v`-periodic fixed-point operator `hyperbolicFixedPoint`, and its global `L^∞`
   Lipschitz continuity.

## Main declarations

- `Papers.arxiv_2212_05308.quasiAffineA`, `Papers.arxiv_2212_05308.memLp_quasiAffineB_comp`,
  `Papers.arxiv_2212_05308.quasiAffineTrajectory`, `Papers.arxiv_2212_05308.bilinearTrajectory`,
  `Papers.arxiv_2212_05308.quasiAffineFlow`, `Papers.arxiv_2212_05308.bilinearFlow`
- `Papers.arxiv_2212_05308.admissiblePairControls`,
  `Papers.arxiv_2212_05308.quasiAffineSysPhi`, `Papers.arxiv_2212_05308.quasiAffine_concat`,
  `Papers.arxiv_2212_05308.quasiAffine_step`,
  `Papers.arxiv_2212_05308.quasiAffine_small_time_shrinking`
- `Papers.arxiv_2212_05308.quasiAffinePeriodicTraj`,
  `Papers.arxiv_2212_05308.quasiAffinePeriodicTraj_eq_autonomizedTrajectory`,
  `Papers.arxiv_2212_05308.sysReachableFrom_quasiAffinePeriodicTraj`,
  `Papers.arxiv_2212_05308.sysControllableTo_quasiAffinePeriodicTraj`,
  `Papers.arxiv_2212_05308.isControlSet_quasiAffinePeriodicTraj_iff`,
  `Papers.arxiv_2212_05308.exists_periodic_admissiblePairControls_fixedPoint`
- `Papers.arxiv_2212_05308.isUnit_one_sub_propagator_mul_period`,
  `Papers.arxiv_2212_05308.isUnit_one_sub_propagator_d_period`,
  `Papers.arxiv_2212_05308.hyperbolicFixedPoint`,
  `Papers.arxiv_2212_05308.quasiAffineTrajectory_d_period_eq_self_iff`,
  `Papers.arxiv_2212_05308.exists_lipschitz_hyperbolicFixedPoint`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 1 (`lines 126–149`, `\eqref{qaffine1}`) and Section 7 (`lines 1998–2022`,
    `\eqref{qaffine2}`, `\eqref{bilinear}`): `quasiAffineA`, `admissiblePairControls`,
    `quasiAffineTrajectory`, `bilinearTrajectory`, `quasiAffineFlow`, `bilinearFlow`.
  - Section 7 (`lines 2036–2060`, `\eqref{periodic_v}`, `\eqref{7.5}`): `quasiAffinePeriodicTraj`,
    `quasiAffinePeriodicTraj_eq_autonomizedTrajectory`,
    `sysReachableFrom_quasiAffinePeriodicTraj`, `sysControllableTo_quasiAffinePeriodicTraj`,
    `isControlSet_quasiAffinePeriodicTraj_iff`.
  - Theorem 7.1 & Theorem 7.2 preliminaries (`lines 2087–2121`, `2174–2192`):
    `quasiAffine_small_time_shrinking`, `exists_periodic_admissiblePairControls_fixedPoint`,
    `isUnit_one_sub_propagator_mul_period`, `hyperbolicFixedPoint`,
    `quasiAffineTrajectory_d_period_eq_self_iff`, `exists_lipschitz_hyperbolicFixedPoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 1. Internal propagator and measurability helpers -/

section Helpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma memLp_of_adm {G : Type*} [NormedAddCommGroup G] {W : Set G} {w : ℝ → G}
    (hw : w ∈ admissibleControls W) : MemLp w ⊤ volume :=
  (mem_admissibleControls_iff.mp hw).1

private lemma ae_mem_of_adm {G : Type*} [NormedAddCommGroup G] {W : Set G} {w : ℝ → G}
    (hw : w ∈ admissibleControls W) : ∀ᵐ t ∂volume, w t ∈ W :=
  (mem_admissibleControls_iff.mp hw).2

private lemma locInt_of_adm {G : Type*} [NormedAddCommGroup G] {W : Set G} {w : ℝ → G}
    (hw : w ∈ admissibleControls W) : LocallyIntegrable w volume :=
  (memLp_of_adm hw).locallyIntegrable le_top

private lemma uIoc_subset_uIoc_of_mem_uIcc {s t r : ℝ} (hr : r ∈ uIcc s t) :
    uIoc s r ⊆ uIoc s t := by
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hr; rw [uIoc_of_le hr.1, uIoc_of_le hst]; exact Ioc_subset_Ioc_right hr.2
  · rw [uIcc_of_ge hts] at hr; rw [uIoc_of_ge hr.2, uIoc_of_ge hts]; exact Ioc_subset_Ioc_left hr.1

private lemma uIoc_right_subset_uIoc {s t r : ℝ} (hr : r ∈ uIcc s t) : uIoc r t ⊆ uIoc s t := by
  rw [uIoc_comm r t, uIoc_comm s t]
  exact uIoc_subset_uIoc_of_mem_uIcc (uIcc_comm s t ▸ hr)

private lemma locallyIntegrable_shift_add {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}
    (hf : LocallyIntegrable f volume) (τ : ℝ) : LocallyIntegrable (fun r ↦ f (τ + r)) volume :=
  (locallyIntegrable_map_homeomorph (Homeomorph.addLeft τ)).mp
    ((measurePreserving_add_left volume τ).map_eq.symm ▸ hf)

private lemma l1LinearPropagator_shift_add {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (τ t s : ℝ) :
    ODE.l1LinearPropagator (fun r ↦ A (τ + r)) t s =
      ODE.l1LinearPropagator A (τ + t) (τ + s) := by
  have hAτ := locallyIntegrable_shift_add hA τ
  ext x; let z : ℝ → E := fun r ↦ ODE.l1LinearPropagator A (τ + r) (τ + s) x
  have hz_cont : ContinuousOn z (uIcc s t) :=
    ((ContinuousLinearMap.apply ℝ E x).continuous.comp
      ((ODE.continuous_l1LinearPropagator_left hA (τ + s)).comp
        (continuous_const.add continuous_id))).continuousOn
  have hz_int : ∀ r ∈ uIcc s t, z r = z s + ∫ σ in s..r, A (τ + σ) (z σ) := fun r _ ↦ by
    rw [show z s = x by simp [z], intervalIntegral.integral_comp_add_left
      (fun ξ ↦ A ξ (ODE.l1LinearPropagator A ξ (τ + s) x)) τ]
    exact ODE.l1LinearPropagator_apply_eq_add_intervalIntegral hA (τ + r) (τ + s) x
  have hIcc := hAτ.integrableOn_isCompact (isCompact_Icc (a := min s t) (b := max s t))
  simpa [z] using
    (ODE.eq_l1LinearPropagator_apply hIcc.aestronglyMeasurable hIcc.norm hz_cont hz_int).symm

private lemma controlTrajectory_shift_add {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (B : ℝ → F →L[ℝ] E) (τ t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory (fun r ↦ A (τ + r)) (fun r ↦ B (τ + r)) t₀ x₀ (fun r ↦ u (τ + r)) t =
      controlTrajectory A B (τ + t₀) x₀ u (τ + t) := by
  simp only [controlTrajectory_eq_propagator_add_integral, l1LinearPropagator_shift_add hA]
  exact congrArg _ (intervalIntegral.integral_comp_add_left
    (fun ξ ↦ ODE.l1LinearPropagator A (τ + t) ξ (B ξ (u ξ))) τ)

private lemma l1LinearPropagator_congr_ae {A₁ A₂ : ℝ → E →L[ℝ] E}
    (hA₁ : LocallyIntegrable A₁ volume) (hA₂ : LocallyIntegrable A₂ volume) {t s : ℝ}
    (hEq : ∀ᵐ τ ∂volume.restrict (uIoc s t), A₁ τ = A₂ τ) :
    ODE.l1LinearPropagator A₁ t s = ODE.l1LinearPropagator A₂ t s := by
  rw [ae_restrict_iff' measurableSet_uIoc] at hEq
  ext x; let z : ℝ → E := fun r ↦ ODE.l1LinearPropagator A₁ r s x
  have hz_cont : ContinuousOn z (uIcc s t) :=
    ((ContinuousLinearMap.apply ℝ E x).continuous.comp
      (ODE.continuous_l1LinearPropagator_left hA₁ s)).continuousOn
  have hz_int : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, A₂ τ (z τ) := fun r hr ↦ by
    rw [show z s = x by simp [z]]
    have hsub := uIoc_subset_uIoc_of_mem_uIcc hr
    rw [intervalIntegral.integral_congr_ae (hEq.mono fun τ hτ hm ↦ by rw [← hτ (hsub hm)])]
    exact ODE.l1LinearPropagator_apply_eq_add_intervalIntegral hA₁ r s x
  have hIcc := hA₂.integrableOn_isCompact (isCompact_Icc (a := min s t) (b := max s t))
  simpa only [z, ODE.l1LinearPropagator_self, one_apply_eq_self] using
    ODE.eq_l1LinearPropagator_apply hIcc.aestronglyMeasurable hIcc.norm hz_cont hz_int

private lemma ae_norm_le_lpNorm_local {G : Type*} [NormedAddCommGroup G] {μ : Measure ℝ}
    (w : Lp G ⊤ μ) : ∀ᵐ t ∂μ, ‖(w : ℝ → G) t‖ ≤ ‖w‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (w : ℝ → G)) (μ := μ)] with t ht
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg ((w : ℝ → G) t)), ofReal_norm]
  exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_ne_top
    (eLpNorm_exponent_top (Lp.memLp w).aestronglyMeasurable ▸ ht)

omit [CompleteSpace E] in
private lemma norm_zero_to_t_integral_le {f : ℝ → E} {t S C : ℝ} (ht : t ∈ Icc 0 S) (hC : 0 ≤ C)
    (hb : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → ‖f s‖ ≤ C) : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ S * C := by
  calc ‖∫ s in (0 : ℝ)..t, f s‖ ≤ C * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const_ae (by rwa [uIoc_of_le ht.1])
    _ = t * C := by rw [sub_zero, abs_of_nonneg ht.1, mul_comm]
    _ ≤ S * C := mul_le_mul_of_nonneg_right ht.2 hC

end Helpers

/-! ### 2. Quasi-affine and bilinear control equations and shift flows -/

section QuasiAffineDefs

variable {d m p : ℕ}

/-- Control-affine drift operator `A(v) = A₀ + ∑ i, vᵢ • Aᵢ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quasiAffineA (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (v : Euc p) : Euc d →L[ℝ] Euc d :=
  A₀ + ∑ i : Fin p, (v.ofLp i) • A_mul i

theorem quasiAffineA_def (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (v : Euc p) : quasiAffineA A₀ A_mul v = A₀ + ∑ i : Fin p, (v.ofLp i) • A_mul i := by rfl

@[simp] theorem quasiAffineA_apply (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (v : Euc p) (x : Euc d) :
    quasiAffineA A₀ A_mul v x = A₀ x + ∑ i : Fin p, (v.ofLp i) • A_mul i x := by
  simp [quasiAffineA_def]

@[simp] theorem quasiAffineA_zero (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d) :
    quasiAffineA A₀ A_mul 0 = A₀ := by
  rw [quasiAffineA_def, Finset.sum_eq_zero (fun i _ ↦ ?_), add_zero]
  change (0 : ℝ) • A_mul i = 0
  exact zero_smul ℝ (A_mul i)

/-- Lipschitz norm bound for `quasiAffineA A₀ A_mul`. -/
theorem norm_quasiAffineA_sub_le (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (v₁ v₂ : Euc p) :
    ‖quasiAffineA A₀ A_mul v₁ - quasiAffineA A₀ A_mul v₂‖ ≤
      (∑ i : Fin p, ‖A_mul i‖) * ‖v₁ - v₂‖ := by
  have hsub : quasiAffineA A₀ A_mul v₁ - quasiAffineA A₀ A_mul v₂ =
      ∑ i : Fin p, ((v₁ - v₂).ofLp i) • A_mul i := by
    rw [quasiAffineA_def, quasiAffineA_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (v₁.ofLp i) (v₂.ofLp i) (A_mul i)).symm
  rw [hsub, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, mul_comm ‖A_mul i‖]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v₁ - v₂) i) (norm_nonneg _)

/-- Operator-norm bound for `quasiAffineA A₀ A_mul v`. -/
theorem norm_quasiAffineA_le (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (v : Euc p) : ‖quasiAffineA A₀ A_mul v‖ ≤ ‖A₀‖ + (∑ i : Fin p, ‖A_mul i‖) * ‖v‖ := by
  have h := norm_quasiAffineA_sub_le A₀ A_mul v 0
  rw [quasiAffineA_zero, sub_zero] at h
  linarith [norm_sub_norm_le (quasiAffineA A₀ A_mul v) A₀]

/-- Continuity of `v ↦ quasiAffineA A₀ A_mul v`. -/
theorem continuous_quasiAffineA (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d) :
    Continuous (quasiAffineA A₀ A_mul) := by
  rw [funext (quasiAffineA_def A₀ A_mul)]
  have hsum : ∀ s : Finset (Fin p),
      Continuous (fun v : Euc p ↦ ∑ i ∈ s, (v.ofLp i) • A_mul i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hjs ih =>
      simp only [Finset.sum_insert hjs]
      exact (Continuous.smul (EuclideanSpace.proj j).continuous continuous_const).add ih
  exact continuous_const.add (hsum Finset.univ)

private lemma memLp_finset_sum_top_local {ι G : Type*} [NormedAddCommGroup G] {μ : Measure ℝ}
    (s : Finset ι) {f : ι → ℝ → G} (hf : ∀ i ∈ s, MemLp (f i) ⊤ μ) :
    MemLp (fun t ↦ ∑ i ∈ s, f i t) ⊤ μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs, Pi.add_def] using
      (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma locInt_finset_sum_local {ι G : Type*} [NormedAddCommGroup G] (s : Finset ι)
    {f : ι → ℝ → G} (hf : ∀ i ∈ s, LocallyIntegrable (f i) volume) :
    LocallyIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using locallyIntegrable_const 0
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs, Pi.add_def] using
      (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Essential boundedness of `t ↦ quasiAffineA A₀ A_mul (v t)` for `v ∈ L^∞`. -/
theorem memLp_quasiAffineA_comp {μ : Measure ℝ} (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) {v : ℝ → Euc p} (hv : MemLp v ⊤ μ) :
    MemLp (fun t ↦ quasiAffineA A₀ A_mul (v t)) ⊤ μ := by
  let L (i : Fin p) : Euc p →L[ℝ] (Euc d →L[ℝ] Euc d) :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (A_mul i)
  change MemLp ((fun _ ↦ A₀) + fun t ↦ ∑ i : Fin p, L i (v t)) ⊤ μ
  exact (memLp_top_const A₀).add <| memLp_finset_sum_top_local Finset.univ fun i _ ↦
    (L i).comp_memLp' hv

/-- Local integrability of `t ↦ quasiAffineA A₀ A_mul (v t)` when `v` is locally integrable. -/
theorem locallyIntegrable_quasiAffineA_comp (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) {v : ℝ → Euc p} (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun t ↦ quasiAffineA A₀ A_mul (v t)) volume := by
  let L (i : Fin p) : Euc p →L[ℝ] (Euc d →L[ℝ] Euc d) :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (A_mul i)
  change LocallyIntegrable ((fun _ ↦ A₀) + fun t ↦ ∑ i : Fin p, L i (v t)) volume
  exact (locallyIntegrable_const A₀).add <|
    locInt_finset_sum_local Finset.univ fun i _ x ↦
      let ⟨s, hs, hfs⟩ := hv x; ⟨s, hs, (L i).integrable_comp hfs⟩

/-- Local integrability of `t ↦ quasiAffineA A₀ A_mul (v t)` for `v ∈ L^∞(ℝ)`. -/
theorem locallyIntegrable_quasiAffineA_of_memLp (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) {v : ℝ → Euc p} (hv : MemLp v ⊤ volume) :
    LocallyIntegrable (fun t ↦ quasiAffineA A₀ A_mul (v t)) volume :=
  (memLp_quasiAffineA_comp A₀ A_mul hv).locallyIntegrable le_top

/-- Periodicity of `t ↦ quasiAffineA A₀ A_mul (v t)` for `T`-periodic `v`. -/
theorem periodic_quasiAffineA_comp (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    {v : ℝ → Euc p} {T : ℝ} (hv : Function.Periodic v T) :
    Function.Periodic (fun t ↦ quasiAffineA A₀ A_mul (v t)) T :=
  hv.comp (quasiAffineA A₀ A_mul)

/-- Essential boundedness of `t ↦ B (v t)` for `v ∈ admissibleControls V` when `V` is compact and
`B : Euc p → G` is continuous on `V`. -/
theorem memLp_comp_admissibleControls {G : Type*} [NormedAddCommGroup G]
    {V : Set (Euc p)} {B : Euc p → G} (hV : IsCompact V) (hB : ContinuousOn B V)
    {v : ℝ → Euc p} (hv : v ∈ admissibleControls V) : MemLp (fun t ↦ B (v t)) ⊤ volume := by
  classical
  have hv_lp := memLp_of_adm hv; have hv_mem := ae_mem_of_adm hv
  obtain ⟨t₀, ht₀⟩ := hv_mem.exists
  let v_mk : ℝ → Euc p := hv_lp.aestronglyMeasurable.mk v
  have hvm_sm : StronglyMeasurable v_mk := hv_lp.aestronglyMeasurable.stronglyMeasurable_mk
  have hS : MeasurableSet (v_mk ⁻¹' V) := hV.isClosed.measurableSet.preimage hvm_sm.measurable
  let v' : ℝ → Euc p := (v_mk ⁻¹' V).piecewise v_mk (fun _ ↦ v t₀)
  have hv'_sm : StronglyMeasurable v' := hvm_sm.piecewise hS stronglyMeasurable_const
  have hv'_mem : ∀ t, v' t ∈ V := fun t ↦ by
    by_cases ht : t ∈ v_mk ⁻¹' V
    · simpa [v', Set.piecewise_eq_of_mem _ _ _ ht] using ht
    · simpa [v', Set.piecewise_eq_of_notMem _ _ _ ht] using ht₀
  have hv'_ae : v' =ᵐ[volume] v := by
    filter_upwards [hv_lp.aestronglyMeasurable.ae_eq_mk, hv_mem] with t hmk hmem
    have hmk' : v t = v_mk t := hmk
    have ht : t ∈ v_mk ⁻¹' V := by rw [mem_preimage, ← hmk']; exact hmem
    dsimp only [v']; rw [Set.piecewise_eq_of_mem _ _ _ ht, hmk']
  have hv_sub_m : Measurable (fun t ↦ (⟨v' t, hv'_mem t⟩ : V)) := hv'_sm.measurable.subtype_mk
  have hBv'_sm : StronglyMeasurable (fun t ↦ B (v' t)) :=
    (continuousOn_iff_continuous_domRestrict.mp hB).comp_stronglyMeasurable
      hv_sub_m.stronglyMeasurable
  obtain ⟨M, hM⟩ := hV.exists_bound_of_continuousOn hB
  exact (memLp_top_of_bound hBv'_sm.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun t ↦ hM (v' t) (hv'_mem t))).ae_eq
    (hv'_ae.mono fun _ ht ↦ congrArg B ht)

/-- Essential boundedness of `t ↦ B (v t)` for `B : Euc p → Euc m →L[ℝ] Euc d`. -/
theorem memLp_quasiAffineB_comp {V : Set (Euc p)} {B : Euc p → Euc m →L[ℝ] Euc d}
    (hV : IsCompact V) (hB : ContinuousOn B V) {v : ℝ → Euc p} (hv : v ∈ admissibleControls V) :
    MemLp (fun t ↦ B (v t)) ⊤ volume :=
  memLp_comp_admissibleControls hV hB hv

/-- Local integrability of `t ↦ B (v t) (u t)` for `u ∈ L^∞(ℝ)` and `v ∈ admissibleControls V`. -/
theorem locallyIntegrable_quasiAffineB_apply {V : Set (Euc p)} {B : Euc p → Euc m →L[ℝ] Euc d}
    (hV : IsCompact V) (hB : ContinuousOn B V) {u : ℝ → Euc m} {v : ℝ → Euc p}
    (hu : MemLp u ⊤ volume) (hv : v ∈ admissibleControls V) :
    LocallyIntegrable (fun t ↦ B (v t) (u t)) volume :=
  locallyIntegrable_clm_apply (memLp_quasiAffineB_comp hV hB hv) hu

/-- Periodicity of `t ↦ B (v t)` for `T`-periodic `v`. -/
theorem periodic_quasiAffineB_comp (B : Euc p → Euc m →L[ℝ] Euc d) {v : ℝ → Euc p} {T : ℝ}
    (hv : Function.Periodic v T) : Function.Periodic (fun t ↦ B (v t)) T :=
  hv.comp B

/-- Carathéodory trajectory `ψ(t; x₀, u, v)` of `x'(t) = A(v(t)) x(t) + B(v(t)) u(t)` with
`x(0) = x₀`. -/
noncomputable def quasiAffineTrajectory (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (x₀ : Euc d)
    (u : ℝ → Euc m) (v : ℝ → Euc p) (t : ℝ) : Euc d :=
  controlTrajectory (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) 0 x₀ u t

theorem quasiAffineTrajectory_def (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (x₀ : Euc d) (u : ℝ → Euc m) (v : ℝ → Euc p) (t : ℝ) :
    quasiAffineTrajectory A₀ A_mul B x₀ u v t =
      controlTrajectory (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) 0 x₀ u t := by rfl

/-- Variation-of-constants representation of `quasiAffineTrajectory`. -/
theorem quasiAffineTrajectory_eq_propagator_add_integral (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (x₀ : Euc d)
    (u : ℝ → Euc m) (v : ℝ → Euc p) (t : ℝ) :
    quasiAffineTrajectory A₀ A_mul B x₀ u v t =
      ODE.l1LinearPropagator (fun s ↦ quasiAffineA A₀ A_mul (v s)) t 0 x₀ +
        ∫ s in (0 : ℝ)..t,
          ODE.l1LinearPropagator (fun r ↦ quasiAffineA A₀ A_mul (v r)) t s (B (v s) (u s)) := by
  rw [quasiAffineTrajectory_def, controlTrajectory_eq_propagator_add_integral]

@[simp] theorem quasiAffineTrajectory_zero (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (x₀ : Euc d)
    (u : ℝ → Euc m) (v : ℝ → Euc p) : quasiAffineTrajectory A₀ A_mul B x₀ u v 0 = x₀ :=
  controlTrajectory_self _ _ 0 x₀ u

/-- Carathéodory trajectory `ψ_hom(t; x₀, v)` of `x'(t) = A(v(t)) x(t)` with `x(0) = x₀`. -/
noncomputable def bilinearTrajectory (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (x₀ : Euc d) (v : ℝ → Euc p) (t : ℝ) : Euc d :=
  ODE.l1LinearPropagator (fun s ↦ quasiAffineA A₀ A_mul (v s)) t 0 x₀

theorem bilinearTrajectory_def (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (x₀ : Euc d) (v : ℝ → Euc p) (t : ℝ) : bilinearTrajectory A₀ A_mul x₀ v t =
      ODE.l1LinearPropagator (fun s ↦ quasiAffineA A₀ A_mul (v s)) t 0 x₀ := by rfl

@[simp] theorem bilinearTrajectory_zero (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (x₀ : Euc d) (v : ℝ → Euc p) :
    bilinearTrajectory A₀ A_mul x₀ v 0 = x₀ := by simp [bilinearTrajectory_def]

@[simp] theorem bilinearTrajectory_zero_state (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (v : ℝ → Euc p) (t : ℝ) :
    bilinearTrajectory A₀ A_mul 0 v t = 0 := by simp [bilinearTrajectory_def]

@[simp] theorem quasiAffineTrajectory_zero_control (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (x₀ : Euc d)
    (v : ℝ → Euc p) (t : ℝ) :
    quasiAffineTrajectory A₀ A_mul B x₀ 0 v t = bilinearTrajectory A₀ A_mul x₀ v t := by
  rw [quasiAffineTrajectory_def, controlTrajectory_zero_control, bilinearTrajectory_def]

/-- Zero initial state and zero additive control keep `quasiAffineTrajectory` at `0`. -/
theorem quasiAffineTrajectory_zero_state_zero_control (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (v : ℝ → Euc p)
    (t : ℝ) : quasiAffineTrajectory A₀ A_mul B 0 0 v t = 0 := by simp

/-- Affine decomposition of `quasiAffineTrajectory` into `bilinearTrajectory` plus zero-state
response. -/
theorem quasiAffineTrajectory_eq_bilinearTrajectory_add_zero (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (x₀ : Euc d)
    (u : ℝ → Euc m) (v : ℝ → Euc p) (t : ℝ) :
    quasiAffineTrajectory A₀ A_mul B x₀ u v t =
      bilinearTrajectory A₀ A_mul x₀ v t + quasiAffineTrajectory A₀ A_mul B 0 u v t :=
  controlTrajectory_eq_propagator_add_zero _ _ 0 x₀ u t

/-- Continuity of `x₀ ↦ quasiAffineTrajectory A₀ A_mul B x₀ u v t`. -/
theorem continuous_quasiAffineTrajectory_state (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d)
    (u : ℝ → Euc m) (v : ℝ → Euc p) (t : ℝ) :
    Continuous (fun x₀ : Euc d ↦ quasiAffineTrajectory A₀ A_mul B x₀ u v t) := by
  rw [funext fun x₀ ↦ quasiAffineTrajectory_eq_bilinearTrajectory_add_zero A₀ A_mul B x₀ u v t]
  exact (ODE.l1LinearPropagator _ t 0).continuous.add continuous_const

/-- Global Carathéodory existence and uniqueness for `quasiAffineTrajectory`. -/
theorem existsUnique_ae_hasDerivAt_quasiAffineTrajectory (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d)
    {u : ℝ → Euc m} {v : ℝ → Euc p} (hv : LocallyIntegrable v volume)
    (hBuv : LocallyIntegrable (fun s ↦ B (v s) (u s)) volume) (x₀ : Euc d) :
    ∃! y : ℝ → Euc d, y 0 = x₀ ∧ (∀ a b : ℝ, AbsolutelyContinuousOnInterval y a b) ∧
      ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt y (quasiAffineA A₀ A_mul (v t) (y t) + B (v t) (u t)) t :=
  existsUnique_ae_hasDerivAt_controlTrajectory
    (locallyIntegrable_quasiAffineA_comp A₀ A_mul hv) hBuv 0 x₀

/-- Controls `(u₁, v₁)` and `(u₂, v₂)` agreeing a.e. on `uIoc 0 t` yield the same state at `t`. -/
theorem quasiAffineTrajectory_congr_ae (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (x₀ : Euc d)
    {u₁ u₂ : ℝ → Euc m} {v₁ v₂ : ℝ → Euc p} {t : ℝ}
    (hv₁ : LocallyIntegrable v₁ volume) (hv₂ : LocallyIntegrable v₂ volume)
    (huv : ∀ᵐ s ∂volume.restrict (uIoc 0 t), u₁ s = u₂ s ∧ v₁ s = v₂ s) :
    quasiAffineTrajectory A₀ A_mul B x₀ u₁ v₁ t =
      quasiAffineTrajectory A₀ A_mul B x₀ u₂ v₂ t := by
  have hA₁ := locallyIntegrable_quasiAffineA_comp A₀ A_mul hv₁
  have hA₂ := locallyIntegrable_quasiAffineA_comp A₀ A_mul hv₂
  rw [ae_restrict_iff' measurableSet_uIoc] at huv
  have hA_eq : ∀ s ∈ uIcc 0 t,
      ODE.l1LinearPropagator (fun r ↦ quasiAffineA A₀ A_mul (v₁ r)) t s =
        ODE.l1LinearPropagator (fun r ↦ quasiAffineA A₀ A_mul (v₂ r)) t s := fun s hs ↦ by
    refine l1LinearPropagator_congr_ae hA₁ hA₂ ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact huv.mono fun r hr hrm ↦
      congrArg (quasiAffineA A₀ A_mul) (hr (uIoc_right_subset_uIoc hs hrm)).2
  rw [quasiAffineTrajectory_eq_propagator_add_integral,
    quasiAffineTrajectory_eq_propagator_add_integral, hA_eq 0 left_mem_uIcc]
  refine congrArg _ (intervalIntegral.integral_congr_ae (huv.mono fun s hs hsm ↦ ?_))
  rw [hA_eq s (uIoc_subset_uIcc hsm), (hs hsm).1, (hs hsm).2]

/-- Cocycle shift identity for `quasiAffineTrajectory`. -/
theorem quasiAffineTrajectory_add (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {u : ℝ → Euc m} {v : ℝ → Euc p}
    (hv : LocallyIntegrable v volume) (hBuv : LocallyIntegrable (fun s ↦ B (v s) (u s)) volume)
    (x : Euc d) (t₁ t₂ : ℝ) :
    quasiAffineTrajectory A₀ A_mul B x u v (t₁ + t₂) =
      quasiAffineTrajectory A₀ A_mul B (quasiAffineTrajectory A₀ A_mul B x u v t₂)
        (fun s ↦ u (t₂ + s)) (fun s ↦ v (t₂ + s)) t₁ := by
  have hA := locallyIntegrable_quasiAffineA_comp A₀ A_mul hv
  rw [quasiAffineTrajectory_def, quasiAffineTrajectory_def, quasiAffineTrajectory_def,
    controlTrajectory_shift_add hA (fun s ↦ B (v s)) t₂ 0 _ u t₁, add_zero, add_comm t₂ t₁,
    controlTrajectory_comp hA hBuv 0 t₂ x (t₁ + t₂)]

/-- Shift skew-product flow `Ψ(t; u, v, x) = (u(t + ·), v(t + ·), ψ(t; x, u, v))`. -/
noncomputable def quasiAffineFlow (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (t : ℝ) (q : (ℝ → Euc m) × (ℝ → Euc p) × Euc d) :
    (ℝ → Euc m) × (ℝ → Euc p) × Euc d :=
  (fun s ↦ q.1 (t + s), fun s ↦ q.2.1 (t + s), quasiAffineTrajectory A₀ A_mul B q.2.2 q.1 q.2.1 t)

theorem quasiAffineFlow_def (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (t : ℝ) (q : (ℝ → Euc m) × (ℝ → Euc p) × Euc d) :
    quasiAffineFlow A₀ A_mul B t q = (fun s ↦ q.1 (t + s), fun s ↦ q.2.1 (t + s),
      quasiAffineTrajectory A₀ A_mul B q.2.2 q.1 q.2.1 t) := by rfl

@[simp] theorem quasiAffineFlow_mk (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (t : ℝ) (u : ℝ → Euc m) (v : ℝ → Euc p) (x : Euc d) :
    quasiAffineFlow A₀ A_mul B t (u, v, x) =
      (fun s ↦ u (t + s), fun s ↦ v (t + s), quasiAffineTrajectory A₀ A_mul B x u v t) := by rfl

@[simp] theorem quasiAffineFlow_zero (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (q : (ℝ → Euc m) × (ℝ → Euc p) × Euc d) :
    quasiAffineFlow A₀ A_mul B 0 q = q := by rcases q with ⟨u, v, x⟩; simp [quasiAffineFlow_def]

/-- Flow group law `Ψ(t₁ + t₂; q) = Ψ(t₁; Ψ(t₂; q))` for `quasiAffineFlow`. -/
theorem quasiAffineFlow_add (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {q : (ℝ → Euc m) × (ℝ → Euc p) × Euc d}
    (hv : LocallyIntegrable q.2.1 volume)
    (hBuv : LocallyIntegrable (fun s ↦ B (q.2.1 s) (q.1 s)) volume) (t₁ t₂ : ℝ) :
    quasiAffineFlow A₀ A_mul B (t₁ + t₂) q =
      quasiAffineFlow A₀ A_mul B t₁ (quasiAffineFlow A₀ A_mul B t₂ q) := by
  rcases q with ⟨u, v, x⟩
  simp only [quasiAffineFlow_mk]
  exact Prod.ext (funext fun _ ↦ congrArg u (by ring))
    (Prod.ext (funext fun _ ↦ congrArg v (by ring))
      (quasiAffineTrajectory_add A₀ A_mul B hv hBuv x t₁ t₂))

/-- Homogeneous linear skew-product shift flow `Ψ_hom(t; v, x) = (v(t + ·), ψ_hom(t; x, v))`. -/
noncomputable def bilinearFlow (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (t : ℝ) (q : (ℝ → Euc p) × Euc d) : (ℝ → Euc p) × Euc d :=
  (fun s ↦ q.1 (t + s), bilinearTrajectory A₀ A_mul q.2 q.1 t)

theorem bilinearFlow_def (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (t : ℝ) (q : (ℝ → Euc p) × Euc d) :
    bilinearFlow A₀ A_mul t q = (fun s ↦ q.1 (t + s), bilinearTrajectory A₀ A_mul q.2 q.1 t) := by
  rfl

@[simp] theorem bilinearFlow_mk (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (t : ℝ) (v : ℝ → Euc p) (x : Euc d) :
    bilinearFlow A₀ A_mul t (v, x) = (fun s ↦ v (t + s), bilinearTrajectory A₀ A_mul x v t) := by
  rfl

@[simp] theorem bilinearFlow_zero (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (q : (ℝ → Euc p) × Euc d) : bilinearFlow A₀ A_mul 0 q = q := by
  rcases q with ⟨v, x⟩; simp [bilinearFlow_def]

/-- Flow group law `Ψ_hom(t₁ + t₂; q) = Ψ_hom(t₁; Ψ_hom(t₂; q))` for `bilinearFlow`. -/
theorem bilinearFlow_add (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    {q : (ℝ → Euc p) × Euc d} (hv : LocallyIntegrable q.1 volume) (t₁ t₂ : ℝ) :
    bilinearFlow A₀ A_mul (t₁ + t₂) q =
      bilinearFlow A₀ A_mul t₁ (bilinearFlow A₀ A_mul t₂ q) := by
  rcases q with ⟨v, x⟩
  have hA := locallyIntegrable_quasiAffineA_comp A₀ A_mul hv
  simp only [bilinearFlow_mk, bilinearTrajectory_def]
  refine Prod.ext (funext fun _ ↦ congrArg v (by ring)) ?_
  rw [l1LinearPropagator_shift_add hA t₂ t₁ 0, add_zero, add_comm t₂ t₁,
    ← ContinuousLinearMap.comp_apply,
    ODE.l1LinearPropagator_comp_of_locallyIntegrable hA (t₁ + t₂) t₂ 0]

end QuasiAffineDefs

/-! ### 3. Semigroup properties and small-time Gronwall shrinking -/

section QuasiAffineSemigroup

variable {d m p : ℕ}

/-- Product set `admissibleControls U ×ˢ admissibleControls V` of admissible control pairs. -/
noncomputable def admissiblePairControls (U : Set (Euc m)) (V : Set (Euc p)) :
    Set ((ℝ → Euc m) × (ℝ → Euc p)) :=
  admissibleControls U ×ˢ admissibleControls V

theorem admissiblePairControls_def (U : Set (Euc m)) (V : Set (Euc p)) :
    admissiblePairControls U V = admissibleControls U ×ˢ admissibleControls V := by rfl

@[simp] theorem mem_admissiblePairControls_iff {U : Set (Euc m)} {V : Set (Euc p)}
    {uv : (ℝ → Euc m) × (ℝ → Euc p)} :
    uv ∈ admissiblePairControls U V ↔ uv.1 ∈ admissibleControls U ∧ uv.2 ∈ admissibleControls V :=
  by rfl

/-- The zero control pair belongs to `admissiblePairControls U V` when `0 ∈ U` and `0 ∈ V`. -/
theorem zero_mem_admissiblePairControls {U : Set (Euc m)} {V : Set (Euc p)}
    (hU0 : (0 : Euc m) ∈ U) (hV0 : (0 : Euc p) ∈ V) :
    ((0 : ℝ → Euc m), (0 : ℝ → Euc p)) ∈ admissiblePairControls U V :=
  ⟨zero_mem_admissibleControls hU0, zero_mem_admissibleControls hV0⟩

/-- Right time shift preserves `admissiblePairControls U V`. -/
theorem shift_mem_admissiblePairControls {U : Set (Euc m)} {V : Set (Euc p)}
    {uv : (ℝ → Euc m) × (ℝ → Euc p)} (huv : uv ∈ admissiblePairControls U V) (c : ℝ) :
    (fun s ↦ uv.1 (s + c), fun s ↦ uv.2 (s + c)) ∈ admissiblePairControls U V :=
  ⟨shift_mem_admissibleControls huv.1 c, shift_mem_admissibleControls huv.2 c⟩

/-- Left time shift preserves `admissiblePairControls U V`. -/
theorem shift_left_mem_admissiblePairControls {U : Set (Euc m)} {V : Set (Euc p)}
    {uv : (ℝ → Euc m) × (ℝ → Euc p)} (huv : uv ∈ admissiblePairControls U V) (c : ℝ) :
    (fun s ↦ uv.1 (c + s), fun s ↦ uv.2 (c + s)) ∈ admissiblePairControls U V :=
  ⟨shift_left_mem_admissibleControls huv.1 c, shift_left_mem_admissibleControls huv.2 c⟩

/-- State transition map `φ(t, x, (u, v)) = ψ(t; x, u, v)` for control-set theory. -/
noncomputable def quasiAffineSysPhi (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (t : ℝ) (x : Euc d)
    (uv : (ℝ → Euc m) × (ℝ → Euc p)) : Euc d :=
  quasiAffineTrajectory A₀ A_mul B x uv.1 uv.2 t

theorem quasiAffineSysPhi_def (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (t : ℝ) (x : Euc d) (uv : (ℝ → Euc m) × (ℝ → Euc p)) :
    quasiAffineSysPhi A₀ A_mul B t x uv = quasiAffineTrajectory A₀ A_mul B x uv.1 uv.2 t := by rfl

@[simp] theorem quasiAffineSysPhi_zero (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (x : Euc d) (uv : (ℝ → Euc m) × (ℝ → Euc p)) :
    quasiAffineSysPhi A₀ A_mul B 0 x uv = x :=
  quasiAffineTrajectory_zero A₀ A_mul B x uv.1 uv.2

@[simp] theorem quasiAffineSysPhi_zero_state_zero_control (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (t : ℝ)
    (v : ℝ → Euc p) : quasiAffineSysPhi A₀ A_mul B t 0 (0, v) = 0 :=
  quasiAffineTrajectory_zero_state_zero_control A₀ A_mul B v t

/-- Flow group law for `quasiAffineFlow` on admissible control pairs. -/
theorem quasiAffineFlow_add_of_admissible (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    {B : Euc p → Euc m →L[ℝ] Euc d} (hV : IsCompact V) (hB : ContinuousOn B V)
    {q : (ℝ → Euc m) × (ℝ → Euc p) × Euc d}
    (hq : (q.1, q.2.1) ∈ admissiblePairControls U V) (t₁ t₂ : ℝ) :
    quasiAffineFlow A₀ A_mul B (t₁ + t₂) q =
      quasiAffineFlow A₀ A_mul B t₁ (quasiAffineFlow A₀ A_mul B t₂ q) :=
  quasiAffineFlow_add A₀ A_mul B (locInt_of_adm hq.2)
    (locallyIntegrable_quasiAffineB_apply hV hB (memLp_of_adm hq.1) hq.2) t₁ t₂

/-- Time `0` fixes every state `x` under `(0, 0) ∈ admissiblePairControls U V`. -/
theorem quasiAffine_zero_fixes_state (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    (hU0 : (0 : Euc m) ∈ U) (hV0 : (0 : Euc p) ∈ V) (x : Euc d) :
    ∃ uv ∈ admissiblePairControls U V, quasiAffineSysPhi A₀ A_mul B 0 x uv = x :=
  ⟨(0, 0), zero_mem_admissiblePairControls hU0 hV0, quasiAffineSysPhi_zero ..⟩

/-- Control `(0, 0)` keeps `0 : Euc d` fixed for all `t ≥ 0`. -/
theorem quasiAffine_zero_fixes_origin (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    (hU0 : (0 : Euc m) ∈ U) (hV0 : (0 : Euc p) ∈ V) :
    ∃ uv ∈ admissiblePairControls U V, ∀ t ≥ (0 : ℝ),
      quasiAffineSysPhi A₀ A_mul B t 0 uv = 0 :=
  ⟨(0, 0), zero_mem_admissiblePairControls hU0 hV0, fun t _ ↦
    quasiAffineSysPhi_zero_state_zero_control A₀ A_mul B t 0⟩

/-- Piecewise trajectory concatenation (`hconcat`) for `quasiAffineSysPhi`. -/
theorem quasiAffine_concat (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    {U : Set (Euc m)} {V : Set (Euc p)} {B : Euc p → Euc m →L[ℝ] Euc d}
    (hV : IsCompact V) (hB : ContinuousOn B V) (x : Euc d) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    {uv₁ uv₂ : (ℝ → Euc m) × (ℝ → Euc p)}
    (huv₁ : uv₁ ∈ admissiblePairControls U V) (huv₂ : uv₂ ∈ admissiblePairControls U V) :
    ∃ w ∈ admissiblePairControls U V,
      (∀ t ∈ Icc 0 t₁,
        quasiAffineSysPhi A₀ A_mul B t x w = quasiAffineSysPhi A₀ A_mul B t x uv₁) ∧
      (∀ t ≥ 0,
        quasiAffineSysPhi A₀ A_mul B (t₁ + t) x w =
          quasiAffineSysPhi A₀ A_mul B t (quasiAffineSysPhi A₀ A_mul B t₁ x uv₁) uv₂) := by
  classical
  let u : ℝ → Euc m := (Iic t₁).piecewise uv₁.1 (fun s ↦ uv₂.1 (s + -t₁))
  let v : ℝ → Euc p := (Iic t₁).piecewise uv₁.2 (fun s ↦ uv₂.2 (s + -t₁))
  have hu : u ∈ admissibleControls U :=
    piecewise_mem_admissibleControls measurableSet_Iic huv₁.1
      (shift_mem_admissibleControls huv₂.1 (-t₁))
  have hv : v ∈ admissibleControls V :=
    piecewise_mem_admissibleControls measurableSet_Iic huv₁.2
      (shift_mem_admissibleControls huv₂.2 (-t₁))
  have hfirst : ∀ t ∈ Icc 0 t₁,
      quasiAffineSysPhi A₀ A_mul B t x (u, v) = quasiAffineSysPhi A₀ A_mul B t x uv₁ := by
    intro t ht
    refine quasiAffineTrajectory_congr_ae A₀ A_mul B x (locInt_of_adm hv) (locInt_of_adm huv₁.2) ?_
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1]
    exact Filter.Eventually.of_forall fun s hs ↦ by
      dsimp only [u, v]
      exact ⟨Set.piecewise_eq_of_mem _ _ _ (hs.2.trans ht.2),
        Set.piecewise_eq_of_mem _ _ _ (hs.2.trans ht.2)⟩
  refine ⟨(u, v), ⟨hu, hv⟩, hfirst, fun t ht ↦ ?_⟩
  have hadd := quasiAffineTrajectory_add A₀ A_mul B (locInt_of_adm hv)
    (locallyIntegrable_quasiAffineB_apply hV hB (memLp_of_adm hu) hv) x t t₁
  rw [add_comm t t₁] at hadd
  change quasiAffineTrajectory A₀ A_mul B x u v (t₁ + t) = _
  rw [hadd, show quasiAffineTrajectory A₀ A_mul B x u v t₁ =
    quasiAffineSysPhi A₀ A_mul B t₁ x uv₁ from hfirst t₁ ⟨ht₁, le_rfl⟩]
  refine quasiAffineTrajectory_congr_ae A₀ A_mul B _
    (locallyIntegrable_shift_add (locInt_of_adm hv) t₁) (locInt_of_adm huv₂.2) ?_
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht]
  refine Filter.Eventually.of_forall fun s hs ↦ ?_
  have hnot : t₁ + s ∉ Iic t₁ := not_le.mpr (lt_add_of_pos_right t₁ hs.1)
  have hcancel : t₁ + s + -t₁ = s := by ring
  exact ⟨by dsimp only [u]; rw [Set.piecewise_eq_of_notMem _ _ _ hnot, hcancel],
    by dsimp only [v]; rw [Set.piecewise_eq_of_notMem _ _ _ hnot, hcancel]⟩

/-- Intermediate-time control-shifting property (`hstep`) for `quasiAffineSysPhi`. -/
theorem quasiAffine_step (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    {U : Set (Euc m)} {V : Set (Euc p)} {B : Euc p → Euc m →L[ℝ] Euc d}
    (hV : IsCompact V) (hB : ContinuousOn B V) (x : Euc d) {t₁ t : ℝ} (_ht : 0 ≤ t)
    (_ht_le : t ≤ t₁) (uv : (ℝ → Euc m) × (ℝ → Euc p)) (huv : uv ∈ admissiblePairControls U V) :
    ∃ uv' ∈ admissiblePairControls U V,
      quasiAffineSysPhi A₀ A_mul B (t₁ - t) (quasiAffineSysPhi A₀ A_mul B t x uv) uv' =
        quasiAffineSysPhi A₀ A_mul B t₁ x uv :=
  ⟨(fun s ↦ uv.1 (t + s), fun s ↦ uv.2 (t + s)), shift_left_mem_admissiblePairControls huv t,
    by simpa only [quasiAffineSysPhi_def, sub_add_cancel] using
      (quasiAffineTrajectory_add A₀ A_mul B (locInt_of_adm huv.2)
        (locallyIntegrable_quasiAffineB_apply hV hB (memLp_of_adm huv.1) huv.2) x (t₁ - t) t).symm⟩

/-- State-continuity property (`hcont`) for `quasiAffineSysPhi`. -/
theorem continuous_quasiAffineSysPhi (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (t : ℝ) (_ht : 0 ≤ t)
    (uv : (ℝ → Euc m) × (ℝ → Euc p)) :
    Continuous (fun x : Euc d ↦ quasiAffineSysPhi A₀ A_mul B t x uv) :=
  continuous_quasiAffineTrajectory_state A₀ A_mul B uv.1 uv.2 t

private lemma norm_l1LinearPropagator_le_of_ae_bound {A : ℝ → Euc d →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) {M_A S : ℝ}
    (hbound : ∀ᵐ s ∂volume, ‖A s‖ ≤ M_A) {r s : ℝ} (hr : r ∈ Icc 0 S) (hs : s ∈ Icc 0 S) :
    ‖ODE.l1LinearPropagator A r s‖ ≤ Real.exp (S * M_A) := by
  have hS : 0 ≤ S := hr.1.trans hr.2
  have hsub : uIcc s r ⊆ Icc 0 S := uIcc_subset_Icc hs hr
  have hI := hA.integrableOn_isCompact (isCompact_Icc (a := min s r) (b := max s r))
  have hint_le : ∫ τ in uIcc s r, ‖A τ‖ ≤ S * M_A := by
    calc ∫ τ in uIcc s r, ‖A τ‖ ≤ ∫ τ in Icc 0 S, ‖A τ‖ :=
          setIntegral_mono_set (hA.integrableOn_isCompact isCompact_Icc).norm
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset
      _ ≤ ∫ _ in Icc (0 : ℝ) S, M_A :=
          setIntegral_mono_ae (hA.integrableOn_isCompact isCompact_Icc).norm
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) hbound
      _ = S * M_A := by simp [Real.volume_real_Icc_of_le hS]
  exact (ODE.norm_l1LinearPropagator_le_exp_integral_norm hI.aestronglyMeasurable hI.norm).trans
    (Real.exp_le_exp.mpr hint_le)

private lemma quasiAffine_step_norm_bounds (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    {B : Euc p → Euc m →L[ℝ] Euc d} {R_U R_V C_B S : ℝ} (_hRU_pos : 0 < R_U) (hRV_pos : 0 < R_V)
    (hRU : ∀ z ∈ U, ‖z‖ ≤ R_U) (hRV : ∀ z ∈ V, ‖z‖ ≤ R_V) (hCB : ∀ z ∈ V, ‖B z‖ ≤ C_B)
    (hS : S ∈ Ioc 0 1) {t : ℝ} (ht : t ∈ Icc 0 S) {uv : (ℝ → Euc m) × (ℝ → Euc p)}
    (huv : uv ∈ admissiblePairControls U V) (x : Euc d) :
    let M_A := ‖A₀‖ + (∑ i : Fin p, ‖A_mul i‖) * R_V
    let M_B := max C_B 0 * R_U
    let E₁ := Real.exp M_A
    let A_v := fun s ↦ quasiAffineA A₀ A_mul (uv.2 s)
    let J := ∫ s in (0 : ℝ)..t, ODE.l1LinearPropagator A_v t s (B (uv.2 s) (uv.1 s))
    ‖ODE.l1LinearPropagator A_v t 0 x - x‖ ≤ S * (E₁ * (M_A * ‖x‖)) ∧
      ‖ODE.l1LinearPropagator A_v 0 t x - x‖ ≤ S * (E₁ * (M_A * ‖x‖)) ∧
      ‖J‖ ≤ S * (E₁ * M_B) ∧ ‖ODE.l1LinearPropagator A_v 0 t J‖ ≤ S * (E₁ * (E₁ * M_B)) := by
  let M_A := ‖A₀‖ + (∑ i : Fin p, ‖A_mul i‖) * R_V
  let M_B := max C_B 0 * R_U
  let E₁ := Real.exp M_A
  let A_v := fun s ↦ quasiAffineA A₀ A_mul (uv.2 s)
  let g := fun s ↦ B (uv.2 s) (uv.1 s)
  have hMA : 0 ≤ M_A := add_nonneg (norm_nonneg _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hRV_pos.le)
  have hMB : 0 ≤ M_B := mul_nonneg (le_max_right _ _) _hRU_pos.le
  have hAv_li : LocallyIntegrable A_v volume :=
    locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (memLp_of_adm huv.2)
  have hAv_bd : ∀ᵐ s ∂volume, ‖A_v s‖ ≤ M_A := (ae_mem_of_adm huv.2).mono fun s hs ↦
    (norm_quasiAffineA_le A₀ A_mul (uv.2 s)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hRV _ hs)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) _)
  have hg_bd : ∀ᵐ s ∂volume, ‖g s‖ ≤ M_B := by
    filter_upwards [ae_mem_of_adm huv.1, ae_mem_of_adm huv.2] with s hus hvs
    exact ((B (uv.2 s)).le_opNorm (uv.1 s)).trans
      (mul_le_mul ((hCB _ hvs).trans (le_max_left _ _)) (hRU _ hus)
        (norm_nonneg _) (le_max_right _ _))
  have hE_le : Real.exp (S * M_A) ≤ E₁ := Real.exp_le_exp.mpr (mul_le_of_le_one_left hMA hS.2)
  have hprop : ∀ r ∈ Icc 0 S, ∀ s ∈ Icc 0 S, ‖ODE.l1LinearPropagator A_v r s‖ ≤ E₁ :=
    fun r hr s hs ↦ (norm_l1LinearPropagator_le_of_ae_bound hAv_li hAv_bd hr hs).trans hE_le
  have hprop_diff : ∀ s₀ ∈ Icc 0 S,
      ‖∫ τ in (0 : ℝ)..t, A_v τ (ODE.l1LinearPropagator A_v τ s₀ x)‖ ≤
        S * (E₁ * (M_A * ‖x‖)) := fun s₀ hs₀ ↦ by
    refine norm_zero_to_t_integral_le ht (by positivity) ?_
    filter_upwards [hAv_bd] with τ hτ hτm
    calc ‖A_v τ (ODE.l1LinearPropagator A_v τ s₀ x)‖
        ≤ ‖A_v τ‖ * (‖ODE.l1LinearPropagator A_v τ s₀‖ * ‖x‖) :=
          ((A_v τ).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((ODE.l1LinearPropagator A_v τ s₀).le_opNorm x) (norm_nonneg _))
      _ ≤ M_A * (E₁ * ‖x‖) :=
          mul_le_mul hτ (mul_le_mul_of_nonneg_right
            (hprop τ ⟨hτm.1.le, hτm.2.trans ht.2⟩ s₀ hs₀) (norm_nonneg _)) (by positivity) hMA
      _ = E₁ * (M_A * ‖x‖) := by ring
  have hJ : ‖∫ s in (0 : ℝ)..t, ODE.l1LinearPropagator A_v t s (g s)‖ ≤ S * (E₁ * M_B) := by
    refine norm_zero_to_t_integral_le ht (by positivity) ?_
    filter_upwards [hg_bd] with s hs hsm
    exact ((ODE.l1LinearPropagator A_v t s).le_opNorm (g s)).trans
      (mul_le_mul (hprop t ht s ⟨hsm.1.le, hsm.2.trans ht.2⟩) hs
        (norm_nonneg _) (Real.exp_nonneg _))
  refine ⟨?_, ?_, hJ, ?_⟩
  · rw [ODE.l1LinearPropagator_apply_eq_add_intervalIntegral hAv_li t 0 x, add_sub_cancel_left]
    exact hprop_diff 0 ⟨le_rfl, hS.1.le⟩
  · rw [ODE.l1LinearPropagator_apply_eq_add_intervalIntegral hAv_li 0 t x, add_sub_cancel_left,
      intervalIntegral.integral_symm 0 t, norm_neg]
    exact hprop_diff t ht
  · calc ‖ODE.l1LinearPropagator A_v 0 t (∫ s in (0 : ℝ)..t, ODE.l1LinearPropagator A_v t s (g s))‖
        ≤ E₁ * (S * (E₁ * M_B)) :=
          ((ODE.l1LinearPropagator A_v 0 t).le_opNorm _).trans
            (mul_le_mul (hprop 0 ⟨le_rfl, hS.1.le⟩ t ht) hJ (norm_nonneg _) (Real.exp_nonneg _))
      _ = S * (E₁ * (E₁ * M_B)) := by ring

/-- Uniform small-time forward and backward ball shrinking (`hsmall`) for the quasi-affine control
system under compact `U, V` and `ContinuousOn B V`. -/
theorem quasiAffine_small_time_shrinking (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    {B : Euc p → Euc m →L[ℝ] Euc d} (hU : IsCompact U) (hV : IsCompact V)
    (hB : ContinuousOn B V) (x : Euc d) (ε : ℝ) (hε : 0 < ε) :
    ∃ S > 0,
      sysReachableUpTo (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) S x ⊆
        Metric.ball x ε ∧
      sysControllableUpTo (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) S x ⊆
        Metric.ball x ε := by
  obtain ⟨R_U, hRU_pos, hRU⟩ := hU.isBounded.exists_pos_norm_le
  obtain ⟨R_V, hRV_pos, hRV⟩ := hV.isBounded.exists_pos_norm_le
  obtain ⟨C_B, hCB⟩ := hV.exists_bound_of_continuousOn hB
  let M_A : ℝ := ‖A₀‖ + (∑ i : Fin p, ‖A_mul i‖) * R_V
  let M_B : ℝ := max C_B 0 * R_U
  have hMA : 0 ≤ M_A := add_nonneg (norm_nonneg _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hRV_pos.le)
  have hMB : 0 ≤ M_B := mul_nonneg (le_max_right _ _) hRU_pos.le
  let E₁ : ℝ := Real.exp M_A
  let K : ℝ := E₁ * (M_A * ‖x‖ + E₁ * M_B) + 1
  have hK_pos : 0 < K := by positivity
  let S : ℝ := min 1 (ε / (2 * K))
  have hS : S ∈ Ioc 0 1 := ⟨lt_min zero_lt_one (div_pos hε (by positivity)), min_le_left _ _⟩
  have hSK_lt : S * K < ε := by
    calc S * K ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  refine ⟨S, hS.1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases mem_sysReachableUpTo_iff.mp hy with ⟨t, ht, uv, huv, rfl⟩
    obtain ⟨h1, -, hJ, -⟩ :=
      quasiAffine_step_norm_bounds A₀ A_mul hRU_pos hRV_pos hRU hRV hCB hS ht huv x
    let A_v := fun s ↦ quasiAffineA A₀ A_mul (uv.2 s)
    let J := ∫ s in (0 : ℝ)..t, ODE.l1LinearPropagator A_v t s (B (uv.2 s) (uv.1 s))
    rw [Metric.mem_ball, dist_eq_norm, quasiAffineSysPhi_def,
      quasiAffineTrajectory_eq_propagator_add_integral]
    have hsplit : ODE.l1LinearPropagator A_v t 0 x + J - x =
        (ODE.l1LinearPropagator A_v t 0 x - x) + J := by abel
    rw [hsplit]
    have hEMB : M_B ≤ E₁ * M_B := le_mul_of_one_le_left hMB (Real.one_le_exp hMA)
    have hE2MB : E₁ * M_B ≤ E₁ * (E₁ * M_B) := mul_le_mul_of_nonneg_left hEMB (Real.exp_nonneg M_A)
    have hleK : S * (E₁ * (M_A * ‖x‖)) + S * (E₁ * M_B) ≤ S * K := by
      dsimp only [K]; nlinarith [hS.1.le, hE2MB]
    exact ((norm_add_le _ _).trans (add_le_add h1 hJ)).trans_lt (hleK.trans_lt hSK_lt)
  · rcases mem_sysControllableUpTo_iff.mp hy with ⟨t, ht, uv, huv, hyx⟩
    obtain ⟨-, h1, -, h2⟩ :=
      quasiAffine_step_norm_bounds A₀ A_mul hRU_pos hRV_pos hRU hRV hCB hS ht huv x
    let A_v := fun s ↦ quasiAffineA A₀ A_mul (uv.2 s)
    let J := ∫ s in (0 : ℝ)..t, ODE.l1LinearPropagator A_v t s (B (uv.2 s) (uv.1 s))
    have hAv_li := locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (memLp_of_adm huv.2)
    rw [quasiAffineSysPhi_def, quasiAffineTrajectory_eq_propagator_add_integral] at hyx
    have hy_eq : y - x = (ODE.l1LinearPropagator A_v 0 t x - x) -
        ODE.l1LinearPropagator A_v 0 t J := by
      have hinv := DFunLike.congr_fun (ODE.l1LinearPropagator_inv hAv_li 0 t) y
      simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hinv
      have hap := congrArg (ODE.l1LinearPropagator A_v 0 t) hyx
      rw [map_add, hinv] at hap
      calc y - x = (ODE.l1LinearPropagator A_v 0 t x - ODE.l1LinearPropagator A_v 0 t J) - x := by
            congr 1; exact eq_sub_of_add_eq hap
        _ = (ODE.l1LinearPropagator A_v 0 t x - x) - ODE.l1LinearPropagator A_v 0 t J := by abel
    rw [Metric.mem_ball, dist_eq_norm, hy_eq]
    have hleK : S * (E₁ * (M_A * ‖x‖)) + S * (E₁ * (E₁ * M_B)) ≤ S * K := by
      dsimp only [K]; nlinarith [hS.1.le]
    exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_lt (hleK.trans_lt hSK_lt)

end QuasiAffineSemigroup

/-! ### 4. Periodic specialization and periodization -/

section PeriodicAndPeriodization

variable {d m p : ℕ}

/-- Augmented autonomous trajectory `ψ_v^a(t; (τ₀, x₀), u)` on `AddCircle T_v × Euc d` associated
to a `T_v`-periodic control `v`. -/
noncomputable def quasiAffinePeriodicTraj (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d)
    (v : ℝ → Euc p) (T_v : ℝ) [Fact (0 < T_v)] (t : ℝ) (q : AddCircle T_v × Euc d)
    (u : ℝ → Euc m) : AddCircle T_v × Euc d :=
  (phaseShift T_v t q.1,
    quasiAffineTrajectory A₀ A_mul B q.2 u (fun s ↦ v (phaseRep T_v q.1 + s)) t)

theorem quasiAffinePeriodicTraj_def (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (v : ℝ → Euc p) (T_v : ℝ) [Fact (0 < T_v)] (t : ℝ)
    (q : AddCircle T_v × Euc d) (u : ℝ → Euc m) :
    quasiAffinePeriodicTraj A₀ A_mul B v T_v t q u =
      (phaseShift T_v t q.1,
        quasiAffineTrajectory A₀ A_mul B q.2 u (fun s ↦ v (phaseRep T_v q.1 + s)) t) := by rfl

@[simp] theorem quasiAffinePeriodicTraj_fst (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (v : ℝ → Euc p)
    (T_v : ℝ) [Fact (0 < T_v)] (t : ℝ) (q : AddCircle T_v × Euc d) (u : ℝ → Euc m) :
    (quasiAffinePeriodicTraj A₀ A_mul B v T_v t q u).1 = phaseShift T_v t q.1 := by rfl

@[simp] theorem quasiAffinePeriodicTraj_snd (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (v : ℝ → Euc p)
    (T_v : ℝ) [Fact (0 < T_v)] (t : ℝ) (q : AddCircle T_v × Euc d) (u : ℝ → Euc m) :
    (quasiAffinePeriodicTraj A₀ A_mul B v T_v t q u).2 =
      quasiAffineTrajectory A₀ A_mul B q.2 u (fun s ↦ v (phaseRep T_v q.1 + s)) t := by rfl

@[simp] theorem quasiAffinePeriodicTraj_zero (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (v : ℝ → Euc p)
    (T_v : ℝ) [Fact (0 < T_v)] (q : AddCircle T_v × Euc d) (u : ℝ → Euc m) :
    quasiAffinePeriodicTraj A₀ A_mul B v T_v 0 q u = q := by
  ext <;> simp [quasiAffinePeriodicTraj_def]

/-- Exact bridge relating `quasiAffinePeriodicTraj` to `autonomizedTrajectory` via phase-shifted
control `s ↦ u (s - phaseRep T_v q.1)`. -/
theorem quasiAffinePeriodicTraj_eq_autonomizedTrajectory (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) {v : ℝ → Euc p}
    (hv : LocallyIntegrable v volume) (T_v : ℝ) [Fact (0 < T_v)] (t : ℝ)
    (q : AddCircle T_v × Euc d) (u : ℝ → Euc m) :
    quasiAffinePeriodicTraj A₀ A_mul B v T_v t q u =
      autonomizedTrajectory (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) T_v q
        (fun s ↦ u (s - phaseRep T_v q.1)) t := by
  have hAv := locallyIntegrable_quasiAffineA_comp A₀ A_mul hv
  refine Prod.ext (autonomizedTrajectory_fst ..).symm ?_
  rw [quasiAffinePeriodicTraj_snd, autonomizedTrajectory_snd, quasiAffineTrajectory_def]
  have hu_eq : u = fun s ↦ (fun r ↦ u (r - phaseRep T_v q.1)) (phaseRep T_v q.1 + s) := by
    ext1 s; simp
  conv_lhs => rw [hu_eq]
  rw [controlTrajectory_shift_add hAv (fun s ↦ B (v s)) (phaseRep T_v q.1) 0 q.2
    (fun r ↦ u (r - phaseRep T_v q.1)) t, add_zero]

/-- Symmetric bridge expressing `autonomizedTrajectory` in terms of `quasiAffinePeriodicTraj`. -/
theorem autonomizedTrajectory_eq_quasiAffinePeriodicTraj (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) {v : ℝ → Euc p}
    (hv : LocallyIntegrable v volume) (T_v : ℝ) [Fact (0 < T_v)] (t : ℝ)
    (q : AddCircle T_v × Euc d) (u : ℝ → Euc m) :
    autonomizedTrajectory (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) T_v q u t =
      quasiAffinePeriodicTraj A₀ A_mul B v T_v t q (fun s ↦ u (phaseRep T_v q.1 + s)) := by
  rw [quasiAffinePeriodicTraj_eq_autonomizedTrajectory A₀ A_mul B hv T_v t q]
  congr 1; ext1 s; simp

/-- Equivalence of `sysReachableFrom` for `quasiAffinePeriodicTraj` with `autonomizedReachableFrom`.
-/
@[simp] theorem sysReachableFrom_quasiAffinePeriodicTraj (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (U : Set (Euc m))
    {v : ℝ → Euc p} (hv : LocallyIntegrable v volume) (T_v : ℝ) [Fact (0 < T_v)]
    (q : AddCircle T_v × Euc d) :
    sysReachableFrom (quasiAffinePeriodicTraj A₀ A_mul B v T_v) (admissibleControls U) q =
      autonomizedReachableFrom (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) U T_v q := by
  ext r; simp only [mem_sysReachableFrom_iff, mem_autonomizedReachableFrom_iff,
    mem_autonomizedReachableSet_iff]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun ⟨u, hu, h⟩ ↦ ?_⟩
  · refine ⟨fun s ↦ u (s + -phaseRep T_v q.1), shift_mem_admissibleControls hu _, ?_⟩
    simpa only [sub_eq_add_neg] using
      (quasiAffinePeriodicTraj_eq_autonomizedTrajectory A₀ A_mul B hv T_v t q u).symm.trans h
  · exact ⟨fun s ↦ u (phaseRep T_v q.1 + s), shift_left_mem_admissibleControls hu _,
      (autonomizedTrajectory_eq_quasiAffinePeriodicTraj A₀ A_mul B hv T_v t q u).symm.trans h⟩

/-- Equivalence of `sysControllableTo` for `quasiAffinePeriodicTraj` with
`autonomizedControllableTo`. -/
@[simp] theorem sysControllableTo_quasiAffinePeriodicTraj (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (U : Set (Euc m))
    {v : ℝ → Euc p} (hv : LocallyIntegrable v volume) (T_v : ℝ) [Fact (0 < T_v)]
    (q : AddCircle T_v × Euc d) :
    sysControllableTo (quasiAffinePeriodicTraj A₀ A_mul B v T_v) (admissibleControls U) q =
      autonomizedControllableTo (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s))
        U T_v q := by
  ext r
  rw [mem_sysControllableTo_iff_mem_sysReachableFrom,
    sysReachableFrom_quasiAffinePeriodicTraj A₀ A_mul B U hv T_v r]
  simp [mem_autonomizedReachableFrom_iff, mem_autonomizedControllableTo_iff]

/-- Control viability under `quasiAffinePeriodicTraj` coincides with `autonomizedTrajectory`. -/
@[simp] theorem isControlViable_quasiAffinePeriodicTraj_iff (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (U : Set (Euc m))
    {v : ℝ → Euc p} (hv : LocallyIntegrable v volume) (T_v : ℝ) [Fact (0 < T_v)]
    (D : Set (AddCircle T_v × Euc d)) :
    IsControlViable (quasiAffinePeriodicTraj A₀ A_mul B v T_v) (admissibleControls U) D ↔
      IsControlViable
        (fun t q u ↦ autonomizedTrajectory (fun s ↦ quasiAffineA A₀ A_mul (v s))
          (fun s ↦ B (v s)) T_v q u t) (admissibleControls U) D := by
  rw [isControlViable_def, isControlViable_def]
  refine forall₂_congr fun q _ ↦ ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun ⟨u, hu, h⟩ ↦ ?_⟩
  · have hu' : (fun s ↦ u (s - phaseRep T_v q.1)) ∈ admissibleControls U := by
      simpa only [sub_eq_add_neg] using shift_mem_admissibleControls hu (-phaseRep T_v q.1)
    refine ⟨_, hu', fun t ht ↦ ?_⟩
    rw [← quasiAffinePeriodicTraj_eq_autonomizedTrajectory A₀ A_mul B hv T_v t q u]
    exact h t ht
  · refine ⟨fun s ↦ u (phaseRep T_v q.1 + s), shift_left_mem_admissibleControls hu _, fun t ht ↦ ?_⟩
    rw [← autonomizedTrajectory_eq_quasiAffinePeriodicTraj A₀ A_mul B hv T_v t q u]
    exact h t ht

/-- Approximate controllability under `quasiAffinePeriodicTraj` coincides with
`autonomizedTrajectory`. -/
@[simp] theorem isApproxControllableSet_quasiAffinePeriodicTraj_iff (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (U : Set (Euc m))
    {v : ℝ → Euc p} (hv : LocallyIntegrable v volume) (T_v : ℝ) [Fact (0 < T_v)]
    (D : Set (AddCircle T_v × Euc d)) :
    IsApproxControllableSet (quasiAffinePeriodicTraj A₀ A_mul B v T_v) (admissibleControls U) D ↔
      IsApproxControllableSet
        (fun t q u ↦ autonomizedTrajectory (fun s ↦ quasiAffineA A₀ A_mul (v s))
          (fun s ↦ B (v s)) T_v q u t) (admissibleControls U) D := by
  rw [isApproxControllableSet_def, isApproxControllableSet_def]
  refine forall₂_congr fun q _ ↦ ?_
  rw [sysReachableFrom_quasiAffinePeriodicTraj A₀ A_mul B U hv T_v q, show sysReachableFrom
    (fun t q u ↦ autonomizedTrajectory (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s))
      T_v q u t) (admissibleControls U) q = autonomizedReachableFrom
        (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) U T_v q by
    ext r; simp [mem_sysReachableFrom_iff, mem_autonomizedReachableFrom_iff]]

/-- Control sets of `quasiAffinePeriodicTraj` coincide identically with control sets of
`autonomizedTrajectory`. -/
@[simp] theorem isControlSet_quasiAffinePeriodicTraj_iff (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d) (U : Set (Euc m))
    {v : ℝ → Euc p} (hv : LocallyIntegrable v volume) (T_v : ℝ) [Fact (0 < T_v)]
    (D : Set (AddCircle T_v × Euc d)) :
    IsControlSet (quasiAffinePeriodicTraj A₀ A_mul B v T_v) (admissibleControls U) D ↔
      IsControlSet
        (fun t q u ↦ autonomizedTrajectory (fun s ↦ quasiAffineA A₀ A_mul (v s))
          (fun s ↦ B (v s)) T_v q u t) (admissibleControls U) D := by
  simp only [isControlSet_def, isControlViable_quasiAffinePeriodicTraj_iff A₀ A_mul B U hv,
    isApproxControllableSet_quasiAffinePeriodicTraj_iff A₀ A_mul B U hv]

/-- Projecting a state reachable under `quasiAffinePeriodicTraj` for `v ∈ admissibleControls V`
yields a state reachable under `quasiAffineSysPhi`. -/
theorem snd_mem_sysReachableFrom_quasiAffine (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d)
    {U : Set (Euc m)} {V : Set (Euc p)} {v : ℝ → Euc p} (hv : v ∈ admissibleControls V)
    (T_v : ℝ) [Fact (0 < T_v)] {q r : AddCircle T_v × Euc d}
    (hr : r ∈ sysReachableFrom (quasiAffinePeriodicTraj A₀ A_mul B v T_v)
      (admissibleControls U) q) :
    r.2 ∈ sysReachableFrom (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) q.2 := by
  rcases mem_sysReachableFrom_iff.mp hr with ⟨t, ht, u, hu, rfl⟩
  exact mem_sysReachableFrom_iff.mpr ⟨t, ht, (u, fun s ↦ v (phaseRep T_v q.1 + s)),
    ⟨hu, shift_left_mem_admissibleControls hv _⟩, rfl⟩

/-- Second-coordinate projection `Prod.snd '' D` of a control-viable set of
`quasiAffinePeriodicTraj` is control-viable for `quasiAffineSysPhi`. -/
theorem isControlViable_snd_image_of_periodic (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d)
    {U : Set (Euc m)} {V : Set (Euc p)} {v : ℝ → Euc p} (hv : v ∈ admissibleControls V)
    (T_v : ℝ) [Fact (0 < T_v)] {D : Set (AddCircle T_v × Euc d)}
    (hD : IsControlViable (quasiAffinePeriodicTraj A₀ A_mul B v T_v) (admissibleControls U) D) :
    IsControlViable (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V)
      (Prod.snd '' D) := by
  rw [isControlViable_def] at hD ⊢
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨u, hu, htraj⟩ := hD q hq
  exact ⟨(u, fun s ↦ v (phaseRep T_v q.1 + s)), ⟨hu, shift_left_mem_admissibleControls hv _⟩,
    fun t ht ↦ ⟨_, htraj t ht, rfl⟩⟩

/-- Second-coordinate projection `Prod.snd '' D` of an approximately controllable set of
`quasiAffinePeriodicTraj` is approximately controllable for `quasiAffineSysPhi`. -/
theorem isApproxControllableSet_snd_image_of_periodic (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d)
    {U : Set (Euc m)} {V : Set (Euc p)} {v : ℝ → Euc p} (hv : v ∈ admissibleControls V)
    (T_v : ℝ) [Fact (0 < T_v)] {D : Set (AddCircle T_v × Euc d)}
    (hD : IsApproxControllableSet (quasiAffinePeriodicTraj A₀ A_mul B v T_v)
      (admissibleControls U) D) :
    IsApproxControllableSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V)
      (Prod.snd '' D) := by
  rw [isApproxControllableSet_def] at hD ⊢
  rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
  have hmem := image_closure_subset_closure_image (continuous_snd (X := AddCircle T_v) (Y := Euc d))
    (mem_image_of_mem Prod.snd (hD q hq hr))
  refine closure_mono ?_ hmem
  rintro _ ⟨z, hz, rfl⟩
  exact snd_mem_sysReachableFrom_quasiAffine A₀ A_mul B hv T_v hz

private noncomputable def periodizeOnIco (T : ℝ) {F : Type*} (f : ℝ → F) (t : ℝ) : F :=
  f (t - (⌊t / T⌋ : ℝ) * T)

private lemma periodic_periodizeOnIco {T : ℝ} (hT : 0 < T) {F : Type*} (f : ℝ → F) :
    Function.Periodic (periodizeOnIco T f) T := fun t ↦ by
  dsimp only [periodizeOnIco]
  rw [show (t + T) / T = t / T + 1 by rw [add_div, div_self hT.ne'],
    Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ring

private lemma periodizeOnIco_eq_on_Ico {T : ℝ} (hT : 0 < T) {F : Type*} (f : ℝ → F)
    {t : ℝ} (ht : t ∈ Ico 0 T) : periodizeOnIco T f t = f t := by
  dsimp only [periodizeOnIco]
  rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).mpr ht.2⟩,
    Int.cast_zero, zero_mul, sub_zero]

private lemma exists_periodic_admissibleControl_ae_Ioc {n : ℕ} {W : Set (Euc n)}
    (hW : IsCompact W) (hW0 : (0 : Euc n) ∈ W) {T : ℝ} (hT : 0 < T) {w : ℝ → Euc n}
    (hw : w ∈ admissibleControls W) :
    ∃ w_per : ℝ → Euc n, w_per ∈ admissibleControls W ∧ Function.Periodic w_per T ∧
      (∀ t, w_per t ∈ W) ∧ ∀ᵐ t ∂volume.restrict (uIoc 0 T), w_per t = w t := by
  classical
  have hw_lp := memLp_of_adm hw; have hw_mem := ae_mem_of_adm hw
  let w_mk : ℝ → Euc n := hw_lp.aestronglyMeasurable.mk w
  have hw_sm : StronglyMeasurable w_mk := hw_lp.aestronglyMeasurable.stronglyMeasurable_mk
  have hS_meas : MeasurableSet (w_mk ⁻¹' W) := hW.isClosed.measurableSet.preimage hw_sm.measurable
  let w_clean : ℝ → Euc n := (w_mk ⁻¹' W).piecewise w_mk (fun _ ↦ 0)
  have hwc_sm : StronglyMeasurable w_clean := hw_sm.piecewise hS_meas stronglyMeasurable_const
  have hwc_mem : ∀ t, w_clean t ∈ W := fun t ↦ by
    by_cases ht : t ∈ w_mk ⁻¹' W
    · simpa [w_clean, Set.piecewise_eq_of_mem _ _ _ ht] using ht
    · simpa [w_clean, Set.piecewise_eq_of_notMem _ _ _ ht] using hW0
  have hwc_ae : w_clean =ᵐ[volume] w := by
    filter_upwards [hw_lp.aestronglyMeasurable.ae_eq_mk, hw_mem] with t hmk hmem
    have hmk' : w t = w_mk t := hmk
    have ht : t ∈ w_mk ⁻¹' W := by rw [mem_preimage, ← hmk']; exact hmem
    dsimp only [w_clean]; rw [Set.piecewise_eq_of_mem _ _ _ ht, hmk']
  let w_per : ℝ → Euc n := periodizeOnIco T w_clean
  have hφ_meas : Measurable (fun t : ℝ ↦ t - (⌊t / T⌋ : ℝ) * T) :=
    measurable_id.sub ((measurable_from_top.comp
      (Int.measurable_floor.comp (measurable_id.div_const T))).mul measurable_const)
  have hwp_meas : AEStronglyMeasurable w_per volume :=
    (hwc_sm.comp_measurable hφ_meas).aestronglyMeasurable
  have hwp_mem : ∀ t, w_per t ∈ W := fun t ↦ hwc_mem _
  obtain ⟨M, _, hM⟩ := hW.isBounded.exists_pos_norm_le
  have hwp_lp : MemLp w_per ⊤ volume :=
    memLp_top_of_bound hwp_meas M (Filter.Eventually.of_forall fun t ↦ hM _ (hwp_mem t))
  refine ⟨w_per, mem_admissibleControls_iff.mpr ⟨hwp_lp, Filter.Eventually.of_forall hwp_mem⟩,
    periodic_periodizeOnIco hT w_clean, hwp_mem, ?_⟩
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hT.le]
  have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [hwc_ae, hneT] with t htc htT htIoc
  dsimp only [w_per]
  rw [periodizeOnIco_eq_on_Ico hT w_clean ⟨htIoc.1.le, lt_of_le_of_ne htIoc.2 htT⟩, htc]

/-- Periodization of a fixed-point trajectory: if `(u, v) ∈ admissiblePairControls U V` steers `x₀`
back to `x₀` at time `T > 0`, then there exist `T`-periodic admissible controls `(u_per, v_per)`
with `v_per t ∈ V` everywhere such that `x₀` returns to `x₀` at every integer multiple `k * T`. -/
theorem exists_periodic_admissiblePairControls_fixedPoint (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    {B : Euc p → Euc m →L[ℝ] Euc d} (hU : IsCompact U) (hV : IsCompact V)
    (hU0 : (0 : Euc m) ∈ U) (hV0 : (0 : Euc p) ∈ V) (hB : ContinuousOn B V)
    {T : ℝ} (hT : 0 < T) {x₀ : Euc d} {uv : (ℝ → Euc m) × (ℝ → Euc p)}
    (huv : uv ∈ admissiblePairControls U V)
    (hfix : quasiAffineTrajectory A₀ A_mul B x₀ uv.1 uv.2 T = x₀) :
    ∃ u_per v_per, (u_per, v_per) ∈ admissiblePairControls U V ∧
      Function.Periodic u_per T ∧ Function.Periodic v_per T ∧ (∀ t, v_per t ∈ V) ∧
      ∀ k : ℕ, quasiAffineTrajectory A₀ A_mul B x₀ u_per v_per ((k : ℝ) * T) = x₀ := by
  obtain ⟨u_per, hu_per, hu_p, -, hu_ae⟩ :=
    exists_periodic_admissibleControl_ae_Ioc hU hU0 hT huv.1
  obtain ⟨v_per, hv_per, hv_p, hv_all, hv_ae⟩ :=
    exists_periodic_admissibleControl_ae_Ioc hV hV0 hT huv.2
  have hT_eq : quasiAffineTrajectory A₀ A_mul B x₀ u_per v_per T = x₀ := by
    refine (quasiAffineTrajectory_congr_ae A₀ A_mul B x₀
      (locInt_of_adm hv_per) (locInt_of_adm huv.2) ?_).trans hfix
    filter_upwards [hu_ae, hv_ae] with s hus hvs using ⟨hus, hvs⟩
  refine ⟨u_per, v_per, ⟨hu_per, hv_per⟩, hu_p, hv_p, hv_all, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd := quasiAffineTrajectory_add A₀ A_mul B (locInt_of_adm hv_per)
      (locallyIntegrable_quasiAffineB_apply hV hB (memLp_of_adm hu_per) hv_per) x₀ T ((k : ℝ) * T)
    have htime : ((k + 1 : ℕ) : ℝ) * T = T + (k : ℝ) * T := by push_cast; ring
    have hu_sh : (fun s ↦ u_per ((k : ℝ) * T + s)) = u_per := by
      ext1 s; rw [add_comm]; exact hu_p.nat_mul k s
    have hv_sh : (fun s ↦ v_per ((k : ℝ) * T + s)) = v_per := by
      ext1 s; rw [add_comm]; exact hv_p.nat_mul k s
    rw [htime, hadd, ih, hu_sh, hv_sh, hT_eq]

end PeriodicAndPeriodization

/-! ### 5. Hyperbolic periodic fixed-point formula and Lipschitz estimate -/

section HyperbolicFixedPoint

variable {d m p : ℕ}

/-- When `0` is not a Floquet exponent of `A_v`, `id - U_{A_v}(k * T_v, 0)` is invertible in
`Euc d →L[ℝ] Euc d` for every `k ≥ 1`. -/
theorem isUnit_one_sub_propagator_mul_period {A_v : ℝ → Euc d →L[ℝ] Euc d}
    (hA_v : LocallyIntegrable A_v volume) {T_v : ℝ} [Fact (0 < T_v)]
    (hAper_v : Function.Periodic A_v T_v)
    (h_hyp : (0 : ℝ) ∉ floquetExponents A_v hA_v T_v hAper_v) {k : ℕ} (hk : 1 ≤ k) :
    IsUnit (ContinuousLinearMap.id ℝ (Euc d) - ODE.l1LinearPropagator A_v ((k : ℝ) * T_v) 0) := by
  let e : Euc d ≃L[ℝ] Euc d := monodromyAt A_v hA_v T_v hAper_v 0
  have he_coe : (e : Euc d →L[ℝ] Euc d) = ODE.l1LinearPropagator A_v T_v 0 := by
    dsimp only [e]; rw [monodromyAt_zero, ODE.toContinuousLinearMap_l1LinearPropagatorEquiv]
  let L : Euc d →L[ℝ] Euc d :=
    ContinuousLinearMap.id ℝ (Euc d) - ODE.l1LinearPropagator A_v ((k : ℝ) * T_v) 0
  have hinj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot (f := (L : Euc d →ₗ[ℝ] Euc d))).mp
    rw [Submodule.eq_bot_iff]; intro x hx_ker; by_contra hx_ne
    have hfix_k : ((e : Euc d →L[ℝ] Euc d) ^ k) x = x := by
      have h0 : L x = 0 := hx_ker
      dsimp only [L] at h0
      rw [sub_apply, ContinuousLinearMap.id_apply,
        ODE.l1LinearPropagator_nat_mul hA_v hAper_v k, ← he_coe, sub_eq_zero] at h0
      exact h0.symm
    have hfix_mk : ∀ n : ℕ, (e ^ ((n * k : ℕ) : ℤ)) x = x := fun n ↦ by
      have hpow : ((e : Euc d →L[ℝ] Euc d) ^ (n * k)) x = x := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.succ_mul, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            hfix_k, ih]
      have hzpow : ∀ j : ℕ, ∀ z : Euc d, (e ^ (j : ℤ)) z = ((e : Euc d →L[ℝ] Euc d) ^ j) z := by
        intro j; induction j with
        | zero => intro z; rfl
        | succ j ihj => intro z; rw [Nat.cast_succ, zpow_add_one, pow_succ]; exact ihj (e z)
      exact (hzpow (n * k) x).trans hpow
    have hsub_top : Tendsto (fun n : ℕ ↦ ((n * k : ℕ) : ℤ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨Int.toNat B, fun n hn ↦ by
        have hnk : Int.toNat B ≤ n * k := le_trans hn (Nat.le_mul_of_pos_right n hk)
        omega⟩
    let rmax := (activeModuli e x).max' (activeModuli_nonempty e hx_ne)
    have htend_lyap := (tendsto_log_norm_zpow_div_atTop_eq_log_max e hx_ne).comp hsub_top
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have htend_zero : Tendsto
        (fun n : ℕ ↦ Real.log ‖(e ^ ((n * k : ℕ) : ℤ)) x‖ / (((n * k : ℕ) : ℤ) : ℝ))
        atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hk_pos)).congr
        fun n ↦ by rw [hfix_mk n, Int.cast_natCast, Nat.cast_mul]
    have hlog0 : Real.log rmax = 0 := tendsto_nhds_unique htend_lyap htend_zero
    have hrmax_mem : rmax ∈ floquetMultipliers A_v hA_v T_v hAper_v := by
      rw [floquetMultipliers_def]
      exact (mem_activeModuli_iff.mp (Finset.max'_mem _ (activeModuli_nonempty e hx_ne))).1
    have hrmax_eq : rmax = 1 :=
      (Real.exp_log (pos_of_mem_floquetMultipliers hrmax_mem)).symm.trans
        (by rw [hlog0, Real.exp_zero])
    exact h_hyp (mem_floquetExponents_iff.mpr
      (by simpa only [zero_mul, Real.exp_zero, ← hrmax_eq] using hrmax_mem))
  let eL : Euc d ≃L[ℝ] Euc d :=
    (LinearEquiv.ofBijective (L : Euc d →ₗ[ℝ] Euc d)
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨⟨L, (eL.symm : Euc d →L[ℝ] Euc d),
    ContinuousLinearMap.ext fun z ↦ eL.apply_symm_apply z,
    ContinuousLinearMap.ext fun z ↦ eL.symm_apply_apply z⟩, rfl⟩

/-- Invertibility of `id - U_{A_v}(d * T_v, 0)` for all state dimensions `d : ℕ` when `0` is not a
Floquet exponent of `A_v`. -/
theorem isUnit_one_sub_propagator_d_period {A_v : ℝ → Euc d →L[ℝ] Euc d}
    (hA_v : LocallyIntegrable A_v volume) {T_v : ℝ} [Fact (0 < T_v)]
    (hAper_v : Function.Periodic A_v T_v)
    (h_hyp : (0 : ℝ) ∉ floquetExponents A_v hA_v T_v hAper_v) :
    IsUnit (ContinuousLinearMap.id ℝ (Euc d) - ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨⟨_, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  · exact isUnit_one_sub_propagator_mul_period hA_v hAper_v h_hyp hd

/-- Unique `d * T_v`-horizon fixed-point operator
`[I_d - X_v(d T_v, 0)]⁻¹ ∫_0^{d T_v} X_v(d T_v, s) B_v(s) u(s) ds`. -/
noncomputable def hyperbolicFixedPoint (A_v : ℝ → Euc d →L[ℝ] Euc d)
    (B_v : ℝ → Euc m →L[ℝ] Euc d) (T_v : ℝ)
    (h_unit : IsUnit (ContinuousLinearMap.id ℝ (Euc d) -
      ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) 0))
    (u : ℝ → Euc m) : Euc d :=
  (↑h_unit.unit⁻¹ : Euc d →L[ℝ] Euc d)
    (∫ s in (0 : ℝ)..((d : ℝ) * T_v), ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) s (B_v s (u s)))

theorem hyperbolicFixedPoint_def (A_v : ℝ → Euc d →L[ℝ] Euc d) (B_v : ℝ → Euc m →L[ℝ] Euc d)
    (T_v : ℝ) (h_unit : IsUnit (ContinuousLinearMap.id ℝ (Euc d) -
      ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) 0)) (u : ℝ → Euc m) :
    hyperbolicFixedPoint A_v B_v T_v h_unit u =
      (↑h_unit.unit⁻¹ : Euc d →L[ℝ] Euc d)
        (∫ s in (0 : ℝ)..((d : ℝ) * T_v),
          ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) s (B_v s (u s))) := by rfl

/-- Initial state `y` is a `d * T_v` fixed point of `controlTrajectory A_v B_v 0 y u` if and only
if `y = hyperbolicFixedPoint A_v B_v T_v h_unit u`. -/
theorem controlTrajectory_d_period_eq_self_iff (A_v : ℝ → Euc d →L[ℝ] Euc d)
    (B_v : ℝ → Euc m →L[ℝ] Euc d) (T_v : ℝ)
    (h_unit : IsUnit (ContinuousLinearMap.id ℝ (Euc d) -
      ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) 0)) (y : Euc d) (u : ℝ → Euc m) :
    controlTrajectory A_v B_v 0 y u ((d : ℝ) * T_v) = y ↔
      y = hyperbolicFixedPoint A_v B_v T_v h_unit u := by
  rw [controlTrajectory_eq_propagator_add_integral, hyperbolicFixedPoint_def]
  let M : Euc d →L[ℝ] Euc d := ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) 0
  let L : Euc d →L[ℝ] Euc d := ContinuousLinearMap.id ℝ (Euc d) - M
  let R : Euc d →L[ℝ] Euc d := ↑h_unit.unit⁻¹
  let I : Euc d := ∫ s in (0 : ℝ)..((d : ℝ) * T_v),
    ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) s (B_v s (u s))
  have hRL : R * L = 1 := h_unit.unit.inv_mul
  have hLR : L * R = 1 := h_unit.unit.mul_inv
  change M y + I = y ↔ y = R I
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hLy : L y = I := by
      dsimp only [L]; rw [sub_apply, ContinuousLinearMap.id_apply]
      nth_rw 1 [← h]; exact add_sub_cancel_left (M y) I
    calc y = (R * L) y := by rw [hRL, one_apply_eq_self]
      _ = R I := by rw [← hLy]; rfl
  · rintro rfl
    have hLRI : L (R I) = I := by change (L * R) I = I; rw [hLR, one_apply_eq_self]
    dsimp only [L] at hLRI
    rw [sub_apply, ContinuousLinearMap.id_apply] at hLRI
    exact add_eq_of_eq_sub' hLRI.symm

/-- For quasi-affine systems with hyperbolic periodic `v`, `quasiAffineTrajectory` returns `y` to
`y` at time `d * T_v` if and only if `y = hyperbolicFixedPoint ... u`. -/
theorem quasiAffineTrajectory_d_period_eq_self_iff (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) (B : Euc p → Euc m →L[ℝ] Euc d)
    (v : ℝ → Euc p) (T_v : ℝ)
    (h_unit : IsUnit (ContinuousLinearMap.id ℝ (Euc d) -
      ODE.l1LinearPropagator (fun s ↦ quasiAffineA A₀ A_mul (v s)) ((d : ℝ) * T_v) 0))
    (y : Euc d) (u : ℝ → Euc m) :
    quasiAffineTrajectory A₀ A_mul B y u v ((d : ℝ) * T_v) = y ↔
      y = hyperbolicFixedPoint (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s))
        T_v h_unit u :=
  controlTrajectory_d_period_eq_self_iff _ _ T_v h_unit y u

/-- Under `d * T_v`-periodic control `u ∈ L^∞`, `controlTrajectory A_v B_v 0 y u` is
`d * T_v`-periodic on all of `ℝ` if and only if `y = hyperbolicFixedPoint A_v B_v T_v h_unit u`. -/
theorem periodic_controlTrajectory_d_period_iff {A_v : ℝ → Euc d →L[ℝ] Euc d}
    {B_v : ℝ → Euc m →L[ℝ] Euc d} (hA_v : LocallyIntegrable A_v volume)
    (hB_v : MemLp B_v ⊤ volume) {T_v : ℝ} (hAper_v : Function.Periodic A_v T_v)
    (hBper_v : Function.Periodic B_v T_v)
    (h_unit : IsUnit (ContinuousLinearMap.id ℝ (Euc d) -
      ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) 0))
    {u : ℝ → Euc m} (hu : MemLp u ⊤ volume) (hu_per : Function.Periodic u ((d : ℝ) * T_v))
    (y : Euc d) :
    Function.Periodic (controlTrajectory A_v B_v 0 y u) ((d : ℝ) * T_v) ↔
      y = hyperbolicFixedPoint A_v B_v T_v h_unit u := by
  rw [← controlTrajectory_d_period_eq_self_iff A_v B_v T_v h_unit y u]
  refine ⟨fun hper ↦ by simpa only [zero_add, controlTrajectory_self] using hper 0, fun hfix t ↦ ?_⟩
  have hBu := locallyIntegrable_clm_apply hB_v hu
  have hsh := controlTrajectory_add_nat_mul_period hA_v hAper_v hBper_v d 0 y u t
  rw [zero_add] at hsh
  rw [← controlTrajectory_comp hA_v hBu 0 ((d : ℝ) * T_v) y (t + (d : ℝ) * T_v), hfix, hsh]
  congr 1; exact funext hu_per

/-- Global `L^∞` Lipschitz continuity of `hyperbolicFixedPoint` with respect to `u ∈ L^∞(ℝ)`. -/
theorem exists_lipschitz_hyperbolicFixedPoint {A_v : ℝ → Euc d →L[ℝ] Euc d}
    {B_v : ℝ → Euc m →L[ℝ] Euc d} (hA_v : LocallyIntegrable A_v volume)
    (hB_v : MemLp B_v ⊤ volume) {T_v : ℝ} (hTv : 0 ≤ T_v)
    (h_unit : IsUnit (ContinuousLinearMap.id ℝ (Euc d) -
      ODE.l1LinearPropagator A_v ((d : ℝ) * T_v) 0)) :
    ∃ C ≥ (0 : ℝ), ∀ (u₁ u₂ : ℝ → Euc m) (hu₁ : MemLp u₁ ⊤ volume) (hu₂ : MemLp u₂ ⊤ volume),
      ‖hyperbolicFixedPoint A_v B_v T_v h_unit u₁ - hyperbolicFixedPoint A_v B_v T_v h_unit u₂‖ ≤
        C * ‖hu₁.toLp u₁ - hu₂.toLp u₂‖ := by
  let T_d : ℝ := (d : ℝ) * T_v
  have hTd : 0 ≤ T_d := mul_nonneg (Nat.cast_nonneg d) hTv
  let R : Euc d →L[ℝ] Euc d := ↑h_unit.unit⁻¹
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ODE.continuous_l1LinearPropagator_right hA_v T_d).continuousOn (s := Icc 0 T_d))
  let M_U : ℝ := max M₀ 0
  have hMU : 0 ≤ M_U := le_max_right _ _
  refine ⟨‖R‖ * (T_d * (M_U * ‖hB_v.toLp B_v‖)), by positivity, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  rw [hyperbolicFixedPoint_def, hyperbolicFixedPoint_def, ← map_sub,
    ← intervalIntegral.integral_sub
      (ODE.intervalIntegrable_l1LinearPropagator_apply hA_v
        (locallyIntegrable_clm_apply hB_v hu₁) T_d 0 T_d)
      (ODE.intervalIntegrable_l1LinearPropagator_apply hA_v
        (locallyIntegrable_clm_apply hB_v hu₂) T_d 0 T_d)]
  have hsub_eq : (fun s ↦ ODE.l1LinearPropagator A_v T_d s (B_v s (u₁ s)) -
      ODE.l1LinearPropagator A_v T_d s (B_v s (u₂ s))) =
      fun s ↦ ODE.l1LinearPropagator A_v T_d s (B_v s (u₁ s - u₂ s)) := by
    ext1 s; rw [← map_sub, ← map_sub]
  rw [hsub_eq]
  let w : Lp (Euc m) ⊤ (volume : Measure ℝ) := hu₁.toLp u₁ - hu₂.toLp u₂
  have hw_ae : ∀ᵐ s ∂volume, u₁ s - u₂ s = (w : ℝ → Euc m) s := by
    filter_upwards [hu₁.coeFn_toLp, hu₂.coeFn_toLp, Lp.coeFn_sub (hu₁.toLp u₁) (hu₂.toLp u₂)]
      with s h1 h2 hsub using by rw [hsub, Pi.sub_apply, h1, h2]
  have hint_le : ‖∫ s in (0 : ℝ)..T_d, ODE.l1LinearPropagator A_v T_d s (B_v s (u₁ s - u₂ s))‖ ≤
      T_d * (M_U * ‖hB_v.toLp B_v‖ * ‖w‖) := by
    refine norm_zero_to_t_integral_le ⟨hTd, le_rfl⟩ (by positivity) ?_
    filter_upwards [hB_v.coeFn_toLp, ae_norm_le_lpNorm_local (hB_v.toLp B_v),
      hw_ae, ae_norm_le_lpNorm_local w] with s hBeq hBn hweq hwn hsIoc
    have hUn : ‖ODE.l1LinearPropagator A_v T_d s‖ ≤ M_U :=
      (hM₀ s ⟨hsIoc.1.le, hsIoc.2⟩).trans (le_max_left _ _)
    have hBn' : ‖B_v s‖ ≤ ‖hB_v.toLp B_v‖ := by rw [← hBeq]; exact hBn
    have hun' : ‖u₁ s - u₂ s‖ ≤ ‖w‖ := by rw [hweq]; exact hwn
    calc ‖ODE.l1LinearPropagator A_v T_d s (B_v s (u₁ s - u₂ s))‖
        ≤ ‖ODE.l1LinearPropagator A_v T_d s‖ * (‖B_v s‖ * ‖u₁ s - u₂ s‖) :=
          ((ODE.l1LinearPropagator A_v T_d s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((B_v s).le_opNorm _) (norm_nonneg _))
      _ ≤ M_U * (‖hB_v.toLp B_v‖ * ‖w‖) :=
          mul_le_mul hUn (mul_le_mul hBn' hun' (norm_nonneg _) (norm_nonneg _))
            (by positivity) hMU
      _ = M_U * ‖hB_v.toLp B_v‖ * ‖w‖ := by ring
  calc ‖R (∫ s in (0 : ℝ)..T_d, ODE.l1LinearPropagator A_v T_d s (B_v s (u₁ s - u₂ s)))‖
      ≤ ‖R‖ * (T_d * (M_U * ‖hB_v.toLp B_v‖ * ‖w‖)) :=
        (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _))
    _ = (‖R‖ * (T_d * (M_U * ‖hB_v.toLp B_v‖))) * ‖w‖ := by ring

/-- Specialization of `exists_lipschitz_hyperbolicFixedPoint` to a periodic admissible control
`v ∈ admissibleControls V` of the quasi-affine system. -/
theorem exists_lipschitz_quasiAffine_hyperbolicFixedPoint (A₀ : Euc d →L[ℝ] Euc d)
    (A_mul : Fin p → Euc d →L[ℝ] Euc d) {V : Set (Euc p)} {B : Euc p → Euc m →L[ℝ] Euc d}
    (hV : IsCompact V) (hB : ContinuousOn B V) {v : ℝ → Euc p} (hv : v ∈ admissibleControls V)
    {T_v : ℝ} [Fact (0 < T_v)] (hv_per : Function.Periodic v T_v)
    (h_hyp : (0 : ℝ) ∉ floquetExponents (fun s ↦ quasiAffineA A₀ A_mul (v s))
      (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1) T_v
      (periodic_quasiAffineA_comp A₀ A_mul hv_per)) :
    let h_unit := isUnit_one_sub_propagator_d_period
      (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1)
      (periodic_quasiAffineA_comp A₀ A_mul hv_per) h_hyp
    ∃ C ≥ (0 : ℝ), ∀ (u₁ u₂ : ℝ → Euc m) (hu₁ : MemLp u₁ ⊤ volume) (hu₂ : MemLp u₂ ⊤ volume),
      ‖hyperbolicFixedPoint (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) T_v h_unit u₁ -
        hyperbolicFixedPoint (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s))
          T_v h_unit u₂‖ ≤
        C * ‖hu₁.toLp u₁ - hu₂.toLp u₂‖ :=
  exists_lipschitz_hyperbolicFixedPoint
    (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1)
    (memLp_quasiAffineB_comp hV hB hv) (Fact.out : 0 < T_v).le _

end HyperbolicFixedPoint

end Papers.arxiv_2212_05308
