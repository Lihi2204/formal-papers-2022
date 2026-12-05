module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Landysh N. Bakirova, Marina A. Shurygina,
   Vadim V. Shurygin,, "Symmetries of the Black-Scholes-Merton equation for European options",
   arXiv:2212.12476, https://arxiv.org/abs/2212.12476. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12476.ReductionCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Prolongation Formulas for the Black-Scholes-Merton PDE

Explicit first- and second-order Olver prolongation formulas for projectable `u`-affine scalar
PDE point vector fields, together with explicit Fréchet derivative evaluations of
`ScalarPdeVectorField.prolong3Action` on `bsmPde` and `bsmReciprocalPde` and shared
time-exponential directional calculus helpers for symmetry verification.

## Main declarations

- `sum_fin3`: expansion of `∑ i : Fin 3, g i` as `g 0 + g 1 + g 2`.
- `prolong1_of_projectable_affine`, `prolong2_of_projectable_affine`: explicit first- and
  second-order prolongation coefficients for `u`-affine projectable vector fields.
- `prolong1_projectable_linear`, `prolong2_projectable_linear`, `prolong_linear_eval`:
  3-dimensional projectable `u`-linear (`η(z, u) = c(z) u`) prolongation specializations.
- `prolong3Action_bsmPde`, `prolong3Action_bsmReciprocalPde`, `bsmReciprocalPde_eq_zero_expanded`.
- `hasSpatialDerivAt_exp_mul_t`, `hasSpatialDerivAt_exp_mul_t_mul_x`,
  `hasSpatialDerivAt_exp_mul_t_mul_ym`, `spatialPartial2_ite_indep2_eq_zero`,
  `spatialPartial2_only_time_eq_zero`, `spatialPartial2_time_coeff_vanish`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`):
- Prolongation calculus for the determining equations of  (`main.tex:83-176`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology
open ContinuousLinearMap (comp_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold

/-- Expand a sum over `Fin 3` into its three components. -/
lemma sum_fin3 (g : Fin 3 → ℝ) : ∑ i : Fin 3, g i = g 0 + g 1 + g 2 :=
  Fin.sum_univ_three g

/-! ### 1. Projectable `u`-affine first- and second-order prolongations -/

section ProjectableAffine

private lemma indepPartial_affine_eta {p : ℕ} {c b : (Fin p → ℝ) → ℝ} {z : Fin p → ℝ}
    (hc : DifferentiableAt ℝ c z) (hb : DifferentiableAt ℝ b z) (i : Fin p) (u : ℝ) :
    indepPartial i (fun q : (Fin p → ℝ) × ℝ ↦ c q.1 * q.2 + b q.1) z u =
      spatialPartial i c z * u + spatialPartial i b z := by
  have hc1 : DifferentiableAt ℝ (fun q : (Fin p → ℝ) × ℝ ↦ c q.1) (z, u) :=
    hc.comp (z, u) (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ).differentiableAt
  have hb1 : DifferentiableAt ℝ (fun q : (Fin p → ℝ) × ℝ ↦ b q.1) (z, u) :=
    hb.comp (z, u) (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ).differentiableAt
  have hu1 : DifferentiableAt ℝ (fun q : (Fin p → ℝ) × ℝ ↦ q.2) (z, u) :=
    (ContinuousLinearMap.snd ℝ (Fin p → ℝ) ℝ).differentiableAt
  rw [indepPartial_add i (hc1.fun_mul hu1) hb1, indepPartial_mul i hc1 hu1]
  simp

private lemma depPartial_affine_eta {p : ℕ} (c b : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin p → ℝ) × ℝ ↦ c q.1 * q.2 + b q.1) z u = c z := by
  rw [depPartial_def]
  have hd : HasDerivAt (fun τ : ℝ ↦ c z * (u + τ) + b z) (c z * 1) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add u).const_mul (c z)).add_const (b z)
  simp [hd.deriv]

/-- First-order prolongation coefficient for a projectable vector field `ξ(z, u) = ξ₀(z)`
with `u`-affine dependent component `η(z, u) = c(z) u + b(z)`. -/
theorem prolong1_of_projectable_affine {p : ℕ} (X : ScalarPdeVectorField p)
    {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)} {c b : (Fin p → ℝ) → ℝ}
    (hproj : ∀ z' u', X.xi z' u' = ξ₀ z')
    (haff : ∀ z' u', X.eta z' u' = c z' * u' + b z')
    {z : Fin p → ℝ} (u : ℝ) (u₁ : Fin p → ℝ) (i : Fin p)
    (hc : DifferentiableAt ℝ c z) (hb : DifferentiableAt ℝ b z)
    (hξ : ∀ m, DifferentiableAt ℝ (fun w ↦ ξ₀ w m) z) :
    X.prolong1 z u u₁ i =
      spatialPartial i c z * u + spatialPartial i b z + c z * u₁ i -
        ∑ m : Fin p, u₁ m * spatialPartial i (fun w ↦ ξ₀ w m) z := by
  have heta_eq : (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2) =
      fun q ↦ c q.1 * q.2 + b q.1 := funext fun q ↦ haff q.1 q.2
  have hc1 : DifferentiableAt ℝ (fun q : (Fin p → ℝ) × ℝ ↦ c q.1) (z, u) :=
    hc.comp (z, u) (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ).differentiableAt
  have hb1 : DifferentiableAt ℝ (fun q : (Fin p → ℝ) × ℝ ↦ b q.1) (z, u) :=
    hb.comp (z, u) (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ).differentiableAt
  have hu1 : DifferentiableAt ℝ (fun q : (Fin p → ℝ) × ℝ ↦ q.2) (z, u) :=
    (ContinuousLinearMap.snd ℝ (Fin p → ℝ) ℝ).differentiableAt
  have heta_diff : DifferentiableAt ℝ (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2) (z, u) := by
    rw [heta_eq]; exact (hc1.fun_mul hu1).fun_add hb1
  have hxi_eq : ∀ m, (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) = fun q ↦ ξ₀ q.1 m :=
    fun m ↦ funext fun q ↦ congrFun (hproj q.1 q.2) m
  have hxi_diff : ∀ m, DifferentiableAt ℝ (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) (z, u) :=
    fun m ↦ by
      rw [hxi_eq m]
      exact (hξ m).comp (z, u) (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ).differentiableAt
  rw [X.prolong1_eq_coord i u₁ heta_diff hxi_diff, heta_eq,
    indepPartial_affine_eta hc hb i u, depPartial_affine_eta c b z u]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun (m : Fin p) _ ↦ by
      rw [hxi_eq m, indepPartial_fst_only (g := fun w ↦ ξ₀ w m),
        depPartial_fst_only (g := fun w ↦ ξ₀ w m)]; ring

private noncomputable def affProlong1Model {p : ℕ} (ξ₀ : (Fin p → ℝ) → (Fin p → ℝ))
    (c b : (Fin p → ℝ) → ℝ) (j : Fin p) (q : ScalarJet1 p) : ℝ :=
  let u₁ : Fin p → ℝ := q.2.2
  spatialPartial j c q.1 * q.2.1 + spatialPartial j b q.1 + c q.1 * u₁ j -
    ∑ m : Fin p, u₁ m * spatialPartial j (fun w ↦ ξ₀ w m) q.1

private lemma pdeTotalDeriv2_affProlong1Model {p : ℕ} {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    {c b : (Fin p → ℝ) → ℝ} {z : Fin p → ℝ} (u : ℝ) (u₁ : Fin p → ℝ)
    (u₂ : Fin p → Fin p → ℝ)
    (hc : ContDiffAt ℝ 2 c z) (hb : ContDiffAt ℝ 2 b z)
    (hξ : ∀ m, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w m) z) (i j : Fin p) :
    pdeTotalDeriv2 i (affProlong1Model ξ₀ c b j) z u u₁ u₂ =
      spatialPartial i (spatialPartial j c) z * u +
        spatialPartial j c z * u₁ i +
        spatialPartial i c z * u₁ j +
        spatialPartial i (spatialPartial j b) z +
        c z * u₂ i j -
        (∑ m : Fin p, u₂ i m * spatialPartial j (fun w ↦ ξ₀ w m) z) -
        ∑ m : Fin p, u₁ m * spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w m)) z := by
  let πz : ScalarJet1 p →L[ℝ] (Fin p → ℝ) := ContinuousLinearMap.fst ℝ (Fin p → ℝ) _
  let πu : ScalarJet1 p →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin p → ℝ) _)
  let πu1 : Fin p → (ScalarJet1 p →L[ℝ] ℝ) := fun m ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin p → ℝ) _))
  have hdc : DifferentiableAt ℝ (spatialPartial j c) z :=
    (contDiffAt_spatialPartial (n := 1) j hc).differentiableAt (by norm_num)
  have hdb : DifferentiableAt ℝ (spatialPartial j b) z :=
    (contDiffAt_spatialPartial (n := 1) j hb).differentiableAt (by norm_num)
  have hc0 : DifferentiableAt ℝ c z := hc.differentiableAt (by norm_num)
  have hdξ : ∀ m, DifferentiableAt ℝ (spatialPartial j (fun w ↦ ξ₀ w m)) z :=
    fun m ↦ (contDiffAt_spatialPartial (n := 1) j (hξ m)).differentiableAt (by norm_num)
  have h1 := (hdc.hasFDerivAt.comp (z, u, u₁) πz.hasFDerivAt).fun_mul πu.hasFDerivAt
  have h2 := hdb.hasFDerivAt.comp (z, u, u₁) πz.hasFDerivAt
  have h3 := (hc0.hasFDerivAt.comp (z, u, u₁) πz.hasFDerivAt).fun_mul (πu1 j).hasFDerivAt
  have h4 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin p))) fun m _ ↦
    (πu1 m).hasFDerivAt.fun_mul ((hdξ m).hasFDerivAt.comp (z, u, u₁) πz.hasFDerivAt)
  have htot := ((h1.fun_add h2).fun_add h3).fun_sub h4
  have heq : affProlong1Model ξ₀ c b j = fun q ↦
      (spatialPartial j c ∘ πz) q * πu q + (spatialPartial j b ∘ πz) q +
        (c ∘ πz) q * πu1 j q -
        ∑ m : Fin p, πu1 m q * (spatialPartial j (fun w ↦ ξ₀ w m) ∘ πz) q := rfl
  rw [pdeTotalDeriv2_def, heq, htot.fderiv]
  simp only [sub_apply, add_apply, smul_apply, sum_apply, comp_apply, proj_apply,
    coe_fst', coe_snd', Function.comp_apply, smul_eq_mul, πz, πu, πu1,
    ← spatialPartial_eq_fderiv i hdc, ← spatialPartial_eq_fderiv i hdb,
    ← spatialPartial_eq_fderiv i hc0, ← spatialPartial_eq_fderiv i (hdξ _),
    Finset.sum_add_distrib]
  simp_rw [mul_comm (spatialPartial j (fun w ↦ ξ₀ w _) z)]
  ring

/-- Second-order prolongation coefficient for a projectable vector field `ξ(z, u) = ξ₀(z)`
with `u`-affine dependent component `η(z, u) = c(z) u + b(z)`, requiring only `C²` regularity
at `z`. -/
theorem prolong2_of_projectable_affine {p : ℕ} (X : ScalarPdeVectorField p)
    {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)} {c b : (Fin p → ℝ) → ℝ}
    (hproj : ∀ z' u', X.xi z' u' = ξ₀ z')
    (haff : ∀ z' u', X.eta z' u' = c z' * u' + b z')
    {z : Fin p → ℝ} (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) (i j : Fin p)
    (hc : ContDiffAt ℝ 2 c z) (hb : ContDiffAt ℝ 2 b z)
    (hξ : ∀ m, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w m) z) :
    X.prolong2 z u u₁ u₂ i j =
      spatialPartial i (spatialPartial j c) z * u +
        spatialPartial j c z * u₁ i +
        spatialPartial i c z * u₁ j +
        spatialPartial i (spatialPartial j b) z +
        c z * u₂ i j -
        (∑ m : Fin p, u₂ i m * spatialPartial j (fun w ↦ ξ₀ w m) z) -
        (∑ m : Fin p, u₂ m j * spatialPartial i (fun w ↦ ξ₀ w m) z) -
        ∑ m : Fin p, u₁ m * spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w m)) z := by
  have hev_c : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ c w :=
    (hc.eventually (by norm_num)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hev_b : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ b w :=
    (hb.eventually (by norm_num)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hev_ξ : ∀ᶠ w in 𝓝 z, ∀ m, DifferentiableAt ℝ (fun y ↦ ξ₀ y m) w :=
    eventually_all.mpr fun m ↦
      ((hξ m).eventually (by norm_num)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hev_j1 : (fun q : ScalarJet1 p ↦ X.prolong1 q.1 q.2.1 q.2.2 j) =ᶠ[𝓝 (z, u, u₁)]
      affProlong1Model ξ₀ c b j := by
    have hfst : ContinuousAt (fun q : ScalarJet1 p ↦ q.1) (z, u, u₁) := continuousAt_fst
    have hnhds : ∀ᶠ q : ScalarJet1 p in 𝓝 (z, u, u₁),
        DifferentiableAt ℝ c q.1 ∧ DifferentiableAt ℝ b q.1 ∧
          ∀ m, DifferentiableAt ℝ (fun y ↦ ξ₀ y m) q.1 :=
      hfst.eventually (hev_c.and (hev_b.and hev_ξ))
    refine hnhds.mono fun q ⟨hqc, hqb, hqξ⟩ ↦ ?_
    exact prolong1_of_projectable_affine X hproj haff q.2.1 q.2.2 j hqc hqb hqξ
  have hD2 : pdeTotalDeriv2 i (fun q : ScalarJet1 p ↦ X.prolong1 q.1 q.2.1 q.2.2 j) z u u₁ u₂ =
      pdeTotalDeriv2 i (affProlong1Model ξ₀ c b j) z u u₁ u₂ := by
    rw [pdeTotalDeriv2_def, pdeTotalDeriv2_def, hev_j1.fderiv_eq]
  have hxi_eq : ∀ m, (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) = fun q ↦ ξ₀ q.1 m :=
    fun m ↦ funext fun q ↦ congrFun (hproj q.1 q.2) m
  have hD1 : ∀ m, pdeTotalDeriv1 i (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) z u u₁ =
      spatialPartial i (fun w ↦ ξ₀ w m) z := fun m ↦ by
    rw [hxi_eq m]
    exact pdeTotalDeriv1_fst_only i ((hξ m).differentiableAt (by norm_num))
  rw [X.prolong2_def, hD2, pdeTotalDeriv2_affProlong1Model u u₁ u₂ hc hb hξ i j]
  simp only [hD1]
  ring

end ProjectableAffine

/-! ### 2. Fréchet derivative of `bsmPde` and `bsmReciprocalPde` -/

section BsmFrechet

private def bsmLikeOp (a₀₀ a₀₁ a₁₁ b₀ b₁ c : ℝ → ℝ) (q : ScalarJet3 3) : ℝ :=
  a₀₀ (q.1 1) * (q.1 0) ^ 2 * q.2.2.2.1 0 0 +
    a₀₁ (q.1 1) * q.1 0 * q.2.2.2.1 0 1 +
    a₁₁ (q.1 1) * q.2.2.2.1 1 1 +
    b₀ (q.1 1) * q.1 0 * q.2.2.1 0 +
    b₁ (q.1 1) * q.2.2.1 1 +
    c (q.1 1) * q.2.1 +
    q.2.2.1 2

private lemma prolong3Action_bsmLikeOp (a₀₀ a₀₁ a₁₁ b₀ b₁ c : ℝ → ℝ)
    (X : ScalarPdeVectorField 3) (q : ScalarJet3 3)
    (ha₀₀ : DifferentiableAt ℝ a₀₀ (q.1 1))
    (ha₀₁ : DifferentiableAt ℝ a₀₁ (q.1 1))
    (ha₁₁ : DifferentiableAt ℝ a₁₁ (q.1 1))
    (hb₀ : DifferentiableAt ℝ b₀ (q.1 1))
    (hb₁ : DifferentiableAt ℝ b₁ (q.1 1))
    (hc : DifferentiableAt ℝ c (q.1 1)) :
    X.prolong3Action (bsmLikeOp a₀₀ a₀₁ a₁₁ b₀ b₁ c) q =
      deriv a₀₀ (q.1 1) * X.xi q.1 q.2.1 1 * (q.1 0) ^ 2 * q.2.2.2.1 0 0 +
        a₀₀ (q.1 1) * (2 * q.1 0 * X.xi q.1 q.2.1 0) * q.2.2.2.1 0 0 +
        a₀₀ (q.1 1) * (q.1 0) ^ 2 * X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 0 +
        deriv a₀₁ (q.1 1) * X.xi q.1 q.2.1 1 * q.1 0 * q.2.2.2.1 0 1 +
        a₀₁ (q.1 1) * X.xi q.1 q.2.1 0 * q.2.2.2.1 0 1 +
        a₀₁ (q.1 1) * q.1 0 * X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 1 +
        deriv a₁₁ (q.1 1) * X.xi q.1 q.2.1 1 * q.2.2.2.1 1 1 +
        a₁₁ (q.1 1) * X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 1 1 +
        deriv b₀ (q.1 1) * X.xi q.1 q.2.1 1 * q.1 0 * q.2.2.1 0 +
        b₀ (q.1 1) * X.xi q.1 q.2.1 0 * q.2.2.1 0 +
        b₀ (q.1 1) * q.1 0 * X.prolong1 q.1 q.2.1 q.2.2.1 0 +
        deriv b₁ (q.1 1) * X.xi q.1 q.2.1 1 * q.2.2.1 1 +
        b₁ (q.1 1) * X.prolong1 q.1 q.2.1 q.2.2.1 1 +
        deriv c (q.1 1) * X.xi q.1 q.2.1 1 * q.2.1 +
        c (q.1 1) * X.eta q.1 q.2.1 +
        X.prolong1 q.1 q.2.1 q.2.2.1 2 := by
  let px : ScalarJet3 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)
  let py : ScalarJet3 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)
  let pu : ScalarJet3 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)
  let pu1 : Fin 3 → (ScalarJet3 3 →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)))
  let pu2 : Fin 3 → Fin 3 → (ScalarJet3 3 →L[ℝ] ℝ) := fun i j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin 3 → Fin 3 → ℝ) _).comp
          ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _).comp
            ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)))))
  have hx2 : HasFDerivAt (fun r : ScalarJet3 3 ↦ (px r) ^ 2) ((2 * q.1 0) • px) q := by
    have hmul := (px.hasFDerivAt (x := q)).fun_mul (px.hasFDerivAt (x := q))
    simpa [sq, two_mul, add_smul, px] using hmul
  have t1 :=
    ((ha₀₀.hasDerivAt.comp_hasFDerivAt q py.hasFDerivAt).fun_mul hx2).fun_mul (pu2 0 0).hasFDerivAt
  have t2 :=
    ((ha₀₁.hasDerivAt.comp_hasFDerivAt q py.hasFDerivAt).fun_mul px.hasFDerivAt).fun_mul
      (pu2 0 1).hasFDerivAt
  have t3 :=
    (ha₁₁.hasDerivAt.comp_hasFDerivAt q py.hasFDerivAt).fun_mul (pu2 1 1).hasFDerivAt
  have t4 :=
    ((hb₀.hasDerivAt.comp_hasFDerivAt q py.hasFDerivAt).fun_mul px.hasFDerivAt).fun_mul
      (pu1 0).hasFDerivAt
  have t5 :=
    (hb₁.hasDerivAt.comp_hasFDerivAt q py.hasFDerivAt).fun_mul (pu1 1).hasFDerivAt
  have t6 :=
    (hc.hasDerivAt.comp_hasFDerivAt q py.hasFDerivAt).fun_mul pu.hasFDerivAt
  have htot := (((((t1.fun_add t2).fun_add t3).fun_add t4).fun_add t5).fun_add t6).fun_add
    (pu1 2).hasFDerivAt
  have heq : bsmLikeOp a₀₀ a₀₁ a₁₁ b₀ b₁ c = fun r ↦
      (a₀₀ ∘ py) r * (px r) ^ 2 * pu2 0 0 r + (a₀₁ ∘ py) r * px r * pu2 0 1 r +
        (a₁₁ ∘ py) r * pu2 1 1 r + (b₀ ∘ py) r * px r * pu1 0 r + (b₁ ∘ py) r * pu1 1 r +
        (c ∘ py) r * pu r + pu1 2 r := rfl
  rw [X.prolong3Action_def, heq, htot.fderiv]
  simp only [add_apply, smul_apply, comp_apply, proj_apply, coe_fst', coe_snd',
    Function.comp_apply, smul_eq_mul, px, py, pu, pu1, pu2]
  ring

/-- Explicit third-order prolongation action of `X : ScalarPdeVectorField 3` on `bsmPde`. -/
theorem prolong3Action_bsmPde (r ρ m mu alpha beta : ℝ) (f : ℝ → ℝ)
    (X : ScalarPdeVectorField 3) (q : ScalarJet3 3)
    (hf : DifferentiableAt ℝ f (q.1 1)) (hf0 : f (q.1 1) ≠ 0) :
    X.prolong3Action (bsmPde r ρ m mu alpha beta f) q =
      f (q.1 1) * deriv f (q.1 1) * X.xi q.1 q.2.1 1 * (q.1 0) ^ 2 * q.2.2.2.1 0 0 +
        (f (q.1 1)) ^ 2 * q.1 0 * X.xi q.1 q.2.1 0 * q.2.2.2.1 0 0 +
        (1 / 2 : ℝ) * (f (q.1 1)) ^ 2 * (q.1 0) ^ 2 *
          X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 0 +
        ρ * beta * deriv f (q.1 1) * X.xi q.1 q.2.1 1 * q.1 0 * q.2.2.2.1 0 1 +
        ρ * beta * X.xi q.1 q.2.1 0 * f (q.1 1) * q.2.2.2.1 0 1 +
        ρ * beta * q.1 0 * f (q.1 1) * X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 1 +
        (1 / 2 : ℝ) * beta ^ 2 * X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 1 1 +
        r * X.xi q.1 q.2.1 0 * q.2.2.1 0 +
        r * q.1 0 * X.prolong1 q.1 q.2.1 q.2.2.1 0 +
        (-alpha + beta * ρ * (mu - r) * deriv f (q.1 1) / (f (q.1 1)) ^ 2) *
          X.xi q.1 q.2.1 1 * q.2.2.1 1 +
        (alpha * (m - q.1 1) - beta * ρ * (mu - r) / f (q.1 1)) *
          X.prolong1 q.1 q.2.1 q.2.2.1 1 -
        r * X.eta q.1 q.2.1 +
        X.prolong1 q.1 q.2.1 q.2.2.1 2 := by
  let a₀₀ : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (f y) ^ 2
  let a₀₁ : ℝ → ℝ := fun y ↦ ρ * beta * f y
  let a₁₁ : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ) * beta ^ 2
  let b₀ : ℝ → ℝ := fun _ ↦ r
  let b₁ : ℝ → ℝ := fun y ↦ alpha * (m - y) - beta * ρ * (mu - r) / f y
  let c : ℝ → ℝ := fun _ ↦ -r
  have heq : bsmPde r ρ m mu alpha beta f = bsmLikeOp a₀₀ a₀₁ a₁₁ b₀ b₁ c := by
    funext s; simp only [bsmPde_def, bsmLikeOp, a₀₀, a₀₁, a₁₁, b₀, b₁, c]; ring
  have ha₀₀ : HasDerivAt a₀₀ (f (q.1 1) * deriv f (q.1 1)) (q.1 1) := by
    have hpow : HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f (q.1 1) * deriv f (q.1 1)) (q.1 1) := by
      convert hf.hasDerivAt.fun_mul hf.hasDerivAt using 1
      · ext y; ring
      · ring
    convert hpow.const_mul (1 / 2 : ℝ) using 1
    ring
  have ha₀₁ : HasDerivAt a₀₁ (ρ * beta * deriv f (q.1 1)) (q.1 1) :=
    hf.hasDerivAt.const_mul (ρ * beta)
  have hb₁_lin : HasDerivAt (fun y : ℝ ↦ alpha * (m - y)) (-alpha) (q.1 1) := by
    simpa using ((hasDerivAt_const (q.1 1) m).sub (hasDerivAt_id (q.1 1))).const_mul alpha
  have hb₁_inv : HasDerivAt (fun y : ℝ ↦ beta * ρ * (mu - r) / f y)
      (-(beta * ρ * (mu - r)) * deriv f (q.1 1) / (f (q.1 1)) ^ 2) (q.1 1) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hf.hasDerivAt.inv hf0).const_mul (beta * ρ * (mu - r))
  have hb₁ : HasDerivAt b₁
      (-alpha + beta * ρ * (mu - r) * deriv f (q.1 1) / (f (q.1 1)) ^ 2) (q.1 1) := by
    convert hb₁_lin.fun_sub hb₁_inv using 1; ring
  rw [heq, prolong3Action_bsmLikeOp a₀₀ a₀₁ a₁₁ b₀ b₁ c X q
    ha₀₀.differentiableAt ha₀₁.differentiableAt (differentiableAt_const _)
    (differentiableAt_const _) hb₁.differentiableAt (differentiableAt_const _),
    ha₀₀.deriv, ha₀₁.deriv, hb₁.deriv]
  simp only [a₀₀, a₀₁, a₁₁, b₀, b₁, c, deriv_const']
  ring

/-- Explicit third-order prolongation action of `X : ScalarPdeVectorField 3` on
`bsmReciprocalPde`. -/
theorem prolong3Action_bsmReciprocalPde (r ρ m beta k g : ℝ)
    (X : ScalarPdeVectorField 3) (q : ScalarJet3 3) (hy : q.1 1 ≠ m) :
    X.prolong3Action (bsmReciprocalPde r ρ m beta k g) q =
      (k / (q.1 1 - m)) * (-k / (q.1 1 - m) ^ 2) * X.xi q.1 q.2.1 1 *
          (q.1 0) ^ 2 * q.2.2.2.1 0 0 +
        (k / (q.1 1 - m)) ^ 2 * q.1 0 * X.xi q.1 q.2.1 0 * q.2.2.2.1 0 0 +
        (1 / 2 : ℝ) * (k / (q.1 1 - m)) ^ 2 * (q.1 0) ^ 2 *
          X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 0 +
        ρ * beta * (-k / (q.1 1 - m) ^ 2) * X.xi q.1 q.2.1 1 * q.1 0 * q.2.2.2.1 0 1 +
        ρ * beta * X.xi q.1 q.2.1 0 * (k / (q.1 1 - m)) * q.2.2.2.1 0 1 +
        ρ * beta * q.1 0 * (k / (q.1 1 - m)) * X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 1 +
        (1 / 2 : ℝ) * beta ^ 2 * X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 1 1 +
        r * X.xi q.1 q.2.1 0 * q.2.2.1 0 +
        r * q.1 0 * X.prolong1 q.1 q.2.1 q.2.2.1 0 +
        (-(1 / 2 : ℝ) * g) * X.xi q.1 q.2.1 1 * q.2.2.1 1 +
        ((1 / 2 : ℝ) * g * (m - q.1 1)) * X.prolong1 q.1 q.2.1 q.2.2.1 1 -
        r * X.eta q.1 q.2.1 +
        X.prolong1 q.1 q.2.1 q.2.2.1 2 := by
  have hym : q.1 1 - m ≠ 0 := sub_ne_zero.mpr hy
  let fy : ℝ → ℝ := fun y ↦ k / (y - m)
  let a₀₀ : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (fy y) ^ 2
  let a₀₁ : ℝ → ℝ := fun y ↦ ρ * beta * fy y
  let a₁₁ : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ) * beta ^ 2
  let b₀ : ℝ → ℝ := fun _ ↦ r
  let b₁ : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * g * (m - y)
  let c : ℝ → ℝ := fun _ ↦ -r
  have heq : bsmReciprocalPde r ρ m beta k g = bsmLikeOp a₀₀ a₀₁ a₁₁ b₀ b₁ c := by
    funext s; simp only [bsmReciprocalPde_def, bsmLikeOp, fy, a₀₀, a₀₁, a₁₁, b₀, b₁, c]; ring
  have hfy : HasDerivAt fy (-k / (q.1 1 - m) ^ 2) (q.1 1) := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - m) 1 (q.1 1) := (hasDerivAt_id (q.1 1)).sub_const m
    simpa [fy, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using (hsub.inv hym).const_mul k
  have ha₀₀ : HasDerivAt a₀₀ ((k / (q.1 1 - m)) * (-k / (q.1 1 - m) ^ 2)) (q.1 1) := by
    have hpow : HasDerivAt (fun y ↦ (fy y) ^ 2)
        (2 * fy (q.1 1) * (-k / (q.1 1 - m) ^ 2)) (q.1 1) := by
      convert hfy.fun_mul hfy using 1
      · ext y; ring
      · ring
    convert hpow.const_mul (1 / 2 : ℝ) using 1
    ring
  have ha₀₁ : HasDerivAt a₀₁ (ρ * beta * (-k / (q.1 1 - m) ^ 2)) (q.1 1) :=
    hfy.const_mul (ρ * beta)
  have hb₁ : HasDerivAt b₁ (-(1 / 2 : ℝ) * g) (q.1 1) := by
    simpa [b₁] using ((hasDerivAt_const (q.1 1) m).sub (hasDerivAt_id (q.1 1))).const_mul
      ((1 / 2 : ℝ) * g)
  rw [heq, prolong3Action_bsmLikeOp a₀₀ a₀₁ a₁₁ b₀ b₁ c X q
    ha₀₀.differentiableAt ha₀₁.differentiableAt (differentiableAt_const _)
    (differentiableAt_const _) hb₁.differentiableAt (differentiableAt_const _),
    ha₀₀.deriv, ha₀₁.deriv, hb₁.deriv]
  simp only [a₀₀, a₀₁, a₁₁, b₀, b₁, c, fy, deriv_const']
  ring

end BsmFrechet

/-! ### 3. Projectable `u`-linear prolongations and directional calculus helpers -/

section ProjectableLinear

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [left; (right; left); (right; right)] <;> rfl

private lemma hasDeriv_coord (i j : Fin 3) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ w j) (if i = j then 1 else 0) z := by
  by_cases h : i = j
  · subst h; simp only [↓reduceIte]; exact hasSpatialDerivAt_coord_self i z
  · simp only [h, ↓reduceIte]; exact hasSpatialDerivAt_coord_ne j (Ne.symm h) z

private lemma spatialPartial2_const (i j : Fin 3) (c : ℝ) (z : Fin 3 → ℝ) :
    spatialPartial i (spatialPartial j (fun _ ↦ c)) z = 0 := by
  have heq : spatialPartial j (fun _ : Fin 3 → ℝ ↦ c) = fun _ ↦ 0 :=
    funext fun w ↦ spatialPartial_const j c w
  rw [heq, spatialPartial_const]

/-- Spatial directional derivative of `w ↦ exp (a * w 2)` on `Fin 3 → ℝ`. -/
lemma hasSpatialDerivAt_exp_mul_t (a : ℝ) (i : Fin 3) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ Real.exp (a * w 2))
      (if i = 2 then a * Real.exp (a * z 2) else 0) z := by
  refine ((hasSpatialDerivAt_const i a z).mul (hasDeriv_coord i 2 z)).exp.congr_deriv ?_
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte] <;> ring

/-- Spatial directional derivative of `w ↦ c * exp (a * w 2) * w 0` on `Fin 3 → ℝ`. -/
lemma hasSpatialDerivAt_exp_mul_t_mul_x (c a : ℝ) (i : Fin 3) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ c * Real.exp (a * w 2) * w 0)
      ((if i = 0 then c * Real.exp (a * z 2) else 0) +
        if i = 2 then c * a * Real.exp (a * z 2) * z 0 else 0) z := by
  refine (((hasSpatialDerivAt_exp_mul_t a i z).const_mul c).mul
    (hasDeriv_coord i 0 z)).congr_deriv ?_
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte] <;> ring

/-- Spatial directional derivative of `w ↦ c * exp (a * w 2) * (w 1 - m)` on `Fin 3 → ℝ`. -/
lemma hasSpatialDerivAt_exp_mul_t_mul_ym (c a m : ℝ) (i : Fin 3) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ c * Real.exp (a * w 2) * (w 1 - m))
      ((if i = 1 then c * Real.exp (a * z 2) else 0) +
        if i = 2 then c * a * Real.exp (a * z 2) * (z 1 - m) else 0) z := by
  refine (((hasSpatialDerivAt_exp_mul_t a i z).const_mul c).mul
    ((hasDeriv_coord i 1 z).sub (hasSpatialDerivAt_const i m z))).congr_deriv ?_
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte] <;> ring

/-- Second spatial partial derivative vanishes for `i, j ≠ 2` when the first partial in direction
`k` is supported on `i = k` and independent of `i ≠ 2`. -/
lemma spatialPartial2_ite_indep2_eq_zero (k : Fin 3) {f A B : (Fin 3 → ℝ) → ℝ}
    {z : Fin 3 → ℝ}
    (hA : ∀ (i : Fin 3), i ≠ 2 → ∀ τ : ℝ, A (z + τ • Pi.single i 1) = A z)
    (hd : ∀ q i, HasSpatialDerivAt i f
      ((if i = k then A q else 0) + if i = 2 then B q else 0) q)
    {i j : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) :
    spatialPartial i (spatialPartial j f) z = 0 :=
  spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hd q j) (by
    by_cases hjk : j = k
    · subst hjk; simp only [hj, ↓reduceIte, add_zero]
      exact hasSpatialDerivAt_const_of_indep fun τ ↦ hA i hi τ
    · simp only [hjk, hj, ↓reduceIte, add_zero]
      exact hasSpatialDerivAt_const i 0 z)

/-- Second spatial partial derivative vanishes whenever `j ≠ 2` and `f` depends only on time `w 2`.
-/
lemma spatialPartial2_only_time_eq_zero {f B : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hd : ∀ q i, HasSpatialDerivAt i f (if i = 2 then B q else 0) q)
    {i j : Fin 3} (hj : j ≠ 2) :
    spatialPartial i (spatialPartial j f) z = 0 :=
  spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hd q j)
    (by simp only [hj, ↓reduceIte]; exact hasSpatialDerivAt_const i 0 z)

/-- Vanishing of all `(0, 0)`, `(0, 1)`, `(1, 1)` second spatial partials of `ξ₀` when its first
partials are affine/exponential in time `t = w 2`. -/
lemma spatialPartial2_time_coeff_vanish (z : Fin 3 → ℝ)
    {ξ₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {A0 B0 A1 B1 B2 : (Fin 3 → ℝ) → ℝ}
    (hA0 : ∀ i : Fin 3, i ≠ 2 → ∀ τ : ℝ, A0 (z + τ • Pi.single i 1) = A0 z)
    (hA1 : ∀ i : Fin 3, i ≠ 2 → ∀ τ : ℝ, A1 (z + τ • Pi.single i 1) = A1 z)
    (hd0 : ∀ q i, HasSpatialDerivAt i (fun w ↦ ξ₀ w 0)
      ((if i = 0 then A0 q else 0) + if i = 2 then B0 q else 0) q)
    (hd1 : ∀ q i, HasSpatialDerivAt i (fun w ↦ ξ₀ w 1)
      ((if i = 1 then A1 q else 0) + if i = 2 then B1 q else 0) q)
    (hd2 : ∀ q i, HasSpatialDerivAt i (fun w ↦ ξ₀ w 2)
      (if i = 2 then B2 q else 0) q) :
    spatialPartial 0 (spatialPartial 0 (fun w ↦ ξ₀ w 0)) z = 0 ∧
    spatialPartial 0 (spatialPartial 1 (fun w ↦ ξ₀ w 0)) z = 0 ∧
    spatialPartial 1 (spatialPartial 1 (fun w ↦ ξ₀ w 0)) z = 0 ∧
    spatialPartial 0 (spatialPartial 0 (fun w ↦ ξ₀ w 1)) z = 0 ∧
    spatialPartial 0 (spatialPartial 1 (fun w ↦ ξ₀ w 1)) z = 0 ∧
    spatialPartial 1 (spatialPartial 1 (fun w ↦ ξ₀ w 1)) z = 0 ∧
    spatialPartial 0 (spatialPartial 0 (fun w ↦ ξ₀ w 2)) z = 0 ∧
    spatialPartial 0 (spatialPartial 1 (fun w ↦ ξ₀ w 2)) z = 0 ∧
    spatialPartial 1 (spatialPartial 1 (fun w ↦ ξ₀ w 2)) z = 0 :=
  ⟨spatialPartial2_ite_indep2_eq_zero 0 hA0 hd0 (by decide) (by decide),
   spatialPartial2_ite_indep2_eq_zero 0 hA0 hd0 (by decide) (by decide),
   spatialPartial2_ite_indep2_eq_zero 0 hA0 hd0 (by decide) (by decide),
   spatialPartial2_ite_indep2_eq_zero 1 hA1 hd1 (by decide) (by decide),
   spatialPartial2_ite_indep2_eq_zero 1 hA1 hd1 (by decide) (by decide),
   spatialPartial2_ite_indep2_eq_zero 1 hA1 hd1 (by decide) (by decide),
   spatialPartial2_only_time_eq_zero hd2 (by decide),
   spatialPartial2_only_time_eq_zero hd2 (by decide),
   spatialPartial2_only_time_eq_zero hd2 (by decide)⟩

/-- Expanded coordinate form of the zero-locus equation `bsmReciprocalPde ... = 0`. -/
lemma bsmReciprocalPde_eq_zero_expanded {r ρ m beta k g : ℝ}
    {z : Fin 3 → ℝ} {u₀ : ℝ} {u₁ : Fin 3 → ℝ} {u₂ : Fin 3 → Fin 3 → ℝ}
    {u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hH : bsmReciprocalPde r ρ m beta k g (z, u₀, u₁, u₂, u₃) = 0) :
    (1 / 2 : ℝ) * (k / (z 1 - m)) ^ 2 * (z 0) ^ 2 * u₂ 0 0 +
      ρ * beta * z 0 * (k / (z 1 - m)) * u₂ 0 1 + (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
      r * z 0 * u₁ 0 + (1 / 2 : ℝ) * g * (m - z 1) * u₁ 1 - r * u₀ + u₁ 2 = 0 := by
  simpa only [bsmReciprocalPde_def] using hH

/-- First-order prolongation coefficient for a 3D projectable `u`-linear vector field. -/
theorem prolong1_projectable_linear (X : ScalarPdeVectorField 3)
    {ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c : (Fin 3 → ℝ) → ℝ}
    (hproj : ∀ z' u', X.xi z' u' = ξ₀ z') (hlin : ∀ z' u', X.eta z' u' = c z' * u')
    (z : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (i : Fin 3)
    (hc : DifferentiableAt ℝ c z) (hξ : ∀ k, DifferentiableAt ℝ (fun w ↦ ξ₀ w k) z) :
    X.prolong1 z u u₁ i =
      spatialPartial i c z * u + c z * u₁ i -
        u₁ 0 * spatialPartial i (fun w ↦ ξ₀ w 0) z -
        u₁ 1 * spatialPartial i (fun w ↦ ξ₀ w 1) z -
        u₁ 2 * spatialPartial i (fun w ↦ ξ₀ w 2) z := by
  rw [prolong1_of_projectable_affine X hproj (fun z' u' ↦ by rw [hlin, add_zero])
    u u₁ i hc (differentiableAt_const _) hξ, spatialPartial_const, add_zero, Fin.sum_univ_three]
  ring

/-- Second-order prolongation coefficient for a 3D projectable `u`-linear vector field. -/
theorem prolong2_projectable_linear (X : ScalarPdeVectorField 3)
    {ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c : (Fin 3 → ℝ) → ℝ}
    (hproj : ∀ z' u', X.xi z' u' = ξ₀ z') (hlin : ∀ z' u', X.eta z' u' = c z' * u')
    (z : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ) (i j : Fin 3)
    (hc : ContDiffAt ℝ 2 c z) (hξ : ∀ k, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w k) z) :
    X.prolong2 z u u₁ u₂ i j =
      spatialPartial i (spatialPartial j c) z * u +
        spatialPartial j c z * u₁ i + spatialPartial i c z * u₁ j + c z * u₂ i j -
        (u₂ i 0 * spatialPartial j (fun w ↦ ξ₀ w 0) z +
          u₂ i 1 * spatialPartial j (fun w ↦ ξ₀ w 1) z +
          u₂ i 2 * spatialPartial j (fun w ↦ ξ₀ w 2) z) -
        (u₂ 0 j * spatialPartial i (fun w ↦ ξ₀ w 0) z +
          u₂ 1 j * spatialPartial i (fun w ↦ ξ₀ w 1) z +
          u₂ 2 j * spatialPartial i (fun w ↦ ξ₀ w 2) z) -
        (u₁ 0 * spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 0)) z +
          u₁ 1 * spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 1)) z +
          u₁ 2 * spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 2)) z) := by
  rw [prolong2_of_projectable_affine X hproj (fun z' u' ↦ by rw [hlin, add_zero])
    u u₁ u₂ i j hc contDiffAt_const hξ, spatialPartial2_const,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

/-- Bundled first- and second-order prolongation evaluation for a 3D projectable `u`-linear
vector field `ξ(z, u) = ξ₀(z)`, `η(z, u) = c(z) u`. -/
theorem prolong_linear_eval (X : ScalarPdeVectorField 3)
    {ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c : (Fin 3 → ℝ) → ℝ}
    (hproj : ∀ z' u', X.xi z' u' = ξ₀ z') (hlin : ∀ z' u', X.eta z' u' = c z' * u')
    (z : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (hc : ContDiffAt ℝ 2 c z) (hξ : ∀ k, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w k) z) :
    (∀ i : Fin 3, X.prolong1 z u u₁ i =
      spatialPartial i c z * u + c z * u₁ i -
        u₁ 0 * spatialPartial i (fun w ↦ ξ₀ w 0) z -
        u₁ 1 * spatialPartial i (fun w ↦ ξ₀ w 1) z -
        u₁ 2 * spatialPartial i (fun w ↦ ξ₀ w 2) z) ∧
    (∀ i j : Fin 3, X.prolong2 z u u₁ u₂ i j =
      spatialPartial i (spatialPartial j c) z * u +
        spatialPartial j c z * u₁ i + spatialPartial i c z * u₁ j + c z * u₂ i j -
        (u₂ i 0 * spatialPartial j (fun w ↦ ξ₀ w 0) z +
          u₂ i 1 * spatialPartial j (fun w ↦ ξ₀ w 1) z +
          u₂ i 2 * spatialPartial j (fun w ↦ ξ₀ w 2) z) -
        (u₂ 0 j * spatialPartial i (fun w ↦ ξ₀ w 0) z +
          u₂ 1 j * spatialPartial i (fun w ↦ ξ₀ w 1) z +
          u₂ 2 j * spatialPartial i (fun w ↦ ξ₀ w 2) z) -
        (u₁ 0 * spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 0)) z +
          u₁ 1 * spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 1)) z +
          u₁ 2 * spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 2)) z)) :=
  ⟨fun i ↦ prolong1_projectable_linear X hproj hlin z u u₁ i (hc.differentiableAt (by norm_num))
      fun k ↦ (hξ k).differentiableAt (by norm_num),
   fun i j ↦ prolong2_projectable_linear X hproj hlin z u u₁ u₂ i j hc hξ⟩

end ProjectableLinear

end Papers.arxiv_2212_12476
