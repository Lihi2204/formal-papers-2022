module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.FellerSemigroup
public import Papers.arxiv_2204_09354.ExampleC.Carrier

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Example C Generators: Walsh-Type and Concatenated Operators, Density, and PMP

Defines the Walsh-type Brownian generator `exaCGenerator` (`A`) on `C(StarGraph κ r, ℝ)` and the
concatenated generator `exaCConcatGenerator` (`A^{co}`) on `C(StarGraph κ r ⊕ Fin κ, ℝ)`, and
proves domain density (`dense_exaCDomain`, `dense_exaCConcatDomain`) and the positive maximum
principle (`positiveMaximumPrinciple_exaCGenerator`, `positiveMaximumPrinciple_exaCConcatGenerator`)
for Section 6.3 (, , `konkusarchiv.tex`, ll. 1064–1113).
-/

@[expose] public section

noncomputable section

open Filter Set ProbabilityTheory
open scoped BigOperators Polynomial Topology

namespace Papers.arxiv_2204_09354

section GeneratorsAndPMP

/-- Domain of the Walsh-type Brownian generator `A` on `C(StarGraph κ r, ℝ)`. -/
def exaCDomain (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ) :
    Submodule ℝ C(StarGraph κ r, ℝ) where
  carrier := {f : C(StarGraph κ r, ℝ) | ∃ hf : f ∈ exaC2Domain κ r hr,
    exaCF_center hr β α ⟨f, hf⟩ = 0 ∧ ∀ j : Fin κ, exaCF_arm hr q d j ⟨f, hf⟩ = 0}
  add_mem' := by
    rintro f₁ f₂ ⟨hf₁, hc₁, ha₁⟩ ⟨hf₂, hc₂, ha₂⟩
    refine ⟨(exaC2Domain κ r hr).add_mem hf₁ hf₂, ?_, fun j ↦ ?_⟩
    · have heq : (⟨f₁ + f₂, (exaC2Domain κ r hr).add_mem hf₁ hf₂⟩ : exaC2Domain κ r hr) =
          ⟨f₁, hf₁⟩ + ⟨f₂, hf₂⟩ := rfl
      rw [heq, exaCF_center_add, hc₁, hc₂, add_zero]
    · have heq : (⟨f₁ + f₂, (exaC2Domain κ r hr).add_mem hf₁ hf₂⟩ : exaC2Domain κ r hr) =
          ⟨f₁, hf₁⟩ + ⟨f₂, hf₂⟩ := rfl
      rw [heq, exaCF_arm_add, ha₁ j, ha₂ j, add_zero]
  zero_mem' := by
    refine ⟨(exaC2Domain κ r hr).zero_mem, ?_, fun j ↦ ?_⟩
    · have heq : (⟨0, (exaC2Domain κ r hr).zero_mem⟩ : exaC2Domain κ r hr) =
          (0 : ℝ) • ⟨0, (exaC2Domain κ r hr).zero_mem⟩ := by ext; simp
      rw [heq, exaCF_center_smul, zero_mul]
    · have heq : (⟨0, (exaC2Domain κ r hr).zero_mem⟩ : exaC2Domain κ r hr) =
          (0 : ℝ) • ⟨0, (exaC2Domain κ r hr).zero_mem⟩ := by ext; simp
      rw [heq, exaCF_arm_smul, zero_mul]
  smul_mem' := by
    rintro c f ⟨hf, hc, ha⟩
    refine ⟨(exaC2Domain κ r hr).smul_mem c hf, ?_, fun j ↦ ?_⟩
    · have heq : (⟨c • f, (exaC2Domain κ r hr).smul_mem c hf⟩ : exaC2Domain κ r hr) =
          c • ⟨f, hf⟩ := rfl
      rw [heq, exaCF_center_smul, hc, mul_zero]
    · have heq : (⟨c • f, (exaC2Domain κ r hr).smul_mem c hf⟩ : exaC2Domain κ r hr) =
          c • ⟨f, hf⟩ := rfl
      rw [heq, exaCF_arm_smul, ha j, mul_zero]

/-- Membership characterization for `exaCDomain`. -/
@[simp, grind =]
theorem mem_exaCDomain_iff {κ : ℕ} {r : ℝ} {hr : 0 < r} {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ}
    {f : C(StarGraph κ r, ℝ)} :
    f ∈ exaCDomain κ r hr β α q d ↔
      ∃ hf : f ∈ exaC2Domain κ r hr,
        exaCF_center hr β α ⟨f, hf⟩ = 0 ∧ ∀ j : Fin κ, exaCF_arm hr q d j ⟨f, hf⟩ = 0 := Iff.rfl

/-- Walsh-type Brownian generator `A f = ½ f''` on `C(StarGraph κ r, ℝ)`. -/
def exaCGenerator (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ) :
    C(StarGraph κ r, ℝ) →ₗ.[ℝ] C(StarGraph κ r, ℝ) where
  domain := exaCDomain κ r hr β α q d
  toFun :=
    { toFun := fun f ↦ (1 / 2 : ℝ) • starDeriv2 hr ⟨f.1, (mem_exaCDomain_iff.mp f.2).1⟩
      map_add' := fun f₁ f₂ ↦ by
        rw [← smul_add]; congr 1
        exact starDeriv2_add hr ⟨f₁.1, (mem_exaCDomain_iff.mp f₁.2).1⟩
          ⟨f₂.1, (mem_exaCDomain_iff.mp f₂.2).1⟩
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_comm]; congr 1
        exact starDeriv2_smul hr c ⟨f.1, (mem_exaCDomain_iff.mp f.2).1⟩ }

/-- Domain of `exaCGenerator`. -/
@[simp]
theorem exaCGenerator_domain (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ) :
    (exaCGenerator κ r hr β α q d).domain = exaCDomain κ r hr β α q d := rfl

/-- Evaluation of `exaCGenerator` as `½ • starDeriv2`. -/
theorem exaCGenerator_apply (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ)
    (f : (exaCGenerator κ r hr β α q d).domain) :
    exaCGenerator κ r hr β α q d f =
      (1 / 2 : ℝ) • starDeriv2 hr ⟨f.1, (mem_exaCDomain_iff.mp f.2).1⟩ := rfl

/-- Pointwise evaluation of `exaCGenerator` along arm `j`. -/
@[simp]
theorem exaCGenerator_apply_starArm (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d : ℝ) (f : (exaCGenerator κ r hr β α q d).domain) (j : Fin κ)
    (x : Set.Icc (0 : ℝ) r) :
    exaCGenerator κ r hr β α q d f (starArm j x) =
      (1 / 2 : ℝ) * starISecondDeriv hr.le (starRestrict κ r j (f : C(StarGraph κ r, ℝ))) x := by
  change ((1 / 2 : ℝ) • starDeriv2 hr ⟨f.1, (mem_exaCDomain_iff.mp f.2).1⟩) (starArm j x) = _
  rw [ContinuousMap.smul_apply, smul_eq_mul, starDeriv2_starArm]

/-- Restriction of `f : C(StarGraph κ r ⊕ Fin κ, ℝ)` to the star-graph component `StarGraph κ r`. -/
def starSumRestrictLeft (κ : ℕ) (r : ℝ) :
    C(StarGraph κ r ⊕ Fin κ, ℝ) →L[ℝ] C(StarGraph κ r, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨Sum.inl, continuous_inl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]; intro v; exact f.norm_coe_le_norm _)

/-- Evaluation of `starSumRestrictLeft`. -/
@[simp]
theorem starSumRestrictLeft_apply (κ : ℕ) (r : ℝ) (f : C(StarGraph κ r ⊕ Fin κ, ℝ))
    (v : StarGraph κ r) : starSumRestrictLeft κ r f v = f (Sum.inl v) := rfl

/-- Domain of the concatenated Walsh-type generator `A^{co}` on `C(StarGraph κ r ⊕ Fin κ, ℝ)`. -/
def exaCConcatDomain (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ)
    (dtilde : Fin κ → ℝ) : Submodule ℝ C(StarGraph κ r ⊕ Fin κ, ℝ) where
  carrier := {f : C(StarGraph κ r ⊕ Fin κ, ℝ) |
    ∃ hf : starSumRestrictLeft κ r f ∈ exaC2Domain κ r hr,
      exaCF_center hr β α ⟨starSumRestrictLeft κ r f, hf⟩ = 0 ∧
      ∀ j : Fin κ, exaCF_arm hr q d j ⟨starSumRestrictLeft κ r f, hf⟩ =
        dtilde j * f (Sum.inr j)}
  add_mem' := by
    rintro f₁ f₂ ⟨hf₁, hc₁, ha₁⟩ ⟨hf₂, hc₂, ha₂⟩
    have heq : (⟨starSumRestrictLeft κ r (f₁ + f₂),
        (exaC2Domain κ r hr).add_mem hf₁ hf₂⟩ : exaC2Domain κ r hr) =
        ⟨starSumRestrictLeft κ r f₁, hf₁⟩ + ⟨starSumRestrictLeft κ r f₂, hf₂⟩ := by ext; simp
    refine ⟨(exaC2Domain κ r hr).add_mem hf₁ hf₂, ?_, fun j ↦ ?_⟩
    · rw [heq, exaCF_center_add, hc₁, hc₂, add_zero]
    · rw [heq, exaCF_arm_add, ha₁ j, ha₂ j, ContinuousMap.add_apply]; ring
  zero_mem' := by
    have heq : (⟨starSumRestrictLeft κ r 0,
        (exaC2Domain κ r hr).zero_mem⟩ : exaC2Domain κ r hr) =
        (0 : ℝ) • ⟨0, (exaC2Domain κ r hr).zero_mem⟩ := by ext; simp
    refine ⟨(exaC2Domain κ r hr).zero_mem, ?_, fun j ↦ ?_⟩
    · rw [heq, exaCF_center_smul, zero_mul]
    · rw [heq, exaCF_arm_smul, zero_mul, ContinuousMap.zero_apply, mul_zero]
  smul_mem' := by
    rintro c f ⟨hf, hc, ha⟩
    have heq : (⟨starSumRestrictLeft κ r (c • f),
        (exaC2Domain κ r hr).smul_mem c hf⟩ : exaC2Domain κ r hr) =
        c • ⟨starSumRestrictLeft κ r f, hf⟩ := by ext; simp
    refine ⟨(exaC2Domain κ r hr).smul_mem c hf, ?_, fun j ↦ ?_⟩
    · rw [heq, exaCF_center_smul, hc, mul_zero]
    · rw [heq, exaCF_arm_smul, ha j, ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- Membership characterization for `exaCConcatDomain`. -/
@[simp, grind =]
theorem mem_exaCConcatDomain_iff {κ : ℕ} {r : ℝ} {hr : 0 < r} {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ}
    {dtilde : Fin κ → ℝ} {f : C(StarGraph κ r ⊕ Fin κ, ℝ)} :
    f ∈ exaCConcatDomain κ r hr β α q d dtilde ↔
      ∃ hf : starSumRestrictLeft κ r f ∈ exaC2Domain κ r hr,
        exaCF_center hr β α ⟨starSumRestrictLeft κ r f, hf⟩ = 0 ∧
        ∀ j : Fin κ, exaCF_arm hr q d j ⟨starSumRestrictLeft κ r f, hf⟩ =
          dtilde j * f (Sum.inr j) := Iff.rfl

/-- Concatenated Walsh-type generator `A^{co}` on `C(StarGraph κ r ⊕ Fin κ, ℝ)`, acting as
`½ f''` on `StarGraph κ r` and `0` on `Fin κ`. -/
def exaCConcatGenerator (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ)
    (dtilde : Fin κ → ℝ) :
    C(StarGraph κ r ⊕ Fin κ, ℝ) →ₗ.[ℝ] C(StarGraph κ r ⊕ Fin κ, ℝ) where
  domain := exaCConcatDomain κ r hr β α q d dtilde
  toFun :=
    { toFun := fun f ↦
        ⟨Sum.elim ((1 / 2 : ℝ) • starDeriv2 hr
            ⟨starSumRestrictLeft κ r f.1, (mem_exaCConcatDomain_iff.mp f.2).1⟩) 0,
          Continuous.sumElim ((1 / 2 : ℝ) • starDeriv2 hr
            ⟨starSumRestrictLeft κ r f.1, (mem_exaCConcatDomain_iff.mp f.2).1⟩).continuous
            continuous_const⟩
      map_add' := fun f₁ f₂ ↦ by
        ext p
        cases p with
        | inl v =>
          simp only [ContinuousMap.coe_mk, Sum.elim_inl, ContinuousMap.add_apply]
          have hadd := congrArg (fun g : C(StarGraph κ r, ℝ) ↦ g v)
            (starDeriv2_add hr ⟨starSumRestrictLeft κ r f₁.1, (mem_exaCConcatDomain_iff.mp f₁.2).1⟩
              ⟨starSumRestrictLeft κ r f₂.1, (mem_exaCConcatDomain_iff.mp f₂.2).1⟩)
          have h12 : (⟨starSumRestrictLeft κ r (f₁ + f₂).1,
              (mem_exaCConcatDomain_iff.mp (f₁ + f₂).2).1⟩ : exaC2Domain κ r hr) =
              ⟨starSumRestrictLeft κ r f₁.1, (mem_exaCConcatDomain_iff.mp f₁.2).1⟩ +
              ⟨starSumRestrictLeft κ r f₂.1, (mem_exaCConcatDomain_iff.mp f₂.2).1⟩ := by
            ext; simp
          change (1 / 2 : ℝ) * starDeriv2 hr _ v =
            (1 / 2 : ℝ) * starDeriv2 hr _ v + (1 / 2 : ℝ) * starDeriv2 hr _ v
          rw [h12]
          change starDeriv2 hr _ v = starDeriv2 hr _ v + starDeriv2 hr _ v at hadd
          linarith
        | inr j => simp
      map_smul' := fun c f ↦ by
        ext p
        cases p with
        | inl v =>
          simp only [RingHom.id_apply, ContinuousMap.coe_mk, Sum.elim_inl,
            ContinuousMap.smul_apply, smul_eq_mul]
          have hsm := congrArg (fun g : C(StarGraph κ r, ℝ) ↦ g v)
            (starDeriv2_smul hr c
              ⟨starSumRestrictLeft κ r f.1, (mem_exaCConcatDomain_iff.mp f.2).1⟩)
          have hcf : (⟨starSumRestrictLeft κ r (c • f).1,
              (mem_exaCConcatDomain_iff.mp (c • f).2).1⟩ : exaC2Domain κ r hr) =
              c • ⟨starSumRestrictLeft κ r f.1, (mem_exaCConcatDomain_iff.mp f.2).1⟩ := by
            ext; simp
          change (1 / 2 : ℝ) * starDeriv2 hr _ v = c * ((1 / 2 : ℝ) * starDeriv2 hr _ v)
          rw [hcf]
          change starDeriv2 hr _ v = c * starDeriv2 hr _ v at hsm
          linarith
        | inr j => simp }

/-- Domain of `exaCConcatGenerator`. -/
@[simp]
theorem exaCConcatGenerator_domain (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d : ℝ) (dtilde : Fin κ → ℝ) :
    (exaCConcatGenerator κ r hr β α q d dtilde).domain =
      exaCConcatDomain κ r hr β α q d dtilde := rfl

/-- Evaluation of `exaCConcatGenerator` on `Sum.inl v`. -/
@[simp]
theorem exaCConcatGenerator_apply_inl (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) (dtilde : Fin κ → ℝ)
    (f : (exaCConcatGenerator κ r hr β α q d dtilde).domain) (v : StarGraph κ r) :
    exaCConcatGenerator κ r hr β α q d dtilde f (Sum.inl v) =
      (1 / 2 : ℝ) * starDeriv2 hr
        ⟨starSumRestrictLeft κ r f.1, (mem_exaCConcatDomain_iff.mp f.2).1⟩ v := rfl

/-- Evaluation of `exaCConcatGenerator` on `Sum.inl (starArm j x)`. -/
theorem exaCConcatGenerator_apply_inl_starArm (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) (dtilde : Fin κ → ℝ)
    (f : (exaCConcatGenerator κ r hr β α q d dtilde).domain)
    (j : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    exaCConcatGenerator κ r hr β α q d dtilde f (Sum.inl (starArm j x)) =
      (1 / 2 : ℝ) * starISecondDeriv hr.le
        (starRestrict κ r j (starSumRestrictLeft κ r (f : C(StarGraph κ r ⊕ Fin κ, ℝ)))) x := by
  rw [exaCConcatGenerator_apply_inl, starDeriv2_starArm]

/-- Evaluation of `exaCConcatGenerator` on `Sum.inr j`. -/
@[simp]
theorem exaCConcatGenerator_apply_inr (κ : ℕ) (r : ℝ) (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d : ℝ) (dtilde : Fin κ → ℝ)
    (f : (exaCConcatGenerator κ r hr β α q d dtilde).domain) (j : Fin κ) :
    exaCConcatGenerator κ r hr β α q d dtilde f (Sum.inr j) = 0 := rfl

private lemma hasDerivAt_posPart_cube (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 3) (3 * (max 0 t) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 3) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x (hx : x < 0); rw [max_eq_left hx.le]; norm_num
    rw [max_eq_left ht.le]
    simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow (by norm_num), mul_zero, hasDerivAt_iff_tendsto_slope,
      tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ((by fun_prop : ContinuousAt (fun y : ℝ ↦ y ^ 2) 0).tendsto).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun y ↦ ?_) hlim
    rw [slope_def_field, max_self, zero_pow (by norm_num), sub_zero, Real.norm_eq_abs, abs_div]
    rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_left hy, zero_pow (by norm_num), abs_zero, zero_div]; positivity
    · rw [max_eq_right hy.le, abs_pow, abs_of_pos hy]; field_simp [hy.ne']
      rw [sub_zero]; exact le_abs_self y
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 3) =ᶠ[𝓝 t] fun x ↦ x ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with x (hx : 0 < x); rw [max_eq_right hx.le]
    rw [max_eq_right ht.le]
    simpa using (hasDerivAt_pow 3 t).congr_of_eventuallyEq hev

private lemma hasDerivAt_posPart_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 3 * (max 0 x) ^ 2) (6 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun x : ℝ ↦ 3 * (max 0 x) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x (hx : x < 0); rw [max_eq_left hx.le]; norm_num
    rw [max_eq_left ht.le]
    simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ ↦ 3 * |y|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ((by fun_prop : ContinuousAt (fun y : ℝ ↦ 3 * |y|) 0).tendsto).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun y ↦ ?_) hlim
    rw [slope_def_field, max_self, zero_pow (by norm_num), mul_zero, sub_zero, Real.norm_eq_abs,
      abs_div]
    rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_left hy, zero_pow (by norm_num), mul_zero, abs_zero, zero_div]; positivity
    · rw [max_eq_right hy.le, abs_mul, abs_pow, abs_of_pos hy,
        abs_of_pos (by norm_num : (3 : ℝ) > 0)]
      field_simp [hy.ne']; rw [sub_zero]; exact le_abs_self y
  · have hev : (fun x : ℝ ↦ 3 * (max 0 x) ^ 2) =ᶠ[𝓝 t] fun x ↦ 3 * x ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with x (hx : 0 < x); rw [max_eq_right hx.le]
    rw [max_eq_right ht.le]
    exact ((hasDerivAt_pow 2 t).const_mul 3).congr_of_eventuallyEq hev |>.congr_deriv (by ring)

private lemma hasDerivAt_linLeft (δ x : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 - y / δ) (-δ⁻¹) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const δ)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma hasDerivAt_linRight (r δ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 - (r - y) / δ) (δ⁻¹) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub
    (((hasDerivAt_const x r).sub (hasDerivAt_id x)).div_const δ)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma hasDerivAt_bumpLeft (δ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max 0 (1 - y / δ)) ^ 3)
      (-(3 / δ) * (max 0 (1 - x / δ)) ^ 2) x := by
  refine ((hasDerivAt_posPart_cube (1 - x / δ)).comp x (hasDerivAt_linLeft δ x)).congr_deriv ?_
  ring

private lemma hasDerivAt_bumpLeft' (δ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(3 / δ) * (max 0 (1 - y / δ)) ^ 2)
      ((6 / δ ^ 2) * max 0 (1 - x / δ)) x := by
  have hc := ((hasDerivAt_posPart_sq (1 - x / δ)).comp x (hasDerivAt_linLeft δ x)).const_mul (-δ⁻¹)
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp; ring)).congr_deriv ?_
  ring

private lemma hasDerivAt_bumpRight (r δ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max 0 (1 - (r - y) / δ)) ^ 3)
      ((3 / δ) * (max 0 (1 - (r - x) / δ)) ^ 2) x := by
  refine ((hasDerivAt_posPart_cube (1 - (r - x) / δ)).comp x
    (hasDerivAt_linRight r δ x)).congr_deriv ?_; ring

private lemma hasDerivAt_bumpRight' (r δ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (3 / δ) * (max 0 (1 - (r - y) / δ)) ^ 2)
      ((6 / δ ^ 2) * max 0 (1 - (r - x) / δ)) x := by
  have hc := ((hasDerivAt_posPart_sq (1 - (r - x) / δ)).comp x
    (hasDerivAt_linRight r δ x)).const_mul (δ⁻¹)
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp; ring)).congr_deriv ?_
  ring

private lemma exists_exaC2_approx {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (hα_sum : β + ∑ j : Fin κ, α j = 1) (f : C(StarGraph κ r, ℝ))
    (target : Fin κ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : exaC2Domain κ r hr,
      ‖(g : C(StarGraph κ r, ℝ)) - f‖ < ε ∧
      exaCF_center hr β α g = 0 ∧
      ∀ j : Fin κ, exaCF_arm hr q d j g = target j := by
  have hp_ex : ∀ j : Fin κ, ∃ p : ℝ[X],
      ‖p.toContinuousMapOn (Set.Icc (0 : ℝ) r) - starRestrict κ r j f‖ < ε / 8 := fun j ↦
    exists_polynomial_near_continuousMap 0 r (starRestrict κ r j f) (ε / 8) (by positivity)
  choose p hp using hp_ex
  let u : Fin κ → ℝ → ℝ := fun j x ↦ (p j).eval x - (p j).eval 0 + f (starOrigin hκ hr.le)
  let u' : Fin κ → ℝ → ℝ := fun j x ↦ (p j).derivative.eval x
  let u'' : Fin κ → ℝ → ℝ := fun j x ↦ (p j).derivative.derivative.eval x
  have hu_err : ∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r, |u j (x : ℝ) - f (starArm j x)| < ε / 4 := by
    intro j x
    have h1 : |(p j).eval (x : ℝ) - f (starArm j x)| < ε / 8 := by
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, starRestrict_apply] using
        (ContinuousMap.norm_lt_iff _ (by positivity : 0 < ε / 8)).mp (hp j) x
    have h2 : |(p j).eval 0 - f (starOrigin hκ hr.le)| < ε / 8 := by
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, starRestrict_apply, starIZero_coe,
        starArm_zero hκ hr.le j] using
        (ContinuousMap.norm_lt_iff _ (by positivity : 0 < ε / 8)).mp (hp j) (starIZero hr.le)
    calc |u j (x : ℝ) - f (starArm j x)|
        = |((p j).eval (x : ℝ) - f (starArm j x)) - ((p j).eval 0 - f (starOrigin hκ hr.le))| := by
          dsimp only [u]; ring_nf
      _ ≤ |(p j).eval (x : ℝ) - f (starArm j x)| + |(p j).eval 0 - f (starOrigin hκ hr.le)| :=
          abs_sub _ _
      _ < ε / 8 + ε / 8 := add_lt_add h1 h2
      _ = ε / 4 := by ring
  let M₂ : ℝ := (∑ j : Fin κ, |u'' j 0|) + 1
  let M₁ : ℝ := |∑ j : Fin κ, α j * u' j 0| / (1 - β) + 1
  let F_u : Fin κ → ℝ := fun j ↦ q * u'' j r + (1 - q) * u' j r + d * u j r
  let M₃ : ℝ := (∑ j : Fin κ, |target j - F_u j|) + 1
  let δ : ℝ := min (min (1 / 2) (r / 3))
    (min (min (ε / (4 * M₂)) (ε / (4 * M₁))) (ε / (4 * M₃)))
  have hM₂ : 0 < M₂ := by positivity
  have h1β : 0 < 1 - β := by linarith [hβ.2]
  have hM₁ : 0 < M₁ := by dsimp [M₁]; positivity
  have hM₃ : 0 < M₃ := by positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_r : δ ≤ r / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_M₂ : δ ≤ ε / (4 * M₂) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_M₁ : δ ≤ ε / (4 * M₁) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_M₃ : δ ≤ ε / (4 * M₃) := (min_le_right _ _).trans (min_le_right _ _)
  let bump0 : ℝ → ℝ := fun x ↦ (max 0 (1 - x / δ)) ^ 3
  let bump0' : ℝ → ℝ := fun x ↦ -(3 / δ) * (max 0 (1 - x / δ)) ^ 2
  let bump0'' : ℝ → ℝ := fun x ↦ (6 / δ ^ 2) * max 0 (1 - x / δ)
  let η₁ : ℝ → ℝ := fun x ↦ x * bump0 x
  let η₁' : ℝ → ℝ := fun x ↦ bump0 x + x * bump0' x
  let η₁'' : ℝ → ℝ := fun x ↦ 2 * bump0' x + x * bump0'' x
  let η₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 * bump0 x
  let η₂' : ℝ → ℝ := fun x ↦ x * bump0 x + (1 / 2 : ℝ) * x ^ 2 * bump0' x
  let η₂'' : ℝ → ℝ := fun x ↦ bump0 x + 2 * x * bump0' x + (1 / 2 : ℝ) * x ^ 2 * bump0'' x
  let ψ : ℝ → ℝ := fun x ↦ (max 0 (1 - (r - x) / δ)) ^ 3
  let ψ' : ℝ → ℝ := fun x ↦ (3 / δ) * (max 0 (1 - (r - x) / δ)) ^ 2
  let ψ'' : ℝ → ℝ := fun x ↦ (6 / δ ^ 2) * max 0 (1 - (r - x) / δ)
  let s : ℝ := -(∑ j : Fin κ, α j * u' j 0) / (1 - β + 6 * β / δ)
  let F_ψ : ℝ := q * (6 / δ ^ 2) + (1 - q) * (3 / δ) + d
  let a : Fin κ → ℝ := fun j ↦ (target j - F_u j) / F_ψ
  let G : Fin κ → ℝ → ℝ := fun j x ↦ u j x - u'' j 0 * η₂ x + s * η₁ x + a j * ψ x
  let G' : Fin κ → ℝ → ℝ := fun j x ↦ u' j x - u'' j 0 * η₂' x + s * η₁' x + a j * ψ' x
  let G'' : Fin κ → ℝ → ℝ := fun j x ↦ u'' j x - u'' j 0 * η₂'' x + s * η₁'' x + a j * ψ'' x
  have hrδ_le0 : 1 - r / δ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hδ_pos]; linarith
  have hb0_r : bump0 r = 0 := by simp [bump0, max_eq_left hrδ_le0]
  have hb0'_r : bump0' r = 0 := by simp [bump0', max_eq_left hrδ_le0]
  have hb0''_r : bump0'' r = 0 := by simp [bump0'', max_eq_left hrδ_le0]
  have hψ_0 : ψ 0 = 0 := by simp [ψ, hrδ_le0]
  have hψ'_0 : ψ' 0 = 0 := by simp [ψ', hrδ_le0]
  have hψ''_0 : ψ'' 0 = 0 := by simp [ψ'', hrδ_le0]
  have hF_ψ_ge : 3 / δ ≤ F_ψ := by
    have h1 : 3 / δ ≤ 6 / δ ^ 2 := by rw [div_le_div_iff₀ hδ_pos (sq_pos_of_pos hδ_pos)]; nlinarith
    have hq1 : 3 / δ * q ≤ 6 / δ ^ 2 * q := mul_le_mul_of_nonneg_right h1 hq.1
    dsimp only [F_ψ]; nlinarith [hq.1, hq.2]
  have hF_ψ_pos : 0 < F_ψ := lt_of_lt_of_le (div_pos (by norm_num) hδ_pos) hF_ψ_ge
  let gArm : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ) := fun j ↦
    ⟨fun x ↦ G j (x : ℝ), (by dsimp only [G, u, η₁, η₂, bump0, ψ]; fun_prop : Continuous (G j)).comp
      continuous_subtype_val⟩
  have hgArm_glue : ∀ j k : Fin κ, gArm j (starIZero hr.le) = gArm k (starIZero hr.le) :=
    fun j k ↦ by change G j 0 = G k 0; dsimp only [G, η₁, η₂, u]; rw [hψ_0]; ring
  let gFun : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le gArm
  have hG_1 : ∀ j : Fin κ, ∀ x : ℝ, HasDerivAt (G j) (G' j x) x := fun j x ↦ by
    have hu_d : HasDerivAt (u j) (u' j x) x := (((p j).hasDerivAt x).sub_const _).add_const _
    have hη₂_d : HasDerivAt η₂ (η₂' x) x :=
      (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).mul
        (hasDerivAt_bumpLeft δ x)
    have hη₁_d : HasDerivAt η₁ (η₁' x) x := by
      refine ((hasDerivAt_id x).mul (hasDerivAt_bumpLeft δ x)).congr_deriv ?_
      dsimp only [η₁', bump0, bump0']; simp only [id_eq]; ring
    exact (((hu_d.sub (hη₂_d.const_mul (u'' j 0))).add (hη₁_d.const_mul s)).add
      ((hasDerivAt_bumpRight r δ x).const_mul (a j)))
  have hG_2 : ∀ j : Fin κ, ∀ x : ℝ, HasDerivAt (G' j) (G'' j x) x := fun j x ↦ by
    have hu'_d : HasDerivAt (u' j) (u'' j x) x := (p j).derivative.hasDerivAt x
    have hη₂'_d : HasDerivAt η₂' (η₂'' x) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y * bump0 y) (bump0 x + x * bump0' x) x := by
        refine ((hasDerivAt_id x).mul (hasDerivAt_bumpLeft δ x)).congr_deriv ?_
        dsimp only [bump0, bump0']; simp only [id_eq]; ring
      refine (h1.add ((((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).mul
        (hasDerivAt_bumpLeft' δ x))).congr_deriv ?_
      dsimp only [η₂'', bump0, bump0', bump0'']; ring
    have hη₁'_d : HasDerivAt η₁' (η₁'' x) x := by
      refine ((hasDerivAt_bumpLeft δ x).add
        ((hasDerivAt_id x).mul (hasDerivAt_bumpLeft' δ x))).congr_deriv ?_
      dsimp only [η₁'', bump0', bump0'']; simp only [id_eq]; ring
    exact (((hu'_d.sub (hη₂'_d.const_mul (u'' j 0))).add (hη₁'_d.const_mul s)).add
      ((hasDerivAt_bumpRight' r δ x).const_mul (a j)))
  obtain ⟨hG_mem, _, hG_center, hG_arm⟩ := exaC2Domain_calculus_of_hasDerivAt hκ hr G G' G''
    (fun j x hx ↦ (starGlueMk_starArm hκ hr.le gArm hgArm_glue j ⟨x, hx⟩).symm)
    (fun j x _ ↦ hG_1 j x) (fun j x _ ↦ hG_2 j x)
    (fun j ↦ (by dsimp only [G'', u'', η₂'', η₁'', bump0, bump0', bump0'', ψ'']; fun_prop :
      Continuous (G'' j)).continuousOn)
    (fun j k ↦ by
      dsimp only [G'', η₂'', η₁'', bump0, bump0', bump0'']; rw [hψ''_0]
      simp only [zero_div, sub_zero, max_eq_right zero_le_one, one_pow, mul_zero, mul_one,
        add_zero]; ring)
  let g : exaC2Domain κ r hr := ⟨gFun, hG_mem⟩
  have hg_norm : ‖gFun - f‖ < ε := by
    rw [ContinuousMap.norm_lt_iff _ hε]
    rintro ⟨v, ⟨j, x⟩, hv⟩
    have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
    rw [ContinuousMap.sub_apply, hv', Real.norm_eq_abs, starGlueMk_starArm hκ hr.le gArm hgArm_glue]
    change |G j (x : ℝ) - f (starArm j x)| < ε
    have hb0_bound : ∀ y : ℝ, 0 ≤ y → |bump0 y| ≤ 1 ∧ (δ ≤ y → bump0 y = 0) := fun y hy ↦ by
      refine ⟨?_, fun hyδ ↦ ?_⟩
      · have hle1 : max 0 (1 - y / δ) ≤ 1 :=
          max_le zero_le_one (by linarith [div_nonneg hy hδ_pos.le])
        have hnn : 0 ≤ max 0 (1 - y / δ) := le_max_left _ _
        rw [abs_of_nonneg (pow_nonneg hnn 3)]; exact pow_le_one₀ hnn hle1
      · have hle0 : 1 - y / δ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hδ_pos]; linarith
        simp [bump0, max_eq_left hle0]
    have hη₂_bd : |η₂ (x : ℝ)| ≤ δ := by
      rcases le_or_gt (x : ℝ) δ with hxδ | hxδ
      · have hb1 := (hb0_bound (x : ℝ) x.2.1).1
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (1 / 2 : ℝ) > 0), abs_pow,
          abs_of_nonneg x.2.1]
        have hx2 : (x : ℝ) ^ 2 ≤ δ ^ 2 := by nlinarith [x.2.1]
        have hδ2 : (1 / 2 : ℝ) * δ ^ 2 ≤ δ := by nlinarith
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hx2 (by norm_num)) hb1 (abs_nonneg _)
          (by positivity)).trans (by linarith)
      · dsimp only [η₂]; rw [(hb0_bound (x : ℝ) x.2.1).2 hxδ.le, mul_zero, abs_zero]
        exact hδ_pos.le
    have hη₁_bd : |η₁ (x : ℝ)| ≤ δ := by
      rcases le_or_gt (x : ℝ) δ with hxδ | hxδ
      · rw [abs_mul, abs_of_nonneg x.2.1]
        exact (mul_le_mul hxδ (hb0_bound (x : ℝ) x.2.1).1 (abs_nonneg _) hδ_pos.le).trans
          (by rw [mul_one])
      · dsimp only [η₁]; rw [(hb0_bound (x : ℝ) x.2.1).2 hxδ.le, mul_zero, abs_zero]
        exact hδ_pos.le
    have hψ_bd : |ψ (x : ℝ)| ≤ 1 := by
      have hle1 : max 0 (1 - (r - (x : ℝ)) / δ) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (sub_nonneg.mpr x.2.2) hδ_pos.le])
      have hnn : 0 ≤ max 0 (1 - (r - (x : ℝ)) / δ) := le_max_left _ _
      rw [abs_of_nonneg (pow_nonneg hnn 3)]; exact pow_le_one₀ hnn hle1
    have h1βδ : 1 - β ≤ 1 - β + 6 * β / δ := by
      have : 0 ≤ 6 * β / δ := by positivity [hβ.1]
      linarith
    have hs_bd : |s| ≤ M₁ := by
      dsimp only [s, M₁]; rw [abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le h1β h1βδ)]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) h1β h1βδ).trans
        (le_add_of_nonneg_right zero_le_one)
    have ha_bd : |a j| ≤ M₃ * δ := by
      dsimp only [a]; rw [abs_div, abs_of_pos hF_ψ_pos]
      have hterm : |target j - F_u j| ≤ M₃ := by
        have := Finset.single_le_sum (fun k _ ↦ abs_nonneg (target k - F_u k)) (Finset.mem_univ j)
        dsimp only [M₃]; linarith
      calc |target j - F_u j| / F_ψ ≤ M₃ / (3 / δ) := div_le_div₀ (by positivity) hterm
            (div_pos (by norm_num) hδ_pos) hF_ψ_ge
        _ ≤ M₃ * δ := by rw [div_div_eq_mul_div]; nlinarith [hM₃, hδ_pos]
    have hu2_bd : |u'' j 0| ≤ M₂ := by
      have := Finset.single_le_sum (fun k _ ↦ abs_nonneg (u'' k 0)) (Finset.mem_univ j)
      dsimp only [M₂]; linarith
    have he2 : |u'' j 0 * η₂ (x : ℝ)| ≤ ε / 4 := by
      rw [abs_mul]
      calc |u'' j 0| * |η₂ (x : ℝ)| ≤ M₂ * δ := mul_le_mul hu2_bd hη₂_bd (abs_nonneg _) hM₂.le
        _ ≤ M₂ * (ε / (4 * M₂)) := mul_le_mul_of_nonneg_left hδ_M₂ hM₂.le
        _ = ε / 4 := by field_simp [hM₂.ne']
    have he1 : |s * η₁ (x : ℝ)| ≤ ε / 4 := by
      rw [abs_mul]
      calc |s| * |η₁ (x : ℝ)| ≤ M₁ * δ := mul_le_mul hs_bd hη₁_bd (abs_nonneg _) hM₁.le
        _ ≤ M₁ * (ε / (4 * M₁)) := mul_le_mul_of_nonneg_left hδ_M₁ hM₁.le
        _ = ε / 4 := by field_simp [hM₁.ne']
    have he3 : |a j * ψ (x : ℝ)| ≤ ε / 4 := by
      rw [abs_mul]
      calc |a j| * |ψ (x : ℝ)| ≤ (M₃ * δ) * 1 :=
            mul_le_mul ha_bd hψ_bd (abs_nonneg _) (by positivity)
        _ ≤ M₃ * (ε / (4 * M₃)) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hδ_M₃ hM₃.le
        _ = ε / 4 := by field_simp [hM₃.ne']
    have hsplit : G j (x : ℝ) - f (starArm j x) =
        (u j (x : ℝ) - f (starArm j x)) - u'' j 0 * η₂ (x : ℝ) +
          s * η₁ (x : ℝ) + a j * ψ (x : ℝ) := by dsimp only [G]; ring
    rw [hsplit]
    have htri : |u j (x : ℝ) - f (starArm j x) - u'' j 0 * η₂ (x : ℝ) +
          s * η₁ (x : ℝ) + a j * ψ (x : ℝ)| ≤
        |u j (x : ℝ) - f (starArm j x)| + |u'' j 0 * η₂ (x : ℝ)| +
          |s * η₁ (x : ℝ)| + |a j * ψ (x : ℝ)| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    linarith [hu_err j x]
  have hcenter : exaCF_center hr β α g = 0 := by
    rw [hG_center β α]
    have hG''0 : G'' ⟨0, hκ⟩ 0 = -(6 * s / δ) := by
      dsimp only [G'', η₂'', η₁'', bump0, bump0', bump0'']; rw [hψ''_0]
      simp only [zero_div, sub_zero, max_eq_right zero_le_one, one_pow, mul_zero, mul_one,
        add_zero]; ring
    have hG'0 : ∀ j : Fin κ, G' j 0 = u' j 0 + s := fun j ↦ by
      dsimp only [G', η₂', η₁', bump0, bump0']; rw [hψ'_0]
      simp only [zero_div, sub_zero, max_eq_right zero_le_one, one_pow, mul_zero, mul_one,
        add_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]; ring
    simp_rw [hG''0, hG'0, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hαs : ∑ j : Fin κ, α j = 1 - β := by linarith
    have hden_ne : 1 - β + 6 * β / δ ≠ 0 := by
      have h0 : 0 ≤ 6 * β / δ := div_nonneg (mul_nonneg (by norm_num) hβ.1) hδ_pos.le
      linarith
    have hhs : (1 - β + 6 * β / δ) * s = -∑ j : Fin κ, α j * u' j 0 := mul_div_cancel₀ _ hden_ne
    rw [hαs, show β * -(6 * s / δ) - (∑ j : Fin κ, α j * u' j 0 + (1 - β) * s) =
      -(∑ j : Fin κ, α j * u' j 0 + (1 - β + 6 * β / δ) * s) by ring, hhs]
    ring
  have harm : ∀ j : Fin κ, exaCF_arm hr q d j g = target j := fun j ↦ by
    rw [hG_arm q d j]
    simp only [G, G', G'', η₂, η₂', η₂'', η₁, η₁', η₁'', hb0_r, hb0'_r, hb0''_r, ψ, ψ', ψ'',
      mul_zero, add_zero, sub_zero, sub_self, zero_div, max_eq_right zero_le_one, one_pow, mul_one]
    rw [show q * (u'' j r + a j * (6 / δ ^ 2)) + (1 - q) * (u' j r + a j * (3 / δ)) +
      d * (u j r + a j) = F_u j + a j * F_ψ by dsimp only [F_u, F_ψ]; ring]
    dsimp only [a]; field_simp [hF_ψ_pos.ne']; ring
  exact ⟨g, hg_norm, hcenter, harm⟩

/-- **Domain density of `exaCDomain`**: for `β ∈ [0, 1)`, `β + ∑ α_j = 1`, `q ∈ [0, 1]`, and
`0 ≤ d`, `exaCDomain κ r hr β α q d` is dense in `C(StarGraph κ r, ℝ)`. -/
theorem dense_exaCDomain {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) :
    Dense (exaCDomain κ r hr β α q d : Set C(StarGraph κ r, ℝ)) := by
  have hκ : 0 < κ := by
    by_contra h0; have hκ0 : κ = 0 := Nat.eq_zero_of_not_pos h0; subst hκ0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hα_sum; linarith [hβ.2]
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨g, hg_norm, hc, ha⟩ := exists_exaC2_approx hκ hr β α q d hβ hq hd hα_sum f 0 hε
  exact ⟨g.1, Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hg_norm), ⟨g.2, hc, ha⟩⟩

/-- **Domain density of `exaCConcatDomain`**: for `β ∈ [0, 1)`, `β + ∑ α_j = 1`, `q ∈ [0, 1]`,
and `0 ≤ d`, `exaCConcatDomain κ r hr β α q d dtilde` is dense in `C(StarGraph κ r ⊕ Fin κ, ℝ)`. -/
theorem dense_exaCConcatDomain {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d : ℝ) (dtilde : Fin κ → ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (hα_sum : β + ∑ j : Fin κ, α j = 1) :
    Dense (exaCConcatDomain κ r hr β α q d dtilde : Set C(StarGraph κ r ⊕ Fin κ, ℝ)) := by
  have hκ : 0 < κ := by
    by_contra h0; have hκ0 : κ = 0 := Nat.eq_zero_of_not_pos h0; subst hκ0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hα_sum; linarith [hβ.2]
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨gL, hgL_norm, hcenter, harm⟩ := exists_exaC2_approx hκ hr β α q d hβ hq hd hα_sum
    (starSumRestrictLeft κ r f) (fun j ↦ dtilde j * f (Sum.inr j)) hε
  let g : C(StarGraph κ r ⊕ Fin κ, ℝ) :=
    ⟨Sum.elim gL.1 (fun j ↦ f (Sum.inr j)),
      Continuous.sumElim gL.1.continuous continuous_of_discreteTopology⟩
  have hg_mem : g ∈ exaCConcatDomain κ r hr β α q d dtilde := by
    have hres : starSumRestrictLeft κ r g = gL.1 := by ext v; rfl
    have hsub : (⟨starSumRestrictLeft κ r g, by rw [hres]; exact gL.2⟩ : exaC2Domain κ r hr) =
        gL := Subtype.ext hres
    refine ⟨by rw [hres]; exact gL.2, ?_, fun j ↦ ?_⟩
    · rw [hsub, hcenter]
    · rw [hsub, harm j]; rfl
  refine ⟨g, Metric.mem_ball.mpr (by
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    rintro (v | j)
    · simpa [g] using (ContinuousMap.norm_lt_iff _ hε).mp hgL_norm v
    · simpa [g] using hε), hg_mem⟩

private lemma hasDerivWithinAt_Icc_max_right {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    {d : ℝ} (hφ : HasDerivWithinAt φ d (Set.Icc (0 : ℝ) r) 0)
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) r, φ y ≤ φ 0) : d ≤ 0 := by
  have htend : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hφ).mono_left <| nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioc_mem_nhdsGT hr) fun y hy ↦ ⟨⟨hy.1.le, hy.2⟩, hy.1.ne'⟩)
  refine le_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with y hy
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax y ⟨hy.1.le, hy.2⟩)) hy.1.le

private lemma hasDerivWithinAt_Icc_max_left {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    {d : ℝ} (hφ : HasDerivWithinAt φ d (Set.Icc (0 : ℝ) r) r)
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) r, φ y ≤ φ r) : 0 ≤ d := by
  have htend : Tendsto (slope φ r) (𝓝[<] r) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hφ).mono_left <| nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ico_mem_nhdsLT hr) fun y hy ↦ ⟨⟨hy.1, hy.2.le⟩, hy.2.ne⟩)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ico_mem_nhdsLT hr] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax y ⟨hy.1, hy.2.le⟩)) (sub_nonpos.mpr hy.2.le)

private lemma secondDeriv_nonpos_of_max_of_deriv_eq_zero {r : ℝ} (hr : 0 < r)
    {φ φ' : ℝ → ℝ} {t : Set.Icc (0 : ℝ) r} {d2 : ℝ}
    (h1 : ∀ y : Set.Icc (0 : ℝ) r, HasDerivWithinAt φ (φ' (y : ℝ)) (Set.Icc (0 : ℝ) r) (y : ℝ))
    (h2 : HasDerivWithinAt φ' d2 (Set.Icc (0 : ℝ) r) (t : ℝ))
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) r, φ y ≤ φ (t : ℝ))
    (hdt : φ' (t : ℝ) = 0) : d2 ≤ 0 := by
  by_contra hpos; push Not at hpos
  rcases lt_or_eq_of_le t.2.2 with htr | htr
  · have htend : Tendsto (slope φ' (t : ℝ)) (𝓝[>] (t : ℝ)) (𝓝 d2) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp h2).mono_left <| nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioc_mem_nhdsGT htr) fun y hy ↦
          ⟨⟨t.2.1.trans hy.1.le, hy.2⟩, hy.1.ne'⟩)
    obtain ⟨b, htb, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      ((htend.eventually (Ioi_mem_nhds hpos)).and (Ioc_mem_nhdsGT htr))
    have hcont : ContinuousOn φ (Set.Icc (t : ℝ) b) := fun y hy ↦
      (h1 ⟨y, t.2.1.trans hy.1, hy.2.trans (hb ⟨htb, le_rfl⟩).2.2⟩).continuousWithinAt.mono
        (Set.Icc_subset_Icc t.2.1 (hb ⟨htb, le_rfl⟩).2.2)
    have hderiv : ∀ y ∈ Set.Ioo (t : ℝ) b, HasDerivAt φ (φ' y) y := fun y hy ↦
      have hy0r : y ∈ Set.Ioo (0 : ℝ) r :=
        ⟨lt_of_le_of_lt t.2.1 hy.1, lt_of_lt_of_le hy.2 (hb ⟨htb, le_rfl⟩).2.2⟩
      (h1 ⟨y, hy0r.1.le, hy0r.2.le⟩).hasDerivAt (Icc_mem_nhds hy0r.1 hy0r.2)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' htb hcont hderiv
    have hc_pos : 0 < slope φ' (t : ℝ) c := (hb ⟨hc.1, hc.2.le⟩).1
    rw [slope_def_field, hdt, sub_zero] at hc_pos
    have hct : 0 < c - (t : ℝ) := sub_pos.mpr hc.1
    have hφ'c : 0 < φ' c := by nlinarith [div_mul_cancel₀ (φ' c) hct.ne']
    rw [hslope] at hφ'c
    have hbt : 0 < b - (t : ℝ) := sub_pos.mpr htb
    have hφ_gt : φ (t : ℝ) < φ b := by nlinarith [div_mul_cancel₀ (φ b - φ (t : ℝ)) hbt.ne']
    linarith [hmax b ⟨t.2.1.trans htb.le, (hb ⟨htb, le_rfl⟩).2.2⟩]
  · have ht0 : 0 < (t : ℝ) := by linarith
    have htend : Tendsto (slope φ' (t : ℝ)) (𝓝[<] (t : ℝ)) (𝓝 d2) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp h2).mono_left <| nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ico_mem_nhdsLT ht0) fun y hy ↦
          ⟨⟨hy.1, hy.2.le.trans t.2.2⟩, hy.2.ne⟩)
    obtain ⟨a, hat, ha⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
      ((htend.eventually (Ioi_mem_nhds hpos)).and (Ico_mem_nhdsLT ht0))
    have hcont : ContinuousOn φ (Set.Icc a (t : ℝ)) := fun y hy ↦
      (h1 ⟨y, (ha ⟨le_rfl, hat⟩).2.1.trans hy.1, hy.2.trans t.2.2⟩).continuousWithinAt.mono
        (Set.Icc_subset_Icc (ha ⟨le_rfl, hat⟩).2.1 t.2.2)
    have hderiv : ∀ y ∈ Set.Ioo a (t : ℝ), HasDerivAt φ (φ' y) y := fun y hy ↦
      have hy0r : y ∈ Set.Ioo (0 : ℝ) r :=
        ⟨lt_of_le_of_lt (ha ⟨le_rfl, hat⟩).2.1 hy.1, lt_of_lt_of_le hy.2 t.2.2⟩
      (h1 ⟨y, hy0r.1.le, hy0r.2.le⟩).hasDerivAt (Icc_mem_nhds hy0r.1 hy0r.2)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hat hcont hderiv
    have hc_pos : 0 < slope φ' (t : ℝ) c := (ha ⟨hc.1.le, hc.2⟩).1
    rw [slope_def_field, hdt, sub_zero] at hc_pos
    have hct : c - (t : ℝ) < 0 := sub_neg.mpr hc.2
    have hφ'c : φ' c < 0 := by nlinarith [div_mul_cancel₀ (φ' c) hct.ne]
    rw [hslope] at hφ'c
    have hta : 0 < (t : ℝ) - a := sub_pos.mpr hat
    have hφ_lt : φ (t : ℝ) < φ a := by nlinarith [div_mul_cancel₀ (φ (t : ℝ) - φ a) hta.ne']
    linarith [hmax a ⟨(ha ⟨le_rfl, hat⟩).2.1, hat.le.trans t.2.2⟩]

private lemma pmp_starGraph_core {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ j : Fin κ, 0 ≤ α j)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {f : C(StarGraph κ r, ℝ)} (hf : f ∈ exaC2Domain κ r hr)
    (hcenter : exaCF_center hr β α ⟨f, hf⟩ = 0)
    (j₀ : Fin κ) (t : Set.Icc (0 : ℝ) r)
    (ht_max : ∀ v : StarGraph κ r, f v ≤ f (starArm j₀ t))
    (harm_end : t = starIEnd hr.le →
      q * starISecondDeriv hr.le (starRestrict κ r j₀ f) (starIEnd hr.le) +
        (1 - q) * starIDeriv hr.le (starRestrict κ r j₀ f) (starIEnd hr.le) ≤ 0) :
    starDeriv2 hr ⟨f, hf⟩ (starArm j₀ t) ≤ 0 := by
  have hf_mem := hf
  obtain ⟨f', f'', hf', hf'', hgl⟩ := hf_mem
  have hmax_arm : ∀ k : Fin κ, ∀ y ∈ Set.Icc (0 : ℝ) r,
      starIExtend hr.le (starRestrict κ r k f) y ≤ f (starArm j₀ t) := fun k y hy ↦ by
    rw [starIExtend_of_mem hr.le _ hy, starRestrict_apply]; exact ht_max (starArm k ⟨y, hy⟩)
  have hmax_j₀ : ∀ y ∈ Set.Icc (0 : ℝ) r,
      starIExtend hr.le (starRestrict κ r j₀ f) y ≤
        starIExtend hr.le (starRestrict κ r j₀ f) (t : ℝ) := fun y hy ↦ by
    rw [starIExtend_coe, starRestrict_apply]; exact hmax_arm j₀ y hy
  rw [starDeriv2_starArm_eq_of_hasDerivWithinAt hr ⟨f, hf⟩ (hf' j₀) (hf'' j₀ t)]
  by_cases ht0 : (t : ℝ) = 0
  · have ht_zero : t = starIZero hr.le := Subtype.ext ht0; subst ht_zero
    have hκ : 0 < κ := j₀.pos
    have hderiv0_le : ∀ k : Fin κ, f' k (starIZero hr.le) ≤ 0 := fun k ↦ by
      have hle : starIExtend hr.le (starRestrict κ r k f) 0 = f (starArm j₀ (starIZero hr.le)) := by
        rw [starIExtend_of_mem hr.le _ (left_mem_Icc.mpr hr.le), starRestrict_apply]
        change f (starArm k (starIZero hr.le)) = f (starArm j₀ (starIZero hr.le))
        rw [starArm_zero hκ hr.le k, starArm_zero hκ hr.le j₀]
      exact hasDerivWithinAt_Icc_max_right hr (hf' k (starIZero hr.le)) fun y hy ↦ by
        rw [hle]; exact hmax_arm k y hy
    have hcenter_eq : β * f'' j₀ (starIZero hr.le) = ∑ k : Fin κ, α k * f' k (starIZero hr.le) := by
      rw [exaCF_center_def, dite_eq_left hκ, ← starArm_zero hκ hr.le j₀,
        starDeriv2_starArm_eq_of_hasDerivWithinAt hr ⟨f, hf⟩ (hf' j₀) (hf'' j₀ (starIZero hr.le))]
        at hcenter
      have hderiv_k : ∀ k : Fin κ,
          starIDeriv hr.le (starRestrict κ r k f) (starIZero hr.le) = f' k (starIZero hr.le) :=
        fun k ↦ starIDeriv_eq_of_hasDerivWithinAt hr (hf' k (starIZero hr.le))
      simp_rw [hderiv_k] at hcenter; linarith
    rcases eq_or_lt_of_le hβ.1 with hβ0 | hβ_pos
    · have hsum_one : ∑ k : Fin κ, α k = 1 := by linarith
      have hsum_zero : ∑ k : Fin κ, α k * f' k (starIZero hr.le) = 0 := by
        rw [← hcenter_eq, ← hβ0, zero_mul]
      have hterm_nonpos : ∀ k ∈ (Finset.univ : Finset (Fin κ)), α k * f' k (starIZero hr.le) ≤ 0 :=
        fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hα_nn k) (hderiv0_le k)
      have hall_zero : ∀ k ∈ (Finset.univ : Finset (Fin κ)), α k * f' k (starIZero hr.le) = 0 := by
        intro k hk; by_contra hne
        have hlt : α k * f' k (starIZero hr.le) < 0 := lt_of_le_of_ne (hterm_nonpos k hk) hne
        have hsum_lt : ∑ m : Fin κ, α m * f' m (starIZero hr.le) < 0 := by
          calc ∑ m : Fin κ, α m * f' m (starIZero hr.le)
              = α k * f' k (starIZero hr.le) +
                  ∑ m ∈ Finset.univ.erase k, α m * f' m (starIZero hr.le) :=
                (Finset.add_sum_erase Finset.univ _ hk).symm
            _ ≤ α k * f' k (starIZero hr.le) + 0 := add_le_add le_rfl (Finset.sum_nonpos
                fun m hm ↦ hterm_nonpos m (Finset.mem_of_mem_erase hm))
            _ < 0 := by linarith
        linarith
      have hex_pos : ∃ k₀ : Fin κ, 0 < α k₀ := by
        by_contra hno; push Not at hno
        have := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ hno k; linarith
      obtain ⟨k₀, hk₀⟩ := hex_pos
      have hf'k₀ : f' k₀ (starIZero hr.le) = 0 :=
        (mul_eq_zero.mp (hall_zero k₀ (Finset.mem_univ k₀))).resolve_left hk₀.ne'
      have hk₀_le : f'' k₀ (starIZero hr.le) ≤ 0 := by
        have hmax_k₀ : ∀ y ∈ Set.Icc (0 : ℝ) r,
            starIExtend hr.le (starRestrict κ r k₀ f) y ≤
              starIExtend hr.le (starRestrict κ r k₀ f) 0 := fun y hy ↦ by
          rw [starIExtend_of_mem hr.le _ (left_mem_Icc.mpr hr.le), starRestrict_apply]
          change _ ≤ f (starArm k₀ (starIZero hr.le))
          rw [starArm_zero hκ hr.le k₀, ← starArm_zero hκ hr.le j₀]; exact hmax_arm k₀ y hy
        exact secondDeriv_nonpos_of_max_of_deriv_eq_zero hr
          (fun y ↦ (hf' k₀ y).congr_deriv (starIExtend_coe hr.le (f' k₀) y).symm)
          (hf'' k₀ (starIZero hr.le)) hmax_k₀
          (by rw [starIExtend_coe]; exact hf'k₀)
      linarith [hgl j₀ k₀]
    · have hsum_nonpos : ∑ k : Fin κ, α k * f' k (starIZero hr.le) ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hα_nn k) (hderiv0_le k)
      by_contra h; push Not at h; nlinarith
  · by_cases htr : (t : ℝ) = r
    · have ht_end : t = starIEnd hr.le := Subtype.ext htr; subst ht_end
      have hderiv_r_nonneg : 0 ≤ f' j₀ (starIEnd hr.le) :=
        hasDerivWithinAt_Icc_max_left hr (hf' j₀ (starIEnd hr.le)) hmax_j₀
      have hcond := harm_end rfl
      rw [starISecondDeriv_eq_of_hasDerivWithinAt hr (hf' j₀) (hf'' j₀ (starIEnd hr.le)),
        starIDeriv_eq_of_hasDerivWithinAt hr (hf' j₀ (starIEnd hr.le))] at hcond
      rcases eq_or_lt_of_le hq.1 with hq0 | hq_pos
      · rw [← hq0, zero_mul, sub_zero, zero_add, one_mul] at hcond
        exact secondDeriv_nonpos_of_max_of_deriv_eq_zero hr
          (fun y ↦ (hf' j₀ y).congr_deriv (starIExtend_coe hr.le (f' j₀) y).symm)
          (hf'' j₀ (starIEnd hr.le)) hmax_j₀
          (by rw [starIExtend_coe]; exact le_antisymm hcond hderiv_r_nonneg)
      · have h1q : 0 ≤ (1 - q) * f' j₀ (starIEnd hr.le) :=
          mul_nonneg (sub_nonneg.mpr hq.2) hderiv_r_nonneg
        by_contra h; push Not at h; nlinarith
    · have ht_int : (t : ℝ) ∈ Set.Ioo (0 : ℝ) r :=
        ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 htr⟩
      have hlocal_max : IsLocalMax (starIExtend hr.le (starRestrict κ r j₀ f)) (t : ℝ) := by
        filter_upwards [Icc_mem_nhds ht_int.1 ht_int.2] with y hy; exact hmax_j₀ y hy
      exact secondDeriv_nonpos_of_max_of_deriv_eq_zero hr
        (fun y ↦ (hf' j₀ y).congr_deriv (starIExtend_coe hr.le (f' j₀) y).symm)
        (hf'' j₀ t) hmax_j₀
        (by
          rw [starIExtend_coe]
          exact hlocal_max.hasDerivAt_eq_zero
            ((hf' j₀ t).hasDerivAt (Icc_mem_nhds ht_int.1 ht_int.2)))

/-- **Positive maximum principle for `exaCGenerator`** (`\ref{pmp}`): for `β ∈ [0, 1)`,
`0 ≤ α j`, `β + ∑ α_j = 1`, `q ∈ [0, 1]`, and `0 ≤ d`, `exaCGenerator` satisfies
`PositiveMaximumPrinciple`. -/
theorem positiveMaximumPrinciple_exaCGenerator {κ : ℕ} {r : ℝ} (hr : 0 < r)
    (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    PositiveMaximumPrinciple (exaCGenerator κ r hr β α q d) := by
  intro f ⟨v, ⟨j₀, t⟩, hv⟩ hx₀ hmax
  have hv' : (⟨v, ⟨j₀, t⟩, hv⟩ : StarGraph κ r) = starArm j₀ t := Subtype.ext hv.symm
  rw [hv'] at hx₀ hmax ⊢
  obtain ⟨hf2, hcenter, harm⟩ := mem_exaCDomain_iff.mp f.2
  rw [exaCGenerator_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  refine pmp_starGraph_core hr β α q hβ hα_nn hα_sum hq hf2 hcenter j₀ t hmax fun ht_end ↦ ?_
  have harmj := harm j₀
  rw [exaCF_arm_def] at harmj
  have hval_nn : 0 ≤ starRestrict κ r j₀ f.1 (starIEnd hr.le) := by
    rw [starRestrict_apply, ← ht_end]; exact hx₀
  linarith [mul_nonneg hd hval_nn]

/-- **Positive maximum principle for `exaCConcatGenerator`**: for `β ∈ [0, 1)`, `0 ≤ α j`,
`β + ∑ α_j = 1`, `q ∈ [0, 1]`, and `0 ≤ dtilde j ≤ d`, `exaCConcatGenerator` satisfies
`PositiveMaximumPrinciple`. -/
theorem positiveMaximumPrinciple_exaCConcatGenerator {κ : ℕ} {r : ℝ} (hr : 0 < r)
    (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ) (dtilde : Fin κ → ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hdt : ∀ j : Fin κ, dtilde j ∈ Set.Icc (0 : ℝ) d) :
    PositiveMaximumPrinciple (exaCConcatGenerator κ r hr β α q d dtilde) := by
  intro f x₀ hx₀ hmax
  cases x₀ with
  | inr j => simp
  | inl v₀ =>
    rcases v₀ with ⟨v, ⟨j₀, t⟩, hv⟩
    have hv' : (⟨v, ⟨j₀, t⟩, hv⟩ : StarGraph κ r) = starArm j₀ t := Subtype.ext hv.symm
    obtain ⟨hf2, hcenter, harm⟩ := mem_exaCConcatDomain_iff.mp f.2
    rw [exaCConcatGenerator_apply_inl, hv']
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
    refine pmp_starGraph_core hr β α q hβ hα_nn hα_sum hq hf2 hcenter j₀ t
      (fun w ↦ by simpa [hv'] using hmax (Sum.inl w)) fun ht_end ↦ ?_
    have harmj := harm j₀
    rw [exaCF_arm_def] at harmj
    have hfr_nn : 0 ≤ starRestrict κ r j₀ (starSumRestrictLeft κ r f.1) (starIEnd hr.le) := by
      simpa [hv', ht_end] using hx₀
    have hfo_le : f.1 (Sum.inr j₀) ≤
        starRestrict κ r j₀ (starSumRestrictLeft κ r f.1) (starIEnd hr.le) := by
      simpa [hv', ht_end] using hmax (Sum.inr j₀)
    have h1 : dtilde j₀ * f.1 (Sum.inr j₀) ≤
        dtilde j₀ * starRestrict κ r j₀ (starSumRestrictLeft κ r f.1) (starIEnd hr.le) :=
      mul_le_mul_of_nonneg_left hfo_le (hdt j₀).1
    have h2 : dtilde j₀ * starRestrict κ r j₀ (starSumRestrictLeft κ r f.1) (starIEnd hr.le) ≤
        d * starRestrict κ r j₀ (starSumRestrictLeft κ r f.1) (starIEnd hr.le) :=
      mul_le_mul_of_nonneg_right (hdt j₀).2 hfr_nn
    linarith

end GeneratorsAndPMP

end Papers.arxiv_2204_09354

end
