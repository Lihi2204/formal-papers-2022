module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2208_11242.Defs
public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Level

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Cotangent Annihilator Submanifold and Singular Bicycle Paths

Formalization of Section 2.3 (`lm:an`, `lm:rest`, Lemma L738, `prop:ab`, and the `n = 2` contact
case) of Gil Bor, Connor Jackman, and Serge Tabachnikov, *"Bicycling geodesics are Kirchhoff
rods"* (`arXiv:2208.11242`, `DOI: 10.1088/1361-6544/acd613`).
-/

namespace Papers.arxiv_2208_11242

open MeasureTheory Set Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology

public section

/-! ### 1. Cotangent Submanifold `D^0`, Symplectic Restriction, and Singular Curves -/

/-- Ambient cotangent bundle $T^* Q \subset T^*(\mathbb{R}^n \times \mathbb{R}^n)$ in coordinates
`((x, v), (p, r))`, defined by `‖v‖^2 = 1` and `⟪r, v⟫ = 0` (`lemma:rv`). -/
def cotangentQ (n : ℕ) : Set ((BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) :=
  { z | ‖z.1.2‖ ^ 2 = 1 ∧ ⟪z.2.2, z.1.2⟫ = 0 }

/-- Membership characterization for `cotangentQ`. -/
@[simp, grind =]
lemma mem_cotangentQ_iff {n : ℕ}
    {z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)} :
    z ∈ cotangentQ n ↔ ‖z.1.2‖ ^ 2 = 1 ∧ ⟪z.2.2, z.1.2⟫ = 0 := by rfl

/-- Annihilator submanifold $\mathscr{D}^0 \subset T^* Q \subset T^*(\mathbb{R}^n \times
\mathbb{R}^n)$ of covectors vanishing on the no-skid distribution $\mathscr{D}$ (`lm:an`). -/
def annihilatorSubmanifold (n : ℕ) :
    Set ((BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) :=
  { z | ‖z.1.2‖ ^ 2 = 1 ∧ ⟪z.2.2, z.1.2⟫ = 0 ∧ z.2.2 + z.2.1 = 0 }

/-- Membership characterization for `annihilatorSubmanifold`. -/
@[simp, grind =]
lemma mem_annihilatorSubmanifold_iff {n : ℕ}
    {z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)} :
    z ∈ annihilatorSubmanifold n ↔
      ‖z.1.2‖ ^ 2 = 1 ∧ ⟪z.2.2, z.1.2⟫ = 0 ∧ z.2.2 + z.2.1 = 0 := by rfl

/-- Algebraic part of `lm:an`: a covector `(p, r)` in $T^* Q$ annihilates `noSkidSpace v` if
and only if `r + p = 0`. -/
lemma mem_annihilatorSubmanifold_iff_annihilates_noSkidSpace {n : ℕ}
    {z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)} (hz : z ∈ cotangentQ n) :
    z ∈ annihilatorSubmanifold n ↔
      ∀ (hv : z.1.2 ∈ Metric.sphere (0 : BikeSpace n) 1),
        ∀ w ∈ noSkidSpace (⟨z.1.2, hv⟩ : BikeSphere n), ⟪z.2.1, w.1⟫ + ⟪z.2.2, w.2⟫ = 0 := by
  rw [mem_cotangentQ_iff] at hz
  have hv1 : z.1.2 ∈ Metric.sphere (0 : BikeSpace n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; nlinarith [norm_nonneg z.1.2, hz.1]
  rw [mem_annihilatorSubmanifold_iff]
  refine ⟨fun h _ w hw ↦ ?_, fun h ↦ ⟨hz.1, hz.2, ?_⟩⟩
  · rw [mem_noSkidSpace_iff.mp hw, inner_sub_right, real_inner_smul_right, hz.2, mul_zero,
      sub_zero, ← inner_add_left, add_comm z.2.1, h.2.2, inner_zero_left]
  · have h0 := h hv1 (z.2.2 + z.2.1, z.2.2 + z.2.1 - ⟪z.2.2 + z.2.1, z.1.2⟫ • z.1.2) (by simp)
    rw [inner_sub_right, real_inner_smul_right, hz.2, mul_zero, sub_zero, ← inner_add_left,
      add_comm z.2.1] at h0
    exact inner_self_eq_zero.mp h0

/-- Defining submersion `(x, v, p, r) ↦ (‖v‖^2, ⟪r, v⟫, r + p)` for `D^0` (`lm:an`). -/
noncomputable def annihilatorMap (n : ℕ) :
    (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n) → ℝ × ℝ × BikeSpace n :=
  fun z ↦ (‖z.1.2‖ ^ 2, ⟪z.2.2, z.1.2⟫, z.2.2 + z.2.1)

/-- Evaluation formula for `annihilatorMap`. -/
@[simp, grind =]
lemma annihilatorMap_apply (n : ℕ)
    (z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) :
    annihilatorMap n z = (‖z.1.2‖ ^ 2, ⟪z.2.2, z.1.2⟫, z.2.2 + z.2.1) := by rfl

/-- `annihilatorSubmanifold n` is the `(1, 0, 0)`-level set of `annihilatorMap n`. -/
lemma mem_annihilatorSubmanifold_iff_annihilatorMap {n : ℕ}
    {z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)} :
    z ∈ annihilatorSubmanifold n ↔ annihilatorMap n z = (1, 0, 0) := by
  simp [Prod.ext_iff]

/-- Smoothness (`C^ω`) of `annihilatorMap n`. -/
lemma contDiff_annihilatorMap (n : ℕ) : ContDiff ℝ ω (annihilatorMap n) := by
  rw [show annihilatorMap n = fun z ↦ (‖z.1.2‖ ^ 2, ⟪z.2.2, z.1.2⟫, z.2.2 + z.2.1) from
    funext (annihilatorMap_apply n)]
  exact ((contDiff_snd.comp contDiff_fst).norm_sq ℝ).prodMk
    (((contDiff_snd.comp contDiff_snd).inner ℝ (contDiff_snd.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp contDiff_snd).add (contDiff_fst.comp contDiff_snd)))

private lemma hasFDerivAt_annihilatorMap (n : ℕ)
    (z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) :
    let vC := ContinuousLinearMap.snd ℝ (BikeSpace n) (BikeSpace n) ∘L
      ContinuousLinearMap.fst ℝ (BikeSpace n × BikeSpace n) (BikeSpace n × BikeSpace n)
    let pC := ContinuousLinearMap.fst ℝ (BikeSpace n) (BikeSpace n) ∘L
      ContinuousLinearMap.snd ℝ (BikeSpace n × BikeSpace n) (BikeSpace n × BikeSpace n)
    let rC := ContinuousLinearMap.snd ℝ (BikeSpace n) (BikeSpace n) ∘L
      ContinuousLinearMap.snd ℝ (BikeSpace n × BikeSpace n) (BikeSpace n × BikeSpace n)
    HasFDerivAt (annihilatorMap n)
      (((2 : ℝ) • ((innerSL ℝ z.1.2).comp vC)).prod
        ((((innerSL ℝ z.1.2).comp rC) + ((innerSL ℝ z.2.2).comp vC)).prod (rC + pC))) z := by
  intro vC pC rC
  rw [show annihilatorMap n = fun w ↦ (‖w.1.2‖ ^ 2, ⟪w.2.2, w.1.2⟫, w.2.2 + w.2.1) from
    funext (annihilatorMap_apply n)]
  have hv := vC.hasFDerivAt (x := z); have hp := pC.hasFDerivAt (x := z)
  have hr := rC.hasFDerivAt (x := z)
  have h1 : HasFDerivAt
      (fun w : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n) ↦ ‖w.1.2‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ z.1.2).comp vC)) z :=
    hv.norm_sq.congr_fderiv (ContinuousLinearMap.ext fun Y ↦ by simp [vC])
  have h2 : HasFDerivAt
      (fun w : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n) ↦ ⟪w.2.2, w.1.2⟫)
      (((innerSL ℝ z.1.2).comp rC) + ((innerSL ℝ z.2.2).comp vC)) z :=
    (hr.inner ℝ hv).congr_fderiv (ContinuousLinearMap.ext fun Y ↦ by
      simp [vC, rC, fderivInnerCLM_apply]; linarith [real_inner_comm Y.2.2 z.1.2])
  exact h1.prodMk (h2.prodMk (hr.add hp))

/-- **`lm:an` (Regular value)**: `(1, 0, 0)` is a regular value of `annihilatorMap n`. -/
theorem lm_an_isRegularValue (n : ℕ) :
    TauCeti.IsRegularValue 𝓘(ℝ, (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n))
      𝓘(ℝ, ℝ × ℝ × BikeSpace n) (annihilatorMap n) (1, 0, 0) := by
  rw [TauCeti.isRegularValue_iff]; intro z hz
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
  rw [← mem_annihilatorSubmanifold_iff_annihilatorMap, mem_annihilatorSubmanifold_iff] at hz
  have hvv : ⟪z.1.2, z.1.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz.1]
  rw [(hasFDerivAt_annihilatorMap n z).fderiv]; rintro ⟨a, b, c⟩
  refine ⟨((0, (a / 2) • z.1.2), (c - b • z.1.2, b • z.1.2)), ?_⟩
  simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', innerSL_apply_apply, add_apply,
    smul_eq_mul, real_inner_smul_right, hvv, hz.2.1]
  exact Prod.ext (by ring) (Prod.ext (by ring) (add_sub_cancel _ _))

/-- **`lm:an` (Manifold structure)**: `{z // annihilatorMap n z = (1, 0, 0)}` is a `C^ω`
embedded submanifold of dimension `3n - 2` in `T^*(ℝ^n × ℝ^n)`. -/
theorem lm_an_isManifold (n : ℕ) :
    let hfm : ∀ z, annihilatorMap n z = (1, 0, 0) →
        ContMDiffAt 𝓘(ℝ, (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n))
          𝓘(ℝ, ℝ × ℝ × BikeSpace n) ω (annihilatorMap n) z :=
      fun z _ ↦ (contDiff_annihilatorMap n).contMDiff.contMDiffAt
    let hn : Module.finrank ℝ ((BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) -
        Module.finrank ℝ (ℝ × ℝ × BikeSpace n) = 3 * n - 2 := by
      simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
    let _ := TauCeti.regularLevelChartedSpace (fun z hz ↦ (hfm z hz).of_le (by simp))
      (lm_an_isRegularValue n) hn
    IsManifold 𝓘(ℝ, Fin (3 * n - 2) → ℝ) ω { z | annihilatorMap n z = (1, 0, 0) } := by
  intro hfm hn
  exact TauCeti.isManifold_regularLevel (by simp) hfm (lm_an_isRegularValue n) hn

/-- Linearized tangent space `T_z D^0` in `T^*(ℝ^n × ℝ^n)` at `z = ((x, v), (p, r))`, defined
by `⟪v, v'⟫ = 0`, `⟪r, v'⟫ + ⟪r', v⟫ = 0`, and `p' + r' = 0` (`main.tex:745`). -/
def annihilatorTangent {n : ℕ}
    (z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) :
    Submodule ℝ ((BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) where
  carrier := { Y |
    ⟪z.1.2, Y.1.2⟫ = 0 ∧ ⟪z.2.2, Y.1.2⟫ + ⟪Y.2.2, z.1.2⟫ = 0 ∧ Y.2.1 + Y.2.2 = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at ha hb ⊢
    exact ⟨by rw [inner_add_right, ha.1, hb.1, add_zero],
      by rw [inner_add_right, inner_add_left]; linarith [ha.2.1, hb.2.1],
      by rw [add_add_add_comm, ha.2.2, hb.2.2, add_zero]⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd] at ha ⊢
    exact ⟨by rw [real_inner_smul_right, ha.1, mul_zero],
      by rw [real_inner_smul_right, real_inner_smul_left, ← mul_add, ha.2.1, mul_zero],
      by rw [← smul_add, ha.2.2, smul_zero]⟩

/-- Membership characterization for `annihilatorTangent`. -/
@[simp, grind =]
lemma mem_annihilatorTangent_iff {n : ℕ}
    {z Y : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)} :
    Y ∈ annihilatorTangent z ↔
      ⟪z.1.2, Y.1.2⟫ = 0 ∧ ⟪z.2.2, Y.1.2⟫ + ⟪Y.2.2, z.1.2⟫ = 0 ∧ Y.2.1 + Y.2.2 = 0 := by rfl

/-- `annihilatorTangent z` equals the kernel of `D(annihilatorMap n)(z)`, and hence the tangent
space of the regular level `D^0` at `z`. -/
lemma annihilatorTangent_eq_ker_fderiv (n : ℕ)
    (z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) :
    annihilatorTangent z = (fderiv ℝ (annihilatorMap n) z).ker := by
  ext Y
  rw [mem_annihilatorTangent_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    (hasFDerivAt_annihilatorMap n z).fderiv]
  simp [Prod.mk_eq_zero, mul_eq_zero, real_inner_comm z.1.2 Y.2.2, add_comm]

/-- Canonical symplectic form `ω = dx ∧ dp + dv ∧ dr` on `T^*(ℝ^n × ℝ^n)`. -/
noncomputable def canonSymp (n : ℕ)
    (Y₁ Y₂ : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) : ℝ :=
  (⟪Y₁.1.1, Y₂.2.1⟫ - ⟪Y₂.1.1, Y₁.2.1⟫) + (⟪Y₁.1.2, Y₂.2.2⟫ - ⟪Y₂.1.2, Y₁.2.2⟫)

/-- Definitional unfolding of `canonSymp`. -/
lemma canonSymp_def (n : ℕ)
    (Y₁ Y₂ : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) :
    canonSymp n Y₁ Y₂ =
      (⟪Y₁.1.1, Y₂.2.1⟫ - ⟪Y₂.1.1, Y₁.2.1⟫) + (⟪Y₁.1.2, Y₂.2.2⟫ - ⟪Y₂.1.2, Y₁.2.2⟫) := by rfl

/-- Evaluation formula for `canonSymp`. -/
@[simp, grind =]
lemma canonSymp_apply (n : ℕ)
    (Y₁ Y₂ : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)) :
    canonSymp n Y₁ Y₂ =
      (⟪Y₁.1.1, Y₂.2.1⟫ - ⟪Y₂.1.1, Y₁.2.1⟫) + (⟪Y₁.1.2, Y₂.2.2⟫ - ⟪Y₂.1.2, Y₁.2.2⟫) := by rfl

/-- **`lm:rest` (Part 1)**: on `T_z D^0`, `ω = dx ∧ dp + dv ∧ dr` restricts to
`(dx - dv) ∧ dp`. -/
theorem lm_rest_eq {n : ℕ}
    {z Y₁ Y₂ : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)}
    (h₁ : Y₁ ∈ annihilatorTangent z) (h₂ : Y₂ ∈ annihilatorTangent z) :
    canonSymp n Y₁ Y₂ = ⟪Y₁.1.1 - Y₁.1.2, Y₂.2.1⟫ - ⟪Y₂.1.1 - Y₂.1.2, Y₁.2.1⟫ := by
  rw [mem_annihilatorTangent_iff] at h₁ h₂
  rw [canonSymp_apply, eq_neg_of_add_eq_zero_right h₁.2.2, eq_neg_of_add_eq_zero_right h₂.2.2,
    inner_neg_right, inner_neg_right, inner_sub_left, inner_sub_left]; ring

private lemma exists_unit_ortho_of_two_le {n : ℕ} (hn : 2 ≤ n) (v : BikeSpace n) :
    ∃ u : BikeSpace n, ‖u‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  have hdim : 1 ≤ Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    have hle : Module.finrank ℝ (ℝ ∙ v) ≤ 1 :=
      (finrank_span_le_card ({v} : Set (BikeSpace n))).trans (by simp)
    rw [finrank_euclideanSpace_fin] at h; omega
  obtain ⟨w, hwmem, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega : (ℝ ∙ v)ᗮ ≠ ⊥)
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, norm_ne_zero_iff.mpr hwne], by
    rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp hwmem,
      mul_zero]⟩

/-- **`lm:rest` (Part 2)**: for `n > 2` (in fact `n ≥ 2`), `ω` does not vanish on `T_z D^0` at
any point `z ∈ D^0`. -/
theorem lm_rest_ne_zero {n : ℕ} (hn : 2 < n)
    {z : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)}
    (hz : z ∈ annihilatorSubmanifold n) :
    ∃ Y₁ ∈ annihilatorTangent z, ∃ Y₂ ∈ annihilatorTangent z, canonSymp n Y₁ Y₂ = 1 := by
  have _ := hz
  obtain ⟨u, hu1, huv⟩ := exists_unit_ortho_of_two_le (Nat.le_of_lt hn) z.1.2
  exact ⟨((u, 0), (0, 0)), by simp, ((0, 0), (u, -u)), by simp [huv], by simp [hu1]⟩

/-- **Lemma L738 (`main.tex:738-739`, repaired off the zero section)**: at any `z ∈ D^0` with
`(p, r) ≠ 0`, a tangent vector `Y = (x', v', p', r') ∈ T_z D^0` satisfies `i_Y ω ≡ 0 mod D^0`
if and only if `p' = 0`, `r' = 0`, and `x' - v' = 0`. -/
theorem ker_canonSymp_on_annihilatorTangent_iff {n : ℕ}
    {z Y : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)}
    (hz : z ∈ annihilatorSubmanifold n) (hz0 : z.2 ≠ 0) (hY : Y ∈ annihilatorTangent z) :
    (∀ W ∈ annihilatorTangent z, canonSymp n Y W = 0) ↔
      Y.2.1 = 0 ∧ Y.2.2 = 0 ∧ Y.1.1 - Y.1.2 = 0 := by
  rw [mem_annihilatorSubmanifold_iff] at hz; rw [mem_annihilatorTangent_iff] at hY
  refine ⟨fun hker ↦ ?_, fun ⟨hp, _, hdiff⟩ W hW ↦ by rw [lm_rest_eq hY hW, hp, hdiff]; simp⟩
  have hp : Y.2.1 = 0 := inner_self_eq_zero.mp <| by
    have hW : ((Y.2.1, (0 : BikeSpace n)), ((0 : BikeSpace n), (0 : BikeSpace n))) ∈
        annihilatorTangent z := by simp
    have h0 := hker _ hW; rw [lm_rest_eq hY hW] at h0
    simpa only [sub_zero, inner_zero_right, zero_sub, neg_eq_zero] using h0
  have hr : Y.2.2 = 0 := by simpa [hp] using hY.2.2
  have hp_ne : z.2.1 ≠ 0 := fun hp0 ↦ hz0 <| Prod.ext hp0 (by simpa [hp0] using hz.2.2)
  have hpv : ⟪z.2.1, z.1.2⟫ = 0 := by
    rw [eq_neg_of_add_eq_zero_right hz.2.2, inner_neg_left, hz.2.1, neg_zero]
  have hperp : ∀ u : BikeSpace n, ⟪u, z.1.2⟫ = 0 → ⟪Y.1.1 - Y.1.2, u⟫ = 0 := fun u hu ↦ by
    have hW : ((0, 0), (u, -u)) ∈ annihilatorTangent z := by simp [hu]
    have h0 := hker _ hW; rw [lm_rest_eq hY hW, hp] at h0; simpa using h0
  have hpar : ⟪Y.1.1 - Y.1.2, z.1.2⟫ = 0 := by
    let v₂ : BikeSpace n := -(‖z.2.1‖ ^ 2)⁻¹ • z.2.1
    have hW : ((0, v₂), (z.1.2, -z.1.2)) ∈ annihilatorTangent z := by
      refine ⟨by simp [v₂, real_inner_smul_right, real_inner_comm, hpv], ?_, add_neg_cancel _⟩
      have hp2 : ‖z.2.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp_ne)
      rw [eq_neg_of_add_eq_zero_left hz.2.2, inner_neg_left, inner_neg_left]
      simp [v₂, real_inner_smul_right, hp2, hz.1]
    have h0 := hker _ hW; rw [lm_rest_eq hY hW, hp] at h0; simpa using h0
  let d := Y.1.1 - Y.1.2
  have hvv : ⟪z.1.2, z.1.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz.1]
  have h1 := hperp (d - ⟪d, z.1.2⟫ • z.1.2)
    (by rw [inner_sub_left, real_inner_smul_left, hvv, mul_one, sub_self])
  rw [inner_sub_right, real_inner_smul_right, hpar, mul_zero, sub_zero] at h1
  exact ⟨hp, hr, inner_self_eq_zero.mp h1⟩

/-- Counterexample showing `main.tex:738` fails on the zero section `(p, r) = 0`: at
`z = ((0, e₀), (0, 0)) ∈ D^0`, `Y = ((e₀, 0), (0, 0)) ∈ T_z D^0` lies in `ker(ω|_{D^0})` yet
`x' - v' = e₀ ≠ 0`. -/
theorem ker_canonSymp_on_annihilatorTangent_zeroSection_counterexample {n : ℕ} (hn : 0 < n) :
    ∃ z Y : (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n),
      z ∈ annihilatorSubmanifold n ∧ z.2 = 0 ∧ Y ∈ annihilatorTangent z ∧
        (∀ W ∈ annihilatorTangent z, canonSymp n Y W = 0) ∧ Y.1.1 - Y.1.2 ≠ 0 := by
  let e₀ : BikeSpace n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨((0, e₀), (0, 0)), ((e₀, 0), (0, 0)), by simp [he₀], rfl, by simp, fun W hW ↦ ?_,
    fun h ↦ by simpa [he₀] using congrArg norm h⟩
  rw [lm_rest_eq (by simp) hW]; rw [mem_annihilatorTangent_iff] at hW
  rw [eq_neg_of_add_eq_zero_left hW.2.2]; simpa [real_inner_comm] using hW.2.1

/-- A **characteristic curve** of `D^0` on `s ⊆ ℝ` (`main.tex:688`): a `C¹` curve
`(x, v, p, r)` lying in `D^0` off the zero section `(p, r) ≠ 0` whose tangent vector lies in
`ker(ω|_{D^0})`. -/
def IsCharacteristicCurveOn {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n)
    (p r : ℝ → BikeSpace n) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 x s ∧ ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace n)) s ∧
    ContDiffOn ℝ 1 p s ∧ ContDiffOn ℝ 1 r s ∧
    (∀ t ∈ s, ((x t, (v t : BikeSpace n)), (p t, r t)) ∈ annihilatorSubmanifold n ∧
      (p t, r t) ≠ 0) ∧
    (∀ t ∈ s, ∀ W ∈ annihilatorTangent ((x t, (v t : BikeSpace n)), (p t, r t)),
      canonSymp n ((derivWithin x s t, derivWithin (fun u ↦ (v u : BikeSpace n)) s t),
        (derivWithin p s t, derivWithin r s t)) W = 0)

/-- Characterization of `IsCharacteristicCurveOn`. -/
lemma isCharacteristicCurveOn_iff {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    {p r : ℝ → BikeSpace n} {s : Set ℝ} :
    IsCharacteristicCurveOn x v p r s ↔
      ContDiffOn ℝ 1 x s ∧ ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace n)) s ∧
        ContDiffOn ℝ 1 p s ∧ ContDiffOn ℝ 1 r s ∧
        (∀ t ∈ s, ((x t, (v t : BikeSpace n)), (p t, r t)) ∈ annihilatorSubmanifold n ∧
          (p t, r t) ≠ 0) ∧
        (∀ t ∈ s, ∀ W ∈ annihilatorTangent ((x t, (v t : BikeSpace n)), (p t, r t)),
          canonSymp n ((derivWithin x s t, derivWithin (fun u ↦ (v u : BikeSpace n)) s t),
            (derivWithin p s t, derivWithin r s t)) W = 0) := by rfl

/-- A **singular curve** of `(Q, D)` on `s ⊆ ℝ` (`main.tex:689`): projection to `Q` of a
characteristic curve of `D^0`. -/
def IsSingularBicyclePathOn {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n)
    (s : Set ℝ) : Prop :=
  ∃ p r : ℝ → BikeSpace n, IsCharacteristicCurveOn x v p r s

/-- Characterization of `IsSingularBicyclePathOn`. -/
lemma isSingularBicyclePathOn_iff_exists {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    {s : Set ℝ} :
    IsSingularBicyclePathOn x v s ↔ ∃ p r : ℝ → BikeSpace n, IsCharacteristicCurveOn x v p r s :=
  by rfl

/-- Along a `C¹` curve in `BikeSphere n`, `v'` is orthogonal to `v`. -/
lemma inner_derivWithin_bikeSphere_eq_zero {n : ℕ} {a b t : ℝ} (hab : a < b)
    {v : ℝ → BikeSphere n} (hv : ContDiffOn ℝ 1 (fun u ↦ (v u : BikeSpace n)) (Icc a b))
    (ht : t ∈ Icc a b) :
    ⟪derivWithin (fun u ↦ (v u : BikeSpace n)) (Icc a b) t, (v t : BikeSpace n)⟫ = 0 := by
  have hdv := (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hnorm : HasDerivWithinAt (fun u ↦ ⟪(v u : BikeSpace n), (v u : BikeSpace n)⟫)
      (2 * ⟪derivWithin (fun u ↦ (v u : BikeSpace n)) (Icc a b) t, (v t : BikeSpace n)⟫)
      (Icc a b) t := by simpa [real_inner_comm, two_mul] using hdv.inner ℝ hdv
  have hc : EqOn (fun u ↦ ⟪(v u : BikeSpace n), (v u : BikeSpace n)⟫) (fun _ ↦ 1) (Icc a b) :=
    fun u _ ↦ inner_bikeSphere_self (v u)
  linarith [(uniqueDiffOn_Icc hab t ht).eq_deriv (Icc a b) hnorm
    ((hasDerivWithinAt_const t (Icc a b) 1).congr hc (hc ht))]

private lemma annihilatorTangent_of_characteristic_Icc {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} {p r : ℝ → BikeSpace n}
    (hv : ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace n)) (Icc a b))
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContDiffOn ℝ 1 r (Icc a b))
    (hD : ∀ t ∈ Icc a b, ((x t, (v t : BikeSpace n)), (p t, r t)) ∈ annihilatorSubmanifold n)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ((derivWithin x (Icc a b) t, derivWithin (fun u ↦ (v u : BikeSpace n)) (Icc a b) t),
      (derivWithin p (Icc a b) t, derivWithin r (Icc a b) t)) ∈
      annihilatorTangent ((x t, (v t : BikeSpace n)), (p t, r t)) := by
  have hu := uniqueDiffOn_Icc hab
  have hvd := (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hpd := (hp.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hrd := (hr.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  refine ⟨by rw [real_inner_comm]; exact inner_derivWithin_bikeSphere_eq_zero hab hv ht, ?_, ?_⟩
  · have hc : EqOn (fun u ↦ ⟪r u, (v u : BikeSpace n)⟫) (fun _ ↦ 0) (Icc a b) :=
      fun u hu' ↦ (mem_annihilatorSubmanifold_iff.mp (hD u hu')).2.1
    exact (hu t ht).eq_deriv (Icc a b) (hrd.inner ℝ hvd)
      ((hasDerivWithinAt_const t (Icc a b) 0).congr hc (hc ht))
  · have hc : EqOn (fun u ↦ (p + r) u) (fun _ ↦ 0) (Icc a b) := fun u hu' ↦ by
      change p u + r u = 0; rw [add_comm]; exact (mem_annihilatorSubmanifold_iff.mp (hD u hu')).2.2
    exact (hu t ht).eq_deriv (Icc a b) (hpd.add hrd)
      ((hasDerivWithinAt_const t (Icc a b) 0).congr hc (hc ht))

/-- A `C¹` curve on `Icc a b` (`a < b`) with zero derivative within `Icc a b` is constant. -/
lemma isConst_of_derivWithin_eq_zero_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (h0 : ∀ t ∈ Icc a b, derivWithin f (Icc a b) t = 0) :
    ∀ t ∈ Icc a b, f t = f a := fun t ht ↦
  (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ ((hf.differentiableOn one_ne_zero s hs).hasDerivWithinAt).differentiableWithinAt)
    (fun s hs ↦ by
      have hd := (hf.differentiableOn one_ne_zero s hs).hasDerivWithinAt
      rw [h0 s hs] at hd; rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs)]; simp)
    ht (left_mem_Icc.2 hab.le)

/-- Every curve with `C¹` `v` and constant back wheel `x - v` on `Icc a b` is automatically a
bicycle path (`IsBicyclePathOn`). -/
lemma isBicyclePathOn_of_const_backCurve {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hv : ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace n)) (Icc a b))
    {y₀ : BikeSpace n} (hy : ∀ t ∈ Icc a b, backCurve x v t = y₀) :
    IsBicyclePathOn x v (Icc a b) := by
  have hx_eq : EqOn x (fun t ↦ y₀ + (v t : BikeSpace n)) (Icc a b) := fun t ht ↦ by
    have h := hy t ht; rw [backCurve_apply, sub_eq_iff_eq_add] at h; exact h
  rw [isBicyclePathOn_iff]
  refine ⟨(contDiffOn_const.add hv).congr hx_eq, hv, fun t ht ↦ ?_⟩
  have hdx := (((hasDerivWithinAt_const t (Icc a b) y₀).add
    (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr_deriv
    (zero_add _)).congr hx_eq (hx_eq ht)
  rw [hdx.derivWithin (uniqueDiffOn_Icc hab t ht), inner_derivWithin_bikeSphere_eq_zero hab hv ht,
    zero_smul, sub_zero]

private lemma const_of_isCharacteristicCurveOn {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} {p r : ℝ → BikeSpace n}
    (hc : IsCharacteristicCurveOn x v p r (Icc a b)) :
    (∀ t ∈ Icc a b, p t = p a) ∧ (∀ t ∈ Icc a b, backCurve x v t = backCurve x v a) := by
  rcases hc with ⟨hx, hv, hp, hr, hD, hker⟩
  have hker' : ∀ t ∈ Icc a b, derivWithin p (Icc a b) t = 0 ∧ derivWithin r (Icc a b) t = 0 ∧
      derivWithin x (Icc a b) t - derivWithin (fun u ↦ (v u : BikeSpace n)) (Icc a b) t = 0 :=
    fun t ht ↦ (ker_canonSymp_on_annihilatorTangent_iff (hD t ht).1 (hD t ht).2
      (annihilatorTangent_of_characteristic_Icc hab hv hp hr (fun u hu ↦ (hD u hu).1) ht)).mp
      (hker t ht)
  refine ⟨isConst_of_derivWithin_eq_zero_Icc hab hp fun t ht ↦ (hker' t ht).1,
    isConst_of_derivWithin_eq_zero_Icc hab ((hx.sub hv).congr fun u _ ↦ backCurve_apply x v u)
      fun t ht ↦ ?_⟩
  rw [(((hx.differentiableOn one_ne_zero t ht).hasDerivWithinAt.sub
    (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr
    (fun u _ ↦ backCurve_apply x v u) (backCurve_apply x v t)).derivWithin
    (uniqueDiffOn_Icc hab t ht)]
  exact (hker' t ht).2.2

/-- Every singular bicycle path on `Icc a b` (`a < b`) is a bicycle path (`IsBicyclePathOn`). -/
lemma isBicyclePathOn_of_isSingularBicyclePathOn {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hsing : IsSingularBicyclePathOn x v (Icc a b)) : IsBicyclePathOn x v (Icc a b) := by
  rcases hsing with ⟨p, r, hc⟩
  exact isBicyclePathOn_of_const_backCurve hab hc.2.1 (const_of_isCharacteristicCurveOn hab hc).2

/-- **`prop:ab` (`main.tex:697-699`)**: for `n > 2` (in fact all `n`) and `a < b`, `(x, v)` is a
singular bicycle path on `Icc a b` if and only if `v` is `C¹`, the back wheel `backCurve x v` is
constant on `Icc a b`, and there exists `p ≠ 0` orthogonal to `v t` for all `t ∈ Icc a b`. -/
theorem isSingularBicyclePathOn_iff {n : ℕ} (_hn : 2 < n) {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} :
    IsSingularBicyclePathOn x v (Icc a b) ↔
      ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace n)) (Icc a b) ∧
        (∃ y₀ : BikeSpace n, ∀ t ∈ Icc a b, backCurve x v t = y₀) ∧
        (∃ p₀ : BikeSpace n, p₀ ≠ 0 ∧ ∀ t ∈ Icc a b, ⟪p₀, (v t : BikeSpace n)⟫ = 0) := by
  constructor
  · rintro ⟨p, r, hc⟩
    obtain ⟨hp_const, hy_const⟩ := const_of_isCharacteristicCurveOn hab hc
    rcases hc with ⟨_, hv, _, _, hD, _⟩
    have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have hpa0 : p a ≠ 0 := fun h0 ↦ (hD a ha_mem).2 <|
      Prod.ext h0 (by simpa [h0] using (mem_annihilatorSubmanifold_iff.mp (hD a ha_mem).1).2.2)
    refine ⟨hv, ⟨backCurve x v a, hy_const⟩, ⟨p a, hpa0, fun t ht ↦ ?_⟩⟩
    have hm := mem_annihilatorSubmanifold_iff.mp (hD t ht).1
    have hrv := hm.2.1
    rwa [eq_neg_of_add_eq_zero_left hm.2.2, inner_neg_left, neg_eq_zero, hp_const t ht] at hrv
  · rintro ⟨hv, ⟨y₀, hy⟩, ⟨p₀, hp₀, hpv⟩⟩
    have hx_eq : EqOn x (fun t ↦ y₀ + (v t : BikeSpace n)) (Icc a b) := fun t ht ↦ by
      have h := hy t ht; rw [backCurve_apply, sub_eq_iff_eq_add] at h; exact h
    have hD_all : ∀ u ∈ Icc a b,
        ((x u, (v u : BikeSpace n)), (p₀, -p₀)) ∈ annihilatorSubmanifold n := fun u hu' ↦
      ⟨by rw [norm_bikeSphere_coe, one_pow], by rw [inner_neg_left, hpv u hu', neg_zero], by simp⟩
    refine ⟨fun _ ↦ p₀, fun _ ↦ -p₀, (contDiffOn_const.add hv).congr hx_eq, hv,
      contDiffOn_const, contDiffOn_const,
      fun t ht ↦ ⟨hD_all t ht, fun h0 ↦ hp₀ (congrArg Prod.fst h0)⟩, fun t ht W hW ↦ ?_⟩
    have hu := uniqueDiffOn_Icc hab
    have hdx := (((hasDerivWithinAt_const t (Icc a b) y₀).add
      (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr_deriv
      (zero_add _)).congr hx_eq (hx_eq ht)
    rw [lm_rest_eq (annihilatorTangent_of_characteristic_Icc hab hv contDiffOn_const
        contDiffOn_const hD_all ht) hW, hdx.derivWithin (hu t ht),
      (hasDerivWithinAt_const t (Icc a b) p₀).derivWithin (hu t ht), sub_self, inner_zero_left,
      inner_zero_right, sub_self]

/-! ### 2. The `n = 2` Contact Case (`main.tex:691`) -/

/-- Quarter-turn rotation `J(a, b) = (-b, a)` on `BikeSpace 2 = ℝ²`. -/
noncomputable def rot90 : BikeSpace 2 →ₗᵢ[ℝ] BikeSpace 2 where
  toLinearMap :=
    { toFun := fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-z 1, z 0]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp [PiLp.smul_apply] }
  norm_map' := fun z ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; ring

/-- Coordinate formula for `rot90`. -/
@[simp, grind =]
lemma rot90_apply (z : BikeSpace 2) (i : Fin 2) :
    rot90 z i = if i = 0 then -z 1 else z 0 := by fin_cases i <;> rfl

/-- `rot90` squares to `-id`. -/
@[simp] lemma rot90_rot90 (z : BikeSpace 2) : rot90 (rot90 z) = -z := by
  ext i; fin_cases i <;> simp

/-- `rot90 z` is orthogonal to `z`. -/
lemma inner_rot90_self (z : BikeSpace 2) : ⟪rot90 z, z⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- `z` is orthogonal to `rot90 z`. -/
lemma inner_self_rot90 (z : BikeSpace 2) : ⟪z, rot90 z⟫ = 0 := by
  rw [real_inner_comm, inner_rot90_self]

private noncomputable def ambientContactForm2Fun (z : BikeSpace 2 × BikeSpace 2) :
    (BikeSpace 2 × BikeSpace 2) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (BikeSpace 2 × BikeSpace 2) ℝ (0 : Fin 1)
    ((innerSL ℝ (rot90 z.2)).comp
      (ContinuousLinearMap.fst ℝ (BikeSpace 2) (BikeSpace 2) -
        ContinuousLinearMap.snd ℝ (BikeSpace 2) (BikeSpace 2)))

private lemma ambientContactForm2Fun_apply (z : BikeSpace 2 × BikeSpace 2)
    (w : Fin 1 → BikeSpace 2 × BikeSpace 2) :
    ambientContactForm2Fun z w = ⟪rot90 z.2, (w 0).1 - (w 0).2⟫ := by
  simp [ambientContactForm2Fun, inner_sub_right]

private lemma contDiff_ambientContactForm2Fun : ContDiff ℝ ∞ ambientContactForm2Fun :=
  (LinearIsometryEquiv.contDiff
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := BikeSpace 2 × BikeSpace 2)
      (F := ℝ) (0 : Fin 1))).comp <|
    (((innerSL ℝ : BikeSpace 2 →L[ℝ] BikeSpace 2 →L[ℝ] ℝ).contDiff.comp
      (rot90.toContinuousLinearMap.contDiff.comp contDiff_snd)).clm_comp contDiff_const)

private noncomputable def ambientContactForm2 :
    TauCeti.SmoothForm 𝓘(ℝ, BikeSpace 2 × BikeSpace 2) (BikeSpace 2 × BikeSpace 2) ℝ 1 :=
  ⟨ambientContactForm2Fun,
    (TauCeti.isSmoothForm_modelSpace_iff.mpr contDiff_ambientContactForm2Fun).mem_smoothBundleForms⟩

private lemma mextDeriv_ambientContactForm2_apply (z : BikeSpace 2 × BikeSpace 2)
    (u w : TangentSpace 𝓘(ℝ, BikeSpace 2 × BikeSpace 2) z) :
    TauCeti.mextDeriv ambientContactForm2.1 z ![u, w] =
      ⟪w.1 - w.2, rot90 u.2⟫ - ⟪u.1 - u.2, rot90 w.2⟫ := by
  have hf : ∀ v : Fin 1 → BikeSpace 2 × BikeSpace 2,
      HasFDerivAt (fun y ↦ ambientContactForm2Fun y v)
        ((innerSL ℝ ((v 0).1 - (v 0).2)).comp (rot90.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (BikeSpace 2) (BikeSpace 2)))) z := fun v ↦ by
    rw [show (fun y ↦ ambientContactForm2Fun y v) = fun y ↦
        ((innerSL ℝ ((v 0).1 - (v 0).2)).comp (rot90.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (BikeSpace 2) (BikeSpace 2)))) y from
      funext fun y ↦ by simp [ambientContactForm2Fun_apply, real_inner_comm, inner_sub_left]]
    exact ContinuousLinearMap.hasFDerivAt _
  have heq : TauCeti.mextDeriv ambientContactForm2.1 z ![u, w] =
      extDeriv ambientContactForm2Fun z ![u, w] :=
    congrArg (fun A ↦ A ![u, w]) (TauCeti.mextDeriv_eq_extDeriv ambientContactForm2.1 z)
  rw [heq, extDeriv_apply (contDiff_ambientContactForm2Fun.differentiable (by simp) z),
    Fin.sum_univ_two, (hf _).fderiv, (hf _).fderiv]
  change (-(1 : ℤ)) ^ (0 : ℕ) • ⟪w.1 - w.2, rot90 u.2⟫ +
      (-(1 : ℤ)) ^ (1 : ℕ) • ⟪u.1 - u.2, rot90 w.2⟫ = _
  simp only [pow_zero, pow_one, one_zsmul, neg_one_zsmul]; ring

private def bikeConfig2Embed (q : BikeConfig 2) : BikeSpace 2 × BikeSpace 2 :=
  (q.1, (q.2 : BikeSpace 2))

private lemma contMDiff_bikeConfig2Embed :
    ContMDiff (bikeModel 1) 𝓘(ℝ, BikeSpace 2 × BikeSpace 2) ∞ bikeConfig2Embed := by
  have _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  exact contMDiff_fst.prodMk_space
    ((contMDiff_coe_sphere (E := BikeSpace 2) (n := 1) (m := ∞)).comp contMDiff_snd)

/-- Global 1-form `(dx - dv) · J v` on `BikeConfig 2 = ℝ² × S¹` (`main.tex:691`). -/
noncomputable def bikeContactForm2 :
    TauCeti.SmoothForm (bikeModel 1) (BikeConfig 2) ℝ 1 :=
  TauCeti.SmoothForm.mpullback bikeConfig2Embed contMDiff_bikeConfig2Embed ambientContactForm2

private lemma mfderiv_bikeConfig2Embed (q : BikeConfig 2)
    (w : TangentSpace (bikeModel 1) q) :
    mfderiv (bikeModel 1) 𝓘(ℝ, BikeSpace 2 × BikeSpace 2) bikeConfig2Embed q w =
      (w.1, mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w.2) := by
  have _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  have hfst := hasMFDerivAt_fst (I := 𝓘(ℝ, BikeSpace 2)) (I' := 𝓡 1) q
  have hcoe : HasMFDerivAt (𝓡 1) 𝓘(ℝ, BikeSpace 2) ((↑) : BikeSphere 2 → BikeSpace 2) q.2
      (mfderiv (𝓡 1) 𝓘(ℝ, BikeSpace 2) ((↑) : BikeSphere 2 → BikeSpace 2) q.2) :=
    ((contMDiff_coe_sphere (E := BikeSpace 2) (n := 1)
      (m := 1)).contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hs := hcoe.comp q (hasMFDerivAt_snd (I := 𝓘(ℝ, BikeSpace 2)) (I' := 𝓡 1) q)
  have hall : HasMFDerivAt (bikeModel 1) 𝓘(ℝ, BikeSpace 2 × BikeSpace 2) bikeConfig2Embed q
      ((ContinuousLinearMap.fst ℝ (BikeSpace 2) (TangentSpace (𝓡 1) q.2)).prod
        ((mfderiv (𝓡 1) 𝓘(ℝ, BikeSpace 2) ((↑) : BikeSphere 2 → BikeSpace 2) q.2).comp
          (ContinuousLinearMap.snd ℝ (BikeSpace 2) (TangentSpace (𝓡 1) q.2)))) :=
    ⟨hfst.1.prodMk hs.1, hfst.2.prodMk hs.2⟩
  rw [hall.mfderiv]
  exact Prod.ext rfl
    (mvfderiv_apply_eq_mfderiv_apply ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w.2).symm

/-- Pointwise evaluation of `bikeContactForm2`. -/
@[simp]
lemma bikeContactForm2_apply (q : BikeConfig 2) (w : TangentSpace (bikeModel 1) q) :
    bikeContactForm2.1 q ![w] =
      ⟪w.1 - mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w.2,
        rot90 (q.2 : BikeSpace 2)⟫ := by
  have hv : (fun i ↦ mfderiv (bikeModel 1) 𝓘(ℝ, BikeSpace 2 × BikeSpace 2)
      bikeConfig2Embed q (![w] i)) =
      ![mfderiv (bikeModel 1) 𝓘(ℝ, BikeSpace 2 × BikeSpace 2) bikeConfig2Embed q w] := by
    ext i; fin_cases i; rfl
  rw [bikeContactForm2, TauCeti.SmoothForm.mpullback_apply, hv]
  change ambientContactForm2Fun (bikeConfig2Embed q) ![_] = _
  rw [ambientContactForm2Fun_apply, mfderiv_bikeConfig2Embed, real_inner_comm]; rfl

/-- Exterior derivative of `bikeContactForm2`. -/
lemma mextDeriv_bikeContactForm2_apply (q : BikeConfig 2)
    (u w : TangentSpace (bikeModel 1) q) :
    TauCeti.mextDeriv bikeContactForm2.1 q ![u, w] =
      ⟪w.1 - mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w.2,
        rot90 (mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 u.2)⟫ -
      ⟪u.1 - mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 u.2,
        rot90 (mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w.2)⟫ := by
  have ha : TauCeti.IsSmoothBundleForm (I := 𝓘(ℝ, BikeSpace 2 × BikeSpace 2)) (F := ℝ)
      (V := Bundle.Trivial (BikeSpace 2 × BikeSpace 2) ℝ) 1 ambientContactForm2.1 :=
    (TauCeti.isSmoothBundleForm_def 1 _).mpr (ambientContactForm2.contMDiff.of_le (by simp))
  have hv : (fun i ↦ mfderiv (bikeModel 1) 𝓘(ℝ, BikeSpace 2 × BikeSpace 2)
      bikeConfig2Embed q (![u, w] i)) =
      ![mfderiv (bikeModel 1) 𝓘(ℝ, BikeSpace 2 × BikeSpace 2) bikeConfig2Embed q u,
        mfderiv (bikeModel 1) 𝓘(ℝ, BikeSpace 2 × BikeSpace 2) bikeConfig2Embed q w] := by
    ext i; fin_cases i <;> rfl
  rw [bikeContactForm2, TauCeti.SmoothForm.coe_mpullback,
    ← TauCeti.mpullback_mextDeriv (contMDiff_bikeConfig2Embed.of_le (by simp)) ha,
    TauCeti.mpullback_apply, hv, mextDeriv_ambientContactForm2_apply,
    mfderiv_bikeConfig2Embed, mfderiv_bikeConfig2Embed]

private lemma inner_rot90_skew (u w : BikeSpace 2) : ⟪u, rot90 w⟫ = -⟪rot90 u, w⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma eq_zero_of_inner_of_inner_rot90 {v z : BikeSpace 2} (hv : ‖v‖ = 1)
    (h1 : ⟪z, v⟫ = 0) (h2 : ⟪z, rot90 v⟫ = 0) : z = 0 := by
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa using h
  have hz0 : z 0 * v 0 + z 1 * v 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h1
  have hz1 : z 0 * (-v 1) + z 1 * v 0 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, rot90_apply, mul_comm] using h2
  ext i; fin_cases i
  · have hm : (v 0 ^ 2 + v 1 ^ 2) * z 0 = 0 := by linear_combination v 0 * hz0 - v 1 * hz1
    rwa [hv_sq, one_mul] at hm
  · have hm : (v 0 ^ 2 + v 1 ^ 2) * z 1 = 0 := by linear_combination v 1 * hz0 + v 0 * hz1
    rwa [hv_sq, one_mul] at hm

/-- For `n = 2`, the kernel distribution of `bikeContactForm2` equals `noSkidDist 1`. -/
theorem kerDistribution_bikeContactForm2 :
    bikeContactForm2.kerDistribution = noSkidDist 1 := by
  have _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  ext q w; rw [TauCeti.SmoothForm.mem_kerDistribution, bikeContactForm2_apply, mem_noSkidDist_iff]
  let v : BikeSpace 2 := (q.2 : BikeSpace 2)
  let dv := mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w.2
  let proj := w.1 - ⟪w.1, v⟫ • v
  have hv1 : ‖v‖ = 1 := norm_bikeSphere_coe q.2
  have hdv_v : ⟪dv, v⟫ = 0 := by
    rw [real_inner_comm]; exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere q.2 w.2
  have hdiff_v : ⟪proj - dv, v⟫ = 0 := by
    simp [proj, inner_sub_left, real_inner_smul_left, hv1, hdv_v]
  have hdiff_rot : ⟪proj - dv, rot90 v⟫ = ⟪w.1 - dv, rot90 v⟫ := by
    rw [show proj - dv = (w.1 - dv) - ⟪w.1, v⟫ • v by simp [proj]; abel, inner_sub_left,
      real_inner_smul_left, inner_self_rot90, mul_zero, sub_zero]
  refine ⟨fun h0 ↦ (sub_eq_zero.mp (eq_zero_of_inner_of_inner_rot90 hv1 hdiff_v
    (hdiff_rot.trans h0))).symm, fun heq ↦ by
      rw [← hdiff_rot, show proj - dv = 0 from sub_eq_zero.mpr heq.symm, inner_zero_left]⟩

/-- **`n = 2` Contact Theorem (`main.tex:691`)**: `bikeContactForm2` is a contact form on
`BikeConfig 2`. -/
theorem isContactForm_bikeContactForm2 : bikeContactForm2.IsContactForm := by
  have _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  rw [TauCeti.SmoothForm.isContactForm_iff]; intro q
  let v : BikeSpace 2 := (q.2 : BikeSpace 2)
  have hvv : ⟪v, v⟫ = 1 := inner_bikeSphere_self q.2
  have hv1 : ‖v‖ = 1 := norm_bikeSphere_coe q.2
  have hrv : ⟪rot90 v, rot90 v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, rot90.norm_map, hv1, one_pow]
  have hr_orth : rot90 v ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_rot90_self]
  rw [← range_mvfderiv_subtypeVal (n := 1) q.2] at hr_orth
  obtain ⟨w_rot, hw_rot⟩ := hr_orth
  have hw_rot' : mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w_rot = rot90 v := hw_rot
  let u₀ : TangentSpace (bikeModel 1) q := (rot90 v, 0)
  refine ⟨⟨u₀, ?_⟩, fun u hu huw ↦ ?_⟩
  · rw [bikeContactForm2_apply]
    change ⟪rot90 v - mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 0, rot90 v⟫ ≠ 0
    rw [ContinuousLinearMap.map_zero, sub_zero, hrv]; exact one_ne_zero
  · have hu_ker : u ∈ noSkidDist 1 q := by
      rw [← kerDistribution_bikeContactForm2, TauCeti.SmoothForm.mem_kerDistribution]; exact hu
    let du := mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 u.2
    have hdu : du = u.1 - ⟪u.1, v⟫ • v := mem_noSkidDist_iff.mp hu_ker
    have hdu_v : ⟪du, v⟫ = 0 := by
      rw [real_inner_comm]; exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere q.2 u.2
    let w₁ : TangentSpace (bikeModel 1) q := (v, 0)
    have htest₁ := huw w₁ (by
      rw [bikeContactForm2_apply]
      change ⟪v - mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 0, rot90 v⟫ = 0
      rw [ContinuousLinearMap.map_zero, sub_zero, inner_self_rot90])
    rw [mextDeriv_bikeContactForm2_apply] at htest₁
    change ⟪v - mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 0, rot90 du⟫ -
      ⟪u.1 - du, rot90 (mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 0)⟫ = 0 at htest₁
    rw [ContinuousLinearMap.map_zero, sub_zero, map_zero, inner_zero_right, sub_zero,
      inner_rot90_skew, neg_eq_zero, real_inner_comm] at htest₁
    have hdu0 : du = 0 := eq_zero_of_inner_of_inner_rot90 hv1 hdu_v htest₁
    let w₂ : TangentSpace (bikeModel 1) q := (rot90 v, w_rot)
    have htest₂ := huw w₂ (by rw [bikeContactForm2_apply]; simp [w₂, hw_rot'])
    rw [mextDeriv_bikeContactForm2_apply] at htest₂
    change ⟪rot90 v - mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w_rot, rot90 du⟫ -
      ⟪u.1 - du, rot90 (mvfderiv (𝓡 1) ((↑) : BikeSphere 2 → BikeSpace 2) q.2 w_rot)⟫ = 0
      at htest₂
    rw [hw_rot', sub_self, inner_zero_left, zero_sub, neg_eq_zero,
      show u.1 - du = ⟪u.1, v⟫ • v by rw [hdu]; abel, real_inner_smul_left, rot90_rot90,
      inner_neg_right, hvv, mul_neg_one, neg_eq_zero] at htest₂
    exact Prod.ext (by rw [htest₂, zero_smul, sub_zero] at hdu; exact hdu.symm.trans hdu0)
      (injective_mvfderiv_subtypeVal_sphere (n := 1) q.2 (hdu0.trans (map_zero _).symm))

/-- For `n = 2`, any `C¹` bicycle path with constant back wheel and `⟪p₀, v t⟫ = 0` (`p₀ ≠ 0`)
has constant `v` and `x`, hence `derivWithin x (Icc a b) t = 0` (zero regular singular curves). -/
theorem no_regular_singular_curves_dim2_on {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace 2} {v : ℝ → BikeSphere 2}
    (hv : ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace 2)) (Icc a b))
    {y₀ : BikeSpace 2} (hy : ∀ t ∈ Icc a b, backCurve x v t = y₀)
    {p₀ : BikeSpace 2} (hp₀ : p₀ ≠ 0) (hpv : ∀ t ∈ Icc a b, ⟪p₀, (v t : BikeSpace 2)⟫ = 0) :
    (∀ t ∈ Icc a b, v t = v a) ∧ (∀ t ∈ Icc a b, x t = x a) ∧
      (∀ t ∈ Icc a b, derivWithin x (Icc a b) t = 0) := by
  have hu := uniqueDiffOn_Icc hab
  have hdv0 : ∀ t ∈ Icc a b, derivWithin (fun u ↦ (v u : BikeSpace 2)) (Icc a b) t = 0 := by
    intro t ht; let dv := derivWithin (fun u ↦ (v u : BikeSpace 2)) (Icc a b) t
    have hpdv : ⟪p₀, dv⟫ = 0 := (hu t ht).eq_deriv (Icc a b)
      (by simpa [dv] using ((hasDerivWithinAt_const t (Icc a b) p₀).inner ℝ
        (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt))
      ((hasDerivWithinAt_const t (Icc a b) 0).congr hpv (hpv t ht))
    have hp_rot : p₀ = ⟪p₀, rot90 (v t : BikeSpace 2)⟫ • rot90 (v t : BikeSpace 2) :=
      sub_eq_zero.mp (eq_zero_of_inner_of_inner_rot90 (norm_bikeSphere_coe (v t))
        (by rw [inner_sub_left, real_inner_smul_left, inner_rot90_self, mul_zero, sub_zero]
            simpa [real_inner_comm] using hpv t ht)
        (by rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, rot90.norm_map,
              norm_bikeSphere_coe, one_pow, mul_one, sub_self]))
    have hc0 : ⟪p₀, rot90 (v t : BikeSpace 2)⟫ ≠ 0 := fun hc ↦ hp₀ (by rw [hp_rot, hc, zero_smul])
    have hdv_rot : ⟪dv, rot90 (v t : BikeSpace 2)⟫ = 0 := by
      rw [hp_rot, real_inner_smul_left, mul_eq_zero] at hpdv
      rw [real_inner_comm]; exact hpdv.resolve_left hc0
    exact eq_zero_of_inner_of_inner_rot90 (norm_bikeSphere_coe (v t))
      (inner_derivWithin_bikeSphere_eq_zero hab hv ht) hdv_rot
  have hv_const : ∀ t ∈ Icc a b, v t = v a := fun t ht ↦
    Subtype.ext (isConst_of_derivWithin_eq_zero_Icc hab hv hdv0 t ht)
  have hx_const : ∀ t ∈ Icc a b, x t = x a := fun t ht ↦ by
    have hxt := hy t ht; have hxa := hy a (left_mem_Icc.2 hab.le)
    rw [backCurve_apply, sub_eq_iff_eq_add] at hxt hxa; rw [hxt, hxa, hv_const t ht]
  exact ⟨hv_const, hx_const, fun t ht ↦
    ((hasDerivWithinAt_const t (Icc a b) (x a)).congr hx_const (hx_const t ht)).derivWithin
      (hu t ht)⟩

/-- Global `n = 2` corollary: there are no regular singular curves for `n = 2`. -/
theorem no_regular_singular_curves_dim2 {x : ℝ → BikeSpace 2} {v : ℝ → BikeSphere 2}
    (hv : ContDiff ℝ 1 (fun t ↦ (v t : BikeSpace 2)))
    {y₀ : BikeSpace 2} (hy : ∀ t : ℝ, backCurve x v t = y₀)
    {p₀ : BikeSpace 2} (hp₀ : p₀ ≠ 0) (hpv : ∀ t : ℝ, ⟪p₀, (v t : BikeSpace 2)⟫ = 0) :
    (∀ t : ℝ, v t = v 0) ∧ (∀ t : ℝ, x t = x 0) ∧ (∀ t : ℝ, deriv x t = 0) := by
  have hloc : ∀ t : ℝ, v t = v 0 ∧ x t = x 0 := fun t ↦ by
    let R := |t| + 1
    have h := no_regular_singular_curves_dim2_on (by simp [R]; linarith [abs_nonneg t] : -R < R)
      hv.contDiffOn (fun s _ ↦ hy s) hp₀ (fun s _ ↦ hpv s)
    have h0 : (0 : ℝ) ∈ Icc (-R) R := by constructor <;> simp [R] <;> linarith [abs_nonneg t]
    have ht : t ∈ Icc (-R) R := ⟨by simp [R]; linarith [neg_abs_le t],
      by simp [R]; linarith [le_abs_self t]⟩
    exact ⟨(h.1 t ht).trans (h.1 0 h0).symm, (h.2.1 t ht).trans (h.2.1 0 h0).symm⟩
  exact ⟨fun t ↦ (hloc t).1, fun t ↦ (hloc t).2, fun t ↦ by
    rw [show x = fun _ ↦ x 0 from funext fun s ↦ (hloc s).2, deriv_const]⟩


end

end Papers.arxiv_2208_11242
