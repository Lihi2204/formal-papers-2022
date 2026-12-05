module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import Papers.arxiv_2204_03292.InternalModel

import PaperLib.Analysis.Semigroups.HilbertComplexification
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Observer-Based Internal-Model Controller for the Flexible Satellite Model

Formalizes the real observer-based internal-model controller `(G₁, G₂, H, B₁, K₁, K₂)` on
`ObserverStateSpace q X = WithLp 2 (PassiveCtrlSpace q × X)` from Govindaraj, Humaloja, and
Paunonen (`arXiv:2204.03292`) under standard Lean axioms. Here `obsG1` realizes the paper's
internal-model matrix `G₁ = diag(iω_{-q} I_Y, ..., iω_0 I_Y, ..., iω_q I_Y)` as a real
skew-adjoint block-diagonal operator on `PassiveCtrlSpace q ≃ (ℝ²)^{2q+1}`, whose Hilbert `L²`
complexification is unitarily equivalent to `diag(iω_{-q} I_Y, ..., iω_q I_Y)`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2204_03292

universe u v
local notation "ℂ₂[" E "]" => WithLp 2 (Complexification E)

/-! ### 1. Product Plumbing, Real Internal Model `(obsG1, obsG2)`, and Sylvester Operator -/

private def l2Fst (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : WithLp 2 (E × F) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
private def l2Snd (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : WithLp 2 (E × F) →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
private def l2Pair {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G →L[ℝ] E) (g : G →L[ℝ] F) : G →L[ℝ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp (f.prod g)

@[simp] private lemma l2Fst_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : WithLp 2 (E × F)) : l2Fst E F p = p.fst := rfl
@[simp] private lemma l2Snd_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : WithLp 2 (E × F)) : l2Snd E F p = p.snd := rfl
@[simp] private lemma l2Pair_apply {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G →L[ℝ] E) (g : G →L[ℝ] F) (x : G) : l2Pair f g x = toLp 2 (f x, g x) := rfl

private lemma norm_fst_le_l2 {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p : WithLp 2 (E × F)) : ‖p.fst‖ ≤ ‖p‖ :=
  le_of_sq_le_sq
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖]) (norm_nonneg p)

private def piLpProj {q : ℕ} (k : Fin q) :
    PiLp 2 (fun _ : Fin q ↦ HarmonicBlock) →L[ℝ] HarmonicBlock :=
  (ContinuousLinearMap.proj k).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
private def piLpMk {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : ℕ}
    (f : Fin q → G →L[ℝ] HarmonicBlock) : G →L[ℝ] PiLp 2 (fun _ : Fin q ↦ HarmonicBlock) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi f)

private lemma linearPMap_eq_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →ₗ.[ℝ] E} (h : A = B) {x : E} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ :=
  (LinearPMap.ext_iff.mp h).2 (hf := hxA) (hg := hxB)

private def perturbSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousSemigroup E) (B : E →L[ℝ] E) : StronglyContinuousSemigroup E :=
  (S.exists_generator_eq_vadd S.canonicalGrowthBound B).choose
private lemma perturbSemigroup_generator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : StronglyContinuousSemigroup E) (B : E →L[ℝ] E) :
    (perturbSemigroup S B).generator = (B : E →ₗ[ℝ] E) +ᵥ S.generator :=
  (S.exists_generator_eq_vadd S.canonicalGrowthBound B).choose_spec.1
private lemma perturbSemigroup_generator_domain_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : StronglyContinuousSemigroup E) (B : E →L[ℝ] E)
    (x : E) : x ∈ (perturbSemigroup S B).generator.domain ↔ x ∈ S.generator.domain := by
  rw [perturbSemigroup_generator, LinearPMap.vadd_domain]
private lemma perturbSemigroup_generator_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : StronglyContinuousSemigroup E) (B : E →L[ℝ] E)
    {x : E} (hx : x ∈ (perturbSemigroup S B).generator.domain) :
    (perturbSemigroup S B).generator ⟨x, hx⟩ = B x + S.generator ⟨x,
      (perturbSemigroup_generator_domain_iff S B x).mp hx⟩ := by
  have hxS := (perturbSemigroup_generator_domain_iff S B x).mp hx
  have hx_v : x ∈ ((B : E →ₗ[ℝ] E) +ᵥ S.generator).domain := by rwa [LinearPMap.vadd_domain]
  exact (linearPMap_eq_apply (perturbSemigroup_generator S B) hx hx_v).trans
    (LinearPMap.vadd_apply (B : E →ₗ[ℝ] E) S.generator ⟨x, hxS⟩)

private def ofRealL2CLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] ℂ₂[E] :=
  (WithLp.complexificationEquivProd E).symm.toLinearIsometry.toContinuousLinearMap.comp
    (l2Pair (ContinuousLinearMap.id ℝ E) 0)
private def reL2CLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ℂ₂[E] →L[ℝ] E :=
  (l2Fst E E).comp (WithLp.complexificationEquivProd E).toLinearIsometry.toContinuousLinearMap
private def imL2CLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ℂ₂[E] →L[ℝ] E :=
  (l2Snd E E).comp (WithLp.complexificationEquivProd E).toLinearIsometry.toContinuousLinearMap

@[simp] private lemma ofRealL2CLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) : ofRealL2CLM E x = toLp 2 (Complexification.ofReal x) := by
  change (WithLp.complexificationEquivProd E).symm (toLp 2 (x, 0)) = _
  rw [WithLp.complexificationEquivProd_symm_apply]
  exact congrArg (toLp 2) (Complexification.ext (by simp) (by simp))
@[simp] private lemma reL2CLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : ℂ₂[E]) : reL2CLM E z = z.ofLp.re := by
  change ((WithLp.complexificationEquivProd E) z).fst = _
  rw [WithLp.complexificationEquivProd_apply]; rfl
@[simp] private lemma imL2CLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : ℂ₂[E]) : imL2CLM E z = z.ofLp.im := by
  change ((WithLp.complexificationEquivProd E) z).snd = _
  rw [WithLp.complexificationEquivProd_apply]; rfl

/-- Hilbert state space `Z = Z₀ × X` of the observer-based internal-model controller. -/
abbrev ObserverStateSpace (q : ℕ) (X : Type*) : Type _ := WithLp 2 (PassiveCtrlSpace q × X)

/-- Skew-adjoint block-diagonal internal-model generator `G₁ = \mathrm{diag}(0, G₁, …, G_q)` on
`PassiveCtrlSpace q`, where `G_k (u, v) = (ω_k v, -ω_k u)`. -/
def obsG1 {q : ℕ} (sched : FrequencySchedule q) :
    PassiveCtrlSpace q →L[ℝ] PassiveCtrlSpace q :=
  l2Pair 0 (piLpMk fun k ↦ l2Pair
    (sched.freq k • (l2Snd ControlSpace ControlSpace).comp ((piLpProj k).comp (l2Snd _ _)))
    ((-sched.freq k) • (l2Fst ControlSpace ControlSpace).comp ((piLpProj k).comp (l2Snd _ _))))

@[simp] theorem obsG1_fst {q : ℕ} (sched : FrequencySchedule q) (z : PassiveCtrlSpace q) :
    (obsG1 sched z).fst = 0 := by rfl
@[simp] theorem obsG1_snd_apply {q : ℕ} (sched : FrequencySchedule q) (z : PassiveCtrlSpace q)
    (k : Fin q) : (obsG1 sched z).snd.ofLp k =
      toLp 2 (sched.freq k • (z.snd.ofLp k).snd, (-sched.freq k) • (z.snd.ofLp k).fst) := by
  simp [obsG1, piLpMk, piLpProj]

/-- Real internal-model input operator `G₂ : ℝ² →L[ℝ] PassiveCtrlSpace q` mapping `y` to
`(y, (y, 0)_{k=1}^q)`. -/
def obsG2 (q : ℕ) : ControlSpace →L[ℝ] PassiveCtrlSpace q :=
  l2Pair (ContinuousLinearMap.id ℝ ControlSpace)
    (piLpMk fun _ ↦ l2Pair (ContinuousLinearMap.id ℝ ControlSpace) 0)

@[simp] theorem obsG2_fst (q : ℕ) (y : ControlSpace) : (obsG2 q y).fst = y := by rfl
@[simp] theorem obsG2_snd_apply (q : ℕ) (y : ControlSpace) (k : Fin q) :
    (obsG2 q y).snd.ofLp k = toLp 2 (y, 0) := by simp [obsG2, piLpMk]

/-- Sylvester operator `H : X →L[ℝ] PassiveCtrlSpace q` solving `G₁ H = H A + G₂ C` on `D(A)`. -/
def observerH {q : ℕ} (sched : FrequencySchedule q) {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S_plant : StronglyContinuousSemigroup X)
    (C : X →L[ℝ] ControlSpace) : X →L[ℝ] PassiveCtrlSpace q :=
  l2Pair (C.comp (S_plant.generator.resolvent (0 : ℝ))) (piLpMk fun k ↦
    let Rk := (S_plant.generator.complexifyL2.resolvent
      ((sched.freq k : ℂ) * Complex.I)).restrictScalars ℝ
    l2Pair (C.comp ((reL2CLM X).comp (Rk.comp (ofRealL2CLM X))))
      (-(C.comp ((imL2CLM X).comp (Rk.comp (ofRealL2CLM X))))))

@[simp] theorem observerH_fst {q : ℕ} (sched : FrequencySchedule q) {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S_plant : StronglyContinuousSemigroup X) (C : X →L[ℝ] ControlSpace) (x : X) :
    (observerH sched S_plant C x).fst = C (S_plant.generator.resolvent (0 : ℝ) x) := by rfl
@[simp] theorem observerH_snd_apply {q : ℕ} (sched : FrequencySchedule q) {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S_plant : StronglyContinuousSemigroup X) (C : X →L[ℝ] ControlSpace) (x : X) (k : Fin q) :
    (observerH sched S_plant C x).snd.ofLp k = toLp 2
      (C (S_plant.generator.complexifyL2.resolvent ((sched.freq k : ℂ) * Complex.I)
        (toLp 2 (Complexification.ofReal x))).ofLp.re,
       -C (S_plant.generator.complexifyL2.resolvent ((sched.freq k : ℂ) * Complex.I)
        (toLp 2 (Complexification.ofReal x))).ofLp.im) := by
  simp [observerH, piLpMk]

private lemma imag_mem_resolventSet_complexifyL2_of_stable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : StronglyContinuousSemigroup E}
    (hS : S.IsUniformlyExponentiallyStable) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ S.generator.complexifyL2.resolventSet := by
  have hSc := S.isUniformlyExponentiallyStable_complexifyL2_iff.mpr hS
  rw [← S.complexGenerator_complexifyL2]
  exact hSc.mem_resolventSet_complexGenerator_of_re_nonneg
    S.isComplexLinear_complexifyL2 (by simp)

/-- **Sylvester equation**: `obsG1 sched (H x) = H (A x) + obsG2 q (C x)` on `x ∈ D(A)`. -/
theorem observerH_sylvester {q : ℕ} (sched : FrequencySchedule q) {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {S_plant : StronglyContinuousSemigroup X} (hS : S_plant.IsUniformlyExponentiallyStable)
    (C : X →L[ℝ] ControlSpace) (x : S_plant.generator.domain) :
    obsG1 sched (observerH sched S_plant C (x : X)) =
      observerH sched S_plant C (S_plant.generator x) + obsG2 q (C (x : X)) := by
  refine ofLp_injective 2 (Prod.ext ?_ (ofLp_injective 2 (funext fun k ↦ ?_)))
  · have hres0 := LinearPMap.resolvent_smul_sub_apply hS.zero_mem_resolventSet_generator x
    rw [zero_smul, zero_sub, map_neg] at hres0; simp [neg_eq_iff_eq_neg.mp hres0]
  · let ω := sched.freq k
    have hmem := imag_mem_resolventSet_complexifyL2_of_stable hS ω
    let ξ := S_plant.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
      (toLp 2 (Complexification.ofReal (x : X)))
    let η := S_plant.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
      (toLp 2 (Complexification.ofReal (S_plant.generator x)))
    have hx_mem : toLp 2 (Complexification.ofReal (x : X)) ∈
        S_plant.generator.complexifyL2.domain := by
      rw [LinearPMap.mem_complexifyL2_domain]
      simp only [Complexification.ofReal_re, Complexification.ofReal_im]
      exact ⟨x.2, S_plant.generator.domain.zero_mem⟩
    have hres := LinearPMap.resolvent_smul_sub_apply hmem ⟨_, hx_mem⟩
    rw [LinearPMap.complexifyL2_ofReal, map_sub, map_smul] at hres
    have hη_eq : η = ((ω : ℂ) * Complex.I) • ξ - toLp 2 (Complexification.ofReal (x : X)) := by
      change ((ω : ℂ) * Complex.I) • ξ - η = toLp 2 (Complexification.ofReal (x : X)) at hres
      rw [← hres]; abel
    have hη_re : η.ofLp.re = -ω • ξ.ofLp.im - (x : X) := by
      simpa [Complexification.smul_re, ξ] using congrArg (·.ofLp.re) hη_eq
    have hη_im : η.ofLp.im = ω • ξ.ofLp.re := by
      simpa [Complexification.smul_im, ξ] using congrArg (·.ofLp.im) hη_eq
    change (obsG1 sched (observerH sched S_plant C (x : X))).snd.ofLp k =
      (observerH sched S_plant C (S_plant.generator x)).snd.ofLp k +
        (obsG2 q (C (x : X))).snd.ofLp k
    rw [obsG1_snd_apply, observerH_snd_apply, observerH_snd_apply, obsG2_snd_apply]
    refine ofLp_injective 2 (Prod.ext ?_ ?_)
    · change ω • (-C ξ.ofLp.im) = C η.ofLp.re + C (x : X)
      rw [hη_re, map_sub, map_smul, smul_neg, neg_smul]; abel
    · change (-ω) • C ξ.ofLp.re = -C η.ofLp.im + 0
      rw [hη_im, map_smul, neg_smul, add_zero]

/-- Projected controller input operator `B₁ = H B : ℝ² →L[ℝ] PassiveCtrlSpace q`. -/
def observerB1 {q : ℕ} (sched : FrequencySchedule q) {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S_plant : StronglyContinuousSemigroup X)
    (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace) :
    ControlSpace →L[ℝ] PassiveCtrlSpace q := (observerH sched S_plant C).comp B

theorem observerB1_def {q : ℕ} (sched : FrequencySchedule q) {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S_plant : StronglyContinuousSemigroup X)
    (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace) :
    observerB1 sched S_plant B C = (observerH sched S_plant C).comp B := by rfl

@[simp] theorem observerB1_apply {q : ℕ} (sched : FrequencySchedule q) {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (u : ControlSpace) :
    observerB1 sched S_plant B C u = observerH sched S_plant C (B u) := by rfl

/-! ### 2. Constructive Stabilizing Gain `K₁ = -B₁^*` -/

private lemma obsG1_inner_self {q : ℕ} (sched : FrequencySchedule q) (z : PassiveCtrlSpace q) :
    ⟪obsG1 sched z, z⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply, show (obsG1 sched z).ofLp.1 = 0 from rfl, inner_zero_left,
    zero_add, PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change ⟪(obsG1 sched z).snd.ofLp k, z.snd.ofLp k⟫_ℝ = 0
  rw [obsG1_snd_apply, WithLp.prod_inner_apply]
  change ⟪sched.freq k • (z.snd.ofLp k).snd, (z.snd.ofLp k).fst⟫_ℝ +
    ⟪(-sched.freq k) • (z.snd.ofLp k).fst, (z.snd.ofLp k).snd⟫_ℝ = 0
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm (z.snd.ofLp k).fst]; ring

private lemma obsG1_eig_offResonance {q : ℕ} {sched : FrequencySchedule q} {ω : ℝ}
    {a b : PassiveCtrlSpace q} (ha : -ω • b = obsG1 sched a) (hb : ω • a = obsG1 sched b)
    (k : Fin q) (hsq : (sched.freq k) ^ 2 ≠ ω ^ 2) :
    a.snd.ofLp k = 0 ∧ b.snd.ofLp k = 0 := by
  let ωk := sched.freq k; have hd : ωk ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  have hpair (p r : PassiveCtrlSpace q) (s : ℝ) (hs : s ^ 2 = ω ^ 2)
      (hp : s • r = obsG1 sched p) (hr : -s • p = obsG1 sched r) : p.snd.ofLp k = 0 := by
    have h1 : s • (r.snd.ofLp k).fst = ωk • (p.snd.ofLp k).snd := by
      simpa [ωk] using congrArg (fun x : PassiveCtrlSpace q ↦ (x.snd.ofLp k).fst) hp
    have h2 : s • (r.snd.ofLp k).snd = (-ωk) • (p.snd.ofLp k).fst := by
      simpa [ωk] using congrArg (fun x : PassiveCtrlSpace q ↦ (x.snd.ofLp k).snd) hp
    have h3 : (-s) • (p.snd.ofLp k).fst = ωk • (r.snd.ofLp k).snd := by
      simpa [ωk] using congrArg (fun x : PassiveCtrlSpace q ↦ (x.snd.ofLp k).fst) hr
    have h4 : ωk • (r.snd.ofLp k).fst = s • (p.snd.ofLp k).snd := by
      simpa [ωk, neg_smul] using neg_inj.mpr
        (congrArg (fun x : PassiveCtrlSpace q ↦ (x.snd.ofLp k).snd) hr).symm
    have hu : (ωk ^ 2 - ω ^ 2) • (p.snd.ofLp k).fst = 0 := by
      have c := congrArg (ωk • ·) h2; rw [smul_comm ωk s, ← h3, smul_smul, smul_smul] at c
      rw [show ωk ^ 2 - ω ^ 2 = -(ωk * -ωk - s * -s) by linear_combination hs,
        neg_smul, sub_smul, ← c, sub_self, neg_zero]
    have hv : (ωk ^ 2 - ω ^ 2) • (p.snd.ofLp k).snd = 0 := by
      have c := congrArg (ωk • ·) h1; rw [smul_comm ωk s, h4, smul_smul, smul_smul] at c
      rw [show ωk ^ 2 - ω ^ 2 = ωk * ωk - s * s by linear_combination hs, sub_smul, c, sub_self]
    exact ofLp_injective 2 (Prod.ext ((smul_eq_zero.mp hu).resolve_left hd)
      ((smul_eq_zero.mp hv).resolve_left hd))
  exact ⟨hpair a b (-ω) (by ring) (by simpa [neg_smul] using ha) (by simpa [neg_smul] using hb),
    hpair b a ω rfl hb (by simpa [neg_smul] using ha)⟩

private lemma re_inner_imag_smul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ω : ℝ) (w : ℂ₂[E]) : (⟪((ω : ℂ) * Complex.I) • w, w⟫_ℂ).re = 0 := by
  rw [WithLp.complexification_re_inner]
  have hre : (((ω : ℂ) * Complex.I) • w).ofLp.re = -ω • w.ofLp.im := by
    simp [Complexification.smul_re]
  have him : (((ω : ℂ) * Complex.I) • w).ofLp.im = ω • w.ofLp.re := by
    simp [Complexification.smul_im]
  rw [hre, him, real_inner_smul_left, real_inner_smul_left, real_inner_comm w.ofLp.re]; ring

private lemma ofBounded_generator_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E)
    (x : (StronglyContinuousSemigroup.ofBounded A).generator.domain) :
    (StronglyContinuousSemigroup.ofBounded A).generator x = A (x : E) :=
  (LinearPMap.ext_iff.mp (StronglyContinuousSemigroup.ofBounded_generator A)).2
    (hf := x.2) (hg := trivial)

private lemma ofBounded_generator_complexifyL2_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (z : (StronglyContinuousSemigroup.ofBounded A).generator.complexifyL2.domain) :
    (StronglyContinuousSemigroup.ofBounded A).generator.complexifyL2 z =
      A.complexifyL2 (z : ℂ₂[E]) := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [LinearPMap.complexifyL2_apply_re, LinearPMap.complexifyL2_apply_im,
      ofBounded_generator_apply_eq, ContinuousLinearMap.ofLp_complexifyL2_apply]

private lemma isUniformlyExponentiallyStable_of_dissipative_and_highFreq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : StronglyContinuousSemigroup E) (hD : IsDissipative T.generator)
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ T.generator.complexifyL2.resolventSet)
    (hhigh : ∃ Ω K : ℝ, ∀ ω : ℝ, Ω ≤ |ω| →
      ‖T.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K) :
    T.IsUniformlyExponentiallyStable := by
  have hMD := hD.isMDissipative (lt_max_of_lt_left zero_lt_one)
    (T.smul_sub_generator_surjective T.canonicalGrowthBound
      (lt_of_lt_of_le (lt_add_one T.canonicalGrowthOmega) (le_max_right 1 _)))
  let Tc := hMD.yosidaLimitSemigroup (T.generator_domain ▸ T.dense_domain)
  have hTc : Tc.toStronglyContinuousSemigroup = T :=
    StronglyContinuousSemigroup.eq_of_generator_eq (hMD.yosidaLimitSemigroup_generator _)
  rw [← hTc,
    OperatorSemigroup.contraction_isUniformlyExponentiallyStable_iff_resolvent_bounded_imag, hTc]
  obtain ⟨Ω, K, hK⟩ := hhigh; let R := max Ω 0
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((LinearPMap.analyticOnNhd_resolvent T.generator.complexifyL2).continuousOn.comp
      (f := fun ω : ℝ ↦ (ω : ℂ) * Complex.I) (by fun_prop) fun ω _ ↦ hmem ω).norm
        (s := Icc (-R) R))
  refine ⟨hmem, max C₀ K, fun ω ↦ ?_⟩
  by_cases hω : |ω| ≤ R
  · exact (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm).trans
      ((hC₀ ω (abs_le.mp hω)).trans (le_max_left _ _))
  · exact (hK ω ((le_max_left Ω 0).trans (le_of_lt (not_le.mp hω)))).trans (le_max_right _ _)

private def clmEquivOfInjective {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : ℂ₂[V] →L[ℂ] ℂ₂[V]) (hf : Function.Injective f) :
    ℂ₂[V] ≃L[ℂ] ℂ₂[V] := by
  have : Module.Finite ℝ ℂ₂[V] :=
    Module.Finite.equiv (WithLp.complexificationEquivProd V).symm.toLinearEquiv
  have : FiniteDimensional ℂ ℂ₂[V] := Module.Finite.of_restrictScalars_finite ℝ ℂ ℂ₂[V]
  exact (LinearEquiv.ofBijective f.toLinearMap
    ⟨hf, LinearMap.injective_iff_surjective.mp hf⟩).toContinuousLinearEquiv

private lemma norm_clmEquivOfInjective_symm_le_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω C_B : ℝ} (B : ℂ₂[V] →L[ℂ] ℂ₂[V])
    (hB : ‖B‖ ≤ C_B) (hω : C_B + 1 ≤ |ω|)
    (hinj : Function.Injective (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[V] - B)) :
    ‖(clmEquivOfInjective _ hinj).symm.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  let e := clmEquivOfInjective _ hinj; let z := e.symm y
  have hz_eq : (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[V] - B) z = y :=
    e.apply_symm_apply y
  have h1 : |ω| * ‖z‖ ≤ ‖y‖ + C_B * ‖z‖ := calc
    |ω| * ‖z‖ = ‖(((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[V] - B) z + B z‖ := by
          rw [show (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[V] - B) z + B z =
            ((ω : ℂ) * Complex.I) • z by simp]; simp [norm_smul]
    _ ≤ ‖y‖ + ‖B z‖ := by rw [hz_eq]; exact norm_add_le _ _
    _ ≤ ‖y‖ + C_B * ‖z‖ := add_le_add le_rfl
        ((B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg z)))
  have h2 : 1 * ‖z‖ ≤ (|ω| - C_B) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
  change ‖z‖ ≤ 1 * ‖y‖; linarith

private lemma complexifyL2_resolvent_ofReal_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {A : X →ₗ.[ℝ] X} (h0 : (0 : ℝ) ∈ A.resolventSet)
    (h0C : (0 : ℂ) ∈ A.complexifyL2.resolventSet) (y : X) :
    A.complexifyL2.resolvent (0 : ℂ) (toLp 2 (Complexification.ofReal y)) =
      toLp 2 (Complexification.ofReal (A.resolvent (0 : ℝ) y)) := by
  have hr_mem : A.resolvent (0 : ℝ) y ∈ A.domain := LinearPMap.resolvent_mem_domain h0 y
  have hr_memC : toLp 2 (Complexification.ofReal (A.resolvent (0 : ℝ) y)) ∈
      A.complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain]; simp [hr_mem, A.domain.zero_mem]
  have hsub := LinearPMap.smul_sub_apply_resolvent h0 y
  rw [zero_smul, zero_sub] at hsub
  have heq : (0 : ℂ) • toLp 2 (Complexification.ofReal (A.resolvent (0 : ℝ) y)) -
      A.complexifyL2 ⟨toLp 2 (Complexification.ofReal (A.resolvent (0 : ℝ) y)), hr_memC⟩ =
      toLp 2 (Complexification.ofReal y) := by
    rw [zero_smul, zero_sub]
    have hsub_eq : (⟨toLp 2 (Complexification.ofReal (A.resolvent (0 : ℝ) y)),
        hr_memC⟩ : A.complexifyL2.domain) =
        ⟨toLp 2 (Complexification.ofReal (⟨A.resolvent (0 : ℝ) y, hr_mem⟩ : A.domain)),
          by simp [hr_mem]⟩ := Subtype.ext rfl
    rw [hsub_eq, LinearPMap.complexifyL2_ofReal]
    exact ofLp_injective 2 (Complexification.ext (by simpa using hsub) (by simp))
  have hresC := LinearPMap.resolvent_smul_sub_apply h0C ⟨_, hr_memC⟩
  rw [heq] at hresC; simpa using hresC

private lemma complexifyL2_resolvent_neg_imag_ofReal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {A : X →ₗ.[ℝ] X} {ω : ℝ}
    (hpos : ((ω : ℂ) * Complex.I) ∈ A.complexifyL2.resolventSet)
    (hneg : (((-ω : ℝ) : ℂ) * Complex.I) ∈ A.complexifyL2.resolventSet) (y : X) :
    let ξ := A.complexifyL2.resolvent ((ω : ℂ) * Complex.I) (toLp 2 (Complexification.ofReal y))
    A.complexifyL2.resolvent (((-ω : ℝ) : ℂ) * Complex.I)
      (toLp 2 (Complexification.ofReal y)) = toLp 2 ⟨ξ.ofLp.re, -ξ.ofLp.im⟩ := by
  intro ξ
  obtain ⟨hre_d, him_d⟩ :=
    (LinearPMap.mem_complexifyL2_domain A ξ).mp (LinearPMap.resolvent_mem_domain hpos _)
  have hres := LinearPMap.smul_sub_apply_resolvent hpos (toLp 2 (Complexification.ofReal y))
  have hre_eq : -ω • ξ.ofLp.im - A ⟨ξ.ofLp.re, hre_d⟩ = y := by
    simpa [LinearPMap.complexifyL2_apply_re, Complexification.smul_re, ξ] using
      congrArg (·.ofLp.re) hres
  have him_eq : ω • ξ.ofLp.re - A ⟨ξ.ofLp.im, him_d⟩ = 0 := by
    simpa [LinearPMap.complexifyL2_apply_im, Complexification.smul_im, ξ] using
      congrArg (·.ofLp.im) hres
  let ξb : ℂ₂[X] := toLp 2 ⟨ξ.ofLp.re, -ξ.ofLp.im⟩
  have hξb_mem : ξb ∈ A.complexifyL2.domain :=
    (LinearPMap.mem_complexifyL2_domain A ξb).mpr ⟨hre_d, A.domain.neg_mem him_d⟩
  have hneg_eq : (((-ω : ℝ) : ℂ) * Complex.I) • ξb - A.complexifyL2 ⟨ξb, hξb_mem⟩ =
      toLp 2 (Complexification.ofReal y) := by
    refine ofLp_injective 2 (Complexification.ext ?_ ?_)
    · simpa [LinearPMap.complexifyL2_apply_re, Complexification.smul_re, ξb, neg_smul] using hre_eq
    · simp only [WithLp.ofLp_sub, Complexification.sub_im, WithLp.ofLp_smul,
        Complexification.smul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.mul_im, add_zero, zero_smul,
        LinearPMap.complexifyL2_apply_im, ξb, Complexification.ofReal_im]
      have hneg_im : A ⟨-ξ.ofLp.im, A.domain.neg_mem him_d⟩ = -A ⟨ξ.ofLp.im, him_d⟩ :=
        A.map_neg ⟨ξ.ofLp.im, him_d⟩
      rw [hneg_im, neg_smul, sub_neg_eq_add, add_comm]
      have h0 : A ⟨ξ.ofLp.im, him_d⟩ - ω • ξ.ofLp.re = 0 := by
        rw [← neg_eq_zero, neg_sub]; exact him_eq
      simpa [sub_eq_add_neg, neg_smul] using h0
  have hresC := LinearPMap.resolvent_smul_sub_apply hneg ⟨ξb, hξb_mem⟩
  rw [hneg_eq] at hresC; exact hresC

private lemma zero_of_inner_transfer_ofReal_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {A : X →ₗ.[ℝ] X}
    {B : ControlSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} {ω : ℝ}
    (hP_surj : Function.Surjective (C.complexifyL2.comp
      ((A.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp B.complexifyL2)))
    (w : ℂ₂[ControlSpace])
    (horth : ∀ v : ControlSpace,
      ⟪C.complexifyL2 (A.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
        (B.complexifyL2 (toLp 2 (Complexification.ofReal v)))), w⟫_ℂ = 0) : w = 0 := by
  let P := C.complexifyL2.comp
    ((A.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp B.complexifyL2)
  obtain ⟨u, hu⟩ := hP_surj w
  have hu_eq : u = toLp 2 (Complexification.ofReal u.ofLp.re) +
      Complex.I • toLp 2 (Complexification.ofReal u.ofLp.im) :=
    ofLp_injective 2 (Complexification.ext (by simp) (by simp))
  have hzero : ⟪w, w⟫_ℂ = 0 := calc
    ⟪w, w⟫_ℂ = ⟪P u, w⟫_ℂ := by rw [hu]
    _ = ⟪P (toLp 2 (Complexification.ofReal u.ofLp.re)), w⟫_ℂ +
        (starRingEnd ℂ) Complex.I * ⟪P (toLp 2 (Complexification.ofReal u.ofLp.im)), w⟫_ℂ := by
          conv_lhs => rw [hu_eq]
          rw [map_add, map_smul, inner_add_left, inner_smul_left]
    _ = 0 := by
          dsimp only [P]
          simp only [ContinuousLinearMap.comp_apply, horth, mul_zero, add_zero]
  exact inner_self_eq_zero.mp hzero

private lemma observerB1_observable {q : ℕ} {sched : FrequencySchedule q} {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {S_plant : StronglyContinuousSemigroup X} (hS : S_plant.IsUniformlyExponentiallyStable)
    {B : ControlSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace}
    (hP_bij : ∀ ω : ℝ, Function.Bijective (C.complexifyL2.comp
      ((S_plant.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp B.complexifyL2)))
    (ω : ℝ) (z : ℂ₂[PassiveCtrlSpace q])
    (heig : ((ω : ℂ) * Complex.I) • z - (obsG1 sched).complexifyL2 z = 0)
    (hobs : (observerB1 sched S_plant B C).adjoint.complexifyL2 z = 0) : z = 0 := by
  let B₁ := observerB1 sched S_plant B C
  have hre : -ω • z.ofLp.im = obsG1 sched z.ofLp.re := sub_eq_zero.mp
    (by simpa [ContinuousLinearMap.ofLp_complexifyL2_apply, Complexification.smul_re] using
      congrArg (·.ofLp.re) heig)
  have him : ω • z.ofLp.re = obsG1 sched z.ofLp.im := sub_eq_zero.mp
    (by simpa [ContinuousLinearMap.ofLp_complexifyL2_apply, Complexification.smul_im] using
      congrArg (·.ofLp.im) heig)
  have hobs_re (v : ControlSpace) : ⟪B₁ v, z.ofLp.re⟫_ℝ = 0 := by
    have h := congrArg (·.ofLp.re) hobs
    simp only [ContinuousLinearMap.ofLp_complexifyL2_apply] at h
    rw [ContinuousLinearMap.complexify_apply_re, ofLp_zero, Complexification.zero_re] at h
    rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]
  have hobs_im (v : ControlSpace) : ⟪B₁ v, z.ofLp.im⟫_ℝ = 0 := by
    have h := congrArg (·.ofLp.im) hobs
    simp only [ContinuousLinearMap.ofLp_complexifyL2_apply] at h
    rw [ContinuousLinearMap.complexify_apply_im, ofLp_zero, Complexification.zero_im] at h
    rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]
  by_cases hω0 : ω = 0
  · subst hω0
    have hsnd (k : Fin q) := obsG1_eig_offResonance hre him k
      (by simpa using pow_ne_zero 2 (sched.freq_ne_zero k))
    have hre_snd : z.ofLp.re.snd = 0 := ofLp_injective 2 (funext fun k ↦ (hsnd k).1)
    have him_snd : z.ofLp.im.snd = 0 := ofLp_injective 2 (funext fun k ↦ (hsnd k).2)
    let w₀ : ℂ₂[ControlSpace] := toLp 2 ⟨z.ofLp.re.fst, z.ofLp.im.fst⟩
    have hw₀ : w₀ = 0 := zero_of_inner_transfer_ofReal_zero (hP_bij 0).2 w₀ fun v ↦ by
      have hres0 := complexifyL2_resolvent_ofReal_zero hS.zero_mem_resolventSet_generator
        (by simpa using imag_mem_resolventSet_complexifyL2_of_stable hS 0) (B v)
      have hP0 : C.complexifyL2 (S_plant.generator.complexifyL2.resolvent ((0 : ℝ) * Complex.I)
          (B.complexifyL2 (toLp 2 (Complexification.ofReal v)))) =
          toLp 2 (Complexification.ofReal (B₁ v).fst) := by
        simp only [Complex.ofReal_zero, zero_mul, ContinuousLinearMap.complexifyL2_toLp_ofReal]
        rw [hres0, ContinuousLinearMap.complexifyL2_toLp_ofReal, observerB1_apply, observerH_fst]
      rw [hP0]; refine Complex.ext ?_ ?_
      · have h1 := hobs_re v; rw [WithLp.prod_inner_apply] at h1
        change ⟪(B₁ v).fst, z.ofLp.re.fst⟫_ℝ + ⟪(B₁ v).snd, z.ofLp.re.snd⟫_ℝ = 0 at h1
        rw [hre_snd, inner_zero_right, add_zero] at h1
        simpa [WithLp.complexification_re_inner, w₀] using h1
      · have h2 := hobs_im v; rw [WithLp.prod_inner_apply] at h2
        change ⟪(B₁ v).fst, z.ofLp.im.fst⟫_ℝ + ⟪(B₁ v).snd, z.ofLp.im.snd⟫_ℝ = 0 at h2
        rw [him_snd, inner_zero_right, add_zero] at h2
        simpa [WithLp.complexification_im_inner, w₀] using h2
    exact ofLp_injective 2 (Complexification.ext
      (ofLp_injective 2 (Prod.ext (by simpa [w₀] using congrArg (·.ofLp.re) hw₀) hre_snd))
      (ofLp_injective 2 (Prod.ext (by simpa [w₀] using congrArg (·.ofLp.im) hw₀) him_snd)))
  · have hre_fst : z.ofLp.re.fst = 0 :=
      (smul_eq_zero.mp (by simpa using congrArg WithLp.fst him)).resolve_left hω0
    have him_fst : z.ofLp.im.fst = 0 := (smul_eq_zero.mp
      (neg_eq_zero.mp (by simpa [neg_smul] using congrArg WithLp.fst hre))).resolve_left hω0
    by_cases hex : ∃ j : Fin q, (sched.freq j) ^ 2 = ω ^ 2
    · obtain ⟨j, hj⟩ := hex
      have hoff (k : Fin q) (hk : k ≠ j) := obsG1_eig_offResonance hre him k fun hsq ↦
        hk (sched.freq_injective ((sq_eq_sq₀ (sched.freq_pos k).le (sched.freq_pos j).le).mp
          (hsq.trans hj.symm)))
      let ωj := sched.freq j
      let u_re := (z.ofLp.re.snd.ofLp j).fst; let v_re := (z.ofLp.re.snd.ofLp j).snd
      let u_im := (z.ofLp.im.snd.ofLp j).fst; let v_im := (z.ofLp.im.snd.ofLp j).snd
      have hv_re : ωj • v_re = -ω • u_im := by
        simpa [ωj, u_im, v_re] using
          (congrArg (fun p : PassiveCtrlSpace q ↦ (p.snd.ofLp j).fst) hre).symm
      have hv_im : ωj • v_im = ω • u_re := by
        simpa [ωj, u_re, v_im] using
          (congrArg (fun p : PassiveCtrlSpace q ↦ (p.snd.ofLp j).fst) him).symm
      have hsub_j (p : PassiveCtrlSpace q) (hp0 : p.fst = 0) (hp : ∀ k ≠ j, p.snd.ofLp k = 0)
          (hall : ∀ v, ⟪B₁ v, p⟫_ℝ = 0) (v : ControlSpace) :
          ⟪(B₁ v).snd.ofLp j, p.snd.ofLp j⟫_ℝ = 0 := by
        have h := hall v; rw [WithLp.prod_inner_apply] at h
        change ⟪(B₁ v).fst, p.fst⟫_ℝ + ⟪(B₁ v).snd, p.snd⟫_ℝ = 0 at h
        rwa [hp0, inner_zero_right, zero_add, PiLp.inner_apply, Finset.sum_eq_single j
          (fun k _ hk ↦ by simp [hp k hk]) (fun h ↦ absurd (Finset.mem_univ j) h)] at h
      let s := ω / ωj
      have hs_mul : s * ωj = ω := div_mul_cancel₀ ω (sched.freq_ne_zero j)
      have hv_re' : v_re = (-s) • u_im :=
        smul_right_injective ControlSpace (sched.freq_ne_zero j) (by
          change ωj • v_re = ωj • ((-s) • u_im)
          rw [hv_re, smul_smul, mul_neg, mul_comm ωj s, hs_mul])
      have hv_im' : v_im = s • u_re :=
        smul_right_injective ControlSpace (sched.freq_ne_zero j) (by
          change ωj • v_im = ωj • (s • u_re); rw [hv_im, smul_smul, mul_comm ωj s, hs_mul])
      let wj : ℂ₂[ControlSpace] := toLp 2 ⟨u_re, u_im⟩
      have hwj : wj = 0 := by
        refine zero_of_inner_transfer_ofReal_zero (hP_bij ω).2 wj fun v ↦ ?_
        let ξ := S_plant.generator.complexifyL2.resolvent ((ωj : ℂ) * Complex.I)
          (toLp 2 (Complexification.ofReal (B v)))
        have hP_v : C.complexifyL2 (S_plant.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
            (B.complexifyL2 (toLp 2 (Complexification.ofReal v)))) =
            toLp 2 ⟨C ξ.ofLp.re, s • C ξ.ofLp.im⟩ := by
          rw [ContinuousLinearMap.complexifyL2_toLp_ofReal]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj.symm with rfl | rfl
          · have hs1 : s = 1 := div_self (sched.freq_ne_zero j); rw [hs1, one_smul]
            refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
              simp [ContinuousLinearMap.ofLp_complexifyL2_apply, ξ, ωj]
          · have hs1 : s = -1 := by simp [s, ωj, neg_div, div_self (sched.freq_ne_zero j)]
            have hneg := complexifyL2_resolvent_neg_imag_ofReal
              (imag_mem_resolventSet_complexifyL2_of_stable hS ωj)
              (imag_mem_resolventSet_complexifyL2_of_stable hS (-ωj)) (B v)
            rw [hs1, neg_one_smul, Complex.ofReal_neg, neg_mul,
              show (-((ωj : ℂ) * Complex.I)) = (((-ωj : ℝ) : ℂ) * Complex.I) by simp, hneg]
            refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
              simp [ContinuousLinearMap.ofLp_complexifyL2_apply, ξ]
        have h1 := hsub_j z.ofLp.re hre_fst (fun k hk ↦ (hoff k hk).1) hobs_re v
        have h2 := hsub_j z.ofLp.im him_fst (fun k hk ↦ (hoff k hk).2) hobs_im v
        rw [show (B₁ v).snd.ofLp j = toLp 2 (C ξ.ofLp.re, -C ξ.ofLp.im) from by simp [B₁, ωj, ξ],
          WithLp.prod_inner_apply] at h1 h2
        change ⟪C ξ.ofLp.re, u_re⟫_ℝ + ⟪-C ξ.ofLp.im, v_re⟫_ℝ = 0 at h1
        change ⟪C ξ.ofLp.re, u_im⟫_ℝ + ⟪-C ξ.ofLp.im, v_im⟫_ℝ = 0 at h2
        rw [hv_re', inner_neg_left, real_inner_smul_right] at h1
        rw [hv_im', inner_neg_left, real_inner_smul_right] at h2
        rw [hP_v]; refine Complex.ext ?_ ?_
        · simpa [WithLp.complexification_re_inner, wj, real_inner_smul_left] using h1
        · simpa [WithLp.complexification_im_inner, wj, real_inner_smul_left, mul_comm s,
            sub_eq_add_neg] using h2
      have hu_re0 : u_re = 0 := by simpa [wj] using congrArg (·.ofLp.re) hwj
      have hu_im0 : u_im = 0 := by simpa [wj] using congrArg (·.ofLp.im) hwj
      have hv_re0 : v_re = 0 := by rw [hv_re', hu_im0, smul_zero]
      have hv_im0 : v_im = 0 := by rw [hv_im', hu_re0, smul_zero]
      exact ofLp_injective 2 (Complexification.ext
        (ofLp_injective 2 (Prod.ext hre_fst (ofLp_injective 2 (funext fun k ↦
          if hk : k = j then hk ▸ ofLp_injective 2 (Prod.ext hu_re0 hv_re0) else (hoff k hk).1))))
        (ofLp_injective 2 (Prod.ext him_fst (ofLp_injective 2 (funext fun k ↦
          if hk : k = j then hk ▸ ofLp_injective 2 (Prod.ext hu_im0 hv_im0) else (hoff k hk).2)))))
    · push Not at hex
      exact ofLp_injective 2 (Complexification.ext
        (ofLp_injective 2 (Prod.ext hre_fst (ofLp_injective 2 (funext fun k ↦
          (obsG1_eig_offResonance hre him k (hex k)).1))))
        (ofLp_injective 2 (Prod.ext him_fst (ofLp_injective 2 (funext fun k ↦
          (obsG1_eig_offResonance hre him k (hex k)).2)))))

/-- **Constructive stabilizing gain**: choosing `K₁ = -(observerB1 sched S_plant B C).adjoint`
makes `G₁ + B₁ K₁` generate a uniformly exponentially stable semigroup whenever `S_plant` is
uniformly exponentially stable and `P(iω)` is bijective along the imaginary axis. -/
theorem isUniformlyExponentiallyStable_obsG1_sub_observerB1_adjoint {q : ℕ}
    (sched : FrequencySchedule q) {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {S_plant : StronglyContinuousSemigroup X}
    (hS : S_plant.IsUniformlyExponentiallyStable) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace)
    (hP_bij : ∀ ω : ℝ, Function.Bijective (C.complexifyL2.comp
      ((S_plant.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp B.complexifyL2))) :
    (StronglyContinuousSemigroup.ofBounded
      (obsG1 sched + (observerB1 sched S_plant B C).comp
        (-(observerB1 sched S_plant B C).adjoint))).IsUniformlyExponentiallyStable := by
  let B₁ := observerB1 sched S_plant B C
  let M : PassiveCtrlSpace q →L[ℝ] PassiveCtrlSpace q := obsG1 sched + B₁.comp (-B₁.adjoint)
  have hM_inner (z : PassiveCtrlSpace q) : ⟪M z, z⟫_ℝ = -‖B₁.adjoint z‖ ^ 2 := by
    change ⟪obsG1 sched z + B₁ (-B₁.adjoint z), z⟫_ℝ = _
    rw [inner_add_left, obsG1_inner_self, zero_add, map_neg, inner_neg_left,
      ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hD : IsDissipative (StronglyContinuousSemigroup.ofBounded M).generator := by
    rw [isDissipative_iff_real_inner_nonpos]
    intro z; rw [ofBounded_generator_apply_eq M z, hM_inner]; nlinarith [sq_nonneg ‖B₁.adjoint z.1‖]
  have hker (ω : ℝ) (z : ℂ₂[PassiveCtrlSpace q])
      (hz : (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[PassiveCtrlSpace q] -
        M.complexifyL2) z = 0) : z = 0 := by
    have hre_in : (⟪((ω : ℂ) * Complex.I) • z - M.complexifyL2 z, z⟫_ℂ).re = 0 := by
      rw [show ((ω : ℂ) * Complex.I) • z - M.complexifyL2 z = 0 from hz, inner_zero_left,
        Complex.zero_re]
    rw [inner_sub_left, Complex.sub_re, re_inner_imag_smul_self, zero_sub,
      WithLp.complexification_re_inner, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
      hM_inner, hM_inner] at hre_in
    have hsq1 : 0 ≤ ‖B₁.adjoint z.ofLp.re‖ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ‖B₁.adjoint z.ofLp.im‖ ^ 2 := sq_nonneg _
    have hre0 : B₁.adjoint z.ofLp.re = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have him0 : B₁.adjoint z.ofLp.im = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hobs : B₁.adjoint.complexifyL2 z = 0 := ofLp_injective 2 (Complexification.ext
      (by simpa [ContinuousLinearMap.ofLp_complexifyL2_apply] using hre0)
      (by simpa [ContinuousLinearMap.ofLp_complexifyL2_apply] using him0))
    have hMC : M.complexifyL2 z = (obsG1 sched).complexifyL2 z := by
      refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
        simp [M, ContinuousLinearMap.ofLp_complexifyL2_apply, hre0, him0]
    exact observerB1_observable hS hP_bij ω z (by simpa [← hMC] using hz) hobs
  have hres_all (ω : ℝ) :
      ((ω : ℂ) * Complex.I) ∈
          (StronglyContinuousSemigroup.ofBounded M).generator.complexifyL2.resolventSet ∧
      (‖M.complexifyL2‖ + 1 ≤ |ω| →
        ‖(StronglyContinuousSemigroup.ofBounded M).generator.complexifyL2.resolvent
          ((ω : ℂ) * Complex.I)‖ ≤ 1) := by
    have hinj : Function.Injective
        (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[PassiveCtrlSpace q] -
          M.complexifyL2) :=
      fun z₁ z₂ hz ↦ sub_eq_zero.mp (hker ω (z₁ - z₂) (by rw [map_sub, hz, sub_self]))
    let R_ω := (clmEquivOfInjective _ hinj).symm.toContinuousLinearMap
    have hmem_dom (y : ℂ₂[PassiveCtrlSpace q]) :
        y ∈ (StronglyContinuousSemigroup.ofBounded M).generator.complexifyL2.domain := by
      rw [LinearPMap.mem_complexifyL2_domain, StronglyContinuousSemigroup.ofBounded_generator]
      exact ⟨trivial, trivial⟩
    have hIsRes : LinearPMap.IsResolventAt
        (StronglyContinuousSemigroup.ofBounded M).generator.complexifyL2
        ((ω : ℂ) * Complex.I) R_ω :=
      { mem_domain := fun y ↦ hmem_dom (R_ω y)
        smul_sub_apply := fun y ↦ by
          rw [ofBounded_generator_complexifyL2_apply]
          exact (clmEquivOfInjective _ hinj).apply_symm_apply y
        apply_smul_sub := fun w ↦ by
          rw [ofBounded_generator_complexifyL2_apply]
          exact (clmEquivOfInjective _ hinj).symm_apply_apply w.1 }
    refine ⟨hIsRes.mem_resolventSet, fun hω_big ↦ ?_⟩
    rw [LinearPMap.resolvent_eq_of_isResolventAt hIsRes]
    exact norm_clmEquivOfInjective_symm_le_one M.complexifyL2 le_rfl hω_big hinj
  exact isUniformlyExponentiallyStable_of_dissipative_and_highFreq _ hD
    (fun ω ↦ (hres_all ω).1) ⟨‖M.complexifyL2‖ + 1, 1, fun ω hω ↦ (hres_all ω).2 hω⟩

/-- **Existence of a stabilizing gain `K₁`**: under exponential stability of `S_plant` and
bijectivity of `P(iω)` for all `ω : ℝ`, there exists `K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace`
making `G₁ + B₁ K₁` Hurwitz. -/
theorem exists_hurwitz_gain_observerB1 {q : ℕ} (sched : FrequencySchedule q) {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {S_plant : StronglyContinuousSemigroup X} (hS : S_plant.IsUniformlyExponentiallyStable)
    (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace)
    (hP_bij : ∀ ω : ℝ, Function.Bijective (C.complexifyL2.comp
      ((S_plant.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp B.complexifyL2))) :
    ∃ K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace,
      (StronglyContinuousSemigroup.ofBounded
        (obsG1 sched + (observerB1 sched S_plant B C).comp K₁)).IsUniformlyExponentiallyStable :=
  ⟨-(observerB1 sched S_plant B C).adjoint,
    isUniformlyExponentiallyStable_obsG1_sub_observerB1_adjoint sched hS B C hP_bij⟩

/-! ### 3. Lower-Triangular Block Semigroup Exponential Stability -/

private lemma lowerTriangular_isUniformlyExponentiallyStable {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {S₁ : StronglyContinuousSemigroup E₁} (hS₁ : S₁.IsUniformlyExponentiallyStable)
    {S₂ : StronglyContinuousSemigroup E₂} (hS₂ : S₂.IsUniformlyExponentiallyStable)
    (L : E₁ →L[ℝ] E₂) :
    (perturbSemigroup (S₁.prodL2 S₂)
      (l2Pair (0 : WithLp 2 (E₁ × E₂) →L[ℝ] E₁) (L.comp (l2Fst E₁ E₂)))
      ).IsUniformlyExponentiallyStable := by
  obtain ⟨ε₁, hε₁, M₁, hb₁⟩ :=
    (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S₁).mp hS₁
  obtain ⟨ε₂, hε₂, M₂, hb₂⟩ :=
    (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S₂).mp hS₂
  let ε := min ε₁ ε₂; let M := max M₁ M₂; have hε : 0 < ε := lt_min hε₁ hε₂
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans hb₁.one_le (le_max_left M₁ M₂))
  have hb₁₂ : (S₁.prodL2 S₂).HasGrowthBound (-ε) M := by
    simpa [ε, M] using (hb₁.mono_omega (neg_le_neg (min_le_left ε₁ ε₂))).prodL2
      (hb₂.mono_omega (neg_le_neg (min_le_right ε₁ ε₂)))
  let r : ℝ := ε / (2 * M * (‖L‖ + 1)); have hr : 0 < r := by positivity
  let D : WithLp 2 (E₁ × E₂) ≃L[ℝ] WithLp 2 (E₁ × E₂) := ContinuousLinearEquiv.equivOfInverse
    (l2Pair (r • l2Fst E₁ E₂) (l2Snd E₁ E₂)) (l2Pair (r⁻¹ • l2Fst E₁ E₂) (l2Snd E₁ E₂))
    (fun p ↦ ofLp_injective 2 (Prod.ext (by simp [hr.ne']) rfl))
    (fun p ↦ ofLp_injective 2 (Prod.ext (by simp [hr.ne']) rfl))
  let Δ := l2Pair (0 : WithLp 2 (E₁ × E₂) →L[ℝ] E₁) (L.comp (l2Fst E₁ E₂))
  let Δ_r := l2Pair (0 : WithLp 2 (E₁ × E₂) →L[ℝ] E₁) ((r • L).comp (l2Fst E₁ E₂))
  let T := perturbSemigroup (S₁.prodL2 S₂) Δ
  have hΔ_r : ‖Δ_r‖ < ε / M := by
    have hnorm : ‖Δ_r‖ ≤ r * ‖L‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
      have hsq : ‖Δ_r p‖ ^ 2 = ‖r • L p.fst‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Δ_r]
      rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq, norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left ((L.le_opNorm p.fst).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le_l2 p) (norm_nonneg L))) hr.le).trans_eq (by ring)
    have hden : 0 < 2 * (‖L‖ + 1) := by positivity
    calc ‖Δ_r‖ ≤ r * ‖L‖ := hnorm
      _ = (ε / M) * (‖L‖ / (2 * (‖L‖ + 1))) := by dsimp [r]; field_simp [hM_pos.ne', hden.ne']
      _ < (ε / M) * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one hden).mpr (by linarith [norm_nonneg L])) (div_pos hε hM_pos)
      _ = ε / M := mul_one _
  obtain ⟨T_tilde, ⟨hT_tilde_gen, _, hT_tilde_stab⟩, _⟩ :=
    perturbed_semigroup_hasGrowthBound_and_stable (S₁.prodL2 S₂) hb₁₂ Δ_r hΔ_r
  have hgen_eq : (T.similar D.symm).generator = T_tilde.generator := by
    rw [hT_tilde_gen]; refine LinearPMap.ext ?_ ?_
    · ext y
      rw [(T.similar D.symm).generator_domain, StronglyContinuousSemigroup.mem_similar_domain_iff,
        D.symm_symm, ← T.generator_domain, perturbSemigroup_generator_domain_iff,
        (S₁.prodL2 S₂).generator_domain, StronglyContinuousSemigroup.mem_prodL2_domain_iff,
        LinearPMap.vadd_domain, (S₁.prodL2 S₂).generator_domain,
        StronglyContinuousSemigroup.mem_prodL2_domain_iff]
      change (r • y.fst ∈ S₁.domain ∧ y.snd ∈ S₂.domain) ↔ (y.fst ∈ S₁.domain ∧ y.snd ∈ S₂.domain)
      exact and_congr_left fun _ ↦ ⟨fun h ↦ by simpa [hr.ne'] using S₁.domain.smul_mem r⁻¹ h,
        fun h ↦ S₁.domain.smul_mem r h⟩
    · intro y hy₁ hy₂
      have hy_sim : y ∈ (T.similar D.symm).domain := by rwa [← (T.similar D.symm).generator_domain]
      have hDy_T : D y ∈ T.generator.domain := by
        rw [T.generator_domain]; exact (T.mem_similar_domain_iff D.symm y).mp hy_sim
      have hDy_prod : D y ∈ (S₁.prodL2 S₂).generator.domain :=
        (perturbSemigroup_generator_domain_iff (S₁.prodL2 S₂) Δ (D y)).mp hDy_T
      have hy_prod : y ∈ (S₁.prodL2 S₂).generator.domain := by rwa [LinearPMap.vadd_domain] at hy₂
      obtain ⟨hy₁', hy₂'⟩ := (StronglyContinuousSemigroup.mem_prodL2_domain_iff S₁ S₂ y).mp
        (by rwa [← (S₁.prodL2 S₂).generator_domain])
      obtain ⟨hDy₁, hDy₂⟩ := (StronglyContinuousSemigroup.mem_prodL2_domain_iff S₁ S₂ (D y)).mp
        (by rwa [← (S₁.prodL2 S₂).generator_domain])
      have hgen_sim := T.similar_generator_apply D.symm hy_sim
      change (T.similar D.symm).generator ⟨y, hy₁⟩ = _ at hgen_sim
      rw [hgen_sim, perturbSemigroup_generator_apply, LinearPMap.vadd_apply,
        StronglyContinuousSemigroup.prodL2_generator_apply,
        StronglyContinuousSemigroup.prodL2_generator_apply]
      have hS1_smul : S₁.generator ⟨(D y).fst, S₁.generator_domain.symm ▸ hDy₁⟩ =
          r • S₁.generator ⟨y.fst, S₁.generator_domain.symm ▸ hy₁'⟩ :=
        LinearPMap.map_smul S₁.generator r ⟨y.fst, _⟩
      have hD_symm_fst (p : WithLp 2 (E₁ × E₂)) : (D.symm p).fst = r⁻¹ • p.fst := rfl
      have hD_symm_snd (p : WithLp 2 (E₁ × E₂)) : (D.symm p).snd = p.snd := rfl
      apply ofLp_injective 2; ext
      · simp only [WithLp.ofLp_add, Prod.fst_add, Δ, Δ_r, l2Pair_apply, zero_apply]
        change (D.symm (toLp 2 (0 + S₁.generator ⟨(D y).fst, _⟩,
          L (D y).fst + S₂.generator ⟨(D y).snd, _⟩))).fst =
          0 + S₁.generator ⟨y.fst, S₁.generator_domain.symm ▸ hy₁'⟩
        rw [hD_symm_fst, WithLp.toLp_fst, zero_add, hS1_smul, smul_smul,
          inv_mul_cancel₀ hr.ne', one_smul, zero_add]
      · simp only [WithLp.ofLp_add, Prod.snd_add, Δ, Δ_r, l2Pair_apply,
          ContinuousLinearMap.comp_apply, l2Fst_apply]
        change (D.symm (toLp 2 (0 + S₁.generator ⟨(D y).fst, _⟩,
          L (D y).fst + S₂.generator ⟨(D y).snd, _⟩))).snd =
          (r • L) y.fst + S₂.generator ⟨y.snd, S₂.generator_domain.symm ▸ hy₂'⟩
        rw [hD_symm_snd, WithLp.toLp_snd]; dsimp [D]; simp [L.map_smul]
  rw [← T.isUniformlyExponentiallyStable_similar D.symm,
    StronglyContinuousSemigroup.eq_of_generator_eq hgen_eq]
  exact hT_tilde_stab

/-! ### 4. Observer-Based Controller and Closed-Loop Exponential Stability -/

/-- Observer-based internal-model controller `(𝒢₁, 𝒢₂, K, 0)` on `ObserverStateSpace q X`, where
`𝒢₁ = [[G₁, 0], [B K₁, A + B K₂]]`, `𝒢₂ = [G₂; 0]`, `K = [K₁, K₂]` with `K₂ = K₁ H`, and
`κ = 0`. -/
def observerController {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace) :
    FeedbackController (ObserverStateSpace q X) where
  semigroup :=
    let K₂ := K₁.comp (observerH sched S_plant C)
    let Δ : ObserverStateSpace q X →L[ℝ] ObserverStateSpace q X :=
      l2Pair 0 ((B.comp K₁).comp (l2Fst (PassiveCtrlSpace q) X) +
        (B.comp K₂).comp (l2Snd (PassiveCtrlSpace q) X))
    perturbSemigroup ((StronglyContinuousSemigroup.ofBounded (obsG1 sched)).prodL2 S_plant) Δ
  inputOp := l2Pair (obsG2 q) 0
  gainOp := K₁.comp (l2Fst (PassiveCtrlSpace q) X) +
    (K₁.comp (observerH sched S_plant C)).comp (l2Snd (PassiveCtrlSpace q) X)
  feedthroughOp := 0

@[simp] theorem observerController_inputOp {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace) (e : ControlSpace) :
    (observerController sched S_plant B C K₁).inputOp e = toLp 2 (obsG2 q e, 0) := by rfl

@[simp] theorem observerController_gainOp {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace)
    (z : ObserverStateSpace q X) :
    (observerController sched S_plant B C K₁).gainOp z =
      K₁ z.fst + K₁ (observerH sched S_plant C z.snd) := by rfl

@[simp] theorem observerController_feedthroughOp {q : ℕ} (sched : FrequencySchedule q)
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace) :
    (observerController sched S_plant B C K₁).feedthroughOp = 0 := by rfl

@[simp] theorem mem_observerController_domain_iff {q : ℕ} (sched : FrequencySchedule q)
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace)
    (z : ObserverStateSpace q X) :
    z ∈ (observerController sched S_plant B C K₁).semigroup.domain ↔ z.snd ∈ S_plant.domain := by
  change z ∈ (perturbSemigroup ((StronglyContinuousSemigroup.ofBounded (obsG1 sched)).prodL2
    S_plant) _).domain ↔ _
  rw [← StronglyContinuousSemigroup.generator_domain, perturbSemigroup_generator_domain_iff,
    ((StronglyContinuousSemigroup.ofBounded (obsG1 sched)).prodL2 S_plant).generator_domain,
    StronglyContinuousSemigroup.mem_prodL2_domain_iff,
    StronglyContinuousSemigroup.ofBounded_domain_eq_top]
  simp

theorem mem_observerController_generator_domain_iff {q : ℕ} (sched : FrequencySchedule q)
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace)
    (z : ObserverStateSpace q X) :
    z ∈ (observerController sched S_plant B C K₁).semigroup.generator.domain ↔
      z.snd ∈ S_plant.generator.domain := by
  rw [StronglyContinuousSemigroup.generator_domain, S_plant.generator_domain]
  exact mem_observerController_domain_iff sched S_plant B C K₁ z

/-- Explicit action of the observer-based controller generator `𝒢₁`. -/
theorem observerController_generator_apply {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace)
    (z : (observerController sched S_plant B C K₁).semigroup.generator.domain) :
    (observerController sched S_plant B C K₁).semigroup.generator z =
      toLp 2 (obsG1 sched (z : ObserverStateSpace q X).fst,
        S_plant.generator ⟨(z : ObserverStateSpace q X).snd,
          (mem_observerController_generator_domain_iff sched S_plant B C K₁ z).mp z.2⟩ +
          B (K₁ (z : ObserverStateSpace q X).fst) +
          B (K₁ (observerH sched S_plant C (z : ObserverStateSpace q X).snd))) := by
  let S_prod := (StronglyContinuousSemigroup.ofBounded (obsG1 sched)).prodL2 S_plant
  let Δ : ObserverStateSpace q X →L[ℝ] ObserverStateSpace q X :=
    l2Pair 0 ((B.comp K₁).comp (l2Fst (PassiveCtrlSpace q) X) +
      (B.comp (K₁.comp (observerH sched S_plant C))).comp (l2Snd (PassiveCtrlSpace q) X))
  have hz_mem : (z : ObserverStateSpace q X) ∈ (perturbSemigroup S_prod Δ).generator.domain := z.2
  change (perturbSemigroup S_prod Δ).generator ⟨(z : ObserverStateSpace q X), hz_mem⟩ = _
  rw [perturbSemigroup_generator_apply, StronglyContinuousSemigroup.prodL2_generator_apply]
  have htop : (z : ObserverStateSpace q X).fst ∈
      (StronglyContinuousSemigroup.ofBounded (obsG1 sched)).generator.domain := by
    rw [StronglyContinuousSemigroup.ofBounded_generator]; trivial
  rw [show (StronglyContinuousSemigroup.ofBounded (obsG1 sched)).generator
      ⟨(z : ObserverStateSpace q X).fst, _⟩ = obsG1 sched (z : ObserverStateSpace q X).fst from
    ofBounded_generator_apply_eq (obsG1 sched) ⟨(z : ObserverStateSpace q X).fst, htop⟩]
  have hΔ : Δ (z : ObserverStateSpace q X) =
      toLp 2 (0, B (K₁ (z : ObserverStateSpace q X).fst) +
        B (K₁ (observerH sched S_plant C (z : ObserverStateSpace q X).snd))) := rfl
  rw [hΔ]; apply ofLp_injective 2; apply Prod.ext
  · simp only [WithLp.ofLp_add, Prod.fst_add, zero_add]
  · simp only [WithLp.ofLp_add, Prod.snd_add]; abel_nf

private lemma ext_triple_l2 {A B C : Type*} {p q : WithLp 2 (A × WithLp 2 (B × C))}
    (h1 : p.fst = q.fst) (h2 : p.snd.fst = q.snd.fst) (h3 : p.snd.snd = q.snd.snd) : p = q :=
  ofLp_injective 2 (Prod.ext h1 (ofLp_injective 2 (Prod.ext h2 h3)))

private def obsSimilarityCLM {q : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] PassiveCtrlSpace q) :
    ExtendedSpace X (ObserverStateSpace q X) ≃L[ℝ]
      ExtendedSpace X (ObserverStateSpace q X) :=
  ContinuousLinearEquiv.equivOfInverse
    (l2Pair (l2Fst X _ - (l2Snd (PassiveCtrlSpace q) X).comp (l2Snd X _))
      (l2Pair ((l2Fst (PassiveCtrlSpace q) X).comp (l2Snd X _) +
          H.comp ((l2Snd (PassiveCtrlSpace q) X).comp (l2Snd X _)))
        ((l2Snd (PassiveCtrlSpace q) X).comp (l2Snd X _))))
    (l2Pair (l2Fst X _ + (l2Snd (PassiveCtrlSpace q) X).comp (l2Snd X _))
      (l2Pair ((l2Fst (PassiveCtrlSpace q) X).comp (l2Snd X _) -
          H.comp ((l2Snd (PassiveCtrlSpace q) X).comp (l2Snd X _)))
        ((l2Snd (PassiveCtrlSpace q) X).comp (l2Snd X _))))
    (fun p ↦ ofLp_injective 2 (Prod.ext (by simp) (ofLp_injective 2 (Prod.ext (by simp) rfl))))
    (fun p ↦ ofLp_injective 2 (Prod.ext (by simp) (ofLp_injective 2 (Prod.ext (by simp) rfl))))

@[simp] private lemma obsSimilarityCLM_fst {q : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] PassiveCtrlSpace q)
    (p : ExtendedSpace X (ObserverStateSpace q X)) :
    (obsSimilarityCLM H p).fst = p.fst - p.snd.snd := rfl
@[simp] private lemma obsSimilarityCLM_snd_fst {q : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] PassiveCtrlSpace q)
    (p : ExtendedSpace X (ObserverStateSpace q X)) :
    (obsSimilarityCLM H p).snd.fst = p.snd.fst + H p.snd.snd := rfl
@[simp] private lemma obsSimilarityCLM_snd_snd {q : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] PassiveCtrlSpace q)
    (p : ExtendedSpace X (ObserverStateSpace q X)) :
    (obsSimilarityCLM H p).snd.snd = p.snd.snd := rfl
@[simp] private lemma obsSimilarityCLM_symm_fst {q : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] PassiveCtrlSpace q)
    (r : ExtendedSpace X (ObserverStateSpace q X)) :
    ((obsSimilarityCLM H).symm r).fst = r.fst + r.snd.snd := rfl
@[simp] private lemma obsSimilarityCLM_symm_snd_fst {q : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] PassiveCtrlSpace q)
    (r : ExtendedSpace X (ObserverStateSpace q X)) :
    ((obsSimilarityCLM H).symm r).snd.fst = r.snd.fst - H r.snd.snd := rfl
@[simp] private lemma obsSimilarityCLM_symm_snd_snd {q : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] PassiveCtrlSpace q)
    (r : ExtendedSpace X (ObserverStateSpace q X)) :
    ((obsSimilarityCLM H).symm r).snd.snd = r.snd.snd := rfl

private def obsTriLower23 {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace) :
    StronglyContinuousSemigroup (ObserverStateSpace q X) :=
  perturbSemigroup ((StronglyContinuousSemigroup.ofBounded
      (obsG1 sched + (observerB1 sched S_plant B C).comp K₁)).prodL2 S_plant)
    (l2Pair 0 ((B.comp K₁).comp (l2Fst (PassiveCtrlSpace q) X)))

private lemma mem_obsTriLower23_domain_iff {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace)
    (u : ObserverStateSpace q X) :
    u ∈ (obsTriLower23 sched S_plant B C K₁).domain ↔ u.snd ∈ S_plant.domain := by
  rw [← (obsTriLower23 sched S_plant B C K₁).generator_domain, obsTriLower23,
    perturbSemigroup_generator_domain_iff,
    ((StronglyContinuousSemigroup.ofBounded _).prodL2 S_plant).generator_domain,
    StronglyContinuousSemigroup.mem_prodL2_domain_iff,
    StronglyContinuousSemigroup.ofBounded_domain_eq_top]
  simp

private lemma obsTriLower23_generator_apply {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace)
    {u : ObserverStateSpace q X}
    (hu : u ∈ (obsTriLower23 sched S_plant B C K₁).generator.domain) :
    (obsTriLower23 sched S_plant B C K₁).generator ⟨u, hu⟩ = toLp 2
      ((obsG1 sched + (observerB1 sched S_plant B C).comp K₁) u.fst,
       B (K₁ u.fst) + S_plant.generator ⟨u.snd, by
         rw [S_plant.generator_domain, ← mem_obsTriLower23_domain_iff sched S_plant B C K₁,
           ← (obsTriLower23 sched S_plant B C K₁).generator_domain]
         exact hu⟩) := by
  let S₁ := StronglyContinuousSemigroup.ofBounded
    (obsG1 sched + (observerB1 sched S_plant B C).comp K₁)
  let Δ := l2Pair (0 : ObserverStateSpace q X →L[ℝ] PassiveCtrlSpace q)
    ((B.comp K₁).comp (l2Fst (PassiveCtrlSpace q) X))
  have hu' : u ∈ (perturbSemigroup (S₁.prodL2 S_plant) Δ).generator.domain := hu
  change (perturbSemigroup (S₁.prodL2 S_plant) Δ).generator ⟨u, hu'⟩ = _
  rw [perturbSemigroup_generator_apply, StronglyContinuousSemigroup.prodL2_generator_apply]
  have htop : u.fst ∈ S₁.generator.domain := by
    rw [StronglyContinuousSemigroup.ofBounded_generator]; trivial
  rw [show S₁.generator ⟨u.fst, _⟩ =
      (obsG1 sched + (observerB1 sched S_plant B C).comp K₁) u.fst from
    ofBounded_generator_apply_eq _ ⟨u.fst, htop⟩]
  apply ofLp_injective 2; apply Prod.ext <;> simp [Δ]

private def obsTriFull {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace) :
    StronglyContinuousSemigroup (ExtendedSpace X (ObserverStateSpace q X)) :=
  perturbSemigroup (S_plant.prodL2 (obsTriLower23 sched S_plant B C K₁))
    (l2Pair 0 ((l2Pair (obsG2 q) (0 : ControlSpace →L[ℝ] X)).comp
      (C.comp (l2Fst X (ObserverStateSpace q X)))))

private lemma mem_obsTriFull_domain_iff {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace)
    (r : ExtendedSpace X (ObserverStateSpace q X)) :
    r ∈ (obsTriFull sched S_plant B C K₁).generator.domain ↔
      r.fst ∈ S_plant.domain ∧ r.snd.snd ∈ S_plant.domain := by
  rw [obsTriFull, perturbSemigroup_generator_domain_iff,
    (S_plant.prodL2 (obsTriLower23 sched S_plant B C K₁)).generator_domain,
    StronglyContinuousSemigroup.mem_prodL2_domain_iff, mem_obsTriLower23_domain_iff]

private lemma obsTriFull_generator_apply {q : ℕ} (sched : FrequencySchedule q) {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace)
    {r : ExtendedSpace X (ObserverStateSpace q X)}
    (hr : r ∈ (obsTriFull sched S_plant B C K₁).generator.domain) :
    (obsTriFull sched S_plant B C K₁).generator ⟨r, hr⟩ = toLp 2
      (S_plant.generator ⟨r.fst, by
          rw [S_plant.generator_domain]
          exact ((mem_obsTriFull_domain_iff sched S_plant B C K₁ r).mp hr).1⟩,
       toLp 2 (obsG2 q (C r.fst) + (obsG1 sched + (observerB1 sched S_plant B C).comp K₁) r.snd.fst,
         B (K₁ r.snd.fst) + S_plant.generator ⟨r.snd.snd, by
           rw [S_plant.generator_domain]
           exact ((mem_obsTriFull_domain_iff sched S_plant B C K₁ r).mp hr).2⟩)) := by
  let S₂₃ := obsTriLower23 sched S_plant B C K₁
  let Δ := l2Pair (0 : ExtendedSpace X (ObserverStateSpace q X) →L[ℝ] X)
    ((l2Pair (obsG2 q) (0 : ControlSpace →L[ℝ] X)).comp
      (C.comp (l2Fst X (ObserverStateSpace q X))))
  have hr' : r ∈ (perturbSemigroup (S_plant.prodL2 S₂₃) Δ).generator.domain := hr
  change (perturbSemigroup (S_plant.prodL2 S₂₃) Δ).generator ⟨r, hr'⟩ = _
  rw [perturbSemigroup_generator_apply, StronglyContinuousSemigroup.prodL2_generator_apply,
    obsTriLower23_generator_apply]
  refine ext_triple_l2 (by simp [Δ]) (by simp [Δ]) (by simp [Δ])

private lemma withLp_add_fst {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (u v : WithLp 2 (A × B)) : (u + v).fst = u.fst + v.fst := rfl
private lemma withLp_add_snd {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (u v : WithLp 2 (A × B)) : (u + v).snd = u.snd + v.snd := rfl
private lemma withLp_pair_fst {A B : Type*} (a : A) (b : B) : (toLp 2 (a, b)).fst = a := rfl
private lemma withLp_pair_snd {A B : Type*} (a : A) (b : B) : (toLp 2 (a, b)).snd = b := rfl

private lemma observerClosedLoop_similar_generator_eq {q : ℕ} (sched : FrequencySchedule q)
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {S_plant : StronglyContinuousSemigroup X} (hS : S_plant.IsUniformlyExponentiallyStable)
    (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace)
    (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace) :
    ((closedLoopSemigroup S_plant B C (observerController sched S_plant B C K₁)).similar
        (obsSimilarityCLM (observerH sched S_plant C))).generator =
      (obsTriFull sched S_plant B C K₁).generator := by
  let H := observerH sched S_plant C
  let ctrl := observerController sched S_plant B C K₁
  let S_e := closedLoopSemigroup S_plant B C ctrl
  let Θ := obsSimilarityCLM H
  have hΘ_fst (w : ExtendedSpace X (ObserverStateSpace q X)) :
      (Θ w).fst = w.fst - w.snd.snd := rfl
  have hΘ_snd_fst (w : ExtendedSpace X (ObserverStateSpace q X)) :
      (Θ w).snd.fst = w.snd.fst + H w.snd.snd := rfl
  have hΘ_snd_snd (w : ExtendedSpace X (ObserverStateSpace q X)) :
      (Θ w).snd.snd = w.snd.snd := rfl
  have hΘ_symm_fst (w : ExtendedSpace X (ObserverStateSpace q X)) :
      (Θ.symm w).fst = w.fst + w.snd.snd := rfl
  have hΘ_symm_snd_fst (w : ExtendedSpace X (ObserverStateSpace q X)) :
      (Θ.symm w).snd.fst = w.snd.fst - H w.snd.snd := rfl
  have hΘ_symm_snd_snd (w : ExtendedSpace X (ObserverStateSpace q X)) :
      (Θ.symm w).snd.snd = w.snd.snd := rfl
  have hctrl_feed : ctrl.feedthroughOp = 0 := rfl
  have hctrl_gain (z : ObserverStateSpace q X) : ctrl.gainOp z = K₁ z.fst + K₁ (H z.snd) := rfl
  have hctrl_in (e : ControlSpace) : ctrl.inputOp e = toLp 2 (obsG2 q e, 0) := rfl
  refine LinearPMap.ext ?_ ?_
  · ext r
    rw [(S_e.similar Θ).generator_domain, StronglyContinuousSemigroup.mem_similar_domain_iff,
      ← S_e.generator_domain, closedLoopSemigroup_generator, mem_closedLoopGenerator_domain_iff,
      mem_observerController_generator_domain_iff, mem_obsTriFull_domain_iff,
      hΘ_symm_fst, hΘ_symm_snd_snd, S_plant.generator_domain]
    refine ⟨fun ⟨hadd, hz₂⟩ ↦ ⟨?_, hz₂⟩, fun ⟨he, hz₂⟩ ↦ ⟨S_plant.domain.add_mem he hz₂, hz₂⟩⟩
    have hsub := S_plant.domain.sub_mem hadd hz₂; rwa [add_sub_cancel_right] at hsub
  · intro r hr₁ hr₂
    have hr_sim : r ∈ (S_e.similar Θ).domain := by
      rw [← (S_e.similar Θ).generator_domain]; exact hr₁
    have hp_Se : Θ.symm r ∈ S_e.generator.domain := by
      rw [S_e.generator_domain]; exact (S_e.mem_similar_domain_iff Θ r).mp hr_sim
    have hp_clg : Θ.symm r ∈ (closedLoopGenerator S_plant B C ctrl).domain := by
      rwa [← closedLoopSemigroup_generator S_plant B C ctrl]
    obtain ⟨he, hz₂⟩ := (mem_obsTriFull_domain_iff sched S_plant B C K₁ r).mp hr₂
    have hgen_sim := S_e.similar_generator_apply Θ hr_sim
    change (S_e.similar Θ).generator ⟨r, hr₁⟩ = _ at hgen_sim
    rw [hgen_sim, linearPMap_eq_apply (closedLoopSemigroup_generator S_plant B C ctrl) hp_Se hp_clg,
      closedLoopGenerator_apply, observerController_generator_apply,
      obsTriFull_generator_apply sched S_plant B C K₁ hr₂]
    have hA_add : S_plant.generator ⟨(Θ.symm r).fst,
        ((mem_closedLoopGenerator_domain_iff S_plant B C ctrl (Θ.symm r)).mp hp_clg).1⟩ =
        S_plant.generator ⟨r.fst, S_plant.generator_domain.symm ▸ he⟩ +
        S_plant.generator ⟨r.snd.snd, S_plant.generator_domain.symm ▸ hz₂⟩ := by
      rw [← LinearPMap.map_add]; congr 1
    have hA_z2 : S_plant.generator ⟨(Θ.symm r).snd.snd,
        (mem_observerController_generator_domain_iff sched S_plant B C K₁ _).mp
          ((mem_closedLoopGenerator_domain_iff S_plant B C ctrl (Θ.symm r)).mp hp_clg).2⟩ =
        S_plant.generator ⟨r.snd.snd, S_plant.generator_domain.symm ▸ hz₂⟩ := by congr 1
    have hK_eq : K₁ (Θ.symm r).snd.fst + K₁ (H (Θ.symm r).snd.snd) = K₁ r.snd.fst := by
      rw [hΘ_symm_snd_fst, hΘ_symm_snd_snd, map_sub, sub_add_cancel]
    have hG1_sub : obsG1 sched (Θ.symm r).snd.fst =
        obsG1 sched r.snd.fst - (H (S_plant.generator ⟨r.snd.snd,
          S_plant.generator_domain.symm ▸ hz₂⟩) + obsG2 q (C r.snd.snd)) := by
      rw [hΘ_symm_snd_fst, map_sub, observerH_sylvester sched hS C
        ⟨r.snd.snd, S_plant.generator_domain.symm ▸ hz₂⟩]
    dsimp only
    rw [hA_add, hA_z2]
    refine ext_triple_l2 ?_ ?_ ?_
    · rw [hΘ_fst]
      simp only [withLp_pair_fst, withLp_pair_snd, withLp_add_snd, hctrl_feed, hctrl_gain,
        hctrl_in, zero_apply, map_zero, sub_zero, add_zero, map_add]
      abel
    · have hBK : B (K₁ (Θ.symm r).snd.fst) + B (K₁ (H (Θ.symm r).snd.snd)) =
          B (K₁ r.snd.fst) := by
        rw [← map_add B, hK_eq]
      rw [hΘ_snd_fst]
      simp only [withLp_pair_fst, withLp_pair_snd, withLp_add_fst, withLp_add_snd, hctrl_in,
        add_zero, hG1_sub, hΘ_symm_fst, add_apply, ContinuousLinearMap.comp_apply,
        observerB1_apply]
      rw [add_assoc (S_plant.generator _), hBK, map_add H, map_add C, map_add (obsG2 q)]
      abel
    · have hBK : B (K₁ (Θ.symm r).snd.fst) + B (K₁ (H (Θ.symm r).snd.snd)) =
          B (K₁ r.snd.fst) := by
        rw [← map_add B, hK_eq]
      rw [hΘ_snd_snd]
      simp only [withLp_pair_snd, withLp_add_snd, hctrl_in, add_zero]
      rw [add_assoc (S_plant.generator _), hBK]
      abel

/-- **Closed-loop exponential stability for arbitrary Hurwitz `K₁`**: if `S_plant` and
`ofBounded (G₁ + B₁ K₁)` are uniformly exponentially stable, then the closed-loop semigroup
under `observerController sched S_plant B C K₁` is uniformly exponentially stable via the
similarity conjugation `(x, (z₁, z₂)) ↦ (x - z₂, (z₁ + H z₂, z₂))`. -/
theorem observerController_closedLoop_exponentiallyStable {q : ℕ} (sched : FrequencySchedule q)
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {S_plant : StronglyContinuousSemigroup X} (hS : S_plant.IsUniformlyExponentiallyStable)
    (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace)
    {K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace}
    (hK₁ : (StronglyContinuousSemigroup.ofBounded
      (obsG1 sched + (observerB1 sched S_plant B C).comp K₁)).IsUniformlyExponentiallyStable) :
    (closedLoopSemigroup S_plant B C
      (observerController sched S_plant B C K₁)).IsUniformlyExponentiallyStable := by
  have hS23_stab : (obsTriLower23 sched S_plant B C K₁).IsUniformlyExponentiallyStable :=
    lowerTriangular_isUniformlyExponentiallyStable hK₁ hS (B.comp K₁)
  have hStri_stab : (obsTriFull sched S_plant B C K₁).IsUniformlyExponentiallyStable :=
    lowerTriangular_isUniformlyExponentiallyStable hS hS23_stab
      ((l2Pair (obsG2 q) (0 : ControlSpace →L[ℝ] X)).comp C)
  rw [← (closedLoopSemigroup S_plant B C (observerController sched S_plant B C K₁)
      ).isUniformlyExponentiallyStable_similar (obsSimilarityCLM (observerH sched S_plant C)),
    StronglyContinuousSemigroup.eq_of_generator_eq
      (observerClosedLoop_similar_generator_eq sched hS B C K₁)]
  exact hStri_stab

/-- **Closed-loop exponential stability for explicit adjoint gain `K₁ = -B₁^*`**: for a uniformly
exponentially stable plant `S_plant` with bijective imaginary-axis transfer operator `P(iω)`, the
observer-based controller with `K₁ = -(observerB1 sched S_plant B C).adjoint` yields a uniformly
exponentially stable closed-loop semigroup. -/
theorem observerController_closedLoop_exponentiallyStable_adjoint {q : ℕ}
    (sched : FrequencySchedule q) {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {S_plant : StronglyContinuousSemigroup X}
    (hS : S_plant.IsUniformlyExponentiallyStable) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace)
    (hP_bij : ∀ ω : ℝ, Function.Bijective (C.complexifyL2.comp
      ((S_plant.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp B.complexifyL2))) :
    (closedLoopSemigroup S_plant B C
      (observerController sched S_plant B C
        (-(observerB1 sched S_plant B C).adjoint))).IsUniformlyExponentiallyStable :=
  observerController_closedLoop_exponentiallyStable sched hS B C
    (isUniformlyExponentiallyStable_obsG1_sub_observerB1_adjoint sched hS B C hP_bij)

end Papers.arxiv_2204_03292
end
