module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07474.EllipticLosses
public import Papers.arxiv_2206_07474.ReQUNetwork
public import Papers.arxiv_2206_07474.UnitCubeDomain

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rademacher Complexity of Two-Layer Neural Networks, Mixed Residual Losses, and Quadrature Error

Local Ledoux–Talagrand contraction, symmetric scalar scaling, population Rademacher bounds for
two-layer networks and their derivatives/divergences/normal traces, mixed residual loss class
bounds, and combined interior + boundary quadrature error bridges on $(0, 1)^d$.

## Main declarations

- Contraction & scaling: `clampReal`, `popRademacher_comp_local_lipschitz_le`, `symmScaleClass`,
  `IsSeparableMeasurableClass.symmScale`, `empiricalRademacher_symmScale_le`,
  `popRademacher_symmScale_le`.
- Network bounds (`lem::RC_NN`): `popRademacher_scalarNetClass_le`,
  `popRademacher_partial_scalarNetClass_le`, `popRademacher_classicalDiv_vecNetClass_le`,
  `popRademacher_inner_vecNetClass_le`, `popRademacher_inner_vecNetClass_le_bound`.
- Loss classes (`eq::loss_function_class`, `lem::rc_of_neumann`): `neumannIntLossClass`,
  `neumannBdryLossClass`, `dirichletIntLossClass`, `dirichletBdryLossClass`, `rcLossConst`,
  `rcLossConst_requ_le_poly`, `popRademacher_neumann_loss_ae_le`, `popRademacher_neumann_loss_le`,
  `popRademacher_dirichlet_loss_ae_le`, `popRademacher_dirichlet_loss_le`,
  `lem_rc_of_neumann_ae`, `lem_rc_of_neumann`, `lem_rc_of_dirichlet_ae`, `lem_rc_of_dirichlet`.

## Source correspondence

Corresponds to `Error_MRM_SINUMv0.tex` (`arXiv:2206.07474v1`,
lines 644–843): `\label{lem::RC_NN}`, and `\label{lemma:quadrature_error}`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped Papers.arxiv_2206_07474

namespace Papers.arxiv_2206_07474

open Bornology Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.PDE
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev μInt := unitCubeInteriorProbMeasure
private abbrev μBdry := unitCubeBoundaryProbMeasure

/-! ### Section 1: Local Contraction and Symmetric-Scaling Helpers -/
section LocalContractionAndScaling
private lemma ae_all_mem_of_compl_null' {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {P : Measure α} [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P), ∀ i : κ, x i ∈ S := ae_all_iff.mpr fun i ↦ by
  rw [ae_iff]; change (Measure.pi fun _ : κ ↦ P) ((fun x : κ → α ↦ x i) ⁻¹' Sᶜ) = 0
  rwa [← Measure.map_apply (measurable_pi_apply i) hS.compl,
    (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq]
private lemma finset_sum_mem_setSum {ι α : Type*} (s : Finset ι) (g : ι → α → ℝ)
    (A : ι → Set (α → ℝ)) (hg : ∀ i ∈ s, g i ∈ A i) :
    (fun a ↦ ∑ i ∈ s, g i a) ∈ ∑ i ∈ s, A i := by
  let _ := Classical.decEq ι; induction s using Finset.induction with
  | empty => simp [← Set.singleton_zero]; rfl
  | insert i₀ s' hi₀ ih =>
    rw [Finset.sum_insert hi₀, show (fun a ↦ ∑ i ∈ insert i₀ s', g i a) =
      g i₀ + fun a ↦ ∑ i ∈ s', g i a from funext fun _ ↦ Finset.sum_insert hi₀]
    exact Set.add_mem_add (hg i₀ (Finset.mem_insert_self i₀ s'))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Symmetric interval clamping $\mathrm{clamp}_R(z) := \max(-R, \min(R, z))$. -/
def clampReal (R z : ℝ) : ℝ := max (-R) (min R z)
theorem clampReal_def (R z : ℝ) : clampReal R z = max (-R) (min R z) := by rfl
@[simp] theorem clampReal_zero {R : ℝ} (hR : 0 ≤ R) : clampReal R 0 = 0 := by
  rw [clampReal_def, min_eq_right hR, max_eq_right (neg_nonpos.mpr hR)]
theorem clampReal_eq_self {R z : ℝ} (hz : |z| ≤ R) : clampReal R z = z :=
  let ⟨h1, h2⟩ := abs_le.mp hz; by rw [clampReal_def, min_eq_right h2, max_eq_right h1]
theorem abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (z : ℝ) : |clampReal R z| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩
theorem abs_clampReal_sub_le (R u v : ℝ) : |clampReal R u - clampReal R v| ≤ |u - v| := by
  have h1 := abs_max_sub_max_le_max (-R) (min R u) (-R) (min R v)
  have h2 := abs_min_sub_min_le_max R u R v; rw [sub_self, abs_zero] at h1 h2
  exact (h1.trans_eq (max_eq_right (abs_nonneg _))).trans
    (h2.trans_eq (max_eq_right (abs_nonneg _)))
theorem continuous_clampReal (R : ℝ) : Continuous (clampReal R) := by
  rw [show clampReal R = fun z ↦ max (-R) (min R z) from funext (clampReal_def R)]; fun_prop

/-- Local Ledoux–Talagrand contraction: $R_n(\sigma(\mathcal{F})) \le 2 l R_n(\mathcal{F})$ when
$\sigma(0) = 0$ and $\sigma$ is $l$-Lipschitz on $[-R, R]$ bounding $\mathcal{F}$ on $S$. -/
theorem popRademacher_comp_local_lipschitz_le {α : Type*} [MeasurableSpace α] (n : ℕ)
    {P : Measure α} [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) {R : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ R) {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ_lip : ∀ u v : ℝ, |u| ≤ R → |v| ≤ R → |σ u - σ v| ≤ l * |u - v|) (hσ0 : σ 0 = 0) :
    popRademacher n P (classComp σ ℱ) ≤ 2 * l * popRademacher n P ℱ := by
  let σR : ℝ → ℝ := fun z ↦ σ (clampReal R z)
  have heq : popRademacher n P (classComp σ ℱ) = popRademacher n P (classComp σR ℱ) := by
    simp_rw [popRademacher_eq, absPopulationRademacherComplexity_def]; refine integral_congr_ae ?_
    filter_upwards [ae_all_mem_of_compl_null' (κ := Fin n) hS hPS] with x hx
    let _ := Classical.decEq (Fin n); simp only [absEmpiricalRademacherComplexity_def]
    refine Finset.expect_congr rfl fun ε _ ↦ congrArg sSup ?_
    rw [classComp_def, classComp_def, ← image_comp, ← image_comp]
    exact image_congr fun f hf ↦ by
      dsimp only [Function.comp_apply, σR]; congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by rw [clampReal_eq_self (hbdd f hf _ (hx i))]
  exact heq ▸ popRademacher_comp_lipschitz_le n hS hPS hℱ hR hbdd hl (fun u v ↦ (hσ_lip _ _
    (abs_clampReal_le hR u) (abs_clampReal_le hR v)).trans (mul_le_mul_of_nonneg_left
    (abs_clampReal_sub_le R u v) hl)) (by simp [σR, clampReal_zero hR, hσ0])

/-- Symmetric bounded scaling class $\{a \mapsto t f(a) \mid f \in \mathcal{F},\,|t| \le M\}$. -/
def symmScaleClass {α : Type*} (M : ℝ) (ℱ : Set (α → ℝ)) : Set (α → ℝ) :=
  {h | ∃ t : ℝ, ∃ f ∈ ℱ, |t| ≤ M ∧ h = fun a ↦ t * f a}
theorem symmScaleClass_def {α : Type*} (M : ℝ) (ℱ : Set (α → ℝ)) :
    symmScaleClass M ℱ = {h | ∃ t : ℝ, ∃ f ∈ ℱ, |t| ≤ M ∧ h = fun a ↦ t * f a} := by rfl
@[simp] theorem mem_symmScaleClass_iff {α : Type*} {M : ℝ} {ℱ : Set (α → ℝ)} {h : α → ℝ} :
    h ∈ symmScaleClass M ℱ ↔ ∃ t : ℝ, ∃ f ∈ ℱ, |t| ≤ M ∧ h = fun a ↦ t * f a := Iff.rfl
@[simp] theorem symmScaleClass_empty {α : Type*} (M : ℝ) :
    symmScaleClass M (∅ : Set (α → ℝ)) = ∅ := by ext; simp
theorem symmScaleClass_mono {α : Type*} {M₁ M₂ : ℝ} {ℱ₁ ℱ₂ : Set (α → ℝ)} (hM : M₁ ≤ M₂)
    (hℱ : ℱ₁ ⊆ ℱ₂) : symmScaleClass M₁ ℱ₁ ⊆ symmScaleClass M₂ ℱ₂ :=
  fun _ ⟨t, f, hf, ht, h⟩ ↦ ⟨t, f, hℱ hf, ht.trans hM, h⟩

/-- Symmetric bounded scaling preserves `IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.symmScale {α : Type*} [MeasurableSpace α] {S : Set α}
    (M : ℝ) {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) :
    IsSeparableMeasurableClass S (symmScaleClass M ℱ) := by
  rcases lt_or_ge M 0 with hM | _
  · rw [show symmScaleClass M ℱ = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨t, _, _, ht, _⟩ ↦
      (abs_nonneg t).not_gt (ht.trans_lt hM)]
    exact IsSeparableMeasurableClass.empty
  rcases (isSeparableMeasurableClass_def S ℱ).mp hℱ with ⟨hmeas, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (-M) M)
  rw [isSeparableMeasurableClass_def]
  refine ⟨fun _ ⟨t, f, hf, _, h⟩ ↦ h ▸ (hmeas f hf).const_mul t,
    (fun p : ℝ × (α → ℝ) ↦ fun a ↦ p.1 * p.2 a) '' ((Subtype.val '' D) ×ˢ ℱ₀),
    by rintro _ ⟨⟨_, f⟩, ⟨⟨q, _, rfl⟩, hf⟩, rfl⟩; exact ⟨q.1, f, hℱ₀_sub hf, abs_le.mpr q.2, rfl⟩,
    ((hD_cnt.image Subtype.val).prod hℱ₀_cnt).image _, fun _ ⟨t, f, hf, ht, h⟩ ↦ ?_⟩
  subst h; obtain ⟨w, hwD, hw_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨t, abs_le.mp ht⟩)
  obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf
  exact ⟨fun k a ↦ (w k).1 * u k a, fun k ↦ ⟨((w k).1, u k), ⟨⟨w k, hwD k, rfl⟩, hu₀ k⟩, rfl⟩,
    fun a ha ↦ ((continuous_subtype_val.tendsto _).comp hw_lim).mul (hu a ha)⟩

/-- Empirical Rademacher bound $\hat{R}_n(\mathrm{symmScaleClass}\,M\,\mathcal{F})(x) \le
M \hat{R}_n(\mathcal{F})(x)$ when $0 \le M$. -/
theorem empiricalRademacher_symmScale_le {α : Type*} (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ℱ : Set (α → ℝ)} (x : Fin n → α) (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C) :
    empiricalRademacher n (symmScaleClass M ℱ) x ≤ M * empiricalRademacher n ℱ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_eval (ε : Fin n → ℤˣ) : BddAbove ((fun f : α → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ) :=
    ⟨max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ by
      dsimp only; rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
      have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn; rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ max C 0) fun i _ ↦ by
          rcases Int.units_eq_one_or (ε i) with h | h <;>
            simp [h, (hC f hf i).trans (le_max_left C 0)]).trans_eq (by simp)))
        (inv_nonneg.mpr hp.le)).trans_eq (inv_mul_cancel_left₀ hp.ne' _)⟩
  let _ := Classical.decEq (Fin n)
  have hne : (symmScaleClass M ℱ).Nonempty :=
    ⟨fun _ ↦ 0, 0, f₀, hf₀, by simpa using hM, funext fun _ ↦ by simp⟩
  change absEmpiricalRademacherComplexity (symmScaleClass M ℱ) x ≤
    M * absEmpiricalRademacherComplexity ℱ x
  rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def,
    Finset.mul_expect]
  refine Finset.expect_le_expect fun ε _ ↦ csSup_le (hne.image _) ?_
  simp only [Fintype.card_fin]; rintro _ ⟨_, ⟨t, f, hf, ht, rfl⟩, rfl⟩; dsimp only
  rw [show (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (t * f (x i)) =
      t * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)) by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, abs_mul]
  exact mul_le_mul ht (le_csSup (hbdd_eval ε) ⟨f, hf, rfl⟩) (abs_nonneg _) hM

/-- Population Rademacher bound $R_n(\mathrm{symmScaleClass}\,M\,\mathcal{F}) \le
M R_n(\mathcal{F})$ on a full-measure domain $S$. -/
theorem popRademacher_symmScale_le {α : Type*} [MeasurableSpace α] (n : ℕ) {P : Measure α}
    [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {M : ℝ} (hM : 0 ≤ M) {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ)
    {R : ℝ} (hR : 0 ≤ R) (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ R) :
    popRademacher n P (symmScaleClass M ℱ) ≤ M * popRademacher n P ℱ := by
  simp_rw [popRademacher_eq, absPopulationRademacherComplexity_def]; rw [← integral_const_mul]
  exact integral_mono_ae (integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
      hS hPS (hℱ.symmScale M) (mul_nonneg hM hR) fun _ ⟨t, f, hf, ht, h⟩ a ha ↦
        h ▸ (abs_mul t (f a)).trans_le (mul_le_mul ht (hbdd f hf a ha) (abs_nonneg _) hM))
    ((integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
      hS hPS hℱ hR hbdd).const_mul M)
    ((ae_all_mem_of_compl_null' (κ := Fin n) hS hPS).mono fun x hx ↦
      empiricalRademacher_symmScale_le n hM x ⟨R, fun f hf i ↦ hbdd f hf (x i) (hx i)⟩)
end LocalContractionAndScaling

/-! ### Section 2: Two-Layer Network and Derivative Rademacher Bounds (`lem::RC_NN`) -/
section NetworkRademacherBounds
private lemma admissible_bounds {d : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) : 0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧
      (∀ z, |z| ≤ √(d : ℝ) + 1 → |σ z| ≤ l₀) ∧ (∀ z, |z| ≤ √(d : ℝ) + 1 → |deriv σ z| ≤ l₁) ∧
      (∀ z₁ z₂, |deriv σ z₁ - deriv σ z₂| ≤ l₂ * |z₁ - z₂|) :=
  (isAdmissibleActivation_iff.mp hσ).2.2.2
private lemma bdd_finsetSum_set {ι α : Type*} (s : Finset ι) {S : Set α} (A : ι → Set (α → ℝ))
    {C : ℝ} (hA : ∀ i ∈ s, ∀ h ∈ A i, ∀ a ∈ S, |h a| ≤ C) :
    ∀ h ∈ ∑ i ∈ s, A i, ∀ a ∈ S, |h a| ≤ (s.card : ℝ) * C := by
  let _ := Classical.decEq ι; induction s using Finset.induction with
  | empty => simp [← Set.singleton_zero]
  | insert i₀ s' hi₀ ih =>
    rw [Finset.sum_insert hi₀, Finset.card_insert_of_notMem hi₀]
    rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ a ha
    exact (abs_add_le _ _).trans ((add_le_add (hA i₀ (Finset.mem_insert_self i₀ s') f₁ hf₁ a ha)
      (ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)) f₂ hf₂ a ha)).trans_eq
      (by push_cast; ring))
private lemma bdd_smul_set {α : Type*} {S : Set α} (c : ℝ) {ℱ : Set (α → ℝ)} {C : ℝ}
    (hℱ : ∀ h ∈ ℱ, ∀ a ∈ S, |h a| ≤ C) : ∀ h ∈ c • ℱ, ∀ a ∈ S, |h a| ≤ |c| * C :=
  fun _ ⟨h, hh, e⟩ a ha ↦
    e ▸ (abs_mul c _).trans_le (mul_le_mul_of_nonneg_left (hℱ h hh a ha) (abs_nonneg _))
private lemma bdd_classSq {α : Type*} {S : Set α} {ℱ : Set (α → ℝ)} {C : ℝ}
    (hℱ : ∀ h ∈ ℱ, ∀ a ∈ S, |h a| ≤ C) : ∀ h ∈ classSq ℱ, ∀ a ∈ S, |h a| ≤ C ^ 2 :=
  fun _ hh a ha ↦ let ⟨f, hf, e⟩ := mem_classSq_iff.mp hh
    e ▸ (abs_sq _).trans_le ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      (hℱ f hf a ha) 2))
private lemma bdd_linearTransBallClass {d : ℕ} {S : Set (RVec d)}
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) :
    ∀ g ∈ linearTransBallClass d, ∀ x ∈ S, |g x| ≤ √(d : ℝ) + 1 := fun _ hg x hx ↦
  let ⟨_, _, hω, hb, e⟩ := mem_linearTransBallClass_iff.mp hg
  e ▸ abs_inner_add_le_sqrt_dim_add_one (hS_box x hx) hω hb
private lemma bdd_symmScale_classComp {d : ℕ} {S : Set (RVec d)}
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) {M C : ℝ} (hM : 0 ≤ M) {τ : ℝ → ℝ}
    (hτ : ∀ z, |z| ≤ √(d : ℝ) + 1 → |τ z| ≤ C) :
    ∀ h ∈ symmScaleClass M (classComp τ (linearTransBallClass d)), ∀ x ∈ S, |h x| ≤ M * C := by
  rintro _ h0 x hx; obtain ⟨t, _, h1, ht, rfl⟩ := mem_symmScaleClass_iff.mp h0
  obtain ⟨g, hg, rfl⟩ := mem_classComp_iff.mp h1
  exact (abs_mul _ _).trans_le (mul_le_mul ht
    (hτ (g x) (bdd_linearTransBallClass hS_box g hg x hx)) (abs_nonneg _) hM)
private lemma bdd_inv_mul_rep_sum {α : Type*} (m : ℕ) (hm : 0 < m) {S : Set α} {ℋ : Set (α → ℝ)}
    {C : ℝ} (hbdd : ∀ h ∈ ℋ, ∀ a ∈ S, |h a| ≤ C) :
    ∀ h ∈ (m : ℝ)⁻¹ • ∑ _i : Fin m, ℋ, ∀ a ∈ S, |h a| ≤ C := fun h hh a ha ↦ by
  have hbd := bdd_smul_set (m : ℝ)⁻¹
    (bdd_finsetSum_set Finset.univ (fun _ : Fin m ↦ ℋ) fun _ _ ↦ hbdd) h hh a ha
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m) : (0 : ℝ) ≤ (m : ℝ)⁻¹),
    Finset.card_univ, Fintype.card_fin] at hbd
  exact hbd.trans_eq (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne') C)
private lemma popRademacher_subset_finsetSum_univ_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (n : ℕ) {P : Measure α} [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S)
    (hPS : P Sᶜ = 0) {ℒ : Set (α → ℝ)} {𝒬 : ι → Set (α → ℝ)} (hsub : ℒ ⊆ ∑ j : ι, 𝒬 j)
    (hsep_ℒ : IsSeparableMeasurableClass S ℒ) (hsep_𝒬 : ∀ j, IsSeparableMeasurableClass S (𝒬 j))
    {C : ℝ} (hC : 0 ≤ C) (hbdd_𝒬 : ∀ j, ∀ h ∈ 𝒬 j, ∀ a ∈ S, |h a| ≤ C) :
    popRademacher n P ℒ ≤ ∑ j : ι, popRademacher n P (𝒬 j) :=
  (popRademacher_mono n hS hPS hsub hsep_ℒ
    (IsSeparableMeasurableClass.finsetSum (J := Finset.univ) fun j _ ↦ hsep_𝒬 j)
    (M := (Fintype.card ι : ℝ) * C) (by positivity) fun h hh a ha ↦ by
      simpa only [Finset.card_univ] using bdd_finsetSum_set Finset.univ 𝒬
        (fun j _ ↦ hbdd_𝒬 j) h hh a ha).trans (popRademacher_finsetSum_le n hS hPS Finset.univ 𝒬
          (fun _ ↦ C) (fun j _ ↦ hsep_𝒬 j) (fun _ _ ↦ hC) (fun j _ ↦ hbdd_𝒬 j))
private lemma popRademacher_avg_symmScale_comp_le {d n m : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hm : 0 < m) {P : Measure (RVec d)} [IsProbabilityMeasure P] {S : Set (RVec d)}
    (hS : MeasurableSet S) (hPS : P Sᶜ = 0) (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) {τ : ℝ → ℝ} (hτ_cont : Continuous τ) (hτ0 : τ 0 = 0) {M l : ℝ}
    (hM : 0 ≤ M) (hl : 0 ≤ l) (hτ_bdd : ∀ z, |z| ≤ √(d : ℝ) + 1 → |τ z| ≤ M)
    (hτ_lip : ∀ u v, |u| ≤ √(d : ℝ) + 1 → |v| ≤ √(d : ℝ) + 1 → |τ u - τ v| ≤ l * |u - v|) :
    let ℋ := symmScaleClass (8 * B) (classComp τ (linearTransBallClass d))
    popRademacher n P ((m : ℝ)⁻¹ • ∑ _i : Fin m, ℋ) ≤
      16 * l * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1) * B / √(n : ℝ) := by
  intro ℋ; have hsep_𝒢 := isSeparableMeasurableClass_linearTransBallClass d S
  have hsep_τ𝒢 := hsep_𝒢.comp_continuous hτ_cont; have hbdd_𝒢 := bdd_linearTransBallClass hS_box
  have hrep : popRademacher n P ((m : ℝ)⁻¹ • ∑ _i : Fin m, ℋ) ≤ popRademacher n P ℋ := by
    rw [popRademacher_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    refine (mul_le_mul_of_nonneg_left ((popRademacher_finsetSum_le n hS hPS Finset.univ
      (fun _ : Fin m ↦ ℋ) (fun _ ↦ 8 * B * M) (fun _ _ ↦ hsep_τ𝒢.symmScale _)
      (fun _ _ ↦ by positivity) fun _ _ ↦ bdd_symmScale_classComp hS_box (by positivity)
      hτ_bdd).trans_eq (by simp)) (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq
      (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne') _)
  have hsc := popRademacher_symmScale_le n hS hPS (M := 8 * B) (by positivity) hsep_τ𝒢 hM
    fun _ hh x hx ↦ let ⟨g, hg, e⟩ := mem_classComp_iff.mp hh; e ▸ hτ_bdd (g x) (hbdd_𝒢 g hg x hx)
  exact ((hrep.trans hsc).trans (mul_le_mul_of_nonneg_left
    (popRademacher_comp_local_lipschitz_le n hS hPS hsep_𝒢 (by positivity) hbdd_𝒢 hl hτ_lip hτ0)
    (by positivity : (0 : ℝ) ≤ 8 * B))).trans <| (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (popRademacher_linearTransBallClass_le hd hn hS hPS hS_box)
      (by positivity)) (by positivity)).trans_eq (by ring)

/-- **Lemma 4.6 (`lem::RC_NN`)**: Population Rademacher bound on `scalarNetClass d m σ B`. -/
theorem popRademacher_scalarNetClass_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (m : ℕ)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B : ℝ} (hB : 0 ≤ B) :
    popRademacher n P (scalarNetClass d m σ B) ≤
      (2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) * B / √(n : ℝ) := by
  obtain ⟨hl₀, hl₁, _, hσ_l₀, _, _⟩ := admissible_bounds hσ
  have hsep_V := isSeparableMeasurableClass_scalarNetClass (m := m) hσ.contDiff.continuous S B
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsub0 : scalarNetClass d 0 σ B ⊆ constBallClass (RVec d) (2 * B) := fun _ hφ ↦
      let ⟨θ, hθ, e⟩ := mem_scalarNetClass_iff.mp hφ
      mem_constBallClass_iff.mpr ⟨θ.1, (mem_scalarWeightBox_iff.mp hθ).1,
        e ▸ funext (evalScalarTwoLayer_zero_width σ θ)⟩
    exact ((popRademacher_mono n hS hPS hsub0 hsep_V (IsSeparableMeasurableClass.constBall (2 * B))
      (M := 2 * B) (by positivity) fun _ hf _ _ ↦
        let ⟨_, hc, h⟩ := mem_constBallClass_iff.mp hf; h ▸ hc).trans
      (popRademacher_const_ball_le hn (mul_nonneg zero_le_two hB))).trans <|
      (le_add_of_nonneg_right (by positivity :
        0 ≤ 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1) * B / √(n : ℝ))).trans_eq
      (by ring)
  · let ℋ := symmScaleClass (8 * B) (classComp σ (linearTransBallClass d))
    have hsub : scalarNetClass d m σ B ⊆
        constBallClass (RVec d) (2 * B) + (m : ℝ)⁻¹ • ∑ _i : Fin m, ℋ := fun _ hφ ↦ by
      obtain ⟨θ, hθ, rfl⟩ := mem_scalarNetClass_iff.mp hφ; rw [mem_scalarWeightBox_iff] at hθ
      refine ⟨fun _ ↦ θ.1, mem_constBallClass_iff.mpr ⟨θ.1, hθ.1, rfl⟩, _, ⟨_,
        finset_sum_mem_setSum Finset.univ _ _ fun i _ ↦ mem_symmScaleClass_iff.mpr ⟨θ.2.1 i, _,
          mem_classComp_iff.mpr ⟨_, mem_linearTransBallClass_iff.mpr
            ⟨θ.2.2.1 i, θ.2.2.2 i, hθ.2.2.1 i, hθ.2.2.2 i, rfl⟩, rfl⟩, hθ.2.1 i, rfl⟩, rfl⟩,
        funext fun x ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalScalarTwoLayer_def]⟩
    have hbdd_ℋ : ∀ h ∈ ℋ, ∀ x ∈ S, |h x| ≤ 8 * l₀ * B := fun h hh x hx ↦
      (bdd_symmScale_classComp hS_box (by positivity) hσ_l₀ h hh x hx).trans_eq (by ring)
    have hbdd_𝒞 : ∀ f ∈ constBallClass (RVec d) (2 * B), ∀ x ∈ S, |f x| ≤ 2 * B :=
      fun _ hf _ _ ↦ let ⟨_, hc, h⟩ := mem_constBallClass_iff.mp hf; h ▸ hc
    have hsep_avg := (IsSeparableMeasurableClass.finsetSum (J := Finset.univ)
      (ℱ := fun _ : Fin m ↦ ℋ) fun _ _ ↦ ((isSeparableMeasurableClass_linearTransBallClass d S
      ).comp_continuous hσ.contDiff.continuous).symmScale (8 * B)).smul (m : ℝ)⁻¹
    exact ((popRademacher_mono n hS hPS hsub hsep_V
      ((IsSeparableMeasurableClass.constBall (2 * B)).add hsep_avg) (M := (2 + 8 * l₀) * B)
      (by positivity) fun _ ⟨f₁, hf₁, f₂, hf₂, h⟩ x hx ↦ h ▸ (abs_add_le _ _).trans (by
        linarith [hbdd_𝒞 f₁ hf₁ x hx, bdd_inv_mul_rep_sum m hm hbdd_ℋ f₂ hf₂ x hx])).trans
      ((popRademacher_add_le n hS hPS (IsSeparableMeasurableClass.constBall (2 * B)) hsep_avg
        (Mℱ := 2 * B) (by positivity) hbdd_𝒞 (M𝒢 := 8 * l₀ * B) (by positivity)
        (bdd_inv_mul_rep_sum m hm hbdd_ℋ)).trans (add_le_add (popRademacher_const_ball_le hn
        (mul_nonneg zero_le_two hB)) (popRademacher_avg_symmScale_comp_le hd hn hm hS hPS hS_box hB
        hσ.contDiff.continuous hσ.map_zero hl₀ hl₁ hσ_l₀
        fun _ _ ↦ hσ.abs_sub_le_of_abs_le)))).trans_eq (by ring)

/-- Population Rademacher bound on coordinate partial derivatives $\partial_{x_j} V^m$. -/
theorem popRademacher_partial_scalarNetClass_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (m : ℕ)
    (j : Fin d) {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (hS_box : ∀ x ∈ S, ∀ k : Fin d, |x k| ≤ 1) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B : ℝ} (hB : 0 ≤ B) :
    popRademacher n P
        ((fun (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ↦ ∇ φ x j) '' scalarNetClass d m σ B) ≤
      16 * l₂ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1) * B / √(n : ℝ) := by
  obtain ⟨_, hl₁, hl₂, _, hσ_l₁, hσ_lip⟩ := admissible_bounds hσ
  have hsep_ℱ := isSeparableMeasurableClass_partial_scalarNetClass (m := m) hσ.contDiff S B j
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsub0 : (fun (φ : RVec d → ℝ) x ↦ ∇ φ x j) '' scalarNetClass d 0 σ B ⊆ 0 := by
      rintro _ ⟨_, hφ, rfl⟩; obtain ⟨θ, _, rfl⟩ := mem_scalarNetClass_iff.mp hφ
      rw [Set.mem_zero]; ext x; simp [gradient_evalScalarTwoLayer_apply hσ.contDiff]
    exact ((popRademacher_mono n hS hPS hsub0 hsep_ℱ IsSeparableMeasurableClass.zero
      (M := (0 : ℝ)) le_rfl (fun _ hf _ _ ↦ by rw [Set.mem_zero] at hf; simp [hf])).trans_eq
      (absPopulationRademacherComplexity_zero_set P)).trans (by positivity)
  · let ℋ := symmScaleClass (8 * B) (classComp (deriv σ) (linearTransBallClass d))
    have hsub : (fun (φ : RVec d → ℝ) x ↦ ∇ φ x j) '' scalarNetClass d m σ B ⊆
        (m : ℝ)⁻¹ • ∑ _i : Fin m, ℋ := fun _ ⟨φ, hφ, h⟩ ↦ by
      obtain ⟨θ, hθ, rfl⟩ := mem_scalarNetClass_iff.mp hφ; rw [mem_scalarWeightBox_iff] at hθ
      refine h ▸ ⟨_, finset_sum_mem_setSum Finset.univ
        (fun i x ↦ (θ.2.1 i * θ.2.2.1 i j) * deriv σ (⟪θ.2.2.1 i, x⟫_ℝ + θ.2.2.2 i))
        (fun _ ↦ ℋ) fun i _ ↦ mem_symmScaleClass_iff.mpr ⟨_, _, mem_classComp_iff.mpr
          ⟨_, mem_linearTransBallClass_iff.mpr ⟨θ.2.2.1 i, θ.2.2.2 i, hθ.2.2.1 i, hθ.2.2.2 i, rfl⟩,
            rfl⟩, (abs_mul _ _).trans_le ((mul_le_mul (hθ.2.1 i) ((Real.norm_eq_abs _).symm.trans_le
          ((PiLp.norm_apply_le _ j).trans (hθ.2.2.1 i))) (abs_nonneg _)
          (by positivity)).trans_eq (mul_one _)), rfl⟩, funext fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, gradient_evalScalarTwoLayer_apply hσ.contDiff,
            mul_assoc]⟩
    have hsep_ℋ := ((isSeparableMeasurableClass_linearTransBallClass d S).comp_continuous
      (hσ.contDiff.continuous_deriv le_rfl)).symmScale (8 * B)
    exact (popRademacher_mono n hS hPS hsub hsep_ℱ
      ((IsSeparableMeasurableClass.finsetSum fun _ _ ↦ hsep_ℋ).smul (m : ℝ)⁻¹)
      (M := 8 * l₁ * B) (by positivity) (bdd_inv_mul_rep_sum m hm fun h hh x hx ↦
        (bdd_symmScale_classComp hS_box (by positivity) hσ_l₁ h hh x hx).trans_eq (by ring))).trans
      (popRademacher_avg_symmScale_comp_le hd hn hm hS hPS hS_box hB
        (hσ.contDiff.continuous_deriv le_rfl) hσ.deriv_zero hl₁ hl₂ hσ_l₁
        fun u v _ _ ↦ hσ_lip u v)

/-- Population Rademacher bound on `classicalDiv '' vecNetClass d m σ (fun _ ↦ B)`. -/
theorem popRademacher_classicalDiv_vecNetClass_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (m : ℕ)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B : ℝ} (hB : 0 ≤ B) :
    popRademacher n P (classicalDiv '' vecNetClass d m σ (fun _ ↦ B)) ≤
      16 * (d : ℝ) * l₂ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1) * B / √(n : ℝ) := by
  obtain ⟨_, hl₁, _, _, _, _⟩ := admissible_bounds hσ
  have hsub : classicalDiv '' vecNetClass d m σ (fun _ ↦ B) ⊆
      ∑ j : Fin d, (fun (φ : RVec d → ℝ) x ↦ ∇ φ x j) '' scalarNetClass d m σ B := by
    rintro _ ⟨ψ, hψ, rfl⟩; obtain ⟨Θ, hΘ, rfl⟩ := mem_vecNetClass_iff.mp hψ
    rw [mem_vecWeightBox_iff] at hΘ
    rw [show classicalDiv (evalVecTwoLayer σ Θ) =
        fun x ↦ ∑ j : Fin d, ∇ (evalScalarTwoLayer σ (Θ j)) x j from
      funext fun x ↦ by rw [classicalDiv_eq_sum_gradient_apply]; simp_rw [evalVecTwoLayer_apply]]
    exact finset_sum_mem_setSum Finset.univ _ _ fun j _ ↦
      ⟨_, mem_scalarNetClass_iff.mpr ⟨Θ j, hΘ j, rfl⟩, rfl⟩
  exact ((popRademacher_subset_finsetSum_univ_le n hS hPS hsub
    (isSeparableMeasurableClass_classicalDiv_vecNetClass (m := m) hσ.contDiff S (fun _ ↦ B))
    (fun j ↦ isSeparableMeasurableClass_partial_scalarNetClass (m := m) hσ.contDiff S B j)
    (C := 8 * l₁ * B) (by positivity) fun j _ ⟨_, hφ, h⟩ x hx ↦
      let ⟨_, hθ, e⟩ := mem_scalarNetClass_iff.mp hφ
      h ▸ e ▸ abs_gradient_evalScalarTwoLayer_apply_le hσ hθ (hS_box x hx) j).trans
    (Finset.sum_le_sum fun j _ ↦
      popRademacher_partial_scalarNetClass_le hd hn m j hS hPS hS_box hσ hB)).trans_eq
    (by simp; ring)

/-- Population Rademacher bound on normal-pairing classes. -/
theorem popRademacher_inner_vecNetClass_le {d : ℕ} (n m : ℕ)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (hS_box : ∀ y ∈ S, ∀ j : Fin d, |y j| ≤ 1) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B : ℝ} (hB : 0 ≤ B)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hν : Measurable ν)
    (hν_bdd : ∀ y ∈ S, ∀ j : Fin d, |ν y j| ≤ 1) :
    popRademacher n P
        ((fun (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y ↦ ⟪ψ y, ν y⟫_ℝ) ''
          vecNetClass d m σ (fun _ ↦ B)) ≤
      2 * (d : ℝ) * popRademacher n P (scalarNetClass d m σ B) := by
  obtain ⟨hl₀, _, _, _, _, _⟩ := admissible_bounds hσ; let 𝒱 := scalarNetClass d m σ B
  have hsub : (fun (ψ : RVec d → RVec d) y ↦ ⟪ψ y, ν y⟫_ℝ) '' vecNetClass d m σ (fun _ ↦ B) ⊆
      ∑ j : Fin d, (fun (φ : RVec d → ℝ) y ↦ ν y j * φ y) '' 𝒱 := by
    rintro _ ⟨ψ, hψ, rfl⟩; dsimp only
    rw [show (fun y ↦ ⟪ψ y, ν y⟫_ℝ) = fun y ↦ ∑ j : Fin d, ν y j * ψ y j from
      funext fun y ↦ by simp [PiLp.inner_apply]]
    exact finset_sum_mem_setSum Finset.univ _ _ fun j _ ↦
      ⟨_, coord_mem_scalarNetClass_of_mem_vecNetClass hψ j, rfl⟩
  have hsep_𝒱 := isSeparableMeasurableClass_scalarNetClass (m := m) hσ.contDiff.continuous S B
  have hmeas_ν (j : Fin d) : Measurable (fun y ↦ ν y j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hν
  have hbdd_𝒱 : ∀ φ ∈ 𝒱, ∀ y ∈ S, |φ y| ≤ (2 + 8 * l₀) * B := fun _ hφ y hy ↦
    let ⟨_, hθ, h⟩ := mem_scalarNetClass_iff.mp hφ
    h ▸ abs_evalScalarTwoLayer_le hσ hθ (hS_box y hy)
  exact ((popRademacher_subset_finsetSum_univ_le n hS hPS hsub
    (isSeparableMeasurableClass_inner_vecNetClass (m := m) hσ.contDiff.continuous S _ hν)
    (fun j ↦ hsep_𝒱.pointwise_mul_measurable (hmeas_ν j)) (C := (2 + 8 * l₀) * B)
    (by positivity) fun j _ ⟨φ, hφ, h⟩ y hy ↦ h ▸ (abs_mul _ _).trans_le
      ((mul_le_mul (hν_bdd y hy j) (hbdd_𝒱 φ hφ y hy) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _))).trans (Finset.sum_le_sum fun j _ ↦ by
    simpa only [mul_one] using popRademacher_mul_bounded_fn_le n hS hPS hsep_𝒱 (by positivity)
      hbdd_𝒱 (hmeas_ν j) zero_le_one (fun y hy ↦ hν_bdd y hy j))).trans_eq (by simp; ring)

/-- Quantitative normal-pairing Rademacher bound. -/
theorem popRademacher_inner_vecNetClass_le_bound {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (m : ℕ)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (hS_box : ∀ y ∈ S, ∀ j : Fin d, |y j| ≤ 1) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B : ℝ} (hB : 0 ≤ B)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hν : Measurable ν)
    (hν_bdd : ∀ y ∈ S, ∀ j : Fin d, |ν y j| ≤ 1) :
    popRademacher n P
        ((fun (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y ↦ ⟪ψ y, ν y⟫_ℝ) ''
          vecNetClass d m σ (fun _ ↦ B)) ≤
      2 * (d : ℝ) * (2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) * B /
        √(n : ℝ) :=
  ((popRademacher_inner_vecNetClass_le n m hS hPS hS_box hσ hB hν hν_bdd).trans
    (mul_le_mul_of_nonneg_left (popRademacher_scalarNetClass_le hd hn m hS hPS hS_box hσ hB)
      (by positivity))).trans_eq (by ring)
end NetworkRademacherBounds

/-! ### Section 3: Mixed Residual Loss Function Classes (`lem::rc_of_neumann`) -/
section LossFunctionClasses
variable {d : ℕ}
private lemma pointwiseDiv_eq_classicalDiv (ψ : RVec d → RVec d) (x : RVec d) :
    pointwiseDiv ψ x = classicalDiv ψ x := by rw [pointwiseDiv_def, ← classicalDiv_def]

/-- Interior Neumann mixed residual loss class $\mathcal{L}^N$. -/
def neumannIntLossClass (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ : ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (W : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | ∃ φ ∈ V, ∃ ψ ∈ W, h = fun x ↦ neumannIntLossDensity f lam₁ φ ψ x}
theorem neumannIntLossClass_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ : ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (W : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :
    neumannIntLossClass f lam₁ V W =
      {h | ∃ φ ∈ V, ∃ ψ ∈ W, h = fun x ↦ neumannIntLossDensity f lam₁ φ ψ x} := by rfl
@[simp] theorem mem_neumannIntLossClass_iff {f lam₁ V W} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    h ∈ neumannIntLossClass f lam₁ V W ↔
      ∃ φ ∈ V, ∃ ψ ∈ W, h = fun x ↦ neumannIntLossDensity f lam₁ φ ψ x := by exact Iff.rfl
theorem neumannIntLossClass_mono {f lam₁} {V₁ V₂ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    (hV : V₁ ⊆ V₂) (hW : W₁ ⊆ W₂) :
    neumannIntLossClass f lam₁ V₁ W₁ ⊆ neumannIntLossClass f lam₁ V₂ W₂ :=
  fun _ ⟨φ, hφ, ψ, hψ, h⟩ ↦ ⟨φ, hV hφ, ψ, hW hψ, h⟩

/-- Boundary Neumann mixed residual loss class $\mathcal{L}_b^N$. -/
def neumannBdryLossClass (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₁ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₂ : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | ∃ ψ ∈ W, h = fun y ↦ neumannBdryLossDensity ν g₁ lam₂ ψ y}
theorem neumannBdryLossClass_def (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₁ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₂ : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :
    neumannBdryLossClass ν g₁ lam₂ W =
      {h | ∃ ψ ∈ W, h = fun y ↦ neumannBdryLossDensity ν g₁ lam₂ ψ y} := by rfl
@[simp] theorem mem_neumannBdryLossClass_iff {ν g₁ lam₂ W} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    h ∈ neumannBdryLossClass ν g₁ lam₂ W ↔
      ∃ ψ ∈ W, h = fun y ↦ neumannBdryLossDensity ν g₁ lam₂ ψ y := by exact Iff.rfl
theorem neumannBdryLossClass_mono {ν g₁ lam₂}
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} (hW : W₁ ⊆ W₂) :
    neumannBdryLossClass ν g₁ lam₂ W₁ ⊆ neumannBdryLossClass ν g₁ lam₂ W₂ :=
  fun _ ⟨ψ, hψ, h⟩ ↦ ⟨ψ, hW hψ, h⟩

/-- Interior Dirichlet mixed residual loss class $\mathcal{L}^D$. -/
def dirichletIntLossClass (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ : ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (W : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | ∃ φ ∈ V, ∃ ψ ∈ W, h = fun x ↦ dirichletIntLossDensity f lam₁ φ ψ x}
theorem dirichletIntLossClass_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ : ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (W : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :
    dirichletIntLossClass f lam₁ V W =
      {h | ∃ φ ∈ V, ∃ ψ ∈ W, h = fun x ↦ dirichletIntLossDensity f lam₁ φ ψ x} := by rfl
@[simp] theorem mem_dirichletIntLossClass_iff {f lam₁ V W} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    h ∈ dirichletIntLossClass f lam₁ V W ↔
      ∃ φ ∈ V, ∃ ψ ∈ W, h = fun x ↦ dirichletIntLossDensity f lam₁ φ ψ x := by exact Iff.rfl
theorem dirichletIntLossClass_mono {f lam₁} {V₁ V₂ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    (hV : V₁ ⊆ V₂) (hW : W₁ ⊆ W₂) :
    dirichletIntLossClass f lam₁ V₁ W₁ ⊆ dirichletIntLossClass f lam₁ V₂ W₂ :=
  fun _ ⟨φ, hφ, ψ, hψ, h⟩ ↦ ⟨φ, hV hφ, ψ, hW hψ, h⟩

/-- Boundary Dirichlet mixed residual loss class $\mathcal{L}_b^D$. -/
def dirichletBdryLossClass (g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₂ : ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ)) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | ∃ φ ∈ V, h = fun y ↦ dirichletBdryLossDensity g₂ lam₂ φ y}
theorem dirichletBdryLossClass_def (g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₂ : ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ)) :
    dirichletBdryLossClass g₂ lam₂ V =
      {h | ∃ φ ∈ V, h = fun y ↦ dirichletBdryLossDensity g₂ lam₂ φ y} := by rfl
@[simp] theorem mem_dirichletBdryLossClass_iff {g₂ lam₂ V} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    h ∈ dirichletBdryLossClass g₂ lam₂ V ↔
      ∃ φ ∈ V, h = fun y ↦ dirichletBdryLossDensity g₂ lam₂ φ y := by exact Iff.rfl
theorem dirichletBdryLossClass_mono {g₂ lam₂} {V₁ V₂ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hV : V₁ ⊆ V₂) : dirichletBdryLossClass g₂ lam₂ V₁ ⊆ dirichletBdryLossClass g₂ lam₂ V₂ :=
  fun _ ⟨φ, hφ, h⟩ ↦ ⟨φ, hV hφ, h⟩

private lemma netProd_image_eq {m : ℕ} {σ : ℝ → ℝ} {B₁ : ℝ} {B₂ : Fin d → ℝ}
    (Φ : (RVec d → ℝ) → (RVec d → RVec d) → RVec d → ℝ) :
    {h | ∃ φ ∈ scalarNetClass d m σ B₁, ∃ ψ ∈ vecNetClass d m σ B₂, h = Φ φ ψ} =
      (fun p : ScalarTwoLayerWeights d m × VecTwoLayerWeights d m ↦
        Φ (evalScalarTwoLayer σ p.1) (evalVecTwoLayer σ p.2)) ''
        (scalarWeightBox d m B₁ ×ˢ vecWeightBox d m B₂) := by
  ext h; refine ⟨fun ⟨_, hφ, _, hψ, e⟩ ↦ ?_, fun ⟨⟨θ, Θ⟩, ⟨hθ, hΘ⟩, e⟩ ↦ ?_⟩
  · obtain ⟨θ, hθ, rfl⟩ := mem_scalarNetClass_iff.mp hφ
    obtain ⟨Θ, hΘ, rfl⟩ := mem_vecNetClass_iff.mp hψ; exact ⟨(θ, Θ), ⟨hθ, hΘ⟩, e.symm⟩
  · exact ⟨_, mem_scalarNetClass_iff.mpr ⟨θ, hθ, rfl⟩,
      _, mem_vecNetClass_iff.mpr ⟨Θ, hΘ, rfl⟩, e.symm⟩
private lemma isSeparableMeasurableClass_intLoss_aux {m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (S : Set (RVec d)) {f : RVec d → ℝ} (hf : Measurable f)
    (c k B₁ : ℝ) (B₂ : Fin d → ℝ) :
    IsSeparableMeasurableClass S {h | ∃ φ ∈ scalarNetClass d m σ B₁,
      ∃ ψ ∈ vecNetClass d m σ B₂,
      h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2 + k * (-classicalDiv ψ x + c * φ x - f x) ^ 2} := by
  let hg := continuous_gradient_evalScalarTwoLayer_uncurry (d := d) (m := m) hσ
  let hv := continuous_evalVecTwoLayer_uncurry (d := d) (m := m) hσ.continuous
  let hd := continuous_classicalDiv_evalVecTwoLayer_uncurry (d := d) (m := m) hσ
  let hs := continuous_evalScalarTwoLayer_uncurry (d := d) (m := m) hσ.continuous
  rw [netProd_image_eq]
  refine IsSeparableMeasurableClass.of_continuous_param _ _
    (fun _ _ ↦ (((hg.comp (continuous_const.prodMk continuous_id)).sub
      (hv.comp (continuous_const.prodMk continuous_id))).norm.pow 2).measurable.add
      ((((((hd.comp (continuous_const.prodMk continuous_id)).neg.add
        ((hs.comp (continuous_const.prodMk continuous_id)).const_mul c)).measurable).sub
          hf).pow_const 2).const_mul k))
    (fun _ _ ↦ (((((hg.comp (continuous_fst.prodMk continuous_const)).sub
      (hv.comp (continuous_snd.prodMk continuous_const))).norm.pow 2).add
      (continuous_const.mul ((((hd.comp (continuous_snd.prodMk continuous_const)).neg.add
        ((hs.comp (continuous_fst.prodMk continuous_const)).const_mul c)).sub
          continuous_const).pow 2))).continuousOn))
/-- Interior Neumann loss class on two-layer network spaces is separable and measurable. -/
theorem isSeparableMeasurableClass_neumannIntLossClass {m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (S : Set (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (lam₁ B₁ : ℝ) (B₂ : Fin d → ℝ) :
    IsSeparableMeasurableClass S
      (neumannIntLossClass f lam₁ (scalarNetClass d m σ B₁) (vecNetClass d m σ B₂)) := by
  simpa only [neumannIntLossClass_def, neumannIntLossDensity_def, pointwiseDiv_eq_classicalDiv,
    one_mul] using isSeparableMeasurableClass_intLoss_aux hσ S hf 1 lam₁ B₁ B₂
/-- Interior Dirichlet loss class on two-layer network spaces is separable and measurable. -/
theorem isSeparableMeasurableClass_dirichletIntLossClass {m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (S : Set (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (lam₁ B₁ : ℝ) (B₂ : Fin d → ℝ) :
    IsSeparableMeasurableClass S
      (dirichletIntLossClass f lam₁ (scalarNetClass d m σ B₁) (vecNetClass d m σ B₂)) := by
  simpa only [dirichletIntLossClass_def, dirichletIntLossDensity_def,
    pointwiseDiv_eq_classicalDiv, zero_mul, add_zero] using
    isSeparableMeasurableClass_intLoss_aux hσ S hf 0 lam₁ B₁ B₂
private lemma isSeparableMeasurableClass_gradDiffSq {m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (S : Set (RVec d)) (B₁ : ℝ) (B₂ : Fin d → ℝ) :
    IsSeparableMeasurableClass S {h | ∃ φ ∈ scalarNetClass d m σ B₁,
      ∃ ψ ∈ vecNetClass d m σ B₂, h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2} := by
  simpa only [zero_mul, add_zero, sub_zero] using
    isSeparableMeasurableClass_intLoss_aux hσ S (measurable_const (a := (0 : ℝ))) 0 0 B₁ B₂
private lemma isSeparableMeasurableClass_lam_sq_sub {S : Set (RVec d)} {ℱ : Set (RVec d → ℝ)}
    (hℱ : IsSeparableMeasurableClass S ℱ) {g : RVec d → ℝ} (hg : Measurable g) (lam₂ : ℝ) :
    IsSeparableMeasurableClass S ((fun (f : RVec d → ℝ) y ↦ lam₂ * (f y - g y) ^ 2) '' ℱ) :=
  hℱ.comp_kernel (fun f hf ↦ ((((isSeparableMeasurableClass_def S ℱ).mp hℱ).1 f hf).sub hg
    |>.pow_const 2).const_mul lam₂)
    fun _ _ ↦ continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
/-- Boundary Neumann loss class on vector two-layer network spaces is separable and measurable. -/
theorem isSeparableMeasurableClass_neumannBdryLossClass {m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (S : Set (EuclideanSpace ℝ (Fin d)))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hν : Measurable ν)
    {g₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : Measurable g₁) (lam₂ : ℝ) (B₂ : Fin d → ℝ) :
    IsSeparableMeasurableClass S (neumannBdryLossClass ν g₁ lam₂ (vecNetClass d m σ B₂)) := by
  rw [show neumannBdryLossClass ν g₁ lam₂ (vecNetClass d m σ B₂) =
      (fun (f : RVec d → ℝ) y ↦ lam₂ * (f y - g₁ y) ^ 2) ''
        ((fun (ψ : RVec d → RVec d) y ↦ ⟪ψ y, ν y⟫_ℝ) '' vecNetClass d m σ B₂) by
    ext h; simp [neumannBdryLossDensity_def, eq_comm]]
  exact isSeparableMeasurableClass_lam_sq_sub
    (isSeparableMeasurableClass_inner_vecNetClass (m := m) hσ.continuous S B₂ hν) hg₁ lam₂
/-- Boundary Dirichlet loss class on scalar two-layer network spaces is separable & measurable. -/
theorem isSeparableMeasurableClass_dirichletBdryLossClass {m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (S : Set (EuclideanSpace ℝ (Fin d)))
    {g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₂ : Measurable g₂) (lam₂ B₁ : ℝ) :
    IsSeparableMeasurableClass S (dirichletBdryLossClass g₂ lam₂ (scalarNetClass d m σ B₁)) := by
  rw [show dirichletBdryLossClass g₂ lam₂ (scalarNetClass d m σ B₁) =
      (fun (f : RVec d → ℝ) y ↦ lam₂ * (f y - g₂ y) ^ 2) '' scalarNetClass d m σ B₁ by
    ext h; simp [dirichletBdryLossDensity_def, eq_comm]]
  exact isSeparableMeasurableClass_lam_sq_sub
    (isSeparableMeasurableClass_scalarNetClass (m := m) hσ.continuous S B₁) hg₂ lam₂
/-- Interior Neumann loss class on ReQU Barron classes is separable and measurable. -/
theorem isSeparableMeasurableClass_neumannIntLossClass_requ
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (lam₁ : ℝ) :
    IsSeparableMeasurableClass S
      (neumannIntLossClass f lam₁ (scalarReQUClass Ω m u) (vecReQUClass Ω m v)) :=
  scalarReQUClass_def Ω m u ▸ vecReQUClass_def Ω m v ▸
    isSeparableMeasurableClass_neumannIntLossClass contDiff_one_requ S hf lam₁ _ _
/-- Interior Dirichlet loss class on ReQU Barron classes is separable and measurable. -/
theorem isSeparableMeasurableClass_dirichletIntLossClass_requ
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (lam₁ : ℝ) :
    IsSeparableMeasurableClass S
      (dirichletIntLossClass f lam₁ (scalarReQUClass Ω m u) (vecReQUClass Ω m v)) :=
  scalarReQUClass_def Ω m u ▸ vecReQUClass_def Ω m v ▸
    isSeparableMeasurableClass_dirichletIntLossClass contDiff_one_requ S hf lam₁ _ _
/-- Boundary Neumann loss class on ReQU Barron classes is separable and measurable. -/
theorem isSeparableMeasurableClass_neumannBdryLossClass_requ
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hν : Measurable ν)
    {g₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : Measurable g₁) (lam₂ : ℝ) :
    IsSeparableMeasurableClass S (neumannBdryLossClass ν g₁ lam₂ (vecReQUClass Ω m v)) :=
  vecReQUClass_def Ω m v ▸
    isSeparableMeasurableClass_neumannBdryLossClass contDiff_one_requ S hν hg₁ lam₂ _
/-- Boundary Dirichlet loss class on ReQU Barron classes is separable and measurable. -/
theorem isSeparableMeasurableClass_dirichletBdryLossClass_requ
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₂ : Measurable g₂)
    (lam₂ : ℝ) :
    IsSeparableMeasurableClass S (dirichletBdryLossClass g₂ lam₂ (scalarReQUClass Ω m u)) :=
  scalarReQUClass_def Ω m u ▸
    isSeparableMeasurableClass_dirichletBdryLossClass contDiff_one_requ S hg₂ lam₂ _

private lemma abs_gradDiff_sq_le {m : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ B B₁ : ℝ} {B₂ : Fin d → ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) (hB₁ : B₁ ≤ B) (hB₂ : ∀ j : Fin d, B₂ j ≤ B)
    {θ : ScalarTwoLayerWeights d m} (hθ : θ ∈ scalarWeightBox d m B₁)
    {Θ : VecTwoLayerWeights d m} (hΘ : Θ ∈ vecWeightBox d m B₂) {x : RVec d}
    (hx : ∀ j : Fin d, |x j| ≤ 1) :
    ‖∇ (evalScalarTwoLayer σ θ) x - evalVecTwoLayer σ Θ x‖ ^ 2 ≤
      (d : ℝ) * ((2 + 8 * l₀ + 8 * l₁) * B) ^ 2 := by
  have hθB := scalarWeightBox_mono hB₁ hθ
  have hΘB := mem_vecWeightBox_iff.mp (vecWeightBox_mono hB₂ hΘ)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ ↦ ((2 + 8 * l₀ + 8 * l₁) * B) ^ 2) fun j _ ↦ ?_).trans_eq
    (by simp)
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, evalVecTwoLayer_apply]
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
    linarith [abs_gradient_evalScalarTwoLayer_apply_le hσ hθB hx j,
      abs_evalScalarTwoLayer_le hσ (hΘB j) hx])) 2)
private lemma abs_inner_vecNet_le {m : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ B : ℝ} {B₂ : Fin d → ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) (hB₂ : ∀ j : Fin d, B₂ j ≤ B)
    {S : Set (RVec d)} (hS_box : ∀ y ∈ S, ∀ j : Fin d, |y j| ≤ 1) {ν : RVec d → RVec d}
    (hν_bdd : ∀ y ∈ S, ∀ j : Fin d, |ν y j| ≤ 1) {Θ : VecTwoLayerWeights d m}
    (hΘ : Θ ∈ vecWeightBox d m B₂) {y : RVec d} (hy : y ∈ S) :
    |⟪evalVecTwoLayer σ Θ y, ν y⟫_ℝ| ≤ (d : ℝ) * (2 + 8 * l₀) * B := by
  have hΘB := mem_vecWeightBox_iff.mp (vecWeightBox_mono hB₂ hΘ); rw [PiLp.inner_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, RCLike.re_to_real, abs_mul, evalVecTwoLayer_apply]
    exact (mul_le_mul (hν_bdd y hy j) (abs_evalScalarTwoLayer_le hσ (hΘB j) (hS_box y hy))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _) :
    ∑ j : Fin d, |RCLike.re (inner ℝ (evalVecTwoLayer σ Θ y j) (ν y j))| ≤
      ∑ _j : Fin d, (2 + 8 * l₀) * B).trans_eq (by simp; ring))
private lemma abs_lam_sq_sub_le {lam₂ C B u g : ℝ} (hu : |u| ≤ C * B) (hg : |g| ≤ B) :
    |lam₂ * (u - g) ^ 2| ≤ |lam₂| * (1 + C) ^ 2 * B ^ 2 := by
  have hlin : |u - g| ≤ (1 + C) * B := by have := abs_sub u g; linarith
  rw [abs_mul, abs_sq, ← sq_abs (u - g)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlin 2)
    (abs_nonneg lam₂)).trans_eq (by ring)

/-- Explicit polynomial-in-`d` (up to $\sqrt{2d\log(2d)}$) constant bounding the sum of interior
and boundary mixed residual Rademacher complexities (`lem::rc_of_neumann`). -/
def rcLossConst (d : ℕ) (l₀ l₁ l₂ lam₁ lam₂ : ℝ) : ℝ :=
  4 * (d : ℝ) * (2 + 8 * l₀ + 8 * l₁) *
      (2 + (16 * l₁ + 16 * l₂) * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) +
    lam₁ * 4 * (3 + 8 * l₀ + 8 * (d : ℝ) * l₁) *
      (3 + (16 * l₁ + 16 * (d : ℝ) * l₂) * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) +
    lam₂ * 4 * (d : ℝ) * (1 + (d : ℝ) * (2 + 8 * l₀)) *
      (1 + 2 * (d : ℝ) * (2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)))
theorem rcLossConst_def (d : ℕ) (l₀ l₁ l₂ lam₁ lam₂ : ℝ) :
    rcLossConst d l₀ l₁ l₂ lam₁ lam₂ =
      4 * (d : ℝ) * (2 + 8 * l₀ + 8 * l₁) *
          (2 + (16 * l₁ + 16 * l₂) * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) +
        lam₁ * 4 * (3 + 8 * l₀ + 8 * (d : ℝ) * l₁) *
          (3 + (16 * l₁ + 16 * (d : ℝ) * l₂) * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) +
        lam₂ * 4 * (d : ℝ) * (1 + (d : ℝ) * (2 + 8 * l₀)) *
          (1 + 2 * (d : ℝ) * (2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1))) := by
  rfl
theorem rcLossConst_nonneg (d : ℕ) {l₀ l₁ l₂ lam₁ lam₂ : ℝ} (hl₀ : 0 ≤ l₀) (hl₁ : 0 ≤ l₁)
    (hl₂ : 0 ≤ l₂) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    0 ≤ rcLossConst d l₀ l₁ l₂ lam₁ lam₂ := by rw [rcLossConst_def]; positivity
/-- For ReQU activation, `rcLossConst` is bounded by an explicit polynomial in $d, \lambda_1,
\lambda_2$. -/
theorem rcLossConst_requ_le_poly (hd : 0 < d) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) :
    rcLossConst d ((√(d : ℝ) + 1) ^ 2) (2 * (√(d : ℝ) + 1)) 2 lam₁ lam₂ ≤
      4 * (d : ℝ) * (2 + 8 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1)) *
          (2 + (32 * ((d : ℝ) + 1) + 32) * (2 * (d : ℝ) + 1)) +
        lam₁ * 4 * (3 + 8 * ((d : ℝ) + 1) ^ 2 + 16 * (d : ℝ) * ((d : ℝ) + 1)) *
          (3 + (32 * ((d : ℝ) + 1) + 32 * (d : ℝ)) * (2 * (d : ℝ) + 1)) +
        lam₂ * 4 * (d : ℝ) * (1 + (d : ℝ) * (2 + 8 * ((d : ℝ) + 1) ^ 2)) *
          (1 + 2 * (d : ℝ) * (2 + 32 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1))) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_le : √(d : ℝ) ≤ (d : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hlog_le : Real.log (2 * (d : ℝ)) ≤ 2 * (d : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h2d : √(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) ≤ 2 * (d : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hL_le : √(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1 ≤ 2 * (d : ℝ) + 1 := by linarith
  have h1 : √(d : ℝ) + 1 ≤ (d : ℝ) + 1 := by linarith
  have h2 : (√(d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [rcLossConst_def, show 8 * (2 * (√(d : ℝ) + 1)) = 16 * (√(d : ℝ) + 1) by ring,
    show 16 * (2 * (√(d : ℝ) + 1)) + 16 * 2 = 32 * (√(d : ℝ) + 1) + 32 by ring,
    show 8 * (d : ℝ) * (2 * (√(d : ℝ) + 1)) = 16 * (d : ℝ) * (√(d : ℝ) + 1) by ring,
    show 16 * (2 * (√(d : ℝ) + 1)) + 16 * (d : ℝ) * 2 = 32 * (√(d : ℝ) + 1) + 32 * (d : ℝ) by ring,
    show 16 * (2 * (√(d : ℝ) + 1)) = 32 * (√(d : ℝ) + 1) by ring]
  gcongr

private theorem popRademacher_gradPenalty_le {n : ℕ} (hd : 0 < d) (hn : 0 < n) (m : ℕ)
    {P : Measure (RVec d)} [IsProbabilityMeasure P] {S : Set (RVec d)} (hS : MeasurableSet S)
    (hPS : P Sᶜ = 0) (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B : ℝ} (hB : 0 ≤ B) :
    popRademacher n P {h | ∃ φ ∈ scalarNetClass d m σ B,
        ∃ ψ ∈ vecNetClass d m σ (fun _ ↦ B), h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2} ≤
      4 * (d : ℝ) * (2 + 8 * l₀ + 8 * l₁) * (2 + (16 * l₁ + 16 * l₂) *
        (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) * B ^ 2 / √(n : ℝ) := by
  obtain ⟨hl₀, hl₁, hl₂, _, _, _⟩ := admissible_bounds hσ
  let dV (j : Fin d) := (fun (φ : RVec d → ℝ) x ↦ ∇ φ x j) '' scalarNetClass d m σ B
  let Wj (j : Fin d) := (fun (ψ : RVec d → RVec d) x ↦ ψ x j) '' vecNetClass d m σ (fun _ ↦ B)
  let Δ (j : Fin d) := dV j + (-1 : ℝ) • Wj j
  have hsub : {h | ∃ φ ∈ scalarNetClass d m σ B, ∃ ψ ∈ vecNetClass d m σ (fun _ ↦ B),
      h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2} ⊆ ∑ j : Fin d, classSq (Δ j) := fun _ ⟨φ, hφ, ψ, hψ, h⟩ ↦ by
    rw [h, show (fun x ↦ ‖∇ φ x - ψ x‖ ^ 2) = fun x ↦ ∑ j : Fin d, (∇ φ x j - ψ x j) ^ 2 from
      funext fun x ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [PiLp.sub_apply]]
    exact finset_sum_mem_setSum Finset.univ _ _ fun j _ ↦ mem_classSq_iff.mpr
      ⟨_, Set.add_mem_add ⟨φ, hφ, rfl⟩ (Set.smul_mem_smul_set ⟨ψ, hψ, rfl⟩),
        funext fun x ↦ by simp [sub_eq_add_neg]⟩
  have hsep_dV j := isSeparableMeasurableClass_partial_scalarNetClass (m := m) hσ.contDiff S B j
  have hsep_Wj j :=
    isSeparableMeasurableClass_coord_vecNetClass (m := m) hσ.contDiff.continuous S (fun _ ↦ B) j
  have hbdd_dV : ∀ j, ∀ h ∈ dV j, ∀ x ∈ S, |h x| ≤ 8 * l₁ * B := fun j _ ⟨_, hφ, h⟩ x hx ↦
    let ⟨_, hθ, e⟩ := mem_scalarNetClass_iff.mp hφ
    h ▸ e ▸ abs_gradient_evalScalarTwoLayer_apply_le hσ hθ (hS_box x hx) j
  have hbdd_nWj : ∀ j, ∀ h ∈ (-1 : ℝ) • Wj j, ∀ x ∈ S, |h x| ≤ (2 + 8 * l₀) * B :=
    fun j _ ⟨_, ⟨_, hψ, e⟩, e2⟩ x hx ↦ let ⟨_, hΘ, e1⟩ := mem_vecNetClass_iff.mp hψ
      e2 ▸ e ▸ e1 ▸ by simpa [abs_neg] using
        abs_evalScalarTwoLayer_le hσ (mem_vecWeightBox_iff.mp hΘ j) (hS_box x hx)
  have hbdd_Δ : ∀ j, ∀ h ∈ Δ j, ∀ x ∈ S, |h x| ≤ (2 + 8 * l₀ + 8 * l₁) * B :=
    fun j _ ⟨f₁, hf₁, f₂, hf₂, h⟩ x hx ↦
      h ▸ (abs_add_le _ _).trans (by linarith [hbdd_dV j f₁ hf₁ x hx, hbdd_nWj j f₂ hf₂ x hx])
  refine ((popRademacher_subset_finsetSum_univ_le n hS hPS hsub
    (isSeparableMeasurableClass_gradDiffSq (d := d) (m := m) hσ.contDiff S B (fun _ ↦ B))
    (fun j ↦ ((hsep_dV j).add ((hsep_Wj j).smul _)).sq) (by positivity)
    fun j ↦ bdd_classSq (hbdd_Δ j)).trans (Finset.sum_le_sum (g := fun _ ↦
      4 * (2 + 8 * l₀ + 8 * l₁) * (2 + (16 * l₁ + 16 * l₂) *
        (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) * B ^ 2 / √(n : ℝ)) fun j _ ↦ ?_)).trans_eq
    (by simp; ring)
  have ha := popRademacher_add_le n hS hPS (hsep_dV j) ((hsep_Wj j).smul (-1 : ℝ))
    (by positivity) (hbdd_dV j) (by positivity) (hbdd_nWj j)
  rw [popRademacher_smul, abs_neg, abs_one, one_mul] at ha
  have hΔ : popRademacher n P (Δ j) ≤ (2 + (16 * l₁ + 16 * l₂) *
      (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) * B / √(n : ℝ) := by
    dsimp only [Δ, dV, Wj]; rw [image_coord_vecNetClass_eq (fun _ ↦ hB) j] at ha ⊢
    exact (ha.trans (add_le_add (popRademacher_partial_scalarNetClass_le hd hn m j hS hPS hS_box
      hσ hB) (popRademacher_scalarNetClass_le hd hn m hS hPS hS_box hσ hB))).trans_eq (by ring)
  exact ((popRademacher_sq_le n hS hPS ((hsep_dV j).add ((hsep_Wj j).smul _)) (by positivity)
    (hbdd_Δ j)).trans (mul_le_mul_of_nonneg_left hΔ (by positivity))).trans_eq (by ring)

private theorem popRademacher_lam_sq_sub_le {α : Type*} [MeasurableSpace α] (nBar : ℕ)
    (hnBar : 0 < nBar) {P : Measure α} [IsProbabilityMeasure P] {S : Set α}
    (hS : MeasurableSet S) (hPS : P Sᶜ = 0) {B lam₂ : ℝ} (C_A R_A : ℝ) (hB : 0 ≤ B)
    (hlam₂ : 0 ≤ lam₂) (hCA : 0 ≤ C_A) {ℒ 𝒜 : Set (α → ℝ)} {g : α → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ y ∈ S, |g y| ≤ B)
    (hsep_ℒ : IsSeparableMeasurableClass S ℒ) (hsep_𝒜 : IsSeparableMeasurableClass S 𝒜)
    (hsub : ℒ ⊆ lam₂ • classSq (𝒜 + {fun y ↦ -g y})) (hbdd_𝒜 : ∀ h ∈ 𝒜, ∀ y ∈ S, |h y| ≤ C_A * B)
    (h𝒜_rc : popRademacher nBar P 𝒜 ≤ R_A * B / √(nBar : ℝ)) :
    popRademacher nBar P ℒ ≤ lam₂ * 4 * (1 + C_A) * (1 + R_A) * B ^ 2 / √(nBar : ℝ) := by
  have hsep_g := IsSeparableMeasurableClass.singleton (S := S) hg_meas.neg
  have hbdd_g : ∀ h ∈ ({fun y ↦ -g y} : Set (α → ℝ)), ∀ y ∈ S, |h y| ≤ B :=
    fun _ h y hy ↦ by rw [Set.mem_singleton_iff.mp h]; simpa using hg_bdd y hy
  have hbdd_sum : ∀ h ∈ 𝒜 + {fun y ↦ -g y}, ∀ y ∈ S, |h y| ≤ (1 + C_A) * B :=
    fun _ ⟨f₁, hf₁, f₂, hf₂, h⟩ y hy ↦
      h ▸ (abs_add_le _ _).trans (by linarith [hbdd_𝒜 f₁ hf₁ y hy, hbdd_g f₂ hf₂ y hy])
  have hmono := popRademacher_mono nBar hS hPS hsub hsep_ℒ ((hsep_𝒜.add hsep_g).sq.smul lam₂)
    (M := lam₂ * ((1 + C_A) * B) ^ 2) (by positivity) fun h hh y hy ↦ by
      simpa [abs_of_nonneg hlam₂] using bdd_smul_set lam₂ (bdd_classSq hbdd_sum) h hh y hy
  rw [popRademacher_smul, abs_of_nonneg hlam₂] at hmono
  have hsum_rc : popRademacher nBar P (𝒜 + {fun y ↦ -g y}) ≤ (1 + R_A) * B / √(nBar : ℝ) :=
    ((popRademacher_add_le nBar hS hPS hsep_𝒜 hsep_g (by positivity) hbdd_𝒜 hB hbdd_g).trans
      (add_le_add h𝒜_rc (popRademacher_singleton_le hnBar hS hPS hg_meas.neg hB
        fun y hy ↦ by simpa using hg_bdd y hy))).trans_eq (by ring)
  exact (hmono.trans (mul_le_mul_of_nonneg_left ((popRademacher_sq_le nBar hS hPS
    (hsep_𝒜.add hsep_g) (by positivity) hbdd_sum).trans
    (mul_le_mul_of_nonneg_left hsum_rc (by positivity))) hlam₂)).trans_eq (by ring)

private theorem popRademacher_intLoss_box_le {n : ℕ} (hd : 0 < d) (hn : 0 < n) (m : ℕ)
    {S : Set (RVec d)} (hS : MeasurableSet S) (hPS : μInt d Sᶜ = 0)
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B B₁ : ℝ} {B₂ : Fin d → ℝ} (hB : 0 ≤ B)
    (hB₁ : B₁ ≤ B) (hB₂ : ∀ j : Fin d, B₂ j ≤ B) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁)
    {f : RVec d → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x ∈ S, |f x| ≤ B) (c : ℝ)
    (hc : |c| ≤ 1) :
    popRademacher n (μInt d) {h | ∃ φ ∈ scalarNetClass d m σ B₁, ∃ ψ ∈ vecNetClass d m σ B₂,
        h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-classicalDiv ψ x + c * φ x - f x) ^ 2} ≤
      (4 * (d : ℝ) * (2 + 8 * l₀ + 8 * l₁) * (2 + (16 * l₁ + 16 * l₂) *
          (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) +
        lam₁ * 4 * (3 + 8 * l₀ + 8 * (d : ℝ) * l₁) * (3 + (16 * l₁ + 16 * (d : ℝ) * l₂) *
          (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1))) * B ^ 2 / √(n : ℝ) := by
  obtain ⟨hl₀, hl₁, hl₂, _, _, _⟩ := admissible_bounds hσ
  let V_B := scalarNetClass d m σ B; let W_B := vecNetClass d m σ (fun _ ↦ B)
  let 𝒟 := classicalDiv '' W_B; let 𝒜 := (-1 : ℝ) • 𝒟 + c • V_B
  let ℒg : Set (RVec d → ℝ) := {h | ∃ φ ∈ V_B, ∃ ψ ∈ W_B, h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2}
  let ℒe := lam₁ • classSq (𝒜 + {fun x ↦ -f x}); let C_A := 2 + 8 * l₀ + 8 * (d : ℝ) * l₁
  let R_A := 2 + (16 * l₁ + 16 * (d : ℝ) * l₂) * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)
  have hsub : {h | ∃ φ ∈ scalarNetClass d m σ B₁, ∃ ψ ∈ vecNetClass d m σ B₂,
      h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-classicalDiv ψ x + c * φ x - f x) ^ 2} ⊆
      ℒg + ℒe := fun _ ⟨φ, hφ, ψ, hψ, h⟩ ↦
    ⟨_, ⟨φ, scalarNetClass_mono hB₁ hφ, ψ, vecNetClass_mono hB₂ hψ, rfl⟩, _,
      ⟨_, mem_classSq_iff.mpr ⟨_, Set.add_mem_add (Set.add_mem_add (Set.smul_mem_smul_set
        ⟨ψ, vecNetClass_mono hB₂ hψ, rfl⟩) (Set.smul_mem_smul_set (scalarNetClass_mono hB₁ hφ)))
        rfl, rfl⟩, rfl⟩,
      (funext fun x ↦ by dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring).trans h.symm⟩
  have hsep_𝒟 :=
    isSeparableMeasurableClass_classicalDiv_vecNetClass (m := m) hσ.contDiff S (fun _ ↦ B)
  have hsep_V := isSeparableMeasurableClass_scalarNetClass (m := m) hσ.contDiff.continuous S B
  have hsep_𝒜 : IsSeparableMeasurableClass S 𝒜 := (hsep_𝒟.smul _).add (hsep_V.smul c)
  have hsep_ℒg :=
    isSeparableMeasurableClass_gradDiffSq (d := d) (m := m) hσ.contDiff S B (fun _ ↦ B)
  have hsep_ℒe := (hsep_𝒜.add (IsSeparableMeasurableClass.singleton hf_meas.neg)).sq.smul lam₁
  have hbdd_n𝒟 : ∀ h ∈ (-1 : ℝ) • 𝒟, ∀ x ∈ S, |h x| ≤ 8 * (d : ℝ) * l₁ * B :=
    fun _ ⟨_, ⟨_, hψ, e⟩, e2⟩ x hx ↦ let ⟨_, hΘ, e1⟩ := mem_vecNetClass_iff.mp hψ
      e2 ▸ e ▸ e1 ▸ by simpa [abs_neg] using
        abs_classicalDiv_evalVecTwoLayer_le hσ (fun _ ↦ le_rfl) hΘ (hS_box x hx)
  have hbdd_cV : ∀ h ∈ c • V_B, ∀ x ∈ S, |h x| ≤ (2 + 8 * l₀) * B :=
    fun _ ⟨_, hφ, e⟩ x hx ↦ let ⟨_, hθ, e1⟩ := mem_scalarNetClass_iff.mp hφ
      e ▸ e1 ▸ by simpa [abs_mul] using
        (mul_le_mul hc (abs_evalScalarTwoLayer_le hσ hθ (hS_box x hx)) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
  have hbdd_𝒜 : ∀ h ∈ 𝒜, ∀ x ∈ S, |h x| ≤ C_A * B := fun _ ⟨f₁, hf₁, f₂, hf₂, h⟩ x hx ↦ h ▸
    (abs_add_le _ _).trans (by dsimp [C_A]; linarith [hbdd_n𝒟 f₁ hf₁ x hx, hbdd_cV f₂ hf₂ x hx])
  have hbdd_ℒg : ∀ h ∈ ℒg, ∀ x ∈ S, |h x| ≤ (d : ℝ) * ((2 + 8 * l₀ + 8 * l₁) * B) ^ 2 :=
    fun _ ⟨_, hφ, _, hψ, e⟩ x hx ↦ let ⟨_, hθ, e1⟩ := mem_scalarNetClass_iff.mp hφ
      let ⟨_, hΘ, e2⟩ := mem_vecNetClass_iff.mp hψ
      e ▸ e1 ▸ e2 ▸ (abs_of_nonneg (sq_nonneg _)).trans_le
        (abs_gradDiff_sq_le hσ le_rfl (fun _ ↦ le_rfl) hθ hΘ (hS_box x hx))
  have hbdd_sub : ∀ h ∈ 𝒜 + {fun x ↦ -f x}, ∀ x ∈ S, |h x| ≤ (1 + C_A) * B :=
    fun _ ⟨f₁, hf₁, f₂, hf₂, e⟩ x hx ↦ e ▸ (abs_add_le _ _).trans (by
      rw [Set.mem_singleton_iff.mp hf₂]; simp only [abs_neg]
      linarith [hbdd_𝒜 f₁ hf₁ x hx, hf_bdd x hx])
  have hbdd_ℒe : ∀ h ∈ ℒe, ∀ x ∈ S, |h x| ≤ lam₁ * ((1 + C_A) * B) ^ 2 := fun h hh x hx ↦
    (bdd_smul_set lam₁ (bdd_classSq hbdd_sub) h hh x hx).trans_eq (by rw [abs_of_nonneg hlam₁])
  have ha := popRademacher_add_le n hS hPS (hsep_𝒟.smul (-1 : ℝ)) (hsep_V.smul c)
    (by positivity) hbdd_n𝒟 (by positivity) hbdd_cV
  rw [popRademacher_smul, abs_neg, abs_one, one_mul, popRademacher_smul] at ha
  have h𝒜_rc : popRademacher n (μInt d) 𝒜 ≤ R_A * B / √(n : ℝ) :=
    (ha.trans (add_le_add (popRademacher_classicalDiv_vecNetClass_le hd hn m hS hPS hS_box hσ hB)
      ((mul_le_of_le_one_left (integral_nonneg fun _ ↦ absEmpiricalRademacherComplexity_nonneg _ _)
        hc).trans (popRademacher_scalarNetClass_le hd hn m hS hPS hS_box hσ hB)))).trans_eq
      (by dsimp [R_A]; ring)
  exact ((popRademacher_mono n hS hPS hsub
    (isSeparableMeasurableClass_intLoss_aux (m := m) hσ.contDiff S hf_meas c lam₁ B₁ B₂)
    (hsep_ℒg.add hsep_ℒe) (M := (d : ℝ) * ((2 + 8 * l₀ + 8 * l₁) * B) ^ 2 +
      lam₁ * ((1 + C_A) * B) ^ 2) (by positivity) fun _ ⟨f₁, hf₁, f₂, hf₂, h⟩ x hx ↦
        h ▸ (abs_add_le _ _).trans (add_le_add (hbdd_ℒg f₁ hf₁ x hx) (hbdd_ℒe f₂ hf₂ x hx))).trans
    ((popRademacher_add_le n hS hPS hsep_ℒg hsep_ℒe (by positivity) hbdd_ℒg (by positivity)
      hbdd_ℒe).trans (add_le_add (popRademacher_gradPenalty_le hd hn m hS hPS hS_box hσ hB)
      (popRademacher_lam_sq_sub_le n hn hS hPS C_A R_A hB hlam₁ (by positivity) hf_meas hf_bdd
        hsep_ℒe hsep_𝒜 Subset.rfl hbdd_𝒜 h𝒜_rc)))).trans_eq (by dsimp [C_A, R_A]; ring)

private lemma mul_inv_sqrt_nBar_le {n nBar : ℕ} (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) {C : ℝ} (hC : 0 ≤ C) : C / √(nBar : ℝ) ≤ C * (d : ℝ) / √(n : ℝ) :=
  have hsqrt : √(n : ℝ) ≤ (d : ℝ) * √(nBar : ℝ) :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hn_le : (n : ℝ) ≤ (d : ℝ) ^ 2 * (nBar : ℝ))).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg d)])
  have hinv : (1 : ℝ) / √(nBar : ℝ) ≤ (d : ℝ) / √(n : ℝ) :=
    (div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnBar))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr (by simpa using hsqrt)
  (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hinv hC).trans_eq (by ring))
private lemma unitCube_subset_support {P : Measure (RVec d)} (hP : P (unitClosedCube d)ᶜ = 0)
    {f : RVec d → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_ae : ∀ᵐ x ∂P, |f x| ≤ B) :
    ∃ S : Set (RVec d), MeasurableSet S ∧ P Sᶜ = 0 ∧
      (∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) ∧ (∀ x ∈ S, |f x| ≤ B) :=
  ⟨unitClosedCube d ∩ {x | |f x| ≤ B}, (measurableSet_unitClosedCube d).inter
    (measurableSet_le (continuous_abs.measurable.comp hf_meas) measurable_const),
    by rw [compl_inter]; exact measure_union_null hP (ae_iff.mp hf_ae),
    fun _ hx j ↦ abs_coord_le_one_of_mem_unitClosedCube hx.1 j, fun _ hx ↦ hx.2⟩

private theorem popRademacher_coupled_loss_box_ae_le {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B B₁ : ℝ} {B₂ : Fin d → ℝ} (hB : 0 ≤ B)
    (hB₁ : B₁ ≤ B) (hB₂ : ∀ j : Fin d, B₂ j ≤ B) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) {f : RVec d → ℝ} (hf_meas : Measurable f)
    (hf_ae : ∀ᵐ x ∂μInt d, |f x| ≤ B) (c : ℝ) (hc : |c| ≤ 1) {g : RVec d → ℝ}
    (hg_meas : Measurable g) (hg_ae : ∀ᵐ y ∂μBdry d, |g y| ≤ B) (𝒜₁ 𝒜 : Set (RVec d → ℝ))
    (h𝒜 : 𝒜₁ ⊆ 𝒜) (C_A R_A : ℝ) (hCA : 0 ≤ C_A) (hRA : 0 ≤ R_A)
    (hc1 : 1 + C_A ≤ 1 + (d : ℝ) * (2 + 8 * l₀))
    (hc2 : 1 + R_A ≤ 1 + 2 * (d : ℝ) *
      (2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)))
    (h𝒜_props : ∀ S : Set (RVec d), MeasurableSet S → μBdry d Sᶜ = 0 →
      (∀ y ∈ S, ∀ j : Fin d, |y j| ≤ 1) → IsSeparableMeasurableClass S 𝒜₁ ∧
        IsSeparableMeasurableClass S 𝒜 ∧ (∀ h ∈ 𝒜, ∀ y ∈ S, |h y| ≤ C_A * B) ∧
        popRademacher nBar (μBdry d) 𝒜 ≤ R_A * B / √(nBar : ℝ)) :
    popRademacher n (μInt d) {h | ∃ φ ∈ scalarNetClass d m σ B₁, ∃ ψ ∈ vecNetClass d m σ B₂,
        h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-classicalDiv ψ x + c * φ x - f x) ^ 2} +
      popRademacher nBar (μBdry d) ((fun (h : RVec d → ℝ) y ↦ lam₂ * (h y - g y) ^ 2) '' 𝒜₁) ≤
      rcLossConst d l₀ l₁ l₂ lam₁ lam₂ * B ^ 2 / √(n : ℝ) := by
  have := isProbabilityMeasure_unitCubeBoundaryProbMeasure hd
  obtain ⟨hl₀, hl₁, _, _, _, _⟩ := admissible_bounds hσ
  obtain ⟨S_i, hSi, hPi, hSi_box, hf_Si⟩ :=
    unitCube_subset_support (unitCubeInteriorProbMeasure_compl_unitClosedCube d) hf_meas hf_ae
  obtain ⟨S_b, hSb, hPb, hSb_box, hg_Sb⟩ :=
    unitCube_subset_support (unitCubeBoundaryProbMeasure_compl_unitClosedCube d) hg_meas hg_ae
  obtain ⟨hsep_A1, hsep_A, hbdd_A, hrc_A⟩ := h𝒜_props S_b hSb hPb hSb_box
  have hrc_B := popRademacher_lam_sq_sub_le nBar hnBar hSb hPb C_A R_A hB hlam₂ hCA hg_meas hg_Sb
    (isSeparableMeasurableClass_lam_sq_sub hsep_A hg_meas lam₂) hsep_A
    (fun _ ⟨h, hh, e⟩ ↦ ⟨_, mem_classSq_iff.mpr ⟨_, Set.add_mem_add hh rfl, rfl⟩,
      e ▸ funext fun y ↦ by dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring⟩)
    hbdd_A hrc_A
  have h2_raw := (popRademacher_mono nBar hSb hPb (image_mono h𝒜)
    (isSeparableMeasurableClass_lam_sq_sub hsep_A1 hg_meas lam₂)
    (isSeparableMeasurableClass_lam_sq_sub hsep_A hg_meas lam₂) (M := lam₂ * ((1 + C_A) * B) ^ 2)
    (by positivity) fun _ ⟨h, hh, heq⟩ y hy ↦ by
      simpa using heq ▸ (abs_lam_sq_sub_le (lam₂ := lam₂) (hbdd_A h hh y hy)
        (hg_Sb y hy)).trans_eq (by rw [abs_of_nonneg hlam₂]; ring)).trans hrc_B
  have h1ca : 0 ≤ 1 + C_A := by positivity
  have h1ra : 0 ≤ 1 + R_A := by positivity
  have h2_le : popRademacher nBar (μBdry d)
        ((fun (h : RVec d → ℝ) y ↦ lam₂ * (h y - g y) ^ 2) '' 𝒜₁) ≤
      lam₂ * 4 * (1 + (d : ℝ) * (2 + 8 * l₀)) * (1 + 2 * (d : ℝ) *
        (2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1))) * B ^ 2 / √(nBar : ℝ) :=
    h2_raw.trans (by gcongr)
  exact (add_le_add
    (popRademacher_intLoss_box_le hd hn m hSi hPi hSi_box hσ hB hB₁ hB₂ hlam₁ hf_meas hf_Si c hc)
    (h2_le.trans (mul_inv_sqrt_nBar_le hn hnBar hn_le (by positivity)))).trans_eq
    (by rw [rcLossConst_def]; ring)

private theorem popRademacher_neumann_loss_box_ae_le {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B B₁ : ℝ} {B₂ : Fin d → ℝ} (hB : 0 ≤ B)
    (hB₁ : B₁ ≤ B) (hB₂ : ∀ j : Fin d, B₂ j ≤ B) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) {f g₁ : RVec d → ℝ} (hf_meas : Measurable f)
    (hf_ae : ∀ᵐ x ∂μInt d, |f x| ≤ B) (hg₁_meas : Measurable g₁)
    (hg₁_ae : ∀ᵐ y ∂μBdry d, |g₁ y| ≤ B) :
    popRademacher n (μInt d)
        (neumannIntLossClass f lam₁ (scalarNetClass d m σ B₁) (vecNetClass d m σ B₂)) +
      popRademacher nBar (μBdry d)
        (neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂ (vecNetClass d m σ B₂)) ≤
      rcLossConst d l₀ l₁ l₂ lam₁ lam₂ * B ^ 2 / √(n : ℝ) := by
  have : IsProbabilityMeasure (μBdry d) := isProbabilityMeasure_unitCubeBoundaryProbMeasure hd
  obtain ⟨hl₀, hl₁, _, _, _, _⟩ := admissible_bounds hσ
  rw [show neumannIntLossClass f lam₁ (scalarNetClass d m σ B₁) (vecNetClass d m σ B₂) =
      {h | ∃ φ ∈ scalarNetClass d m σ B₁, ∃ ψ ∈ vecNetClass d m σ B₂,
        h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-classicalDiv ψ x + 1 * φ x - f x) ^ 2} by
    simp only [neumannIntLossClass_def, neumannIntLossDensity_def, pointwiseDiv_eq_classicalDiv,
      one_mul],
    show neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂ (vecNetClass d m σ B₂) =
      (fun (h : RVec d → ℝ) y ↦ lam₂ * (h y - g₁ y) ^ 2) ''
        ((fun (ψ : RVec d → RVec d) y ↦ ⟪ψ y, unitCubeOuterNormal d y⟫_ℝ) ''
          vecNetClass d m σ B₂) by ext h; simp [neumannBdryLossDensity_def, eq_comm]]
  exact popRademacher_coupled_loss_box_ae_le hd hn hnBar hn_le m hσ hB hB₁ hB₂ hlam₁ hlam₂
    hf_meas hf_ae 1 (by norm_num) hg₁_meas hg₁_ae _ _ (image_mono (vecNetClass_mono hB₂))
    ((d : ℝ) * (2 + 8 * l₀))
    (2 * (d : ℝ) * (2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1))) (by positivity)
    (by positivity) le_rfl le_rfl fun S hSb hPb hS_box ↦
      ⟨isSeparableMeasurableClass_inner_vecNetClass (m := m) hσ.contDiff.continuous S _
        (measurable_unitCubeOuterNormal d),
      isSeparableMeasurableClass_inner_vecNetClass (m := m) hσ.contDiff.continuous S _
        (measurable_unitCubeOuterNormal d),
      fun _ ⟨_, hψ, e⟩ y hy ↦ let ⟨_, hΘ, e1⟩ := mem_vecNetClass_iff.mp hψ
        e ▸ e1 ▸ abs_inner_vecNet_le hσ (fun _ ↦ le_rfl) hS_box
          (fun y _ j ↦ abs_unitCubeOuterNormal_coord_le_one d y j) hΘ hy,
      popRademacher_inner_vecNetClass_le_bound hd hnBar m hSb hPb hS_box hσ hB
        (measurable_unitCubeOuterNormal d) fun y _ j ↦ abs_unitCubeOuterNormal_coord_le_one d y j⟩

private theorem popRademacher_dirichlet_loss_box_ae_le {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B B₁ : ℝ} {B₂ : Fin d → ℝ} (hB : 0 ≤ B)
    (hB₁ : B₁ ≤ B) (hB₂ : ∀ j : Fin d, B₂ j ≤ B) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) {f g₂ : RVec d → ℝ} (hf_meas : Measurable f)
    (hf_ae : ∀ᵐ x ∂μInt d, |f x| ≤ B) (hg₂_meas : Measurable g₂)
    (hg₂_ae : ∀ᵐ y ∂μBdry d, |g₂ y| ≤ B) :
    popRademacher n (μInt d)
        (dirichletIntLossClass f lam₁ (scalarNetClass d m σ B₁) (vecNetClass d m σ B₂)) +
      popRademacher nBar (μBdry d)
        (dirichletBdryLossClass g₂ lam₂ (scalarNetClass d m σ B₁)) ≤
      rcLossConst d l₀ l₁ l₂ lam₁ lam₂ * B ^ 2 / √(n : ℝ) := by
  have : IsProbabilityMeasure (μBdry d) := isProbabilityMeasure_unitCubeBoundaryProbMeasure hd
  obtain ⟨hl₀, hl₁, _, _, _, _⟩ := admissible_bounds hσ
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL_p : 0 ≤ 2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1) := by positivity
  rw [show dirichletIntLossClass f lam₁ (scalarNetClass d m σ B₁) (vecNetClass d m σ B₂) =
      {h | ∃ φ ∈ scalarNetClass d m σ B₁, ∃ ψ ∈ vecNetClass d m σ B₂,
        h = fun x ↦ ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-classicalDiv ψ x + 0 * φ x - f x) ^ 2} by
    simp only [dirichletIntLossClass_def, dirichletIntLossDensity_def,
      pointwiseDiv_eq_classicalDiv, zero_mul, add_zero],
    show dirichletBdryLossClass g₂ lam₂ (scalarNetClass d m σ B₁) =
      (fun (h : RVec d → ℝ) y ↦ lam₂ * (h y - g₂ y) ^ 2) '' scalarNetClass d m σ B₁ by
      ext h; simp [dirichletBdryLossDensity_def, eq_comm]]
  exact popRademacher_coupled_loss_box_ae_le hd hn hnBar hn_le m hσ hB hB₁ hB₂ hlam₁ hlam₂
    hf_meas hf_ae 0 (by norm_num) hg₂_meas hg₂_ae _ _ (scalarNetClass_mono hB₁) (2 + 8 * l₀)
    (2 + 16 * l₁ * (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1)) (by positivity)
    (by positivity) (by nlinarith)
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * (d : ℝ)) hL_p])
    fun S hSb hPb hS_box ↦
      ⟨isSeparableMeasurableClass_scalarNetClass (m := m) hσ.contDiff.continuous S B₁,
      isSeparableMeasurableClass_scalarNetClass (m := m) hσ.contDiff.continuous S B,
      fun _ hφ y hy ↦ let ⟨_, hθ, e⟩ := mem_scalarNetClass_iff.mp hφ
        e ▸ abs_evalScalarTwoLayer_le hσ hθ (hS_box y hy),
      popRademacher_scalarNetClass_le hd hnBar m hSb hPb hS_box hσ hB⟩

private lemma requ_barron_box_bounds {u : RVec d → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (RVec d)) 4 u) :
    let Ω : Set (RVec d) := unitCubeOpens d; let B := barronNorm Ω 4 u
    0 ≤ B ∧ barronNorm3 Ω u ≤ B ∧ ∀ j : Fin d, barronNorm3 Ω (fun x ↦ ∇ u x j) ≤ B := by
  intro Ω B; have hgrad := (memVecBarron_gradient_of_memBarron_add_one (Ω := unitCubeOpens d)
    (s := 3) (by norm_num) ((by norm_num : (3 : ℝ) + 1 = 4).symm ▸ hu)).2
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at hgrad
  exact ⟨barronNorm_nonneg Ω 4 u, barronNorm_mono (by norm_num) hu,
    fun j ↦ (barronNorm_coord_le_vecBarronNorm Ω 3 (∇ u) j).trans hgrad⟩
private lemma ae_int_of_bdd {f : RVec d → ℝ} {B : ℝ} (hf : ∀ x ∈ unitClosedCube d, |f x| ≤ B) :
    ∀ᵐ x ∂μInt d, |f x| ≤ B :=
  (ae_iff.mpr (unitCubeInteriorProbMeasure_compl_unitClosedCube d)).mono hf
private lemma ae_bdry_of_bdd {g : RVec d → ℝ} {B : ℝ} (hg : ∀ y ∈ unitClosedCube d, |g y| ≤ B) :
    ∀ᵐ y ∂μBdry d, |g y| ≤ B :=
  (ae_iff.mpr (unitCubeBoundaryProbMeasure_compl_unitClosedCube d)).mono hg

/-- Combined interior + boundary Neumann Rademacher bound (`lem::rc_of_neumann`, a.e. form). -/
theorem popRademacher_neumann_loss_ae_le {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B lam₁ lam₂ : ℝ} (hB : 0 ≤ B)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {f g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d, |f x| ≤ B)
    (hg₁_meas : Measurable g₁) (hg₁_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d, |g₁ y| ≤ B) :
    popRademacher n (unitCubeInteriorProbMeasure d)
        (neumannIntLossClass f lam₁ (scalarNetClass d m σ B) (vecNetClass d m σ (fun _ ↦ B))) +
      popRademacher nBar (unitCubeBoundaryProbMeasure d)
        (neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂ (vecNetClass d m σ (fun _ ↦ B))) ≤
      rcLossConst d l₀ l₁ l₂ lam₁ lam₂ * B ^ 2 / √(n : ℝ) :=
  popRademacher_neumann_loss_box_ae_le hd hn hnBar hn_le m hσ hB le_rfl (fun _ ↦ le_rfl)
    hlam₁ hlam₂ hf_meas hf_ae hg₁_meas hg₁_ae
/-- **Lemma 4.7 (`lem::rc_of_neumann`)** for general two-layer network classes on $[0, 1]^d$. -/
theorem popRademacher_neumann_loss_le {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B lam₁ lam₂ : ℝ} (hB : 0 ≤ B)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {f g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x ∈ unitClosedCube d, |f x| ≤ B)
    (hg₁_meas : Measurable g₁) (hg₁_bdd : ∀ y ∈ unitClosedCube d, |g₁ y| ≤ B) :
    popRademacher n (unitCubeInteriorProbMeasure d)
        (neumannIntLossClass f lam₁ (scalarNetClass d m σ B) (vecNetClass d m σ (fun _ ↦ B))) +
      popRademacher nBar (unitCubeBoundaryProbMeasure d)
        (neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂ (vecNetClass d m σ (fun _ ↦ B))) ≤
      rcLossConst d l₀ l₁ l₂ lam₁ lam₂ * B ^ 2 / √(n : ℝ) :=
  popRademacher_neumann_loss_ae_le hd hn hnBar hn_le m hσ hB hlam₁ hlam₂ hf_meas
    (ae_int_of_bdd hf_bdd) hg₁_meas (ae_bdry_of_bdd hg₁_bdd)
/-- Combined interior + boundary Dirichlet Rademacher bound under a.e. $L^\infty$ bounds. -/
theorem popRademacher_dirichlet_loss_ae_le {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B lam₁ lam₂ : ℝ} (hB : 0 ≤ B)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {f g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d, |f x| ≤ B)
    (hg₂_meas : Measurable g₂) (hg₂_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d, |g₂ y| ≤ B) :
    popRademacher n (unitCubeInteriorProbMeasure d)
        (dirichletIntLossClass f lam₁ (scalarNetClass d m σ B) (vecNetClass d m σ (fun _ ↦ B))) +
      popRademacher nBar (unitCubeBoundaryProbMeasure d)
        (dirichletBdryLossClass g₂ lam₂ (scalarNetClass d m σ B)) ≤
      rcLossConst d l₀ l₁ l₂ lam₁ lam₂ * B ^ 2 / √(n : ℝ) :=
  popRademacher_dirichlet_loss_box_ae_le hd hn hnBar hn_le m hσ hB le_rfl (fun _ ↦ le_rfl)
    hlam₁ hlam₂ hf_meas hf_ae hg₂_meas hg₂_ae
/-- **Lemma 4.7 (`lem::rc_of_neumann`, Dirichlet)** for general network classes on $[0, 1]^d$. -/
theorem popRademacher_dirichlet_loss_le {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {B lam₁ lam₂ : ℝ} (hB : 0 ≤ B)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {f g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x ∈ unitClosedCube d, |f x| ≤ B)
    (hg₂_meas : Measurable g₂) (hg₂_bdd : ∀ y ∈ unitClosedCube d, |g₂ y| ≤ B) :
    popRademacher n (unitCubeInteriorProbMeasure d)
        (dirichletIntLossClass f lam₁ (scalarNetClass d m σ B) (vecNetClass d m σ (fun _ ↦ B))) +
      popRademacher nBar (unitCubeBoundaryProbMeasure d)
        (dirichletBdryLossClass g₂ lam₂ (scalarNetClass d m σ B)) ≤
      rcLossConst d l₀ l₁ l₂ lam₁ lam₂ * B ^ 2 / √(n : ℝ) :=
  popRademacher_dirichlet_loss_ae_le hd hn hnBar hn_le m hσ hB hlam₁ hlam₂ hf_meas
    (ae_int_of_bdd hf_bdd) hg₂_meas (ae_bdry_of_bdd hg₂_bdd)
/-- **Lemma 4.7 (`lem::rc_of_neumann`)** for ReQU Barron classes under a.e. bounds. -/
theorem lem_rc_of_neumann_ae {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {f g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hg₁_meas : Measurable g₁) (hg₁_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₁ y| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := unitCubeOpens d; let B := barronNorm Ω 4 u
    popRademacher n (unitCubeInteriorProbMeasure d)
        (neumannIntLossClass f lam₁ (scalarReQUClass Ω m u) (vecReQUClass Ω m (∇ u))) +
      popRademacher nBar (unitCubeBoundaryProbMeasure d)
        (neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂ (vecReQUClass Ω m (∇ u))) ≤
      rcLossConst d ((√(d : ℝ) + 1) ^ 2) (2 * (√(d : ℝ) + 1)) 2 lam₁ lam₂ * B ^ 2 / √(n : ℝ) := by
  intro Ω B; obtain ⟨hB, hB₁, hB₂⟩ := requ_barron_box_bounds hu
  simpa only [scalarReQUClass_def, vecReQUClass_def] using
    popRademacher_neumann_loss_box_ae_le hd hn hnBar hn_le m (isAdmissibleActivation_requ d)
      hB hB₁ hB₂ hlam₁ hlam₂ hf_meas hf_ae hg₁_meas hg₁_ae
/-- **Lemma 4.7 (`lem::rc_of_neumann`)** for ReQU Barron classes on $(0, 1)^d$. -/
theorem lem_rc_of_neumann {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {f g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x ∈ unitClosedCube d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hg₁_meas : Measurable g₁) (hg₁_bdd : ∀ y ∈ unitClosedCube d,
      |g₁ y| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := unitCubeOpens d; let B := barronNorm Ω 4 u
    popRademacher n (unitCubeInteriorProbMeasure d)
        (neumannIntLossClass f lam₁ (scalarReQUClass Ω m u) (vecReQUClass Ω m (∇ u))) +
      popRademacher nBar (unitCubeBoundaryProbMeasure d)
        (neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂ (vecReQUClass Ω m (∇ u))) ≤
      rcLossConst d ((√(d : ℝ) + 1) ^ 2) (2 * (√(d : ℝ) + 1)) 2 lam₁ lam₂ * B ^ 2 / √(n : ℝ) :=
  lem_rc_of_neumann_ae hd hn hnBar hn_le m hu hlam₁ hlam₂ hf_meas (ae_int_of_bdd hf_bdd)
    hg₁_meas (ae_bdry_of_bdd hg₁_bdd)
/-- **Lemma 4.7 (`lem::rc_of_neumann`, Dirichlet)** for ReQU Barron classes under a.e. bounds. -/
theorem lem_rc_of_dirichlet_ae {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {f g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hg₂_meas : Measurable g₂) (hg₂_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₂ y| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := unitCubeOpens d; let B := barronNorm Ω 4 u
    popRademacher n (unitCubeInteriorProbMeasure d)
        (dirichletIntLossClass f lam₁ (scalarReQUClass Ω m u) (vecReQUClass Ω m (∇ u))) +
      popRademacher nBar (unitCubeBoundaryProbMeasure d)
        (dirichletBdryLossClass g₂ lam₂ (scalarReQUClass Ω m u)) ≤
      rcLossConst d ((√(d : ℝ) + 1) ^ 2) (2 * (√(d : ℝ) + 1)) 2 lam₁ lam₂ * B ^ 2 / √(n : ℝ) := by
  intro Ω B; obtain ⟨hB, hB₁, hB₂⟩ := requ_barron_box_bounds hu
  simpa only [scalarReQUClass_def, vecReQUClass_def] using
    popRademacher_dirichlet_loss_box_ae_le hd hn hnBar hn_le m (isAdmissibleActivation_requ d)
      hB hB₁ hB₂ hlam₁ hlam₂ hf_meas hf_ae hg₂_meas hg₂_ae
/-- **Lemma 4.7 (`lem::rc_of_neumann`, Dirichlet)** for ReQU Barron classes on $(0, 1)^d$. -/
theorem lem_rc_of_dirichlet {n nBar : ℕ} (hd : 0 < d) (hn : 0 < n) (hnBar : 0 < nBar)
    (hn_le : n ≤ d ^ 2 * nBar) (m : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {f g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x ∈ unitClosedCube d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hg₂_meas : Measurable g₂) (hg₂_bdd : ∀ y ∈ unitClosedCube d,
      |g₂ y| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := unitCubeOpens d; let B := barronNorm Ω 4 u
    popRademacher n (unitCubeInteriorProbMeasure d)
        (dirichletIntLossClass f lam₁ (scalarReQUClass Ω m u) (vecReQUClass Ω m (∇ u))) +
      popRademacher nBar (unitCubeBoundaryProbMeasure d)
        (dirichletBdryLossClass g₂ lam₂ (scalarReQUClass Ω m u)) ≤
      rcLossConst d ((√(d : ℝ) + 1) ^ 2) (2 * (√(d : ℝ) + 1)) 2 lam₁ lam₂ * B ^ 2 / √(n : ℝ) :=
  lem_rc_of_dirichlet_ae hd hn hnBar hn_le m hu hlam₁ hlam₂ hf_meas (ae_int_of_bdd hf_bdd)
    hg₂_meas (ae_bdry_of_bdd hg₂_bdd)
end LossFunctionClasses

end Papers.arxiv_2206_07474
