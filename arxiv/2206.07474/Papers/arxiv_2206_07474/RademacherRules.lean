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

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Rademacher Complexity Calculation Rules, Linear Classes, and Quadrature Error

Empirical and population Rademacher complexity calculus on probability spaces supported on a
measurable domain $S$, separable measurable function-class permanence, Massart bounds for affine
and homogeneous Euclidean linear classes on $[-1, 1]^d$, and Gini–Vapnik–Chervonenkis Monte Carlo
quadrature symmetrization.

## Main declarations

- `Papers.arxiv_2206_07474.empiricalRademacher`, `Papers.arxiv_2206_07474.popRademacher`:
  `Fin n`-indexed empirical and population Rademacher complexity specializations of
  `ProbabilityTheory.absEmpiricalRademacherComplexity` and
  `ProbabilityTheory.absPopulationRademacherComplexity`.
- `Papers.arxiv_2206_07474.classComp`, `Papers.arxiv_2206_07474.classSq`,
  `Papers.arxiv_2206_07474.constBallClass`, `Papers.arxiv_2206_07474.supNormOn`,
  `Papers.arxiv_2206_07474.classSupNormOn`, `Papers.arxiv_2206_07474.IsUniformlyBoundedOn`:
  post-composition, pointwise squaring, constant-offset balls, and domain supremum envelopes.
- `Papers.arxiv_2206_07474.IsSeparableMeasurableClass`: pointwise-on-$S$ countably approximable
  measurable function classes, permanence rules (`of_continuous_param`, `add`, `finsetSum`, `smul`,
  `comp_continuous`, `sq`, `mul`, `union`, `comp_kernel`, `pointwise_mul_measurable`), and
  countable-indicator skeleton bridges.
- `Papers.arxiv_2206_07474.popRademacher_add_le`, `popRademacher_finsetSum_le`,
  `popRademacher_smul`, `popRademacher_singleton_le`, `popRademacher_const_ball_le`,
  `popRademacher_comp_lipschitz_le`, `popRademacher_coord_lipschitz_le`,
  `popRademacher_mul_bounded_fn_le`, `popRademacher_sq_le`, `popRademacher_sq_le_supNormOn`,
  `popRademacher_mul_le`, `popRademacher_mul_le_supNormOn`: Rademacher calculation rules.
- `Papers.arxiv_2206_07474.linearHomogBallClass`, `linearTransBallClass`,
  `linearTransSphereClass`, `popRademacher_linearHomogBallClass_le`,
  `popRademacher_linearTransBallClass_le`, `popRademacher_linearTransSphereClass_le`,
  `gt_unadjusted_log_bound_linearTransSphereClass_dim_one`: Euclidean linear-class Massart bounds
  on $[-1, 1]^d$ and $d = 1, n = 1$ uniform-cube sharpness witness.
- `Papers.arxiv_2206_07474.quadrature_error_le`, `quadrature_error_comp_loss_le`,
  `quadrature_error_image_le`, `unitCubeProbMeasure_quadrature_nonvacuity`: Monte Carlo quadrature
  symmetrization bounds and intended-domain non-vacuity verification on $[0, 1]^2$.

## Source correspondence

Corresponds to `Error_MRM_SINUMv0.tex` (`arXiv:2206.07474v1`):
- `\label{sec:rc_complexity}` (Definition 4.3): `empiricalRademacher`, `popRademacher`.
- `\label{lem::computing_rules}` and `\label{app_CR}` (Lemma 4.4, Appendix B): `classComp`,
  `classSq`, `constBallClass`, `supNormOn`, `classSupNormOn`, `popRademacher_add_le`,
  `popRademacher_finsetSum_le`, `popRademacher_smul`, `popRademacher_singleton_le`,
  `popRademacher_const_ball_le`, `popRademacher_comp_lipschitz_le`,
  `popRademacher_coord_lipschitz_le`, `popRademacher_mul_bounded_fn_le`, `popRademacher_sq_le`,
  `popRademacher_sq_le_supNormOn`, `popRademacher_mul_le`, `popRademacher_mul_le_supNormOn`.
- `\label{lem::linear_trans}` and `\label{lem::massart}` (Lemma 4.5): `linearHomogBallClass`,
  `linearTransBallClass`, `linearTransSphereClass`, `popRademacher_linearHomogBallClass_le`,
  `popRademacher_linearTransBallClass_le`, `popRademacher_linearTransSphereClass_le`.
- `\label{lemma:quadrature_error}` (Lemma 4.8): `quadrature_error_le`,
  `quadrature_error_comp_loss_le`, `quadrature_error_image_le`.

## Formalization Notes

In `Error_MRM_SINUMv0.tex` (`arXiv:2206.07474v1`), the displayed
statement of `\label{lem::linear_trans}` (line 602) writes $(\sqrt{2d\log d} + 1)/\sqrt{n}$,
omitting the factor $2$ inside $\log(2d)$ derived in its proof (line 639) and used in
`\label{lem::RC_NN}` (line 683). At $d = 1, n = 1$ under uniform Lebesgue measure on $[0, 1]^1$,
$R_1(\mathcal{G}_{\mathrm{sphere}}) > 1 = (\sqrt{2 \cdot 1 \cdot \log 1} + 1)/\sqrt{1}$
(`gt_unadjusted_log_bound_linearTransSphereClass_dim_one`).
-/

public section
noncomputable section

namespace Papers.arxiv_2206_07474

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Pointwise ProbabilityTheory Topology

/-! ### Empirical/Population Rademacher Aliases and Function Class Operations -/

/-- Empirical Rademacher complexity $\hat{R}_n(\mathcal{F})(x)$ on $x : \mathrm{Fin}\,n \to \alpha$,
specializing `ProbabilityTheory.absEmpiricalRademacherComplexity`. -/
abbrev empiricalRademacher {α : Type*} (n : ℕ) (ℱ : Set (α → ℝ)) (x : Fin n → α) : ℝ :=
  absEmpiricalRademacherComplexity ℱ x

/-- Population Rademacher complexity $R_n(\mathcal{F})$ over $n$ independent draws from $P$,
specializing `ProbabilityTheory.absPopulationRademacherComplexity` to `Fin n`. -/
abbrev popRademacher {α : Type*} [MeasurableSpace α] (n : ℕ) (P : Measure α) (ℱ : Set (α → ℝ)) :
    ℝ := absPopulationRademacherComplexity (Fin n) P ℱ
/-- Explicit expansion of `popRademacher` as `absPopulationRademacherComplexity (Fin n)`. -/
theorem popRademacher_eq {α : Type*} [MeasurableSpace α] (n : ℕ) (P : Measure α)
    (ℱ : Set (α → ℝ)) : popRademacher n P ℱ = absPopulationRademacherComplexity (Fin n) P ℱ := by
  rfl

/-- Post-composition $\sigma(\mathcal{F}) := \{a \mapsto \sigma(f(a)) \mid f \in \mathcal{F}\}$. -/
def classComp {α : Type*} (σ : ℝ → ℝ) (ℱ : Set (α → ℝ)) : Set (α → ℝ) :=
  (fun (f : α → ℝ) a ↦ σ (f a)) '' ℱ
/-- Definitional expansion of `classComp`. -/
lemma classComp_def {α : Type*} (σ : ℝ → ℝ) (ℱ : Set (α → ℝ)) :
    classComp σ ℱ = (fun (f : α → ℝ) a ↦ σ (f a)) '' ℱ := by rfl
/-- Membership characterization for `classComp`. -/
@[simp] theorem mem_classComp_iff {α : Type*} {σ : ℝ → ℝ} {ℱ : Set (α → ℝ)} {h : α → ℝ} :
    h ∈ classComp σ ℱ ↔ ∃ f ∈ ℱ, (fun a ↦ σ (f a)) = h := by exact Iff.rfl
/-- Post-composition of the empty class is empty. -/
@[simp] theorem classComp_empty {α : Type*} (σ : ℝ → ℝ) :
    classComp σ (∅ : Set (α → ℝ)) = ∅ := by simp [classComp_def]

/-- Pointwise squared class $\mathcal{F}^2 := \{a \mapsto f(a)^2 \mid f \in \mathcal{F}\}$. -/
def classSq {α : Type*} (ℱ : Set (α → ℝ)) : Set (α → ℝ) := (fun (f : α → ℝ) a ↦ (f a) ^ 2) '' ℱ
/-- Definitional expansion of `classSq`. -/
lemma classSq_def {α : Type*} (ℱ : Set (α → ℝ)) :
    classSq ℱ = (fun (f : α → ℝ) a ↦ (f a) ^ 2) '' ℱ := by rfl
/-- Membership characterization for `classSq`. -/
@[simp] theorem mem_classSq_iff {α : Type*} {ℱ : Set (α → ℝ)} {h : α → ℝ} :
    h ∈ classSq ℱ ↔ ∃ f ∈ ℱ, (fun a ↦ (f a) ^ 2) = h := by exact Iff.rfl
/-- Pointwise squaring of the empty class is empty. -/
@[simp] theorem classSq_empty {α : Type*} : classSq (∅ : Set (α → ℝ)) = ∅ := by simp [classSq_def]
/-- `classSq ℱ` coincides with `classComp (fun t ↦ t ^ 2) ℱ`. -/
theorem classSq_eq_classComp {α : Type*} (ℱ : Set (α → ℝ)) :
    classSq ℱ = classComp (fun t : ℝ ↦ t ^ 2) ℱ := by rfl

/-- Constant-offset ball $\mathcal{C}_b := \{a \mapsto c \mid |c| \le b\}$ on $\alpha$. -/
def constBallClass (α : Type*) (b : ℝ) : Set (α → ℝ) := {f | ∃ c : ℝ, |c| ≤ b ∧ f = fun _ ↦ c}
/-- Definitional expansion of `constBallClass`. -/
lemma constBallClass_def (α : Type*) (b : ℝ) :
    constBallClass α b = {f : α → ℝ | ∃ c : ℝ, |c| ≤ b ∧ f = fun _ ↦ c} := by rfl
/-- Membership characterization for `constBallClass`. -/
@[simp] theorem mem_constBallClass_iff {α : Type*} {b : ℝ} {f : α → ℝ} :
    f ∈ constBallClass α b ↔ ∃ c : ℝ, |c| ≤ b ∧ f = fun _ ↦ c := by exact Iff.rfl

/-- Pointwise supremum norm $\sup_{a \in S} |f(a)|$ of $f : \alpha \to \mathbb{R}$ on $S$. -/
def supNormOn {α : Type*} (S : Set α) (f : α → ℝ) : ℝ := sSup ((fun a ↦ |f a|) '' S)
/-- Definitional expansion of `supNormOn`. -/
lemma supNormOn_def {α : Type*} (S : Set α) (f : α → ℝ) :
    supNormOn S f = sSup ((fun a ↦ |f a|) '' S) := by rfl
/-- Uniform class supremum $\sup_{f \in \mathcal{F}} \sup_{a \in S} |f(a)|$ on $S$. -/
def classSupNormOn {α : Type*} (S : Set α) (ℱ : Set (α → ℝ)) : ℝ :=
  sSup ((fun f ↦ supNormOn S f) '' ℱ)
/-- Definitional expansion of `classSupNormOn`. -/
lemma classSupNormOn_def {α : Type*} (S : Set α) (ℱ : Set (α → ℝ)) :
    classSupNormOn S ℱ = sSup ((fun f ↦ supNormOn S f) '' ℱ) := by rfl
/-- Uniform envelope predicate $0 \le M \wedge \forall f \in \mathcal{F},\,\forall a \in S,\,
|f(a)| \le M$. -/
def IsUniformlyBoundedOn {α : Type*} (S : Set α) (M : ℝ) (ℱ : Set (α → ℝ)) : Prop :=
  0 ≤ M ∧ ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M
/-- Definitional expansion of `IsUniformlyBoundedOn`. -/
lemma isUniformlyBoundedOn_def {α : Type*} (S : Set α) (M : ℝ) (ℱ : Set (α → ℝ)) :
    IsUniformlyBoundedOn S M ℱ = (0 ≤ M ∧ ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M) := by rfl
/-- Equivalence form of `IsUniformlyBoundedOn`. -/
@[simp] theorem isUniformlyBoundedOn_iff {α : Type*} {S : Set α} {M : ℝ} {ℱ : Set (α → ℝ)} :
    IsUniformlyBoundedOn S M ℱ ↔ 0 ≤ M ∧ ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M := by exact Iff.rfl
/-- `supNormOn S f` is unconditionally nonnegative. -/
theorem supNormOn_nonneg {α : Type*} (S : Set α) (f : α → ℝ) : 0 ≤ supNormOn S f :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
/-- `classSupNormOn S ℱ` is unconditionally nonnegative. -/
theorem classSupNormOn_nonneg {α : Type*} (S : Set α) (ℱ : Set (α → ℝ)) : 0 ≤ classSupNormOn S ℱ :=
  Real.sSup_nonneg fun _ ⟨f, _, h⟩ ↦ h ▸ supNormOn_nonneg S f
/-- If $|f(a)| \le M$ on $S$ with $0 \le M$, then `supNormOn S f ≤ M`. -/
theorem supNormOn_le {α : Type*} {S : Set α} {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a ∈ S, |f a| ≤ M) : supNormOn S f ≤ M := by
  rw [supNormOn_def]; rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hM
  · exact csSup_le (hS.image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ hf a ha
/-- Under `IsUniformlyBoundedOn S M ℱ`, `classSupNormOn S ℱ ≤ M` and `classSupNormOn S ℱ` itself
uniformly bounds $\mathcal{F}$ on $S$. -/
theorem isUniformlyBoundedOn_classSupNormOn {α : Type*} {S : Set α} {M : ℝ} {ℱ : Set (α → ℝ)}
    (hbdd : IsUniformlyBoundedOn S M ℱ) :
    classSupNormOn S ℱ ≤ M ∧ IsUniformlyBoundedOn S (classSupNormOn S ℱ) ℱ := by
  rcases hbdd with ⟨hM, hFM⟩
  have hsup_le : ∀ g ∈ ℱ, supNormOn S g ≤ M := fun g hg ↦ supNormOn_le hM (hFM g hg)
  have hclass_le : classSupNormOn S ℱ ≤ M := by
    rw [classSupNormOn_def]; rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
    · simpa using hM
    · exact csSup_le (hℱ.image _) fun _ ⟨g, hg, h⟩ ↦ h ▸ hsup_le g hg
  refine ⟨hclass_le, classSupNormOn_nonneg S ℱ, fun f hf a ha ↦ ?_⟩
  exact (show |f a| ≤ supNormOn S f by
    rw [supNormOn_def]; exact le_csSup ⟨M, fun _ ⟨b, hb, h⟩ ↦ h ▸ hFM f hf b hb⟩ ⟨a, ha, rfl⟩).trans
    (by rw [classSupNormOn_def]
        exact le_csSup ⟨M, fun _ ⟨g, hg, h⟩ ↦ h ▸ hsup_le g hg⟩ ⟨f, hf, rfl⟩)

/-! ### Separable Measurable Function Classes and Countable-Skeleton Bridges -/

/-- Measurable function class $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$ admitting a countable
subset $\mathcal{F}_0 \subseteq \mathcal{F}$ sequentially pointwise dense on $S$. -/
def IsSeparableMeasurableClass {α : Type*} [MeasurableSpace α] (S : Set α) (ℱ : Set (α → ℝ)) :
    Prop :=
  (∀ f ∈ ℱ, Measurable f) ∧ ∃ ℱ₀ ⊆ ℱ, ℱ₀.Countable ∧
    ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧ ∀ a ∈ S, Tendsto (fun k ↦ u k a) atTop (𝓝 (f a))
/-- Definitional expansion of `IsSeparableMeasurableClass`. -/
lemma isSeparableMeasurableClass_def {α : Type*} [MeasurableSpace α] (S : Set α)
    (ℱ : Set (α → ℝ)) : IsSeparableMeasurableClass S ℱ =
      ((∀ f ∈ ℱ, Measurable f) ∧ ∃ ℱ₀ ⊆ ℱ, ℱ₀.Countable ∧
        ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
          ∀ a ∈ S, Tendsto (fun k ↦ u k a) atTop (𝓝 (f a))) := by rfl

section SeparableMeasurablePermanence
variable {α : Type*} [MeasurableSpace α] {S : Set α}
/-- The empty class is vacuously separable and measurable on any domain $S$. -/
theorem IsSeparableMeasurableClass.empty : IsSeparableMeasurableClass S (∅ : Set (α → ℝ)) :=
  ⟨by simp, ∅, Subset.rfl, countable_empty, by simp⟩
/-- A singleton $\{g\}$ of a measurable function is separable and measurable on $S$. -/
theorem IsSeparableMeasurableClass.singleton {g : α → ℝ} (hg : Measurable g) :
    IsSeparableMeasurableClass S ({g} : Set (α → ℝ)) :=
  ⟨by simp [hg], {g}, Subset.rfl, countable_singleton g, by
    simp only [mem_singleton_iff, forall_eq]
    exact ⟨fun _ ↦ g, fun _ ↦ rfl, fun _ _ ↦ tendsto_const_nhds⟩⟩
/-- The zero set `(0 : Set (α → ℝ)) = {0}` is separable and measurable on $S$. -/
theorem IsSeparableMeasurableClass.zero : IsSeparableMeasurableClass S (0 : Set (α → ℝ)) :=
  Set.singleton_zero (α := α → ℝ) ▸ IsSeparableMeasurableClass.singleton measurable_const
/-- Any countable family of measurable functions is separable and measurable on $S$. -/
theorem IsSeparableMeasurableClass.of_countable {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) : IsSeparableMeasurableClass S ℱ :=
  ⟨hmeas, ℱ, Subset.rfl, hcount, fun f hf ↦ ⟨fun _ ↦ f, fun _ ↦ hf, fun _ _ ↦ tendsto_const_nhds⟩⟩
/-- Continuous parameterization over a subset $A$ of a second-countable space $\Theta$ yields a
separable measurable class on $S$. -/
theorem IsSeparableMeasurableClass.of_continuous_param {Θ : Type*} [TopologicalSpace Θ]
    [SecondCountableTopology Θ] (A : Set Θ) (Φ : Θ → α → ℝ)
    (hmeas : ∀ θ ∈ A, Measurable (Φ θ)) (hcont : ∀ a ∈ S, ContinuousOn (fun θ ↦ Φ θ a) A) :
    IsSeparableMeasurableClass S (Φ '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simpa using IsSeparableMeasurableClass.empty
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense A
  refine ⟨fun _ ⟨θ, hθ, h⟩ ↦ h ▸ hmeas θ hθ, (fun z : A ↦ Φ z.1) '' D,
    fun _ ⟨z, _, h⟩ ↦ h ▸ mem_image_of_mem Φ z.2, hD_count.image _, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨w, hwD, hw_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨θ, hθ⟩)
  exact ⟨fun k ↦ Φ (w k).1, fun k ↦ ⟨w k, hwD k, rfl⟩, fun a ha ↦
    ((continuousOn_iff_continuous_domRestrict.mp (hcont a ha)).tendsto ⟨θ, hθ⟩).comp hw_lim⟩
/-- Pointwise sum $\mathcal{F} + \mathcal{G}$ preserves `IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.add {ℱ 𝒢 : Set (α → ℝ)}
    (hℱ : IsSeparableMeasurableClass S ℱ) (h𝒢 : IsSeparableMeasurableClass S 𝒢) :
    IsSeparableMeasurableClass S (ℱ + 𝒢) := by
  rcases hℱ with ⟨hmℱ, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩
  rcases h𝒢 with ⟨hm𝒢, 𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, h𝒢₀_app⟩
  refine ⟨?_, ℱ₀ + 𝒢₀, Set.add_subset_add hℱ₀_sub h𝒢₀_sub,
    (hℱ₀_cnt.prod h𝒢₀_cnt).image (fun p ↦ p.1 + p.2) |>.mono ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩; exact (hmℱ f hf).add (hm𝒢 g hg)
  · rintro _ ⟨f, hf, g, hg, rfl⟩; exact ⟨(f, g), ⟨hf, hg⟩, rfl⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf; obtain ⟨v, hv₀, hv⟩ := h𝒢₀_app g hg
    exact ⟨fun k ↦ u k + v k, fun k ↦ Set.add_mem_add (hu₀ k) (hv₀ k),
      fun a ha ↦ (hu a ha).add (hv a ha)⟩
/-- Finite pointwise sum $\sum_{j \in J} \mathcal{F}_j$ preserves `IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.finsetSum {ι : Type*} {J : Finset ι} {ℱ : ι → Set (α → ℝ)}
    (hℱ : ∀ j ∈ J, IsSeparableMeasurableClass S (ℱ j)) :
    IsSeparableMeasurableClass S (∑ j ∈ J, ℱ j) := by
  classical
  induction J using Finset.induction with
  | empty => simpa using IsSeparableMeasurableClass.zero
  | insert j₀ J' hj₀ ih =>
    rw [Finset.sum_insert hj₀]
    exact (hℱ j₀ (Finset.mem_insert_self j₀ J')).add
      (ih fun j hj ↦ hℱ j (Finset.mem_insert_of_mem hj))
/-- Scalar multiple $c \cdot \mathcal{F}$ preserves `IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.smul {ℱ : Set (α → ℝ)} (c : ℝ)
    (hℱ : IsSeparableMeasurableClass S ℱ) : IsSeparableMeasurableClass S (c • ℱ) := by
  rcases hℱ with ⟨hmℱ, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩; rw [← Set.image_smul]
  refine ⟨fun _ ⟨f, hf, h⟩ ↦ h ▸ (hmℱ f hf).const_mul c, (c • ·) '' ℱ₀,
    image_mono hℱ₀_sub, hℱ₀_cnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf
  exact ⟨fun k ↦ c • u k, fun k ↦ mem_image_of_mem _ (hu₀ k), fun a ha ↦ (hu a ha).const_mul c⟩
/-- Post-composition with a continuous $\sigma : \mathbb{R} \to \mathbb{R}$ preserves
`IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.comp_continuous {σ : ℝ → ℝ} (hσ : Continuous σ)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) :
    IsSeparableMeasurableClass S (classComp σ ℱ) := by
  rcases hℱ with ⟨hmℱ, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩
  refine ⟨fun _ ⟨f, hf, h⟩ ↦ h ▸ hσ.measurable.comp (hmℱ f hf), classComp σ ℱ₀,
    image_mono hℱ₀_sub, hℱ₀_cnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf
  exact ⟨fun k a ↦ σ (u k a), fun k ↦ mem_image_of_mem _ (hu₀ k),
    fun a ha ↦ (hσ.tendsto (f a)).comp (hu a ha)⟩
/-- Pointwise squaring `classSq ℱ` preserves `IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.sq {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) :
    IsSeparableMeasurableClass S (classSq ℱ) :=
  classSq_eq_classComp ℱ ▸ hℱ.comp_continuous (continuous_pow 2)
/-- Pointwise product $\mathcal{F} \cdot \mathcal{G}$ preserves `IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.mul {ℱ 𝒢 : Set (α → ℝ)}
    (hℱ : IsSeparableMeasurableClass S ℱ) (h𝒢 : IsSeparableMeasurableClass S 𝒢) :
    IsSeparableMeasurableClass S (ℱ * 𝒢) := by
  rcases hℱ with ⟨hmℱ, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩
  rcases h𝒢 with ⟨hm𝒢, 𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, h𝒢₀_app⟩
  refine ⟨?_, ℱ₀ * 𝒢₀, Set.mul_subset_mul hℱ₀_sub h𝒢₀_sub,
    (hℱ₀_cnt.prod h𝒢₀_cnt).image (fun p ↦ p.1 * p.2) |>.mono ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩; exact (hmℱ f hf).mul (hm𝒢 g hg)
  · rintro _ ⟨f, hf, g, hg, rfl⟩; exact ⟨(f, g), ⟨hf, hg⟩, rfl⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf; obtain ⟨v, hv₀, hv⟩ := h𝒢₀_app g hg
    exact ⟨fun k ↦ u k * v k, fun k ↦ Set.mul_mem_mul (hu₀ k) (hv₀ k),
      fun a ha ↦ (hu a ha).mul (hv a ha)⟩
/-- Set union $\mathcal{F} \cup \mathcal{G}$ preserves `IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.union {ℱ 𝒢 : Set (α → ℝ)}
    (hℱ : IsSeparableMeasurableClass S ℱ) (h𝒢 : IsSeparableMeasurableClass S 𝒢) :
    IsSeparableMeasurableClass S (ℱ ∪ 𝒢) := by
  rcases hℱ with ⟨hmℱ, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩
  rcases h𝒢 with ⟨hm𝒢, 𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, h𝒢₀_app⟩
  refine ⟨?_, ℱ₀ ∪ 𝒢₀, union_subset_union hℱ₀_sub h𝒢₀_sub, hℱ₀_cnt.union h𝒢₀_cnt, ?_⟩
  · rintro f (hf | hg); exacts [hmℱ f hf, hm𝒢 f hg]
  · rintro f (hf | hg)
    · obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf; exact ⟨u, fun k ↦ Or.inl (hu₀ k), hu⟩
    · obtain ⟨v, hv₀, hv⟩ := h𝒢₀_app f hg; exact ⟨v, fun k ↦ Or.inr (hv₀ k), hv⟩
/-- Pointwise composition with a fibrewise-on-$S$ continuous kernel $\varphi : \alpha \to \mathbb{R}
\to \mathbb{R}$ preserves `IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.comp_kernel {φ : α → ℝ → ℝ} {ℱ : Set (α → ℝ)}
    (hℱ : IsSeparableMeasurableClass S ℱ) (hmφ : ∀ f ∈ ℱ, Measurable (fun a ↦ φ a (f a)))
    (hcφ : ∀ a ∈ S, Continuous (φ a)) :
    IsSeparableMeasurableClass S ((fun (f : α → ℝ) a ↦ φ a (f a)) '' ℱ) := by
  rcases hℱ with ⟨_, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩
  refine ⟨fun _ ⟨f, hf, h⟩ ↦ h ▸ hmφ f hf, (fun (f : α → ℝ) a ↦ φ a (f a)) '' ℱ₀,
    image_mono hℱ₀_sub, hℱ₀_cnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf
  exact ⟨fun k a ↦ φ a (u k a), fun k ↦ mem_image_of_mem _ (hu₀ k),
    fun a ha ↦ ((hcφ a ha).tendsto (f a)).comp (hu a ha)⟩
/-- Pointwise multiplication by a fixed measurable weight $w : \alpha \to \mathbb{R}$ preserves
`IsSeparableMeasurableClass`. -/
theorem IsSeparableMeasurableClass.pointwise_mul_measurable {w : α → ℝ} (hw : Measurable w)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) :
    IsSeparableMeasurableClass S ((fun (f : α → ℝ) a ↦ w a * f a) '' ℱ) :=
  hℱ.comp_kernel (fun f hf ↦ hw.mul (hℱ.1 f hf)) (fun _ _ ↦ continuous_const.mul continuous_id)
/-- The constant-offset ball `constBallClass α b` is separable and measurable on any $S$. -/
theorem IsSeparableMeasurableClass.constBall (b : ℝ) :
    IsSeparableMeasurableClass S (constBallClass α b) := by
  have heq : constBallClass α b = (fun (c : ℝ) (_ : α) ↦ c) '' {c : ℝ | |c| ≤ b} := by
    ext f; simp [constBallClass_def, eq_comm]
  rw [heq]; exact IsSeparableMeasurableClass.of_continuous_param {c : ℝ | |c| ≤ b} (fun c _ ↦ c)
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_id.continuousOn)
end SeparableMeasurablePermanence

private lemma abs_radEval_le {α κ : Type*} [Fintype κ] {ε : κ → ℤˣ} {x : κ → α} {f : α → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hfx : ∀ i : κ, |f (x i)| ≤ M) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)| ≤ M := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa [Fintype.card_eq_zero] using hM
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  have hsum : |∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)| ≤ (Fintype.card κ : ℝ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hfx i]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq
    (inv_mul_cancel_left₀ hp.ne' M)

private lemma bddAbove_radEval {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) (ε : κ → ℤˣ) :
    BddAbove ((fun f : α → ℝ ↦
      |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ) := by
  obtain ⟨C, hC⟩ := hbdd
  exact ⟨max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ abs_radEval_le (le_max_right C 0)
    fun i ↦ (hC f hf i).trans (le_max_left C 0)⟩

section CountableSkeletonBridge
variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]

private lemma ae_all_mem_of_compl_null {P : Measure α} [IsProbabilityMeasure P]
    {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P), ∀ i : κ, x i ∈ S := by
  rw [ae_all_iff]; intro i; rw [ae_iff]
  change (Measure.pi fun _ : κ ↦ P) ((fun x : κ → α ↦ x i) ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply i) hS.compl,
    (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq]; exact hPS

private lemma ae_mem_of_compl_null {P : Measure α} {S : Set α} (hPS : P Sᶜ = 0) :
    ∀ᵐ a ∂P, a ∈ S := ae_iff.mpr hPS

private lemma tendsto_sum_finset {ι β : Type*} (s : Finset ι) {f : ι → β → ℝ} {l : Filter β}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun b ↦ ∑ i ∈ s, f i b) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i₀ s' hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [MeasurableSpace α] in
/-- On any sample $x : \kappa \to \alpha$ landing in $S$, `absEmpiricalRademacherComplexity ℱ x`
coincides with `absEmpiricalRademacherComplexity (S.indicator '' ℱ₀) x` for any countable
pointwise-on-$S$ dense subset $\mathcal{F}_0 \subseteq \mathcal{F}$. -/
theorem absEmpiricalRademacherComplexity_eq_indicator_skeleton {S : Set α} {ℱ ℱ₀ : Set (α → ℝ)}
    (hℱ₀_sub : ℱ₀ ⊆ ℱ)
    (hℱ₀_app : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ a ∈ S, Tendsto (fun k ↦ u k a) atTop (𝓝 (f a)))
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M)
    {x : κ → α} (hx : ∀ i, x i ∈ S) :
    absEmpiricalRademacherComplexity ℱ x =
      absEmpiricalRademacherComplexity (S.indicator '' ℱ₀) x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · rw [subset_empty_iff.mp hℱ₀_sub, image_empty]
  obtain ⟨f₁, hf₁⟩ := id hℱ_ne; obtain ⟨u₁, hu₁, _⟩ := hℱ₀_app f₁ hf₁
  have hℱ₀_ne : ℱ₀.Nonempty := ⟨u₁ 0, hu₁ 0⟩
  let _ := Classical.decEq κ
  rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  let Ψ : (α → ℝ) → ℝ := fun f ↦ |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)|
  have hind_eq : Ψ '' (S.indicator '' ℱ₀) = Ψ '' ℱ₀ := by
    rw [← image_comp]; refine image_congr fun f _ ↦ ?_
    dsimp only [Function.comp_apply, Ψ]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Set.indicator_of_mem (hx i)]
  rw [hind_eq]
  have hbddℱ : BddAbove (Ψ '' ℱ) := ⟨M, fun _ ⟨f, hf, h⟩ ↦
    h ▸ abs_radEval_le hM fun i ↦ hbdd f hf (x i) (hx i)⟩
  have hbddℱ₀ : BddAbove (Ψ '' ℱ₀) := hbddℱ.mono (image_mono hℱ₀_sub)
  refine le_antisymm (csSup_le (hℱ_ne.image Ψ) ?_)
    (csSup_le_csSup hbddℱ (hℱ₀_ne.image Ψ) (image_mono hℱ₀_sub))
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf
  exact le_of_tendsto ((tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ fun i _ ↦
    tendsto_const_nhds.mul (hu (x i) (hx i)))).abs)
    (Eventually.of_forall fun k ↦ le_csSup hbddℱ₀ (mem_image_of_mem Ψ (hu₀ k)))

/-- On any sample $x : \kappa \to \alpha$ landing in $S$ where $P(S^{\mathsf{c}}) = 0$,
`empiricalSupDiscrepancy P ℱ x` coincides with `empiricalSupDiscrepancy P (S.indicator '' ℱ₀) x`
for any countable pointwise-on-$S$ dense subset $\mathcal{F}_0 \subseteq \mathcal{F}$. -/
theorem empiricalSupDiscrepancy_eq_indicator_skeleton {P : Measure α} [IsProbabilityMeasure P]
    {S : Set α} (hPS : P Sᶜ = 0) {ℱ ℱ₀ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hℱ₀_sub : ℱ₀ ⊆ ℱ)
    (hℱ₀_app : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ a ∈ S, Tendsto (fun k ↦ u k a) atTop (𝓝 (f a)))
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M)
    {x : κ → α} (hx : ∀ i, x i ∈ S) :
    empiricalSupDiscrepancy P ℱ x = empiricalSupDiscrepancy P (S.indicator '' ℱ₀) x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · rw [subset_empty_iff.mp hℱ₀_sub, image_empty]
  obtain ⟨f₁, hf₁⟩ := id hℱ_ne; obtain ⟨u₁, hu₁, _⟩ := hℱ₀_app f₁ hf₁
  have hℱ₀_ne : ℱ₀.Nonempty := ⟨u₁ 0, hu₁ 0⟩
  rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
  let Δ : (α → ℝ) → ℝ := fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|
  have haeS : ∀ᵐ a ∂P, a ∈ S := ae_mem_of_compl_null hPS
  have hind_eq : Δ '' (S.indicator '' ℱ₀) = Δ '' ℱ₀ := by
    rw [← image_comp]; refine image_congr fun f _ ↦ ?_
    dsimp only [Function.comp_apply, Δ]
    have hemp : empiricalExpectation x (S.indicator f) = empiricalExpectation x f := by
      rw [empiricalExpectation_def, empiricalExpectation_def]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hx i) f
    rw [hemp, integral_congr_ae (haeS.mono fun a ha ↦ Set.indicator_of_mem ha f)]
  rw [hind_eq]
  have hΔ_le : ∀ f ∈ ℱ, Δ f ≤ 2 * M := fun f hf ↦ by
    have hemp_le : |empiricalExpectation x f| ≤ M := by
      rcases isEmpty_or_nonempty κ with hκ | hκ
      · simpa [empiricalExpectation_def, Fintype.card_eq_zero] using hM
      have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
      rw [empiricalExpectation_def, abs_mul, abs_of_pos (inv_pos.mpr hp)]
      have hsum : |∑ i : κ, f (x i)| ≤ (Fintype.card κ : ℝ) * M :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hbdd f hf (x i) (hx i)).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq
        (inv_mul_cancel_left₀ hp.ne' M)
    have hint_le : |∫ a, f a ∂P| ≤ M := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq (by rw [probReal_univ]; ring)
      exact haeS.mono fun a ha ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf a ha)
    dsimp only [Δ]; linarith [abs_sub (empiricalExpectation x f) (∫ a, f a ∂P)]
  have hbddℱ : BddAbove (Δ '' ℱ) := ⟨2 * M, fun _ ⟨f, hf, h⟩ ↦ h ▸ hΔ_le f hf⟩
  have hbddℱ₀ : BddAbove (Δ '' ℱ₀) := hbddℱ.mono (image_mono hℱ₀_sub)
  refine le_antisymm (csSup_le (hℱ_ne.image Δ) ?_)
    (csSup_le_csSup hbddℱ (hℱ₀_ne.image Δ) (image_mono hℱ₀_sub))
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu₀, hu⟩ := hℱ₀_app f hf
  have htend_emp : Tendsto (fun k ↦ empiricalExpectation x (u k)) atTop
      (𝓝 (empiricalExpectation x f)) := by
    simp_rw [empiricalExpectation_def]
    exact tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ fun i _ ↦ hu (x i) (hx i))
  have htend_int : Tendsto (fun k ↦ ∫ a, u k a ∂P) atTop (𝓝 (∫ a, f a ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ (hmeas (u k) (hℱ₀_sub (hu₀ k))).aestronglyMeasurable) (integrable_const M)
      (fun k ↦ haeS.mono fun a ha ↦
        (Real.norm_eq_abs _).trans_le (hbdd (u k) (hℱ₀_sub (hu₀ k)) a ha))
      (haeS.mono fun a ha ↦ hu a ha)
  exact le_of_tendsto (htend_emp.sub htend_int).abs
    (Eventually.of_forall fun k ↦ le_csSup hbddℱ₀ (mem_image_of_mem Δ (hu₀ k)))

/-- Product integrability of `absEmpiricalRademacherComplexity ℱ` on $P^{\otimes \kappa}$ for a
separable measurable class uniformly bounded on a full-measure domain $S$. -/
theorem integrable_absEmpiricalRademacherComplexity_of_separable {P : Measure α}
    [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M) :
    Integrable (absEmpiricalRademacherComplexity ℱ) (Measure.pi fun _ : κ ↦ P) := by
  rcases hℱ with ⟨hmeas, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩
  refine (integrable_absEmpiricalRademacherComplexity_of_bdd P (hℱ₀_cnt.image S.indicator)
    (fun _ ⟨f, hf, h⟩ ↦ h ▸ (hmeas f (hℱ₀_sub hf)).indicator hS) hM ?_).congr ?_
  · rintro _ ⟨f, hf, rfl⟩ a
    by_cases ha : a ∈ S
    · simpa [Set.indicator_of_mem ha] using hbdd f (hℱ₀_sub hf) a ha
    · simpa [Set.indicator_of_notMem ha] using hM
  · filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
    exact (absEmpiricalRademacherComplexity_eq_indicator_skeleton hℱ₀_sub hℱ₀_app hM hbdd hx).symm

/-- Product integrability of `empiricalSupDiscrepancy P ℱ` on $P^{\otimes \kappa}$ (`[Nonempty κ]`)
for a separable measurable class uniformly bounded on a full-measure domain $S$. -/
theorem integrable_empiricalSupDiscrepancy_of_separable [Nonempty κ] {P : Measure α}
    [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M) :
    Integrable (empiricalSupDiscrepancy P ℱ) (Measure.pi fun _ : κ ↦ P) := by
  rcases hℱ with ⟨hmeas, ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_app⟩
  refine (integrable_empiricalSupDiscrepancy_of_bdd P (hℱ₀_cnt.image S.indicator)
    (fun _ ⟨f, hf, h⟩ ↦ h ▸ (hmeas f (hℱ₀_sub hf)).indicator hS) hM ?_).congr ?_
  · rintro _ ⟨f, hf, rfl⟩ a
    by_cases ha : a ∈ S
    · simpa [Set.indicator_of_mem ha] using hbdd f (hℱ₀_sub hf) a ha
    · simpa [Set.indicator_of_notMem ha] using hM
  · filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
    exact (empiricalSupDiscrepancy_eq_indicator_skeleton hPS hmeas hℱ₀_sub hℱ₀_app hM hbdd hx).symm

end CountableSkeletonBridge

/-! ### Empirical and Population Calculation Rules -/

section ComputingRules
variable {α κ : Type*} [Fintype κ]

/-- `absEmpiricalRademacherComplexity` vanishes on `(0 : Set (α → ℝ)) = {0}`. -/
theorem absEmpiricalRademacherComplexity_zero_set (x : κ → α) :
    absEmpiricalRademacherComplexity (0 : Set (α → ℝ)) x = 0 := by
  let _ := Classical.decEq κ
  rw [← Set.singleton_zero, absEmpiricalRademacherComplexity_def]; simp

/-- `absPopulationRademacherComplexity` vanishes on `(0 : Set (α → ℝ)) = {0}`. -/
theorem absPopulationRademacherComplexity_zero_set [MeasurableSpace α] (P : Measure α) :
    absPopulationRademacherComplexity κ P (0 : Set (α → ℝ)) = 0 := by
  simp [absPopulationRademacherComplexity_def, absEmpiricalRademacherComplexity_zero_set]

/-- Empirical Rademacher subadditivity on $\mathcal{F} + \mathcal{G}$ for samplewise bounded
classes. -/
theorem absEmpiricalRademacherComplexity_add_le {ℱ 𝒢 : Set (α → ℝ)} {x : κ → α}
    (hbddℱ : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C)
    (hbdd𝒢 : ∃ C, ∀ g ∈ 𝒢, ∀ i : κ, |g (x i)| ≤ C) :
    absEmpiricalRademacherComplexity (ℱ + 𝒢) x ≤
      absEmpiricalRademacherComplexity ℱ x + absEmpiricalRademacherComplexity 𝒢 x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simpa using absEmpiricalRademacherComplexity_nonneg 𝒢 x
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢
  · simpa using absEmpiricalRademacherComplexity_nonneg ℱ x
  let _ := Classical.decEq κ
  rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def,
    absEmpiricalRademacherComplexity_def, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun ε _ ↦ ?_
  let q : (α → ℝ) → ℝ := fun h ↦ |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * h (x i)|
  refine csSup_le ((hℱ.add h𝒢).image q) ?_
  rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
  have hfg : q (f + g) ≤ q f + q g := by
    dsimp only [q, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
    exact abs_add_le _ _
  exact hfg.trans (add_le_add (le_csSup (bddAbove_radEval hbddℱ ε) ⟨f, hf, rfl⟩)
    (le_csSup (bddAbove_radEval hbdd𝒢 ε) ⟨g, hg, rfl⟩))

omit [Fintype κ] in
private lemma bdd_finsetSum_sample {ι : Type*} (J : Finset ι) (ℱ : ι → Set (α → ℝ)) (x : κ → α)
    (hbdd : ∀ j ∈ J, ∃ C, ∀ f ∈ ℱ j, ∀ i : κ, |f (x i)| ≤ C) :
    ∃ C, ∀ h ∈ ∑ j ∈ J, ℱ j, ∀ i : κ, |h (x i)| ≤ C := by
  classical
  induction J using Finset.induction with
  | empty => exact ⟨0, by simp [← Set.singleton_zero]⟩
  | insert j₀ J' hj₀ ih =>
    obtain ⟨C₀, hC₀⟩ := hbdd j₀ (Finset.mem_insert_self j₀ J')
    obtain ⟨C', hC'⟩ := ih fun j hj ↦ hbdd j (Finset.mem_insert_of_mem hj)
    refine ⟨C₀ + C', ?_⟩; rw [Finset.sum_insert hj₀]; rintro _ ⟨f, hf, g, hg, rfl⟩ i
    exact (abs_add_le _ _).trans (add_le_add (hC₀ f hf i) (hC' g hg i))

/-- Empirical Rademacher subadditivity over a finite sum $\sum_{j \in J} \mathcal{F}_j$. -/
theorem absEmpiricalRademacherComplexity_finsetSum_le {ι : Type*} (J : Finset ι)
    (ℱ : ι → Set (α → ℝ)) (x : κ → α)
    (hbdd : ∀ j ∈ J, ∃ C, ∀ f ∈ ℱ j, ∀ i : κ, |f (x i)| ≤ C) :
    absEmpiricalRademacherComplexity (∑ j ∈ J, ℱ j) x ≤
      ∑ j ∈ J, absEmpiricalRademacherComplexity (ℱ j) x := by
  classical
  induction J using Finset.induction with
  | empty => simp [absEmpiricalRademacherComplexity_zero_set]
  | insert j₀ J' hj₀ ih =>
    rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀]
    have hsub : ∀ j ∈ J', ∃ C, ∀ f ∈ ℱ j, ∀ i : κ, |f (x i)| ≤ C :=
      fun j hj ↦ hbdd j (Finset.mem_insert_of_mem hj)
    exact (absEmpiricalRademacherComplexity_add_le (hbdd j₀ (Finset.mem_insert_self j₀ J'))
      (bdd_finsetSum_sample J' ℱ x hsub)).trans (add_le_add le_rfl (ih hsub))

/-- Empirical Rademacher scalar homogeneity on pointwise scalar multiples $a \cdot \mathcal{F}$. -/
theorem absEmpiricalRademacherComplexity_pointwise_smul (a : ℝ) (ℱ : Set (α → ℝ)) (x : κ → α) :
    absEmpiricalRademacherComplexity (a • ℱ) x = |a| * absEmpiricalRademacherComplexity ℱ x := by
  rw [← Set.image_smul, absEmpiricalRademacherComplexity_smul]
private lemma inv_mul_sqrt_eq {r : ℝ} (hr : 0 < r) : r⁻¹ * √r = (√r)⁻¹ :=
  mul_right_cancel₀ (Real.sqrt_pos.mpr hr).ne' (by
    rw [mul_assoc, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne',
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hr).ne'])
private lemma expect_mul_rademacher [DecidableEq κ] (i j : κ) :
    (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have h1 : ∀ ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp_rw [h1]; exact Finset.expect_const Finset.univ_nonempty 1
  · let flip : (κ → ℤˣ) → (κ → ℤˣ) := fun ε ↦ Function.update ε i (-ε i)
    have hinv : Function.Involutive flip := fun ε ↦ by
      ext k; by_cases hk : k = i <;> simp [flip, hk]
    let e := Function.Involutive.toPerm flip hinv
    have hneg : (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
        -(𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
      rw [← Finset.expect_neg_distrib]; refine Fintype.expect_equiv e _ _ fun ε ↦ ?_
      have hei : e ε i = -ε i := by simp [e, flip]
      have hej : e ε j = ε j := by simp [e, flip, Ne.symm hij]
      rw [hei, hej]; simp
    linarith
/-- Exact second moment $\mathbb{E}_\varepsilon [(\sum_{i \in \kappa} \varepsilon_i v_i)^2] =
\sum_{i \in \kappa} v_i^2$ of a Rademacher linear form. -/
theorem expect_sq_rademacher_sum [DecidableEq κ] (v : κ → ℝ) :
    (𝔼 ε : κ → ℤˣ, (∑ i : κ, ((ε i : ℤ) : ℝ) * v i) ^ 2) = ∑ i : κ, (v i) ^ 2 := by
  have hexp : ∀ ε : κ → ℤˣ, (∑ i : κ, ((ε i : ℤ) : ℝ) * v i) ^ 2 =
      ∑ i : κ, ∑ j : κ, (v i * v j) * (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := fun ε ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp, Finset.expect_sum_comm, ← Finset.mul_expect, expect_mul_rademacher]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]; simp [sq]
private lemma expect_abs_rademacher_sum_le [DecidableEq κ] (v : κ → ℝ) :
    (𝔼 ε : κ → ℤˣ, |∑ i : κ, ((ε i : ℤ) : ℝ) * v i|) ≤ √(∑ i : κ, (v i) ^ 2) := by
  let S : (κ → ℤˣ) → ℝ := fun ε ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * v i
  let μ : ℝ := 𝔼 ε : κ → ℤˣ, |S ε|
  have hvar : 0 ≤ 𝔼 ε : κ → ℤˣ, (|S ε| - μ) ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hpt : ∀ ε : κ → ℤˣ, (|S ε| - μ) ^ 2 = (S ε) ^ 2 - 2 * μ * |S ε| + μ ^ 2 := fun ε ↦ by
    calc (|S ε| - μ) ^ 2 = |S ε| ^ 2 - 2 * μ * |S ε| + μ ^ 2 := by ring
      _ = (S ε) ^ 2 - 2 * μ * |S ε| + μ ^ 2 := by rw [sq_abs]
  simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty] at hvar
  have hS2 : (𝔼 ε : κ → ℤˣ, (S ε) ^ 2) = ∑ i : κ, (v i) ^ 2 := expect_sq_rademacher_sum v
  have hμ_eq : (𝔼 ε : κ → ℤˣ, |S ε|) = μ := rfl
  rw [hS2, hμ_eq] at hvar; exact Real.le_sqrt_of_sq_le (by linarith)
/-- Empirical Rademacher bound $\hat{R}_n(\{g\})(x) \le b / \sqrt{n}$ for a single function
bounded by $b$ on $x : \mathrm{Fin}\,n \to \alpha$ ($n \ge 1$). -/
theorem empiricalRademacher_singleton_le {n : ℕ} (hn : 0 < n) {g : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → α) (hgx : ∀ i : Fin n, |g (x i)| ≤ b) :
    empiricalRademacher n {g} x ≤ b / √(n : ℝ) := by
  let _ := Classical.decEq (Fin n); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [empiricalRademacher, absEmpiricalRademacherComplexity_def]
  simp only [Fintype.card_fin, image_singleton, csSup_singleton, abs_mul,
    abs_of_pos (inv_pos.mpr hn_pos), ← Finset.mul_expect]
  have hsum_sq : ∑ i : Fin n, (g (x i)) ^ 2 ≤ (n : ℝ) * b ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgx i) 2
  have hrad : (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)|) ≤ √(n : ℝ) * b :=
    (@expect_abs_rademacher_sum_le (Fin n) _ (Classical.decEq (Fin n)) (fun i ↦ g (x i))).trans
      ((Real.sqrt_le_sqrt hsum_sq).trans_eq (by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hb]))
  exact (mul_le_mul_of_nonneg_left hrad (inv_nonneg.mpr hn_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_sqrt_eq hn_pos, inv_mul_eq_div])
/-- Empirical Rademacher bound $\hat{R}_n(\mathcal{C}_b)(x) \le b / \sqrt{n}$ for the
constant-offset ball $\mathcal{C}_b = \{a \mapsto c \mid |c| \le b\}$ ($n \ge 1$). -/
theorem empiricalRademacher_constBallClass_le {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → α) : empiricalRademacher n (constBallClass α b) x ≤ b / √(n : ℝ) := by
  have hne : (constBallClass α b).Nonempty := ⟨fun _ ↦ 0, 0, by simpa using hb, rfl⟩
  refine (show empiricalRademacher n (constBallClass α b) x ≤
      empiricalRademacher n {(fun _ : α ↦ b)} x from ?_).trans
    (empiricalRademacher_singleton_le hn hb x fun _ ↦ by rw [abs_of_nonneg hb])
  rw [empiricalRademacher, empiricalRademacher, absEmpiricalRademacherComplexity_def,
    absEmpiricalRademacherComplexity_def]
  refine Finset.expect_le_expect fun ε _ ↦ ?_
  simp only [Fintype.card_fin, image_singleton, csSup_singleton]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩; dsimp only
  have hfac : ∀ r : ℝ, (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * r =
      r * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ)) := fun r ↦ by rw [← Finset.sum_mul]; ring
  rw [hfac c, hfac b, abs_mul c, abs_mul b, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
/-- Sample-dependent Ledoux–Talagrand contraction for `absEmpiricalRademacherComplexity`: if each
coordinate map $u \mapsto \varphi(x_i, u)$ is $l$-Lipschitz and vanishes at $0$, then
$\hat{\mathfrak{R}}_x(\varphi(\cdot, \mathcal{F})) \le 2 l \hat{\mathfrak{R}}_x(\mathcal{F})$. -/
theorem absEmpiricalRademacherComplexity_coord_lipschitz_le {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) {l : ℝ} (hl : 0 ≤ l) (φ : α → ℝ → ℝ)
    (hφ : ∀ i : κ, ∀ u v : ℝ, |φ (x i) u - φ (x i) v| ≤ l * |u - v|)
    (hφ0 : ∀ i : κ, φ (x i) 0 = 0) :
    absEmpiricalRademacherComplexity ((fun (f : α → ℝ) a ↦ φ a (f a)) '' ℱ) x ≤
      2 * l * absEmpiricalRademacherComplexity ℱ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  let _ := Classical.decEq κ; let _ := Classical.decEq (κ → ℝ)
  let Φ : (α → ℝ) → α → ℝ := fun f a ↦ φ a (f a)
  let q : (κ → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε h ↦ |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * h (x i)|
  have hnn : 0 ≤ (Fintype.card κ : ℝ)⁻¹ := by positivity
  rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : κ → ℤˣ, ∃ f ∈ ℱ, sSup (q ε '' (Φ '' ℱ)) - η < q ε (Φ f) := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hℱ.image Φ).image (q ε)) (sub_lt_self _ hη)
    exact ⟨f, hf, hlt⟩
  choose f hf_mem hf_lt using hex
  let evalF : (κ → ℤˣ) → κ → ℝ := fun δ i ↦ f δ (x i)
  let T₀ : Finset (κ → ℝ) := Finset.univ.image evalF
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image evalF
  have hlhs : (𝔼 ε : κ → ℤˣ, sSup (q ε '' (Φ '' ℱ))) - η ≤ (Fintype.card κ : ℝ)⁻¹ *
      𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦ |∑ i : κ, ((ε i : ℤ) : ℝ) * φ (x i) (t i)| := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ (hf_lt ε).le.trans ?_
    dsimp only [q, Φ]; rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun t : κ → ℝ ↦ |∑ i : κ, ((ε i : ℤ) : ℝ) * φ (x i) (t i)|)
      (Finset.mem_image_of_mem evalF (Finset.mem_univ ε))) hnn
  have hcontr := expect_sup'_abs_sum_rademacher_lipschitz_le hT₀ hl (fun i u ↦ φ (x i) u) hφ hφ0
  have hrhs : (Fintype.card κ : ℝ)⁻¹ *
      (𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦ |∑ i : κ, ((ε i : ℤ) : ℝ) * t i|) ≤
        𝔼 ε : κ → ℤˣ, sSup (q ε '' ℱ) := by
    rw [Finset.mul_expect]; refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [Finset.mul₀_sup' hnn _ T₀ hT₀]; refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    exact (show (Fintype.card κ : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ) * evalF δ i| = q ε (f δ) by
      dsimp only [q, evalF]; rw [abs_mul, abs_of_nonneg hnn]).trans_le
      (le_csSup (bddAbove_radEval hbdd ε) ⟨f δ, hf_mem δ, rfl⟩)
  have hmid : (Fintype.card κ : ℝ)⁻¹ *
      (𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦ |∑ i : κ, ((ε i : ℤ) : ℝ) * φ (x i) (t i)|) ≤
        2 * l * ((Fintype.card κ : ℝ)⁻¹ *
          𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦ |∑ i : κ, ((ε i : ℤ) : ℝ) * t i|) :=
    (mul_le_mul_of_nonneg_left hcontr hnn).trans_eq (by ring)
  linarith [hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs (by positivity)))]
private def clampSq (M t : ℝ) : ℝ := (max (-M) (min M t)) ^ 2
private lemma clampSq_zero {M : ℝ} (hM : 0 ≤ M) : clampSq M 0 = 0 := by
  rw [clampSq, min_eq_right hM, max_eq_right (neg_nonpos.mpr hM), zero_pow two_ne_zero]
private lemma clampSq_eq_sq {M t : ℝ} (ht : |t| ≤ M) : clampSq M t = t ^ 2 := by
  rcases abs_le.mp ht with ⟨h1, h2⟩; rw [clampSq, min_eq_right h2, max_eq_right h1]
private lemma clampSq_lipschitz {M : ℝ} (hM : 0 ≤ M) (u v : ℝ) :
    |clampSq M u - clampSq M v| ≤ 2 * M * |u - v| := by
  let cu := max (-M) (min M u); let cv := max (-M) (min M v)
  have hcu : |cu| ≤ M := abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩
  have hcv : |cv| ≤ M := abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩
  have hlip : |cu - cv| ≤ |u - v| := by
    have h1 : |cu - cv| ≤ max |-M - -M| |min M u - min M v| :=
      abs_max_sub_max_le_max (-M) (min M u) (-M) (min M v)
    have h2 : |min M u - min M v| ≤ max |M - M| |u - v| := abs_min_sub_min_le_max M u M v
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h1 h2; exact h1.trans h2
  calc |clampSq M u - clampSq M v| = |cu + cv| * |cu - cv| := by
        change |cu ^ 2 - cv ^ 2| = _; rw [← abs_mul]; congr 1; ring
    _ ≤ (M + M) * |u - v| := mul_le_mul ((abs_add_le cu cv).trans (add_le_add hcu hcv)) hlip
        (abs_nonneg _) (by positivity)
    _ = 2 * M * |u - v| := by ring
/-- Empirical Rademacher squaring bound: if $|f(x_i)| \le M$ for all $f \in \mathcal{F}$, then
$\hat{\mathfrak{R}}_x(\mathcal{F}^2) \le 4 M \hat{\mathfrak{R}}_x(\mathcal{F})$. -/
theorem absEmpiricalRademacherComplexity_sq_le {ℱ : Set (α → ℝ)} {x : κ → α} {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ M) :
    absEmpiricalRademacherComplexity (classSq ℱ) x ≤
      4 * M * absEmpiricalRademacherComplexity ℱ x := by
  have heval : ((fun h : α → ℝ ↦ fun i : κ ↦ h (x i)) '' classSq ℱ) =
      ((fun h : α → ℝ ↦ fun i : κ ↦ h (x i)) '' classComp (clampSq M) ℱ) := by
    rw [classSq_def, classComp_def, ← image_comp, ← image_comp]
    refine image_congr fun f hf ↦ ?_; ext i; exact (clampSq_eq_sq (hbdd f hf i)).symm
  rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity, heval,
    ← absEmpiricalRademacherComplexity_eq_absRademacherComplexity, classComp_def]
  exact (absEmpiricalRademacherComplexity_comp_lipschitz_le ⟨M, hbdd⟩ (mul_nonneg zero_le_two hM)
    (clampSq M) (clampSq_lipschitz hM) (clampSq_zero hM)).trans_eq (by ring)
/-- Empirical Rademacher product bound: if $|f(x_i)| \le M$ on $\mathcal{F}$ and $|g(x_i)| \le M$
on $\mathcal{G}$, then $\hat{\mathfrak{R}}_x(\mathcal{F} \cdot \mathcal{G}) \le
6 M (\hat{\mathfrak{R}}_x(\mathcal{F}) + \hat{\mathfrak{R}}_x(\mathcal{G}))$. -/
theorem absEmpiricalRademacherComplexity_mul_le {ℱ 𝒢 : Set (α → ℝ)} {x : κ → α} {M : ℝ}
    (hM : 0 ≤ M) (hbddℱ : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ M)
    (hbdd𝒢 : ∀ g ∈ 𝒢, ∀ i : κ, |g (x i)| ≤ M) :
    absEmpiricalRademacherComplexity (ℱ * 𝒢) x ≤
      6 * M * (absEmpiricalRademacherComplexity ℱ x + absEmpiricalRademacherComplexity 𝒢 x) := by
  let 𝒜 : Set (α → ℝ) := classSq (ℱ + 𝒢)
  let ℬ : Set (α → ℝ) := (-1 : ℝ) • classSq ℱ
  let 𝒞 : Set (α → ℝ) := (-1 : ℝ) • classSq 𝒢
  let ℋ : Set (α → ℝ) := (2 : ℝ)⁻¹ • (𝒜 + (ℬ + 𝒞))
  have hsub : ℱ * 𝒢 ⊆ ℋ := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    refine ⟨_, ⟨(fun a ↦ (f a + g a) ^ 2), ⟨f + g, Set.add_mem_add hf hg, rfl⟩, _,
      ⟨(-1 : ℝ) • (fun a ↦ (f a) ^ 2), Set.smul_mem_smul_set ⟨f, hf, rfl⟩,
       (-1 : ℝ) • (fun a ↦ (g a) ^ 2), Set.smul_mem_smul_set ⟨g, hg, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    ext a; simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring
  have hbdd_fg : ∀ h ∈ ℱ + 𝒢, ∀ i : κ, |h (x i)| ≤ 2 * M := by
    rintro _ ⟨f, hf, g, hg, rfl⟩ i
    exact (abs_add_le _ _).trans ((add_le_add (hbddℱ f hf i) (hbdd𝒢 g hg i)).trans_eq (by ring))
  have hb𝒜 : ∀ h ∈ 𝒜, ∀ i : κ, |h (x i)| ≤ (2 * M) ^ 2 := by
    rintro _ ⟨h, hh, rfl⟩ i; simpa [abs_sq] using pow_le_pow_left₀ (abs_nonneg _) (hbdd_fg h hh i) 2
  have hbℬ : ∀ h ∈ ℬ, ∀ i : κ, |h (x i)| ≤ M ^ 2 := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ i
    simpa [abs_sq] using pow_le_pow_left₀ (abs_nonneg _) (hbddℱ f hf i) 2
  have hb𝒞 : ∀ h ∈ 𝒞, ∀ i : κ, |h (x i)| ≤ M ^ 2 := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ i
    simpa [abs_sq] using pow_le_pow_left₀ (abs_nonneg _) (hbdd𝒢 g hg i) 2
  have hbℬ𝒞 : ∀ h ∈ ℬ + 𝒞, ∀ i : κ, |h (x i)| ≤ M ^ 2 + M ^ 2 := by
    rintro _ ⟨v, hv, w, hw, rfl⟩ i
    exact (abs_add_le _ _).trans (add_le_add (hbℬ v hv i) (hb𝒞 w hw i))
  have hbdd_ℋ : ∃ C, ∀ h ∈ ℋ, ∀ i : κ, |h (x i)| ≤ C := by
    refine ⟨(2 : ℝ)⁻¹ * ((2 * M) ^ 2 + (M ^ 2 + M ^ 2)), ?_⟩
    rintro _ ⟨_, ⟨u, hu, z, hz, rfl⟩, rfl⟩ i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (hb𝒜 u hu i) (hbℬ𝒞 z hz i))) (by positivity)
  have h1 : absEmpiricalRademacherComplexity (ℱ * 𝒢) x ≤
      (2 : ℝ)⁻¹ * absEmpiricalRademacherComplexity (𝒜 + (ℬ + 𝒞)) x :=
    (absEmpiricalRademacherComplexity_mono hsub hbdd_ℋ).trans_eq
      (by rw [absEmpiricalRademacherComplexity_pointwise_smul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)])
  have h2 := absEmpiricalRademacherComplexity_add_le ⟨(2 * M) ^ 2, hb𝒜⟩ ⟨M ^ 2 + M ^ 2, hbℬ𝒞⟩
  have h3 := absEmpiricalRademacherComplexity_add_le ⟨M ^ 2, hbℬ⟩ ⟨M ^ 2, hb𝒞⟩
  have hℬ_eq : absEmpiricalRademacherComplexity ℬ x =
      absEmpiricalRademacherComplexity (classSq ℱ) x := by
    dsimp only [ℬ]; rw [absEmpiricalRademacherComplexity_pointwise_smul, abs_neg, abs_one, one_mul]
  have h𝒞_eq : absEmpiricalRademacherComplexity 𝒞 x =
      absEmpiricalRademacherComplexity (classSq 𝒢) x := by
    dsimp only [𝒞]; rw [absEmpiricalRademacherComplexity_pointwise_smul, abs_neg, abs_one, one_mul]
  have hsq1 : absEmpiricalRademacherComplexity 𝒜 x ≤
      8 * M * (absEmpiricalRademacherComplexity ℱ x + absEmpiricalRademacherComplexity 𝒢 x) :=
    ((absEmpiricalRademacherComplexity_sq_le (mul_nonneg zero_le_two hM) hbdd_fg).trans
      (mul_le_mul_of_nonneg_left (absEmpiricalRademacherComplexity_add_le ⟨M, hbddℱ⟩ ⟨M, hbdd𝒢⟩)
        (by positivity))).trans_eq (by ring)
  linarith [absEmpiricalRademacherComplexity_sq_le hM hbddℱ,
    absEmpiricalRademacherComplexity_sq_le hM hbdd𝒢]

section PopulationRules
variable [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {S : Set α}
/-- Population Rademacher monotonicity under $\mathcal{F} \subseteq \mathcal{G}$ for separable
measurable classes uniformly bounded on a full-measure domain $S$. -/
theorem popRademacher_mono (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) (hℱ : IsSeparableMeasurableClass S ℱ)
    (h𝒢 : IsSeparableMeasurableClass S 𝒢) {M : ℝ} (hM : 0 ≤ M)
    (hbdd𝒢 : ∀ g ∈ 𝒢, ∀ a ∈ S, |g a| ≤ M) :
    popRademacher n P ℱ ≤ popRademacher n P 𝒢 := by
  simp_rw [popRademacher_eq, absPopulationRademacherComplexity_def]
  refine integral_mono_ae
    (integrable_absEmpiricalRademacherComplexity_of_separable hS hPS hℱ hM
      fun f hf ↦ hbdd𝒢 f (hsub hf))
    (integrable_absEmpiricalRademacherComplexity_of_separable hS hPS h𝒢 hM hbdd𝒢) ?_
  filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
  exact absEmpiricalRademacherComplexity_mono hsub ⟨M, fun g hg i ↦ hbdd𝒢 g hg (x i) (hx i)⟩
/-- Population Rademacher subadditivity $R_n(\mathcal{F} + \mathcal{G}) \le R_n(\mathcal{F}) +
R_n(\mathcal{G})$ on a full-measure domain $S$. -/
theorem popRademacher_add_le (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ 𝒢 : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ)
    (h𝒢 : IsSeparableMeasurableClass S 𝒢) {Mℱ M𝒢 : ℝ} (hMℱ : 0 ≤ Mℱ)
    (hbddℱ : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ Mℱ) (hM𝒢 : 0 ≤ M𝒢)
    (hbdd𝒢 : ∀ g ∈ 𝒢, ∀ a ∈ S, |g a| ≤ M𝒢) :
    popRademacher n P (ℱ + 𝒢) ≤ popRademacher n P ℱ + popRademacher n P 𝒢 := by
  have hiℱ := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS hℱ hMℱ hbddℱ
  have hi𝒢 := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS h𝒢 hM𝒢 hbdd𝒢
  have hi_add := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS (hℱ.add h𝒢) (add_nonneg hMℱ hM𝒢) (by
      rintro _ ⟨f, hf, g, hg, rfl⟩ a ha
      exact (abs_add_le _ _).trans (add_le_add (hbddℱ f hf a ha) (hbdd𝒢 g hg a ha)))
  simp_rw [popRademacher_eq, absPopulationRademacherComplexity_def]; rw [← integral_add hiℱ hi𝒢]
  refine integral_mono_ae hi_add (hiℱ.add hi𝒢) ?_
  filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
  exact absEmpiricalRademacherComplexity_add_le
    ⟨Mℱ, fun f hf i ↦ hbddℱ f hf (x i) (hx i)⟩ ⟨M𝒢, fun g hg i ↦ hbdd𝒢 g hg (x i) (hx i)⟩
/-- Population Rademacher subadditivity $R_n(\sum_{j \in J} \mathcal{F}_j) \le \sum_{j \in J}
R_n(\mathcal{F}_j)$ over a finite sum of separable measurable classes on $S$. -/
theorem popRademacher_finsetSum_le {ι : Type*} (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (J : Finset ι) (ℱ : ι → Set (α → ℝ)) (M : ι → ℝ)
    (hℱ : ∀ j ∈ J, IsSeparableMeasurableClass S (ℱ j))
    (hM : ∀ j ∈ J, 0 ≤ M j) (hbdd : ∀ j ∈ J, ∀ f ∈ ℱ j, ∀ a ∈ S, |f a| ≤ M j) :
    popRademacher n P (∑ j ∈ J, ℱ j) ≤ ∑ j ∈ J, popRademacher n P (ℱ j) := by
  classical
  have hsum_bdd : ∀ K : Finset ι, K ⊆ J →
      ∀ h ∈ ∑ j ∈ K, ℱ j, ∀ a ∈ S, |h a| ≤ ∑ j ∈ K, M j := by
    intro K hKJ; induction K using Finset.induction with
    | empty => simp [← Set.singleton_zero]
    | insert j₀ K' hj₀ ih =>
      rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀]; rintro _ ⟨f, hf, g, hg, rfl⟩ a ha
      exact (abs_add_le _ _).trans (add_le_add
        (hbdd j₀ (hKJ (Finset.mem_insert_self j₀ K')) f hf a ha)
        (ih (Finset.insert_subset_iff.mp hKJ).2 g hg a ha))
  suffices ∀ K : Finset ι, K ⊆ J →
      popRademacher n P (∑ j ∈ K, ℱ j) ≤ ∑ j ∈ K, popRademacher n P (ℱ j) from this J Subset.rfl
  intro K hKJ; induction K using Finset.induction with
  | empty => simp [popRademacher_eq, absPopulationRademacherComplexity_zero_set]
  | insert j₀ K' hj₀ ih =>
    rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀]
    have hj₀J := hKJ (Finset.mem_insert_self j₀ K')
    have hK'J := (Finset.insert_subset_iff.mp hKJ).2
    exact (popRademacher_add_le n hS hPS (hℱ j₀ hj₀J)
      (IsSeparableMeasurableClass.finsetSum fun j hj ↦ hℱ j (hK'J hj))
      (hM j₀ hj₀J) (hbdd j₀ hj₀J) (Finset.sum_nonneg fun j hj ↦ hM j (hK'J hj))
      (hsum_bdd K' hK'J)).trans (add_le_add le_rfl (ih hK'J))
/-- Unconditional scalar homogeneity $R_n(a \cdot \mathcal{F}) = |a| R_n(\mathcal{F})$. -/
theorem popRademacher_smul (n : ℕ) (P : Measure α) (a : ℝ) (ℱ : Set (α → ℝ)) :
    popRademacher n P (a • ℱ) = |a| * popRademacher n P ℱ := by
  simp_rw [popRademacher_eq, absPopulationRademacherComplexity_def,
    absEmpiricalRademacherComplexity_pointwise_smul, integral_const_mul]
/-- Population Rademacher bound $R_n(\{g\}) \le b / \sqrt{n}$ ($n \ge 1$) for a measurable
function $g$ bounded in magnitude by $b$ on $S$. -/
theorem popRademacher_singleton_le {n : ℕ} (hn : 0 < n) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {g : α → ℝ} (hg : Measurable g) {b : ℝ} (hb : 0 ≤ b) (hgb : ∀ a ∈ S, |g a| ≤ b) :
    popRademacher n P {g} ≤ b / √(n : ℝ) := by
  rw [popRademacher_eq, absPopulationRademacherComplexity_def]
  refine (integral_mono_ae
    (integrable_absEmpiricalRademacherComplexity_of_separable hS hPS
      (IsSeparableMeasurableClass.singleton hg) hb (by simpa using hgb))
    (integrable_const (b / √(n : ℝ))) ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
  exact empiricalRademacher_singleton_le hn hb x fun i ↦ hgb (x i) (hx i)
/-- Population Rademacher bound $R_n(\mathcal{C}_b) \le b / \sqrt{n}$ ($n \ge 1$) for the
constant-offset ball $\mathcal{C}_b = \{a \mapsto c \mid |c| \le b\}$. -/
theorem popRademacher_const_ball_le {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) :
    popRademacher n P (constBallClass α b) ≤ b / √(n : ℝ) := by
  rw [popRademacher_eq, absPopulationRademacherComplexity_def]
  have hint := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n) (P := P)
    MeasurableSet.univ (by simp) (IsSeparableMeasurableClass.constBall b) hb
    (by rintro _ ⟨c, hc, rfl⟩ _ _; exact hc)
  exact (integral_mono hint (integrable_const _) fun x ↦
    empiricalRademacher_constBallClass_le hn hb x).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
/-- Domain-dependent population Ledoux–Talagrand contraction: if $\varphi(a, \cdot)$ is
$l$-Lipschitz with $\varphi(a, 0) = 0$ on $S$, then
$R_n(\{a \mapsto \varphi(a, f(a)) \mid f \in \mathcal{F}\}) \le 2 l R_n(\mathcal{F})$. -/
theorem popRademacher_coord_lipschitz_le (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M) {l : ℝ} (hl : 0 ≤ l) {φ : α → ℝ → ℝ}
    (hmφ : ∀ f ∈ ℱ, Measurable (fun a ↦ φ a (f a)))
    (hφ_lip : ∀ a ∈ S, ∀ u v : ℝ, |φ a u - φ a v| ≤ l * |u - v|)
    (hφ0 : ∀ a ∈ S, φ a 0 = 0) :
    popRademacher n P ((fun (f : α → ℝ) a ↦ φ a (f a)) '' ℱ) ≤
      2 * l * popRademacher n P ℱ := by
  have hcφ : ∀ a ∈ S, Continuous (φ a) := fun a ha ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal l) fun u v ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal l hl] using hφ_lip a ha u v).continuous
  have hbdd_φ : ∀ h ∈ ((fun (f : α → ℝ) a ↦ φ a (f a)) '' ℱ), ∀ a ∈ S, |h a| ≤ l * M := by
    rintro _ ⟨f, hf, rfl⟩ a ha
    calc |φ a (f a)| = |φ a (f a) - φ a 0| := by rw [hφ0 a ha, sub_zero]
      _ ≤ l * |f a - 0| := hφ_lip a ha (f a) 0
      _ ≤ l * M := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left (hbdd f hf a ha) hl
  have hiℱ := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS hℱ hM hbdd
  have hiΦ := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS (hℱ.comp_kernel hmφ hcφ) (mul_nonneg hl hM) hbdd_φ
  simp_rw [popRademacher_eq, absPopulationRademacherComplexity_def]; rw [← integral_const_mul]
  refine integral_mono_ae hiΦ (hiℱ.const_mul (2 * l)) ?_
  filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
  exact absEmpiricalRademacherComplexity_coord_lipschitz_le ⟨M, fun f hf i ↦ hbdd f hf (x i) (hx i)⟩
    hl φ (fun i ↦ hφ_lip (x i) (hx i)) (fun i ↦ hφ0 (x i) (hx i))
/-- Population Ledoux–Talagrand contraction $R_n(\sigma(\mathcal{F})) \le 2 l R_n(\mathcal{F})$
for an $l$-Lipschitz map $\sigma : \mathbb{R} \to \mathbb{R}$ satisfying $\sigma(0) = 0$. -/
theorem popRademacher_comp_lipschitz_le (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M) {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ_lip : ∀ u v : ℝ, |σ u - σ v| ≤ l * |u - v|) (hσ0 : σ 0 = 0) :
    popRademacher n P (classComp σ ℱ) ≤ 2 * l * popRademacher n P ℱ := by
  have hσ_cont : Continuous σ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal l) fun u v ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal l hl] using hσ_lip u v).continuous
  rw [classComp_def]; exact popRademacher_coord_lipschitz_le n hS hPS hℱ hM hbdd hl
    (fun f hf ↦ hσ_cont.measurable.comp (hℱ.1 f hf)) (fun _ _ ↦ hσ_lip) (fun _ _ ↦ hσ0)
/-- Population contraction under pointwise multiplication by a measurable weight $w : \alpha \to
\mathbb{R}$ satisfying $|w(a)| \le l$ on $S$:
$R_n(\{a \mapsto w(a) f(a) \mid f \in \mathcal{F}\}) \le 2 l R_n(\mathcal{F})$. -/
theorem popRademacher_mul_bounded_fn_le (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M) {w : α → ℝ} (hw : Measurable w) {l : ℝ} (hl : 0 ≤ l)
    (hwb : ∀ a ∈ S, |w a| ≤ l) :
    popRademacher n P ((fun (f : α → ℝ) a ↦ w a * f a) '' ℱ) ≤ 2 * l * popRademacher n P ℱ :=
  popRademacher_coord_lipschitz_le n hS hPS hℱ hM hbdd hl (fun f hf ↦ hw.mul (hℱ.1 f hf))
    (fun a ha u v ↦ by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (hwb a ha) (abs_nonneg _))
    (fun _ _ ↦ mul_zero _)
/-- Population squaring bound $R_n(\mathcal{F}^2) \le 4 M R_n(\mathcal{F})$ for a separable
measurable class uniformly bounded by $M$ on $S$. -/
theorem popRademacher_sq_le (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M) :
    popRademacher n P (classSq ℱ) ≤ 4 * M * popRademacher n P ℱ := by
  have hiℱ := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS hℱ hM hbdd
  have hi_sq := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS hℱ.sq (sq_nonneg M) (by
      rintro _ ⟨f, hf, rfl⟩ a ha
      simpa [abs_sq] using pow_le_pow_left₀ (abs_nonneg _) (hbdd f hf a ha) 2)
  simp_rw [popRademacher_eq, absPopulationRademacherComplexity_def]; rw [← integral_const_mul]
  refine integral_mono_ae hi_sq (hiℱ.const_mul (4 * M)) ?_
  filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
  exact absEmpiricalRademacherComplexity_sq_le hM fun f hf i ↦ hbdd f hf (x i) (hx i)
/-- Domain-supremum form of `popRademacher_sq_le`:
$R_n(\mathcal{F}^2) \le 4 \sup_{f \in \mathcal{F}} \|f\|_{L^\infty(S)} R_n(\mathcal{F})$. -/
theorem popRademacher_sq_le_supNormOn (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ) {M : ℝ}
    (hbdd : IsUniformlyBoundedOn S M ℱ) :
    popRademacher n P (classSq ℱ) ≤ 4 * classSupNormOn S ℱ * popRademacher n P ℱ := by
  obtain ⟨_, hM', hbdd'⟩ := isUniformlyBoundedOn_classSupNormOn hbdd
  exact popRademacher_sq_le n hS hPS hℱ hM' hbdd'
/-- Population product bound $R_n(\mathcal{F}\mathcal{G}) \le 6 M (R_n(\mathcal{F}) +
R_n(\mathcal{G}))$ for separable measurable classes uniformly bounded by $M$ on $S$. -/
theorem popRademacher_mul_le (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ 𝒢 : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ)
    (h𝒢 : IsSeparableMeasurableClass S 𝒢) {M : ℝ} (hM : 0 ≤ M)
    (hbddℱ : ∀ f ∈ ℱ, ∀ a ∈ S, |f a| ≤ M) (hbdd𝒢 : ∀ g ∈ 𝒢, ∀ a ∈ S, |g a| ≤ M) :
    popRademacher n P (ℱ * 𝒢) ≤ 6 * M * (popRademacher n P ℱ + popRademacher n P 𝒢) := by
  have hiℱ := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS hℱ hM hbddℱ
  have hi𝒢 := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS h𝒢 hM hbdd𝒢
  have hi_mul := integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin n)
    hS hPS (hℱ.mul h𝒢) (sq_nonneg M) (by
      rintro _ ⟨f, hf, g, hg, rfl⟩ a ha; change |f a * g a| ≤ M ^ 2; rw [abs_mul, sq]
      exact mul_le_mul (hbddℱ f hf a ha) (hbdd𝒢 g hg a ha) (abs_nonneg _) hM)
  simp_rw [popRademacher_eq, absPopulationRademacherComplexity_def]
  rw [← integral_add hiℱ hi𝒢, ← integral_const_mul]
  refine integral_mono_ae hi_mul ((hiℱ.add hi𝒢).const_mul (6 * M)) ?_
  filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
  exact absEmpiricalRademacherComplexity_mul_le hM
    (fun f hf i ↦ hbddℱ f hf (x i) (hx i)) (fun g hg i ↦ hbdd𝒢 g hg (x i) (hx i))
/-- Domain-supremum form of `popRademacher_mul_le`: $R_n(\mathcal{F}\mathcal{G}) \le
6 \sup_{h \in \mathcal{F} \cup \mathcal{G}} \|h\|_{L^\infty(S)}
(R_n(\mathcal{F}) + R_n(\mathcal{G}))$. -/
theorem popRademacher_mul_le_supNormOn (n : ℕ) (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ 𝒢 : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ)
    (h𝒢 : IsSeparableMeasurableClass S 𝒢) {M : ℝ}
    (hbdd : IsUniformlyBoundedOn S M (ℱ ∪ 𝒢)) :
    popRademacher n P (ℱ * 𝒢) ≤
      6 * classSupNormOn S (ℱ ∪ 𝒢) * (popRademacher n P ℱ + popRademacher n P 𝒢) := by
  obtain ⟨_, hM', hbdd'⟩ := isUniformlyBoundedOn_classSupNormOn hbdd
  exact popRademacher_mul_le n hS hPS hℱ h𝒢 hM'
    (fun f hf ↦ hbdd' f (Or.inl hf)) (fun g hg ↦ hbdd' g (Or.inr hg))
end PopulationRules
end ComputingRules

/-! ### Linear Transformation Classes and Massart Bounds -/

section LinearTransformationClass
/-- Homogeneous Euclidean unit-ball linear class $\hat{\mathcal{G}}_{\mathrm{ball}} :=
\{x \mapsto \langle \omega, x \rangle \mid \|\omega\|_2 \le 1\}$ on $\mathbb{R}^d$. -/
def linearHomogBallClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ ω : EuclideanSpace ℝ (Fin d), ‖ω‖ ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ}
/-- Definitional expansion of `linearHomogBallClass`. -/
lemma linearHomogBallClass_def (d : ℕ) : linearHomogBallClass d =
    {f | ∃ ω : EuclideanSpace ℝ (Fin d), ‖ω‖ ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ} := by rfl
/-- Membership characterization for `linearHomogBallClass`. -/
@[simp] theorem mem_linearHomogBallClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ linearHomogBallClass d ↔
      ∃ ω : EuclideanSpace ℝ (Fin d), ‖ω‖ ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ := by exact Iff.rfl
/-- Affine Euclidean unit-ball linear class $\mathcal{G}_{\mathrm{ball}} :=
\{x \mapsto \langle \omega, x \rangle + b \mid \|\omega\|_2 \le 1,\,|b| \le 1\}$ on
$\mathbb{R}^d$. -/
def linearTransBallClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖ω‖ ≤ 1 ∧ |b| ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ + b}
/-- Definitional expansion of `linearTransBallClass`. -/
lemma linearTransBallClass_def (d : ℕ) : linearTransBallClass d =
    {f | ∃ (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ‖ω‖ ≤ 1 ∧ |b| ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ + b} := by rfl
/-- Membership characterization for `linearTransBallClass`. -/
@[simp] theorem mem_linearTransBallClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ linearTransBallClass d ↔ ∃ (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ‖ω‖ ≤ 1 ∧ |b| ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ + b := by exact Iff.rfl
/-- Affine Euclidean unit-sphere linear class $\mathcal{G}_{\mathrm{sphere}} :=
\{x \mapsto \langle \omega, x \rangle + b \mid \|\omega\|_2 = 1,\,|b| \le 1\}$ on
$\mathbb{R}^d$. -/
def linearTransSphereClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖ω‖ = 1 ∧ |b| ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ + b}
/-- Definitional expansion of `linearTransSphereClass`. -/
lemma linearTransSphereClass_def (d : ℕ) : linearTransSphereClass d =
    {f | ∃ (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ‖ω‖ = 1 ∧ |b| ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ + b} := by rfl
/-- Membership characterization for `linearTransSphereClass`. -/
@[simp] theorem mem_linearTransSphereClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ linearTransSphereClass d ↔ ∃ (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ‖ω‖ = 1 ∧ |b| ≤ 1 ∧ f = fun x ↦ ⟪ω, x⟫_ℝ + b := by exact Iff.rfl
/-- Inclusion $\mathcal{G}_{\mathrm{sphere}} \subseteq \mathcal{G}_{\mathrm{ball}}$. -/
theorem linearTransSphereClass_subset_ball (d : ℕ) :
    linearTransSphereClass d ⊆ linearTransBallClass d := by
  rintro _ ⟨ω, b, hω, hb, rfl⟩; exact ⟨ω, b, hω.le, hb, rfl⟩
/-- Decomposition $\mathcal{G}_{\mathrm{ball}} = \hat{\mathcal{G}}_{\mathrm{ball}} +
\mathcal{C}_1$. -/
theorem linearTransBallClass_eq_add_constBall (d : ℕ) :
    linearTransBallClass d =
      linearHomogBallClass d + constBallClass (EuclideanSpace ℝ (Fin d)) 1 := by
  ext f; simp only [mem_linearTransBallClass_iff, Set.mem_add, mem_linearHomogBallClass_iff,
    mem_constBallClass_iff]
  exact ⟨fun ⟨ω, b, hω, hb, hf⟩ ↦ ⟨fun x ↦ ⟪ω, x⟫_ℝ, ⟨ω, hω, rfl⟩, fun _ ↦ b, ⟨b, hb, rfl⟩,
    hf.symm⟩, fun ⟨_, ⟨ω, hω, rfl⟩, _, ⟨b, hb, rfl⟩, hf⟩ ↦ ⟨ω, b, hω, hb, hf.symm⟩⟩
/-- `linearHomogBallClass d` is a separable measurable class on any $S \subseteq \mathbb{R}^d$. -/
theorem isSeparableMeasurableClass_linearHomogBallClass (d : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSeparableMeasurableClass S (linearHomogBallClass d) := by
  rw [show linearHomogBallClass d =
      (fun (ω : EuclideanSpace ℝ (Fin d)) x ↦ ⟪ω, x⟫_ℝ) '' {ω | ‖ω‖ ≤ 1} by
    ext f; simp [linearHomogBallClass_def, eq_comm]]
  exact IsSeparableMeasurableClass.of_continuous_param {ω | ‖ω‖ ≤ 1} (fun ω x ↦ ⟪ω, x⟫_ℝ)
    (fun _ _ ↦ (continuous_const.inner continuous_id).measurable)
    (fun _ _ ↦ (continuous_id.inner continuous_const).continuousOn)
/-- `linearTransBallClass d` is a separable measurable class on any $S \subseteq \mathbb{R}^d$. -/
theorem isSeparableMeasurableClass_linearTransBallClass (d : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSeparableMeasurableClass S (linearTransBallClass d) := by
  rw [linearTransBallClass_eq_add_constBall]
  exact (isSeparableMeasurableClass_linearHomogBallClass d S).add
    (IsSeparableMeasurableClass.constBall 1)
/-- `linearTransSphereClass d` is a separable measurable class on any $S \subseteq
\mathbb{R}^d$. -/
theorem isSeparableMeasurableClass_linearTransSphereClass (d : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSeparableMeasurableClass S (linearTransSphereClass d) := by
  rw [show linearTransSphereClass d =
      (fun (p : EuclideanSpace ℝ (Fin d) × ℝ) x ↦ ⟪p.1, x⟫_ℝ + p.2) ''
        {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ = 1 ∧ |p.2| ≤ 1} by
    ext f; simp only [linearTransSphereClass_def, mem_image, Prod.exists, mem_ofPred_eq]
    exact ⟨fun ⟨ω, b, h1, h2, hf⟩ ↦ ⟨ω, b, ⟨h1, h2⟩, hf.symm⟩,
      fun ⟨ω, b, ⟨h1, h2⟩, hf⟩ ↦ ⟨ω, b, h1, h2, hf.symm⟩⟩]
  exact IsSeparableMeasurableClass.of_continuous_param
    {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ = 1 ∧ |p.2| ≤ 1} (fun p x ↦ ⟪p.1, x⟫_ℝ + p.2)
    (fun _ _ ↦ ((continuous_const.inner continuous_id).add continuous_const).measurable)
    (fun _ _ ↦ ((continuous_fst.inner continuous_const).add continuous_snd).continuousOn)
private lemma sum_abs_coord_le_sqrt_dim {d : ℕ} {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ ≤ 1) :
    ∑ j : Fin d, |ω j| ≤ √(d : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |ω j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs, ← EuclideanSpace.real_norm_sq_eq] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg d)
    (pow_le_one₀ (n := 2) (norm_nonneg ω) hω)))
private lemma norm_le_sqrt_dim_of_box {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ 1) : ‖x‖ ≤ √(d : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hx j) 2).trans_eq (one_pow 2)
private lemma abs_inner_le_sqrt_dim_of_box {d : ℕ} {ω x : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ ≤ 1)
    (hx : ∀ j : Fin d, |x j| ≤ 1) : |⟪ω, x⟫_ℝ| ≤ √(d : ℝ) :=
  (abs_real_inner_le_norm ω x).trans ((mul_le_mul hω (norm_le_sqrt_dim_of_box hx) (norm_nonneg x)
    zero_le_one).trans_eq (one_mul _))
/-- Empirical Rademacher bound $\hat{R}_n(\hat{\mathcal{G}}_{\mathrm{ball}})(x) \le
\sqrt{2 d \log(2d)} / \sqrt{n}$ for samples $x : \mathrm{Fin}\,n \to [-1, 1]^d$ ($d, n \ge 1$). -/
theorem empiricalRademacher_linearHomogBallClass_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ i : Fin n, ∀ j : Fin d, |x i j| ≤ 1) :
    empiricalRademacher n (linearHomogBallClass d) x ≤
      √(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) / √(n : ℝ) := by
  let _ := Classical.decEq (Fin n → ℝ); have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne : (linearHomogBallClass d).Nonempty := ⟨0, 0, by simp, by ext; simp⟩
  let coordF : Fin d → Fin n → ℝ := fun j i ↦ x i j
  let A : Finset (Fin n → ℝ) := Finset.univ.image coordF
  have hA : A.Nonempty := Finset.univ_nonempty.image coordF
  have hpt : ∀ ε : Fin n → ℤˣ,
      sSup ((fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
        |((n : ℝ))⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' linearHomogBallClass d) ≤
      (n : ℝ)⁻¹ * √(d : ℝ) * A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i| := by
    intro ε; refine csSup_le (hne.image _) ?_; rintro _ ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    dsimp only; rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
    have hswap : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪ω, x i⟫_ℝ) =
        ∑ j : Fin d, ω j * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * x i j := by
      simp_rw [PiLp.inner_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap]
    let Mε := A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|
    have hMε_nn : 0 ≤ Mε := (abs_nonneg _).trans
      (Finset.le_sup' (fun a : Fin n → ℝ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) hA.choose_spec)
    calc |∑ j : Fin d, ω j * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * x i j|
        ≤ ∑ j : Fin d, |ω j| * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * x i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
      _ ≤ ∑ j : Fin d, |ω j| * Mε := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun a : Fin n → ℝ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|)
            (Finset.mem_image_of_mem coordF (Finset.mem_univ j))) (abs_nonneg _)
      _ = (∑ j : Fin d, |ω j|) * Mε := (Finset.sum_mul _ _ _).symm
      _ ≤ √(d : ℝ) * Mε := mul_le_mul_of_nonneg_right (sum_abs_coord_le_sqrt_dim hω) hMε_nn
  let _ := Classical.decEq (Fin n)
  rw [empiricalRademacher, absEmpiricalRademacherComplexity_def]; simp only [Fintype.card_fin]
  have hexp_le : (𝔼 ε : Fin n → ℤˣ, sSup ((fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' linearHomogBallClass d)) ≤
      (n : ℝ)⁻¹ * √(d : ℝ) *
        (𝔼 ε : Fin n → ℤˣ, A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) :=
    (Finset.expect_le_expect fun ε _ ↦ hpt ε).trans_eq (Finset.mul_expect _ _ _).symm
  have hmassart : (𝔼 ε : Fin n → ℤˣ, A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) ≤
      √(n : ℝ) * √(2 * Real.log (2 * A.card)) := by
    refine @expect_sup'_abs_sum_rademacher_le (Fin n) _ (Classical.decEq (Fin n)) A hA √(n : ℝ)
      (Real.sqrt_nonneg _) fun a ha ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]))
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hx i j) 2).trans_eq (one_pow 2)
  have hlog_le : Real.log (2 * A.card) ≤ Real.log (2 * (d : ℝ)) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos zero_lt_two hA.card_pos)
      (by exact_mod_cast Nat.mul_le_mul_left 2 (Finset.card_image_le.trans_eq (by simp)))
  refine hexp_le.trans ((mul_le_mul_of_nonneg_left
    (hmassart.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le zero_le_two))
      (Real.sqrt_nonneg _))) (by positivity)).trans_eq ?_)
  have hsqrt_comb : √(d : ℝ) * √(2 * Real.log (2 * (d : ℝ))) =
      √(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]; congr 1; ring
  calc (n : ℝ)⁻¹ * √(d : ℝ) * (√(n : ℝ) * √(2 * Real.log (2 * (d : ℝ))))
      = ((n : ℝ)⁻¹ * √(n : ℝ)) * (√(d : ℝ) * √(2 * Real.log (2 * (d : ℝ)))) := by ring
    _ = √(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) / √(n : ℝ) := by
        rw [inv_mul_sqrt_eq hn_pos, hsqrt_comb, div_eq_inv_mul]
/-- Population Rademacher bound $R_n(\hat{\mathcal{G}}_{\mathrm{ball}}) \le
\sqrt{2 d \log(2d)} / \sqrt{n}$ ($d, n \ge 1$) for any probability measure $P$ supported on
$S \subseteq [-1, 1]^d$. -/
theorem popRademacher_linearHomogBallClass_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) :
    popRademacher n P (linearHomogBallClass d) ≤
      √(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) / √(n : ℝ) := by
  rw [popRademacher_eq, absPopulationRademacherComplexity_def]
  refine (integral_mono_ae
    (integrable_absEmpiricalRademacherComplexity_of_separable hS hPS
      (isSeparableMeasurableClass_linearHomogBallClass d S) (Real.sqrt_nonneg _)
      (by rintro _ ⟨ω, hω, rfl⟩ x hx; exact abs_inner_le_sqrt_dim_of_box hω (hS_box x hx)))
    (integrable_const _) ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
  exact empiricalRademacher_linearHomogBallClass_le hd hn x fun i j ↦ hS_box (x i) (hx i) j
/-- Population Rademacher bound $R_n(\mathcal{G}_{\mathrm{ball}}) \le
(\sqrt{2 d \log(2d)} + 1) / \sqrt{n}$ ($d, n \ge 1$) for any probability measure $P$ supported on
$S \subseteq [-1, 1]^d$. -/
theorem popRademacher_linearTransBallClass_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) :
    popRademacher n P (linearTransBallClass d) ≤
      (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1) / √(n : ℝ) := by
  rw [linearTransBallClass_eq_add_constBall, add_div]
  exact (popRademacher_add_le n hS hPS (isSeparableMeasurableClass_linearHomogBallClass d S)
    (IsSeparableMeasurableClass.constBall 1) (Real.sqrt_nonneg _)
    (by rintro _ ⟨ω, hω, rfl⟩ x hx; exact abs_inner_le_sqrt_dim_of_box hω (hS_box x hx))
    zero_le_one (by rintro _ ⟨b, hb, rfl⟩ _ _; exact hb)).trans
    (add_le_add (popRademacher_linearHomogBallClass_le hd hn hS hPS hS_box)
      (popRademacher_const_ball_le hn zero_le_one))
/-- Population Rademacher bound $R_n(\mathcal{G}_{\mathrm{sphere}}) \le
R_n(\mathcal{G}_{\mathrm{ball}}) \le (\sqrt{2 d \log(2d)} + 1) / \sqrt{n}$ ($d, n \ge 1$) for any
probability measure $P$ supported on $S \subseteq [-1, 1]^d$. -/
theorem popRademacher_linearTransSphereClass_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) :
    popRademacher n P (linearTransSphereClass d) ≤ popRademacher n P (linearTransBallClass d) ∧
    popRademacher n P (linearTransSphereClass d) ≤
      (√(2 * (d : ℝ) * Real.log (2 * (d : ℝ))) + 1) / √(n : ℝ) := by
  have hmono := popRademacher_mono n hS hPS (linearTransSphereClass_subset_ball d)
    (isSeparableMeasurableClass_linearTransSphereClass d S)
    (isSeparableMeasurableClass_linearTransBallClass d S)
    (add_nonneg (Real.sqrt_nonneg _) zero_le_one) (by
      rintro _ ⟨ω, b, hω, hb, rfl⟩ x hx
      exact (abs_add_le _ _).trans (add_le_add (abs_inner_le_sqrt_dim_of_box hω (hS_box x hx)) hb))
  exact ⟨hmono, hmono.trans (popRademacher_linearTransBallClass_le hd hn hS hPS hS_box)⟩
end LinearTransformationClass

/-! ### Quadrature Error Symmetrization Bound and Concrete Cube Verification -/

section QuadratureError
variable {α : Type*} [MeasurableSpace α]
/-- Monte Carlo quadrature error symmetrization bound:
$\mathbb{E}_X \sup_{f \in \mathcal{L}} |\hat{P}_X f - \int f\,\mathrm{d}P| \le 2 R_n(\mathcal{L})$
($n \ge 1$) for any separable measurable class $\mathcal{L}$ uniformly bounded on a full-measure
domain $S$. -/
theorem quadrature_error_le {n : ℕ} (hn : 0 < n) {P : Measure α} [IsProbabilityMeasure P]
    {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0) {ℒ : Set (α → ℝ)}
    (hℒ : IsSeparableMeasurableClass S ℒ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℒ, ∀ a ∈ S, |f a| ≤ M) :
    ∫ x : Fin n → α, empiricalSupDiscrepancy P ℒ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      2 * absPopulationRademacherComplexity (Fin n) P ℒ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases hℒ with ⟨hmeas, ℒ₀, hℒ₀_sub, hℒ₀_cnt, hℒ₀_app⟩
  have hae_disc : empiricalSupDiscrepancy P ℒ =ᵐ[Measure.pi fun _ : Fin n ↦ P]
      empiricalSupDiscrepancy P (S.indicator '' ℒ₀) := by
    filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
    exact empiricalSupDiscrepancy_eq_indicator_skeleton hPS hmeas hℒ₀_sub hℒ₀_app hM hbdd hx
  have hae_rad : absEmpiricalRademacherComplexity ℒ =ᵐ[Measure.pi fun _ : Fin n ↦ P]
      absEmpiricalRademacherComplexity (S.indicator '' ℒ₀) := by
    filter_upwards [ae_all_mem_of_compl_null hS hPS] with x hx
    exact absEmpiricalRademacherComplexity_eq_indicator_skeleton hℒ₀_sub hℒ₀_app hM hbdd hx
  rw [integral_congr_ae hae_disc, absPopulationRademacherComplexity_def, integral_congr_ae hae_rad,
    ← absPopulationRademacherComplexity_def]
  refine integral_empiricalSupDiscrepancy_le_two_mul_of_bdd P (hℒ₀_cnt.image S.indicator)
    (fun _ ⟨f, hf, h⟩ ↦ h ▸ (hmeas f (hℒ₀_sub hf)).indicator hS) hM ?_
  rintro _ ⟨f, hf, rfl⟩ a
  by_cases ha : a ∈ S
  · simpa [Set.indicator_of_mem ha] using hbdd f (hℒ₀_sub hf) a ha
  · simpa [Set.indicator_of_notMem ha] using hM
/-- Parameterized loss-family quadrature error bound over an arbitrary index set $U \subseteq
\iota$: if $\mathcal{L} := \ell(U)$ is separable, measurable, and uniformly bounded on $S$, then
$L(u) := \int \ell(u)\,\mathrm{d}P = \mathbb{E}_X[\hat{P}_X(\ell(u))]$ and
$\mathbb{E}_X \sup_{u \in U} |L(u) - \hat{P}_X(\ell(u))| \le 2 R_n(\ell(U))$. -/
theorem quadrature_error_image_le {ι : Type*} {n : ℕ} (hn : 0 < n) {P : Measure α}
    [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    (U : Set ι) (ℓ : ι → α → ℝ) (hℒ : IsSeparableMeasurableClass S (ℓ '' U))
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ u ∈ U, ∀ a ∈ S, |ℓ u a| ≤ M) :
    (∀ u ∈ U, ∫ x : Fin n → α, empiricalExpectation x (ℓ u)
        ∂Measure.pi (fun _ : Fin n ↦ P) = ∫ a, ℓ u a ∂P) ∧
    ∫ x : Fin n → α, sSup ((fun u ↦ |(∫ a, ℓ u a ∂P) - empiricalExpectation x (ℓ u)|) '' U)
        ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 2 * popRademacher n P (ℓ '' U) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨fun u hu ↦ integral_empiricalExpectation_pi
    (Integrable.of_bound (hℒ.1 (ℓ u) ⟨u, hu, rfl⟩).aestronglyMeasurable M
      ((ae_mem_of_compl_null hPS).mono fun a ha ↦
        (Real.norm_eq_abs _).trans_le (hbdd u hu a ha))), ?_⟩
  have hsup_eq : ∀ x : Fin n → α,
      sSup ((fun u ↦ |(∫ a, ℓ u a ∂P) - empiricalExpectation x (ℓ u)|) '' U) =
        empiricalSupDiscrepancy P (ℓ '' U) x := fun x ↦ by
    rw [empiricalSupDiscrepancy_def, ← image_comp]
    exact congrArg sSup (image_congr fun _ _ ↦ abs_sub_comm _ _)
  simp_rw [hsup_eq]
  exact quadrature_error_le hn hS hPS hℒ hM (by rintro _ ⟨u, hu, rfl⟩; exact hbdd u hu)
/-- Composed pointwise-loss quadrature error bound: for $\mathcal{F} \subseteq (\alpha \to
\mathbb{R})$ and $l : \alpha \to \mathbb{R} \to \mathbb{R}$ fibrewise continuous on $S$, letting
$\mathcal{L} := \{a \mapsto l(a, u(a)) \mid u \in \mathcal{F}\}$ and
$L(u) := \int l(a, u(a))\,\mathrm{d}P(a)$, one has $\mathbb{E}_X[\hat{P}_X(l(\cdot, u(\cdot)))] =
L(u)$ and $\mathbb{E}_X \sup_{u \in \mathcal{F}} |L(u) - \hat{P}_X(l(\cdot, u(\cdot)))| \le
2 R_n(\mathcal{L})$. -/
theorem quadrature_error_comp_loss_le {n : ℕ} (hn : 0 < n) {P : Measure α}
    [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0)
    {ℱ : Set (α → ℝ)} (hℱ : IsSeparableMeasurableClass S ℱ)
    {l : α → ℝ → ℝ} (hml : ∀ u ∈ ℱ, Measurable (fun a ↦ l a (u a)))
    (hcl : ∀ a ∈ S, Continuous (l a)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ u ∈ ℱ, ∀ a ∈ S, |l a (u a)| ≤ M) :
    (∀ u ∈ ℱ, ∫ x : Fin n → α, empiricalExpectation x (fun a ↦ l a (u a))
        ∂Measure.pi (fun _ : Fin n ↦ P) = ∫ a, l a (u a) ∂P) ∧
    ∫ x : Fin n → α,
        sSup ((fun u ↦ |(∫ a, l a (u a) ∂P) - empiricalExpectation x (fun a ↦ l a (u a))|) '' ℱ)
        ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      2 * popRademacher n P ((fun (u : α → ℝ) a ↦ l a (u a)) '' ℱ) :=
  quadrature_error_image_le hn hS hPS ℱ (fun u a ↦ l a (u a)) (hℱ.comp_kernel hml hcl) hM hbdd
end QuadratureError

/-! ### Unit-Cube Lebesgue Probability Measure, Sharpness Witness, and Non-Vacuity -/

section UnitCubeVerification
/-- Closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitClosedCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional expansion of `unitClosedCube`. -/
lemma unitClosedCube_def (d : ℕ) :
    unitClosedCube d = {x | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1} := by rfl
/-- Membership characterization for `unitClosedCube`. -/
@[simp] theorem mem_unitClosedCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitClosedCube d ↔ ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1 := by exact Iff.rfl
/-- Uniform Lebesgue probability measure on $[0, 1]^d \subseteq \mathrm{EuclideanSpace}\,\mathbb{R}
\,(\mathrm{Fin}\,d)$. -/
def unitCubeProbMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).map
    (EuclideanSpace.equiv (Fin d) ℝ).symm
private instance instIsProbabilityMeasure_restrict_unitIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
/-- `unitCubeProbMeasure d` is a Borel probability measure on `EuclideanSpace ℝ (Fin d)`. -/
scoped instance instIsProbabilityMeasure_unitCubeProbMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeProbMeasure d) :=
  ⟨by rw [unitCubeProbMeasure, Measure.map_apply
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩
/-- `unitClosedCube d` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_unitClosedCube (d : ℕ) : MeasurableSet (unitClosedCube d) := by
  rw [show unitClosedCube d =
      ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹' Set.Icc (0 : ℝ) 1 by
    ext x; simp [unitClosedCube_def]]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
/-- `unitCubeProbMeasure d` assigns measure $0$ to the complement of `unitClosedCube d`. -/
theorem unitCubeProbMeasure_compl_eq_zero (d : ℕ) :
    unitCubeProbMeasure d (unitClosedCube d)ᶜ = 0 := by
  rw [unitCubeProbMeasure, Measure.map_apply
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
    (measurableSet_unitClosedCube d).compl]
  have hnull : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hae := ae_all_mem_of_compl_null (κ := Fin d)
    (P := volume.restrict (Set.Icc (0 : ℝ) 1)) measurableSet_Icc hnull
  refine measure_mono_null ?_ (ae_iff.mp hae); intro y hy hmem; exact hy hmem
/-- Every point of `unitClosedCube d` has coordinates bounded in absolute value by $1$. -/
theorem abs_coord_le_one_of_mem_unitClosedCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitClosedCube d) (j : Fin d) : |x j| ≤ 1 := by
  rcases hx j with ⟨h0, h1⟩; exact abs_le.mpr ⟨by linarith, h1⟩
private lemma univ_pi_units_congr_fin {n : ℕ} (d₁ d₂ : DecidableEq (Fin n)) :
    @Finset.univ (Fin n → ℤˣ) (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (Fin n → ℤˣ) (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) d₂ _ _) := by ext; simp
/-- Genuine-carrier counterexample on $[0, 1]^1$ under uniform Lebesgue measure (`d = 1, n = 1`):
$R_1(\mathcal{G}_{\mathrm{sphere}}) > (\sqrt{2 \cdot 1 \cdot \log 1} + 1) / \sqrt{1} = 1$,
showing that the factor $2$ inside $\log(2d)$ cannot be omitted in
`popRademacher_linearTransSphereClass_le`. -/
theorem gt_unadjusted_log_bound_linearTransSphereClass_dim_one :
    (√(2 * ((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ)) + 1) / √((1 : ℕ) : ℝ) <
      popRademacher 1 (unitCubeProbMeasure 1) (linearTransSphereClass 1) := by
  rw [show (√(2 * ((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ)) + 1) / √((1 : ℕ) : ℝ) = 1 by simp]
  let ω₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hω₁ : ‖ω₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ⟪ω₁, x⟫_ℝ + 1
  have hf₁_mem : f₁ ∈ linearTransSphereClass 1 := ⟨ω₁, 1, hω₁, by norm_num, rfl⟩
  have hbdd_sph : ∀ f ∈ linearTransSphereClass 1, ∀ x ∈ unitClosedCube 1, |f x| ≤ 2 := by
    rintro _ ⟨ω, b, hω, hb, rfl⟩ x hx
    have hinn : |⟪ω, x⟫_ℝ| ≤ 1 := (abs_inner_le_sqrt_dim_of_box hω.le
      (abs_coord_le_one_of_mem_unitClosedCube hx)).trans_eq (by simp)
    linarith [abs_add_le ⟪ω, x⟫_ℝ b]
  have hemp_ge : ∀ x : Fin 1 → EuclideanSpace ℝ (Fin 1), (∀ i, x i ∈ unitClosedCube 1) →
      x 0 0 + 1 ≤ absEmpiricalRademacherComplexity (linearTransSphereClass 1) x := by
    intro x hx; have hx0 : 0 ≤ x 0 0 := (hx 0 0).1
    rw [absEmpiricalRademacherComplexity_def]; dsimp only
    rw [univ_pi_units_congr_fin (Classical.decEq (Fin 1)) inferInstance]
    refine Finset.le_expect Finset.univ_nonempty fun ε _ ↦ ?_
    have hval : |(Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * f₁ (x i)| =
        x 0 0 + 1 := by
      simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, f₁, ω₁,
        EuclideanSpace.inner_single_left, conj_trivial]
      rcases Int.units_eq_one_or (ε 0) with h | h
      · rw [h]; simp [abs_of_nonneg (by linarith : 0 ≤ x 0 0 + 1)]
      · rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        rw [show (-1 : ℝ) * (x 0 0 + 1) = -(x 0 0 + 1) by ring, abs_neg,
          abs_of_nonneg (by linarith : 0 ≤ x 0 0 + 1)]
    exact hval ▸ le_csSup (bddAbove_radEval ⟨2, fun f hf i ↦ hbdd_sph f hf (x i) (hx i)⟩ ε)
      ⟨f₁, hf₁_mem, rfl⟩
  let P₁ := unitCubeProbMeasure 1; let πP₁ := Measure.pi fun _ : Fin 1 ↦ P₁
  have hm_proj : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hx_int : Integrable (fun x : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ x 0 0) πP₁ := by
    refine Integrable.of_bound (hm_proj.comp (measurable_pi_apply (0 : Fin 1))).aestronglyMeasurable
      1 ?_
    filter_upwards [ae_all_mem_of_compl_null (measurableSet_unitClosedCube 1)
      (unitCubeProbMeasure_compl_eq_zero 1)] with x hx
    exact (Real.norm_eq_abs _).trans_le (abs_coord_le_one_of_mem_unitClosedCube (hx 0) 0)
  have hint_le : ∫ x, (x 0 0 + 1) ∂πP₁ ≤ popRademacher 1 P₁ (linearTransSphereClass 1) := by
    rw [popRademacher_eq, absPopulationRademacherComplexity_def]
    refine integral_mono_ae (hx_int.add (integrable_const 1))
      (integrable_absEmpiricalRademacherComplexity_of_separable (κ := Fin 1)
        (measurableSet_unitClosedCube 1) (unitCubeProbMeasure_compl_eq_zero 1)
        (isSeparableMeasurableClass_linearTransSphereClass 1 (unitClosedCube 1)) (by norm_num)
        hbdd_sph) ?_
    filter_upwards [ae_all_mem_of_compl_null (measurableSet_unitClosedCube 1)
      (unitCubeProbMeasure_compl_eq_zero 1)] with x hx
    exact hemp_ge x hx
  have hint_coord_pos : 0 < ∫ x : Fin 1 → EuclideanSpace ℝ (Fin 1), x 0 0 ∂πP₁ := by
    let μ₁ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have h1 : (∫ x : Fin 1 → EuclideanSpace ℝ (Fin 1), x 0 0 ∂πP₁) =
        ∫ z : EuclideanSpace ℝ (Fin 1), z 0 ∂P₁ := by
      have hm0 := measurable_pi_apply (X := fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) (0 : Fin 1)
      rw [← (measurePreserving_eval (fun _ : Fin 1 ↦ P₁) (0 : Fin 1)).map_eq,
        integral_map hm0.aemeasurable hm_proj.aestronglyMeasurable]
    have h2 : (∫ z : EuclideanSpace ℝ (Fin 1), z 0 ∂P₁) =
        ∫ y : Fin 1 → ℝ, y 0 ∂Measure.pi (fun _ : Fin 1 ↦ μ₁) := by
      change (∫ z : EuclideanSpace ℝ (Fin 1), z 0 ∂(Measure.pi fun _ : Fin 1 ↦ μ₁).map
        (EuclideanSpace.equiv (Fin 1) ℝ).symm) = _
      exact integral_map (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.aemeasurable
        hm_proj.aestronglyMeasurable
    have h3 : (∫ y : Fin 1 → ℝ, y 0 ∂Measure.pi (fun _ : Fin 1 ↦ μ₁)) = ∫ t : ℝ, t ∂μ₁ := by
      have hm0 := measurable_pi_apply (X := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 1 ↦ μ₁) (0 : Fin 1)).map_eq]
      exact (integral_map hm0.aemeasurable measurable_id'.aestronglyMeasurable).symm
    rw [h1, h2, h3]
    let g : ℝ → ℝ := (Set.Icc (1 / 2 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ)
    have hg_int : Integrable g μ₁ := (integrable_const (1 / 2 : ℝ)).indicator measurableSet_Icc
    have ht_int : Integrable (fun t : ℝ ↦ t) μ₁ := Integrable.of_bound
      measurable_id'.aestronglyMeasurable 1 ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
    have hgle : g ≤ᵐ[μ₁] fun t : ℝ ↦ t := (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      dsimp only [g]; by_cases h : t ∈ Set.Icc (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_mem h]; exact h.1
      · rw [Set.indicator_of_notMem h]; exact ht.1
    have hg_val : ∫ t, g t ∂μ₁ = 1 / 4 := by
      rw [integral_indicator measurableSet_Icc, integral_const, Measure.restrict_restrict
        measurableSet_Icc, Set.Icc_inter_Icc, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
        min_eq_left le_rfl, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    linarith [integral_mono_ae hg_int ht_int hgle]
  have hint_split : ∫ x : Fin 1 → EuclideanSpace ℝ (Fin 1), (x 0 0 + 1) ∂πP₁ =
      (∫ x : Fin 1 → EuclideanSpace ℝ (Fin 1), x 0 0 ∂πP₁) + 1 := by
    rw [integral_add hx_int (integrable_const 1), integral_const, probReal_univ, one_smul]
  linarith
/-- Intended-domain non-vacuity verification on $[0, 1]^2 \subseteq
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ under the uniform Lebesgue probability
measure `unitCubeProbMeasure 2`: all hypotheses of `popRademacher_linearTransBallClass_le` and
`quadrature_error_le` hold jointly and yield the explicit $O(n^{-1/2})$ quadrature bound. -/
theorem unitCubeProbMeasure_quadrature_nonvacuity {n : ℕ} (hn : 0 < n) :
    MeasurableSet (unitClosedCube 2) ∧
    unitCubeProbMeasure 2 (unitClosedCube 2)ᶜ = 0 ∧
    IsSeparableMeasurableClass (unitClosedCube 2) (linearTransBallClass 2) ∧
    ∫ x : Fin n → EuclideanSpace ℝ (Fin 2),
        empiricalSupDiscrepancy (unitCubeProbMeasure 2) (linearTransBallClass 2) x
        ∂Measure.pi (fun _ : Fin n ↦ unitCubeProbMeasure 2) ≤
      2 * ((√(2 * ((2 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ))) + 1) / √(n : ℝ)) := by
  have hS := measurableSet_unitClosedCube 2
  have hPS := unitCubeProbMeasure_compl_eq_zero 2
  have hsep := isSeparableMeasurableClass_linearTransBallClass 2 (unitClosedCube 2)
  have hbdd : ∀ f ∈ linearTransBallClass 2, ∀ x ∈ unitClosedCube 2, |f x| ≤ √(2 : ℝ) + 1 := by
    rintro _ ⟨ω, b, hω, hb, rfl⟩ x hx
    exact (abs_add_le _ _).trans (add_le_add ((abs_inner_le_sqrt_dim_of_box hω
      (abs_coord_le_one_of_mem_unitClosedCube hx)).trans_eq (by norm_cast)) hb)
  have hquad := quadrature_error_le hn hS hPS hsep (by positivity) hbdd
  have hlin := popRademacher_linearTransBallClass_le (by decide : 0 < 2) hn hS hPS
    fun x hx ↦ abs_coord_le_one_of_mem_unitClosedCube hx
  exact ⟨hS, hPS, hsep, hquad.trans (mul_le_mul_of_nonneg_left hlin zero_le_two)⟩
end UnitCubeVerification
end Papers.arxiv_2206_07474
