module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.Spaces
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import PaperLib.Data.EReal.ENNReal

/-!
# Demyanov–Rubinov Subdifferentials, Uniform Subdifferentiability, and Calculus Rules

Finite-dimensional and functional directional subdifferentials, uniform and absolute uniform
subdifferentiability, subdifferential calculus rules, and Bolza problem formulations from
A. V. Fominyh, *The Subdifferential Descent Method in a Nonsmooth Variational Problem*
(`arXiv:2205.01093`, Section 2 and Section 4):

1. **Right-hand directional derivatives**: `HasDirDerivRight` and `dirDerivRight`
   (eqs. `\label{3}` and `\label{3'}`).
2. **Finite-dimensional subdifferentiability**: `IsSubdiffAt`, support attainment on compact convex
   subdifferentials, uniqueness of the subdifferential via Hahn–Banach separation, and the
   remainder decomposition `subdiffRemainder` (eq. `\label{3''}`).
3. **Uniform and absolute uniform subdifferentiability**: `IsUniformlySubdiffAt`,
   `IsAbsUniformlySubdiffAlong`, and the Demyanov–Vasil'ev local-Lipschitz sufficiency criterion
   (line 149 and eq. `\label{11}`).
4. **Functional subdifferentiability on $X = C_n[0, T] \times P_n[0, T]$**: `IsFuncSubdiffAt`
   (eq. `\label{3'}`), characterized via convex weakly compact subsets of $L_2^{2n}[0, T]$.
5. **Subdifferential calculus rules**: nonnegative scalar multiplication, differentiable
   functions, finite sums, and finite pointwise maxima of differentiable functions.
6. **Bolza variational problem and Tonelli–Ioffe / Rockafellar regularity**: `bolzaFunctional`,
   `erealIntervalIntegral`, `bolzaFunctionalEReal`, `HasBoundaryConditions`, `IsBolzaMeasurable`,
   `rockafellarConjugate`, `IsIoffeBolzaIntegrand`, and `IsRockafellarBolzaIntegrand`.

## Main declarations

* `Papers.arxiv_2205_01093.HasDirDerivRight`, `Papers.arxiv_2205_01093.dirDerivRight`.
* `Papers.arxiv_2205_01093.IsSubdiffAt`, `Papers.arxiv_2205_01093.subdiffRemainder`,
  `Papers.arxiv_2205_01093.IsUniformlySubdiffAt`,
  `Papers.arxiv_2205_01093.IsAbsUniformlySubdiffAlong`,
  `Papers.arxiv_2205_01093.IsFuncSubdiffAt`.
* `Papers.arxiv_2205_01093.exists_isMaxOn_inner`,
  `Papers.arxiv_2205_01093.subdiff_unique_of_isSubdiffAt`,
  `Papers.arxiv_2205_01093.isUniformlySubdiffAt_of_isSubdiffAt_of_locallyLipschitz`.
* `Papers.arxiv_2205_01093.isSubdiffAt_smul_nonneg`,
  `Papers.arxiv_2205_01093.isSubdiffAt_of_hasFDerivAt`,
  `Papers.arxiv_2205_01093.isSubdiffAt_add`,
  `Papers.arxiv_2205_01093.isSubdiffAt_finset_sup'`.
* `Papers.arxiv_2205_01093.bolzaFunctional`, `Papers.arxiv_2205_01093.erealIntervalIntegral`,
  `Papers.arxiv_2205_01093.bolzaFunctionalEReal`,
  `Papers.arxiv_2205_01093.HasBoundaryConditions`, `Papers.arxiv_2205_01093.IsBolzaMeasurable`,
  `Papers.arxiv_2205_01093.rockafellarConjugate`,
  `Papers.arxiv_2205_01093.IsIoffeBolzaIntegrand`,
  `Papers.arxiv_2205_01093.IsRockafellarBolzaIntegrand`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 2, eqs. `\label{1}`–`\label{2}` (lines 116–124): `bolzaFunctional`,
    `HasBoundaryConditions`.
  - Section 2, eqs. `\label{3}`–`\label{3'''}` (lines 136–163): `HasDirDerivRight`,
    `IsSubdiffAt`, `subdiffRemainder`, `IsUniformlySubdiffAt`, `IsAbsUniformlySubdiffAlong`,
    `IsFuncSubdiffAt`, `isUniformlySubdiffAt_of_isSubdiffAt_of_locallyLipschitz`.
  - Section 2, `Theorem 1.1` & `Theorem 1.2` (lines 194–231): `erealIntervalIntegral`,
    `bolzaFunctionalEReal`, `IsBolzaMeasurable`, `rockafellarConjugate`, `IsIoffeBolzaIntegrand`,
    `IsRockafellarBolzaIntegrand`.
  - Section 4, subdifferential calculus rules (lines 396–411): `isSubdiffAt_smul_nonneg`,
    `isSubdiffAt_of_hasFDerivAt`, `isSubdiffAt_add`, `isSubdiffAt_finset_sup'`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2205_01093

/-! ### Right-hand directional derivatives -/

/-- The right-hand directional derivative $\frac{\partial \varphi(x)}{\partial g} =
\lim_{\alpha \downarrow 0} \frac{\varphi(x + \alpha g) - \varphi(x)}{\alpha}$
(eqs. `\label{3}` and `\label{3'}`). -/
noncomputable def dirDerivRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → ℝ) (x g : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α)

/-- Definitional characterization of `dirDerivRight`. -/
lemma dirDerivRight_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → ℝ) (x g : E) :
    dirDerivRight φ x g = limUnder (𝓝[>] (0 : ℝ)) (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α) :=
  rfl

/-- Proposition asserting that $\varphi$ has right-hand directional derivative $d$ at $x$ in
direction $g$ as $\alpha \downarrow 0$. -/
def HasDirDerivRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → ℝ) (x g : E) (d : ℝ) : Prop :=
  Tendsto (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- Definitional characterization of `HasDirDerivRight`. -/
lemma hasDirDerivRight_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → ℝ) (x g : E) (d : ℝ) :
    HasDirDerivRight φ x g d ↔
      Tendsto (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
  Iff.rfl

/-- If `HasDirDerivRight φ x g d`, then `dirDerivRight φ x g = d`. -/
lemma HasDirDerivRight.dirDerivRight_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → ℝ} {x g : E} {d : ℝ} (h : HasDirDerivRight φ x g d) :
    dirDerivRight φ x g = d :=
  h.limUnder_eq

/-- Right-hand directional derivative of a sum. -/
lemma HasDirDerivRight.add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ₁ φ₂ : E → ℝ} {x g : E} {d₁ d₂ : ℝ}
    (h₁ : HasDirDerivRight φ₁ x g d₁) (h₂ : HasDirDerivRight φ₂ x g d₂) :
    HasDirDerivRight (fun y ↦ φ₁ y + φ₂ y) x g (d₁ + d₂) := by
  have hfun : (fun α : ℝ ↦ ((φ₁ (x + α • g) + φ₂ (x + α • g)) - (φ₁ x + φ₂ x)) / α) =
      fun α : ℝ ↦ (φ₁ (x + α • g) - φ₁ x) / α + (φ₂ (x + α • g) - φ₂ x) / α := by
    ext α
    ring
  rw [HasDirDerivRight, hfun]
  exact Filter.Tendsto.add h₁ h₂

/-- Right-hand directional derivative of a scalar multiple. -/
lemma HasDirDerivRight.const_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → ℝ} {x g : E} {d : ℝ} (c : ℝ) (h : HasDirDerivRight φ x g d) :
    HasDirDerivRight (fun y ↦ c * φ y) x g (c * d) := by
  have hfun : (fun α : ℝ ↦ (c * φ (x + α • g) - c * φ x) / α) =
      fun α : ℝ ↦ c * ((φ (x + α • g) - φ x) / α) := by
    ext α
    ring
  rw [HasDirDerivRight, hfun]
  exact Filter.Tendsto.const_mul c h

/-- A Fréchet differentiable function has right-hand directional derivative `f' g` in every
direction `g`. -/
lemma HasDirDerivRight.of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt φ f' x) (g : E) :
    HasDirDerivRight φ x g (f' g) := by
  have hline : HasDerivAt (fun α : ℝ ↦ φ (x + α • g)) (f' g) 0 := by
    have h1 : HasDerivAt (fun α : ℝ ↦ x + α • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x
    have hf0 : HasFDerivAt φ f' (x + (0 : ℝ) • g) := by simpa using hf
    exact hf0.comp_hasDerivAt 0 h1
  rw [hasDerivAt_iff_tendsto_slope_zero] at hline
  rw [HasDirDerivRight]
  refine (hline.mono_left (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  simp only [smul_eq_mul, zero_add, zero_smul, add_zero, div_eq_inv_mul]

/-! ### Finite-dimensional Demyanov–Rubinov subdifferentiability -/

/-- Support function attainment: on a nonempty compact set $D$ in a real inner product space,
$v \mapsto \langle v, g \rangle$ attains its maximum on $D$. -/
lemma exists_isMaxOn_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} (hne : D.Nonempty) (hcomp : IsCompact D) (g : E) :
    ∃ v₀ ∈ D, IsMaxOn (fun v ↦ ⟪v, g⟫_ℝ) D v₀ :=
  hcomp.exists_isMaxOn hne ((continuous_id.inner continuous_const).continuousOn)

/-- Support function equals `⟪v₀, g⟫` at any maximizer `v₀ ∈ D`. -/
lemma sSup_image_inner_eq_of_isMaxOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {g v₀ : E} (hv₀ : v₀ ∈ D) (hmax : IsMaxOn (fun v ↦ ⟪v, g⟫_ℝ) D v₀) :
    sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D) = ⟪v₀, g⟫_ℝ := by
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨v₀, hv₀⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hmax hv
  · refine le_csSup ?_ ⟨v₀, hv₀, rfl⟩
    exact ⟨⟪v₀, g⟫_ℝ, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩

/-- A function $\varphi : E \to \mathbb{R}$ is subdifferentiable at $x \in E$ with subdifferential
$D \subset E$ if $D$ is nonempty, compact, and convex and $\frac{\partial \varphi(x)}{\partial g}
= \max_{v \in D} \langle v, g \rangle$ for all $g \in E$ (eq. `\label{3}`). -/
def IsSubdiffAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x : E) (D : Set E) : Prop :=
  D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧
    ∀ g : E, HasDirDerivRight φ x g (sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D))

/-- Definitional characterization of `IsSubdiffAt`. -/
lemma isSubdiffAt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x : E) (D : Set E) :
    IsSubdiffAt φ x D ↔
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧
        ∀ g : E, HasDirDerivRight φ x g (sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D)) :=
  Iff.rfl

/-- Uniqueness of the compact convex subdifferential via geometric Hahn–Banach separation. -/
theorem subdiff_unique_of_isSubdiffAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {x : E} {D₁ D₂ : Set E}
    (h₁ : IsSubdiffAt φ x D₁) (h₂ : IsSubdiffAt φ x D₂) :
    D₁ = D₂ := by
  have hsup : ∀ g : E, sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D₁) = sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D₂) := fun g ↦
    tendsto_nhds_unique (h₁.2.2.2 g) (h₂.2.2.2 g)
  suffices hsub : ∀ {A B : Set E}, A.Nonempty → IsCompact A → Convex ℝ A →
      B.Nonempty → IsCompact B → Convex ℝ B →
      (∀ g : E, sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' A) = sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' B)) → A ⊆ B by
    exact le_antisymm (hsub h₁.1 h₁.2.1 h₁.2.2.1 h₂.1 h₂.2.1 h₂.2.2.1 hsup)
      (hsub h₂.1 h₂.2.1 h₂.2.2.1 h₁.1 h₁.2.1 h₁.2.2.1 fun g ↦ (hsup g).symm)
  intro A B _ hAcomp _ hBne hBcomp hBconv heq v₀ hv₀
  by_contra hv₀B
  obtain ⟨f, u, hv₀u, hfu⟩ := geometric_hahn_banach_point_closed hBconv hBcomp.isClosed hv₀B
  let g : E := -((InnerProductSpace.toDual ℝ E).symm f)
  have hfg : ∀ v : E, ⟪v, g⟫_ℝ = -f v := fun v ↦ by
    simp only [g, inner_neg_right, neg_inj]
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  obtain ⟨w₀, hw₀, hw₀max⟩ := exists_isMaxOn_inner hBne hBcomp g
  have hle_B : sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' B) < ⟪v₀, g⟫_ℝ := by
    rw [sSup_image_inner_eq_of_isMaxOn hw₀ hw₀max, hfg w₀, hfg v₀]
    linarith [hfu w₀ hw₀]
  have hle_A : ⟪v₀, g⟫_ℝ ≤ sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' A) := by
    obtain ⟨a₀, ha₀, ha₀max⟩ := exists_isMaxOn_inner ⟨v₀, hv₀⟩ hAcomp g
    rw [sSup_image_inner_eq_of_isMaxOn ha₀ ha₀max]
    exact ha₀max hv₀
  linarith [heq g]

/-- The subdifferential remainder $o(\alpha, x, g) = \varphi(x + \alpha g) - \varphi(x) -
\alpha \max_{v \in D} \langle v, g \rangle$ (eq. `\label{3''}`). -/
noncomputable def subdiffRemainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x : E) (D : Set E) (α : ℝ) (g : E) : ℝ :=
  φ (x + α • g) - φ x - α * sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D)

/-- Definitional characterization of `subdiffRemainder`. -/
lemma subdiffRemainder_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x : E) (D : Set E) (α : ℝ) (g : E) :
    subdiffRemainder φ x D α g =
      φ (x + α • g) - φ x - α * sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D) :=
  rfl

/-- If `IsSubdiffAt φ x D`, then `subdiffRemainder φ x D α g / α → 0` as `α ↓ 0`. -/
lemma tendsto_subdiffRemainder_div_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {x : E} {D : Set E} (h : IsSubdiffAt φ x D) (g : E) :
    Tendsto (fun α : ℝ ↦ subdiffRemainder φ x D α g / α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 := (h.2.2.2 g).sub_const (sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D))
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hne : α ≠ 0 := ne_of_gt hα
  simp [subdiffRemainder, sub_div, mul_div_cancel_left₀ _ hne]

/-! ### Uniform and absolute uniform subdifferentiability -/

/-- A function $\varphi : E \to \mathbb{R}$ is uniformly subdifferentiable at $x$ with
subdifferential $D$ if for every $g \in E$ and $\varepsilon > 0$ there exist $\delta > 0$ and
$\alpha_0 > 0$ such that $|o(\alpha, x, \overline{g})| < \alpha \varepsilon$ for all
$\overline{g} \in \overline{B}_\delta(g)$ and $\alpha \in (0, \alpha_0)$ (line 149). -/
def IsUniformlySubdiffAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x : E) (D : Set E) : Prop :=
  IsSubdiffAt φ x D ∧
    ∀ g : E, ∀ ε > 0, ∃ δ > 0, ∃ α₀ > 0,
      ∀ g' ∈ Metric.closedBall g δ, ∀ α ∈ Set.Ioo (0 : ℝ) α₀,
        |subdiffRemainder φ x D α g'| < α * ε

/-- Definitional characterization of `IsUniformlySubdiffAt`. -/
lemma isUniformlySubdiffAt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x : E) (D : Set E) :
    IsUniformlySubdiffAt φ x D ↔
      IsSubdiffAt φ x D ∧
        ∀ g : E, ∀ ε > 0, ∃ δ > 0, ∃ α₀ > 0,
          ∀ g' ∈ Metric.closedBall g δ, ∀ α ∈ Set.Ioo (0 : ℝ) α₀,
            |subdiffRemainder φ x D α g'| < α * ε :=
  Iff.rfl

/-- Demyanov–Vasil'ev lemma (line 149, `\cite{DemyanovVasiliev}`): if $\varphi$ is subdifferentiable
at $x$ and locally Lipschitz continuous in a neighborhood of $x$, then $\varphi$ is uniformly
subdifferentiable at $x$. -/
theorem isUniformlySubdiffAt_of_isSubdiffAt_of_locallyLipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {x : E} {D : Set E} (hsub : IsSubdiffAt φ x D)
    {L : ℝ≥0} {r : ℝ} (hr : 0 < r) (hlip : LipschitzOnWith L φ (Metric.ball x r)) :
    IsUniformlySubdiffAt φ x D := by
  refine ⟨hsub, fun g ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := hsub.2.1.isBounded.subset_closedBall 0
  set M₀ : ℝ := max M 0
  have hM₀ : ∀ v ∈ D, ‖v‖ ≤ M₀ := fun v hv ↦ by
    have hv' := hM hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv'
    exact hv'.trans (le_max_left M 0)
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  set C : ℝ := (L : ℝ) + M₀ + 1
  have hC_pos : 0 < C := by linarith [L.coe_nonneg]
  set δ : ℝ := min 1 (ε / (2 * C))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have htend := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_subdiffRemainder_div_self hsub g)
    (ε / 2) (half_pos hε)
  obtain ⟨α₁, hα₁_pos, hα₁⟩ := htend
  set R : ℝ := ‖g‖ + 1
  have hR_pos : 0 < R := by linarith [norm_nonneg g]
  set α₀ : ℝ := min α₁ (r / R)
  have hα₀_pos : 0 < α₀ := lt_min hα₁_pos (div_pos hr hR_pos)
  refine ⟨δ, hδ_pos, α₀, hα₀_pos, fun g' hg' α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα.1
  have hg'_dist : ‖g' - g‖ ≤ δ := by simpa [dist_eq_norm] using hg'
  have hg'_norm : ‖g'‖ ≤ R := by
    calc
      ‖g'‖ = ‖(g' - g) + g‖ := by abel_nf
      _ ≤ ‖g' - g‖ + ‖g‖ := norm_add_le _ _
      _ ≤ δ + ‖g‖ := add_le_add_left hg'_dist ‖g‖
      _ ≤ 1 + ‖g‖ := add_le_add_left (min_le_left _ _) ‖g‖
      _ = R := add_comm 1 ‖g‖
  have hball_g : x + α • g ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hα_pos]
    calc
      α * ‖g‖ < (r / R) * R :=
        mul_lt_mul'' (hα.2.trans_le (min_le_right _ _)) (by linarith) hα_pos.le (norm_nonneg g)
      _ = r := div_mul_cancel₀ r hR_pos.ne'
  have hball_g' : x + α • g' ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hα_pos]
    calc
      α * ‖g'‖ ≤ α * R := mul_le_mul_of_nonneg_left hg'_norm hα_pos.le
      _ < (r / R) * R := mul_lt_mul_of_pos_right (hα.2.trans_le (min_le_right _ _)) hR_pos
      _ = r := div_mul_cancel₀ r hR_pos.ne'
  have hrem_g : |subdiffRemainder φ x D α g| < α * (ε / 2) := by
    have hdist : dist α 0 < α₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
      exact hα.2.trans_le (min_le_left _ _)
    have hq := hα₁ hα_pos hdist
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hα_pos, div_lt_iff₀ hα_pos] at hq
    linarith
  have hlip_diff : |φ (x + α • g') - φ (x + α • g)| ≤ (L : ℝ) * (α * ‖g' - g‖) := by
    have h1 := hlip.dist_le_mul (x + α • g') hball_g' (x + α • g) hball_g
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hα_pos] at h1
    exact h1
  obtain ⟨v₁, hv₁, hv₁max⟩ := exists_isMaxOn_inner hsub.1 hsub.2.1 g'
  obtain ⟨v₂, hv₂, hv₂max⟩ := exists_isMaxOn_inner hsub.1 hsub.2.1 g
  have hsup_diff :
      |sSup ((fun v ↦ ⟪v, g'⟫_ℝ) '' D) - sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D)| ≤ M₀ * ‖g' - g‖ := by
    rw [sSup_image_inner_eq_of_isMaxOn hv₁ hv₁max, sSup_image_inner_eq_of_isMaxOn hv₂ hv₂max,
      abs_le]
    constructor
    · have hle : ⟪v₂, g'⟫_ℝ ≤ ⟪v₁, g'⟫_ℝ := hv₁max hv₂
      have hsub_inner : ⟪v₂, g'⟫_ℝ - ⟪v₂, g⟫_ℝ = ⟪v₂, g' - g⟫_ℝ := (inner_sub_right v₂ g' g).symm
      have habs : |⟪v₂, g' - g⟫_ℝ| ≤ M₀ * ‖g' - g‖ :=
        (abs_real_inner_le_norm v₂ (g' - g)).trans
          (mul_le_mul_of_nonneg_right (hM₀ v₂ hv₂) (norm_nonneg _))
      linarith [(abs_le.mp habs).1]
    · have hle : ⟪v₁, g⟫_ℝ ≤ ⟪v₂, g⟫_ℝ := hv₂max hv₁
      have hsub_inner : ⟪v₁, g'⟫_ℝ - ⟪v₁, g⟫_ℝ = ⟪v₁, g' - g⟫_ℝ := (inner_sub_right v₁ g' g).symm
      have habs : |⟪v₁, g' - g⟫_ℝ| ≤ M₀ * ‖g' - g‖ :=
        (abs_real_inner_le_norm v₁ (g' - g)).trans
          (mul_le_mul_of_nonneg_right (hM₀ v₁ hv₁) (norm_nonneg _))
      linarith [(abs_le.mp habs).2]
  have hdiff_rem :
      |subdiffRemainder φ x D α g' - subdiffRemainder φ x D α g| ≤ α * (ε / 2) := by
    have heq : subdiffRemainder φ x D α g' - subdiffRemainder φ x D α g =
        (φ (x + α • g') - φ (x + α • g)) -
          α * (sSup ((fun v ↦ ⟪v, g'⟫_ℝ) '' D) - sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D)) := by
      simp only [subdiffRemainder]
      ring
    rw [heq]
    calc
      |(φ (x + α • g') - φ (x + α • g)) -
          α * (sSup ((fun v ↦ ⟪v, g'⟫_ℝ) '' D) - sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D))| ≤
        |φ (x + α • g') - φ (x + α • g)| +
          |α * (sSup ((fun v ↦ ⟪v, g'⟫_ℝ) '' D) - sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D))| :=
        abs_sub _ _
      _ ≤ (L : ℝ) * (α * ‖g' - g‖) +
          α * (M₀ * ‖g' - g‖) := by
        rw [abs_mul, abs_of_pos hα_pos]
        exact add_le_add hlip_diff (mul_le_mul_of_nonneg_left hsup_diff hα_pos.le)
      _ = α * (((L : ℝ) + M₀) * ‖g' - g‖) := by ring
      _ ≤ α * (C * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
        exact mul_le_mul (by linarith) hg'_dist (norm_nonneg _) hC_pos.le
      _ ≤ α * (C * (ε / (2 * C))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le) hα_pos.le
      _ = α * (ε / 2) := by
        congr 1
        field_simp [hC_pos.ne']
  calc
    |subdiffRemainder φ x D α g'| =
        |(subdiffRemainder φ x D α g' - subdiffRemainder φ x D α g) +
          subdiffRemainder φ x D α g| := by ring_nf
    _ ≤ |subdiffRemainder φ x D α g' - subdiffRemainder φ x D α g| +
          |subdiffRemainder φ x D α g| := abs_add_le _ _
    _ < α * (ε / 2) + α * (ε / 2) := add_lt_add_of_le_of_lt hdiff_rem hrem_g
    _ = α * ε := by ring

/-- A time-dependent integrand $f(\xi, t)$ is absolutely uniformly subdifferentiable along
$\xi(t)$ on $[0, T]$ with subdifferential $D(t)$ if at every $t \in [0, T]$ it is uniformly
subdifferentiable and for every piecewise continuous direction $g \in P_{2n}[0, T]$ the remainder
$o(\alpha, \xi(t), g(t), t) / \alpha \to 0$ as $\alpha \downarrow 0$ uniformly in $t \in [0, T]$
(line 149 and eq. `\label{11}`). -/
def IsAbsUniformlySubdiffAlong {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (D : ℝ → Set (StateDeriv n)) (ξ : ℝ → StateDeriv n) : Prop :=
  (∀ t ∈ Set.Icc 0 T, IsUniformlySubdiffAt (fun w ↦ f w t) (ξ t) (D t)) ∧
    ∀ g : ℝ → StateDeriv n, IsPiecewiseContinuousOn T g →
      ∀ ε > 0, ∃ α₀ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) α₀, ∀ t ∈ Set.Icc 0 T,
        |subdiffRemainder (fun w ↦ f w t) (ξ t) (D t) α (g t)| ≤ α * ε

/-! ### Functional subdifferentiability on $X = C_n[0, T] \times P_n[0, T]$ -/

/-- Functional subdifferentiability of $I : (C_n[0, T] \times P_n[0, T], \|\cdot\|_{L_2}) \to
\mathbb{R}$ at $\xi = (x, z)$ with subdifferential $\underline{\partial} I(\xi) \subset
L_2^{2n}[0, T] \cong X^*$ (eqs. `\label{3'}` and `\label{3'''}`). -/
def IsFuncSubdiffAt {n : ℕ} (T : ℝ) (I : (ℝ → StateDeriv n) → ℝ)
    (ξ : ℝ → StateDeriv n) (D : Set (L2Space n T)) : Prop :=
  D.Nonempty ∧ Convex ℝ D ∧ IsCompact (toWeakSpace ℝ (L2Space n T) '' D) ∧
    ∀ g : ℝ → StateDeriv n,
      TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T →
      IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t)) →
      HasDirDerivRight I ξ g (sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D))

/-! ### Finite-dimensional subdifferential calculus rules (lines 396–411) -/

/-- Nonnegative scalar multiplication rule (line 397): if $\lambda \ge 0$ and $\underline{\partial}
\varphi(\xi_0) = D$, then $\underline{\partial}(\lambda \varphi)(\xi_0) = \lambda D$. -/
theorem isSubdiffAt_smul_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {x : E} {D : Set E} (h : IsSubdiffAt φ x D) {c : ℝ} (hc : 0 ≤ c) :
    IsSubdiffAt (fun y ↦ c * φ y) x ((c • ·) '' D) := by
  refine ⟨h.1.image _, h.2.1.image (continuous_const_smul c),
    h.2.2.1.linear_image (LinearMap.lsmul ℝ E c), fun g ↦ ?_⟩
  obtain ⟨v₀, hv₀, hv₀max⟩ := exists_isMaxOn_inner h.1 h.2.1 g
  have hmax_c : IsMaxOn (fun v ↦ ⟪v, g⟫_ℝ) ((c • ·) '' D) (c • v₀) := by
    rintro _ ⟨v, hv, rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hv₀max hv) hc
  have hmem_c : c • v₀ ∈ (c • ·) '' D := ⟨v₀, hv₀, rfl⟩
  have hsup_eq : sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' ((c • ·) '' D)) =
      c * sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D) := by
    rw [sSup_image_inner_eq_of_isMaxOn hmem_c hmax_c,
      sSup_image_inner_eq_of_isMaxOn hv₀ hv₀max, real_inner_smul_left]
  rw [hsup_eq]
  exact (h.2.2.2 g).const_mul c

/-- Differentiable function rule (line 407): if $\varphi$ has gradient $v_0$ at $\xi_0$, then
$\underline{\partial} \varphi(\xi_0) = \{v_0\}$. -/
theorem isSubdiffAt_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {x v₀ : E}
    (hf : HasFDerivAt φ (InnerProductSpace.toDual ℝ E v₀) x) :
    IsSubdiffAt φ x {v₀} := by
  refine ⟨singleton_nonempty v₀, isCompact_singleton, convex_singleton v₀, fun g ↦ ?_⟩
  have hsup : sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' ({v₀} : Set E)) = ⟪v₀, g⟫_ℝ := by
    simp [Set.image_singleton]
  rw [hsup]
  simpa [InnerProductSpace.toDual_apply_apply] using HasDirDerivRight.of_hasFDerivAt hf g

/-- Finite sum rule (line 408): if $\varphi_1, \varphi_2$ are subdifferentiable at $\xi_0$, then
$\underline{\partial}(\varphi_1 + \varphi_2)(\xi_0) = \underline{\partial}\varphi_1(\xi_0) +
\underline{\partial}\varphi_2(\xi_0)$. -/
theorem isSubdiffAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ₁ φ₂ : E → ℝ} {x : E} {D₁ D₂ : Set E}
    (h₁ : IsSubdiffAt φ₁ x D₁) (h₂ : IsSubdiffAt φ₂ x D₂) :
    IsSubdiffAt (fun y ↦ φ₁ y + φ₂ y) x (D₁ + D₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1, fun g ↦ ?_⟩
  obtain ⟨v₁, hv₁, hv₁max⟩ := exists_isMaxOn_inner h₁.1 h₁.2.1 g
  obtain ⟨v₂, hv₂, hv₂max⟩ := exists_isMaxOn_inner h₂.1 h₂.2.1 g
  have hmax : IsMaxOn (fun v ↦ ⟪v, g⟫_ℝ) (D₁ + D₂) (v₁ + v₂) := by
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [inner_add_left, inner_add_left]
    exact add_le_add (hv₁max hw₁) (hv₂max hw₂)
  have hsup_eq : sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' (D₁ + D₂)) =
      sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D₁) + sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D₂) := by
    rw [sSup_image_inner_eq_of_isMaxOn (Set.add_mem_add hv₁ hv₂) hmax,
      sSup_image_inner_eq_of_isMaxOn hv₁ hv₁max,
      sSup_image_inner_eq_of_isMaxOn hv₂ hv₂max, inner_add_left]
  rw [hsup_eq]
  exact (h₁.2.2.2 g).add (h₂.2.2.2 g)

/-- Pointwise maximum of finitely many differentiable functions (lines 409–411): if
$\varphi(y) = \max_{k \in s} \varphi_k(y)$ where each $\varphi_k$ is differentiable at $x$, then
$\underline{\partial}\varphi(x) = \mathrm{co}\{\nabla \varphi_k(x) \mid k \in s,\,
\varphi_k(x) = \varphi(x)\}$. -/
theorem isSubdiffAt_finset_sup' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {grad : ι → E} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (φ i) (InnerProductSpace.toDual ℝ E (grad i)) x) :
    IsSubdiffAt (fun y ↦ s.sup' hs (fun i ↦ φ i y)) x
      (convexHull ℝ (grad '' {i ∈ (s : Set ι) | φ i x = s.sup' hs (fun j ↦ φ j x)})) := by
  classical
  let actFin : Finset ι := s.filter (fun i ↦ φ i x = s.sup' hs (fun j ↦ φ j x))
  let act : Set ι := (actFin : Set ι)
  have hact_eq : {i ∈ (s : Set ι) | φ i x = s.sup' hs (fun j ↦ φ j x)} = act := by
    ext i
    simp [act, actFin]
  rw [hact_eq]
  have hact_fin : act.Finite := actFin.finite_toSet
  have hactFin_ne : actFin.Nonempty := by
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun j ↦ φ j x) hs
    refine ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, le_antisymm (s.le_sup' (fun j ↦ φ j x) hi₀) ?_⟩⟩
    exact Finset.sup'_le hs _ fun j hj ↦ hmax j hj
  have hact_ne : act.Nonempty := hactFin_ne
  refine ⟨(hact_ne.image grad).convexHull, (hact_fin.image grad).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, ?_⟩
  intro g
  set M : ℝ := sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' convexHull ℝ (grad '' act))
  obtain ⟨i_max, hi_max_fin, hi_max_spec⟩ :=
    actFin.exists_max_image (fun i ↦ ⟪grad i, g⟫_ℝ) hactFin_ne
  have hi_max : i_max ∈ act := hi_max_fin
  have hi_max_mem_s : i_max ∈ s := (Finset.mem_filter.mp hi_max_fin).1
  have hi_max_val : φ i_max x = s.sup' hs (fun j ↦ φ j x) := (Finset.mem_filter.mp hi_max_fin).2
  have hne_hull_img :
      ((fun v ↦ ⟪v, g⟫_ℝ) '' convexHull ℝ (grad '' act)).Nonempty :=
    ⟨⟪grad i_max, g⟫_ℝ, grad i_max, subset_convexHull ℝ _ ⟨i_max, hi_max, rfl⟩, rfl⟩
  have hM_eq : M = sSup ((fun i ↦ ⟪grad i, g⟫_ℝ) '' act) := by
    apply le_antisymm
    · refine csSup_le hne_hull_img ?_
      rintro _ ⟨v, hv, rfl⟩
      have hconv_half : convexHull ℝ (grad '' act) ⊆
          {w : E | ⟪w, g⟫_ℝ ≤ sSup ((fun i ↦ ⟪grad i, g⟫_ℝ) '' act)} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨i, hi, rfl⟩
          exact le_csSup (hact_fin.image (fun i ↦ ⟪grad i, g⟫_ℝ)).bddAbove ⟨i, hi, rfl⟩
        · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
          rw [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          calc
            a * ⟪w₁, g⟫_ℝ + b * ⟪w₂, g⟫_ℝ ≤
                a * sSup ((fun i ↦ ⟪grad i, g⟫_ℝ) '' act) +
                  b * sSup ((fun i ↦ ⟪grad i, g⟫_ℝ) '' act) :=
              add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
            _ = sSup ((fun i ↦ ⟪grad i, g⟫_ℝ) '' act) := by rw [← add_mul, hab, one_mul]
      exact hconv_half hv
    · refine csSup_le (hact_ne.image _) ?_
      rintro _ ⟨i, hi, rfl⟩
      refine le_csSup (((hact_fin.image grad).isCompact_convexHull ℝ).image
        (continuous_id.inner continuous_const)).bddAbove ?_
      exact ⟨grad i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩, rfl⟩
  have hM_val : M = ⟪grad i_max, g⟫_ℝ := by
    rw [hM_eq]
    apply le_antisymm
    · refine csSup_le (hact_ne.image _) ?_
      rintro _ ⟨i, hi, rfl⟩
      exact hi_max_spec i hi
    · exact le_csSup (hact_fin.image (fun i ↦ ⟪grad i, g⟫_ℝ)).bddAbove ⟨i_max, hi_max, rfl⟩
  rw [HasDirDerivRight, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hderiv_each : ∀ i ∈ s,
      Tendsto (fun α : ℝ ↦ (φ i (x + α • g) - φ i x) / α) (𝓝[>] (0 : ℝ)) (𝓝 ⟪grad i, g⟫_ℝ) := by
    intro i hi
    have hd := HasDirDerivRight.of_hasFDerivAt (hf i hi) g
    rw [HasDirDerivRight, InnerProductSpace.toDual_apply_apply] at hd
    exact hd
  have hδ_each : ∀ i ∈ s, ∃ δᵢ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) δᵢ,
      |(φ i (x + α • g) - φ i x) / α - ⟪grad i, g⟫_ℝ| < ε / 2 := by
    intro i hi
    obtain ⟨δᵢ, hδᵢ, hbound⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hderiv_each i hi) (ε / 2) (half_pos hε)
    refine ⟨δᵢ, hδᵢ, fun α hα ↦ ?_⟩
    have hdist : dist α 0 < δᵢ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
      exact hα.2
    simpa [Real.dist_eq] using hbound hα.1 hdist
  choose δ_fn hδ_pos hδ_spec using hδ_each
  let nonact : Finset ι := s.filter (fun i ↦ φ i x < s.sup' hs (fun j ↦ φ j x))
  have hcont_each : ∀ i ∈ s, ContinuousAt (fun α : ℝ ↦ φ i (x + α • g)) 0 := by
    intro i hi
    have h1 : ContinuousAt (fun α : ℝ ↦ x + α • g) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h2 : ContinuousAt (φ i) (x + (0 : ℝ) • g) := by simpa using (hf i hi).continuousAt
    exact ContinuousAt.comp (g := φ i) (f := fun α : ℝ ↦ x + α • g) h2 h1
  have hδ_nonact : ∀ i ∈ nonact, ∃ ηᵢ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) ηᵢ,
      φ i (x + α • g) < φ i_max (x + α • g) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hgap : φ i x < φ i_max x := by
      rw [hi_max_val]
      exact hi.2
    have hlim : Tendsto (fun α : ℝ ↦ φ i_max (x + α • g) - φ i (x + α • g)) (𝓝 0)
        (𝓝 (φ i_max x - φ i x)) := by
      have hsub_t := (hcont_each i_max hi_max_mem_s).tendsto.sub (hcont_each i hi.1).tendsto
      simpa using hsub_t
    have hev : ∀ᶠ α in 𝓝 (0 : ℝ), 0 < φ i_max (x + α • g) - φ i (x + α • g) :=
      hlim.eventually (lt_mem_nhds (sub_pos.mpr hgap))
    obtain ⟨ηᵢ, hηᵢ, hη_spec⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ηᵢ, hηᵢ, fun α hα ↦ sub_pos.mp (hη_spec (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
      exact hα.2))⟩
  choose η_fn hη_pos hη_spec using hδ_nonact
  let δ₁ : ℝ := s.attach.inf' (Finset.attach_nonempty_iff.mpr hs) (fun i ↦ δ_fn i.1 i.2)
  have hδ₁_pos : 0 < δ₁ :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i.1 i.2
  let δ₂ : ℝ := if hna : nonact.Nonempty then
    nonact.attach.inf' (Finset.attach_nonempty_iff.mpr hna) (fun i ↦ η_fn i.1 i.2) else 1
  have hδ₂_pos : 0 < δ₂ := by
    dsimp only [δ₂]
    split_ifs with hna
    · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hη_pos i.1 i.2
    · exact zero_lt_one
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun α hα_pos hdist ↦ ?_⟩
  have hα0 : 0 < α := hα_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hα0] at hdist
  have hα_lt₁ : α < δ₁ := hdist.trans_le (min_le_left _ _)
  have hα_lt₂ : α < δ₂ := hdist.trans_le (min_le_right _ _)
  have h_le_δ_fn : ∀ i (hi : i ∈ s), δ₁ ≤ δ_fn i hi := fun i hi ↦
    Finset.inf'_le (fun j : {x // x ∈ s} ↦ δ_fn j.1 j.2) (Finset.mem_attach s ⟨i, hi⟩)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hle_sup : φ i_max (x + α • g) ≤ s.sup' hs (fun i ↦ φ i (x + α • g)) :=
      Finset.le_sup' (fun i ↦ φ i (x + α • g)) hi_max_mem_s
    have hq_imax := (abs_lt.mp (hδ_spec i_max hi_max_mem_s α
      ⟨hα0, hα_lt₁.trans_le (h_le_δ_fn i_max hi_max_mem_s)⟩)).1
    have hdiv_mono : (φ i_max (x + α • g) - φ i_max x) / α ≤
        (s.sup' hs (fun i ↦ φ i (x + α • g)) - s.sup' hs (fun i ↦ φ i x)) / α := by
      rw [← hi_max_val]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hle_sup _) hα0.le
    linarith [hM_val]
  · have hsup_eq : s.sup' hs (fun i ↦ φ i (x + α • g)) ≤
        (s.sup' hs (fun i ↦ φ i x)) + α * (M + ε / 2) := by
      refine Finset.sup'_le hs _ fun i hi ↦ ?_
      by_cases hact_i : i ∈ act
      · have hq_i := (abs_lt.mp (hδ_spec i hi α
          ⟨hα0, hα_lt₁.trans_le (h_le_δ_fn i hi)⟩)).2
        have hle_M : ⟪grad i, g⟫_ℝ ≤ M := by
          rw [hM_val]
          exact hi_max_spec i hact_i
        have hval_i : φ i x = s.sup' hs (fun j ↦ φ j x) := (Finset.mem_filter.mp hact_i).2
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hα0] at hq_i
        nlinarith
      · have hna_i : i ∈ nonact := by
          rw [Finset.mem_filter]
          refine ⟨hi, lt_of_le_of_ne (Finset.le_sup' (fun j ↦ φ j x) hi) ?_⟩
          intro heq_sup
          exact hact_i (Finset.mem_filter.mpr ⟨hi, heq_sup⟩)
        have hna_ne : nonact.Nonempty := ⟨i, hna_i⟩
        have hα_lt_η : α < η_fn i hna_i := by
          have hδ₂_eq : δ₂ =
              nonact.attach.inf' (Finset.attach_nonempty_iff.mpr hna_ne) (fun j ↦ η_fn j.1 j.2) :=
            dite_eq_left_of_eq_true (eq_true hna_ne)
          have hle_η : δ₂ ≤ η_fn i hna_i := by
            rw [hδ₂_eq]
            exact Finset.inf'_le (fun j : {x // x ∈ nonact} ↦ η_fn j.1 j.2)
              (Finset.mem_attach nonact ⟨i, hna_i⟩)
          exact hα_lt₂.trans_le hle_η
        have hlt_imax := hη_spec i hna_i α ⟨hα0, hα_lt_η⟩
        have hq_imax := (abs_lt.mp (hδ_spec i_max hi_max_mem_s α
          ⟨hα0, hα_lt₁.trans_le (h_le_δ_fn i_max hi_max_mem_s)⟩)).2
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hα0] at hq_imax
        nlinarith [hi_max_val, hM_val]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hα0]
    nlinarith

/-! ### Classical Bolza variational problem and Tonelli–Ioffe / Rockafellar conditions -/

/-- The Bolza variational functional $\overline{J}(x) = \int_0^T f(x(t), \dot{x}(t), t)\,dt$
for real-valued integrands (eq. `\label{1}`). -/
noncomputable def bolzaFunctional {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (x z : ℝ → Eucl n) : ℝ :=
  ∫ t in (0 : ℝ)..T, f (pairStateDeriv (x t) (z t)) t

/-- Definitional characterization of `bolzaFunctional`. -/
lemma bolzaFunctional_def {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (x z : ℝ → Eucl n) :
    bolzaFunctional T f x z = ∫ t in (0 : ℝ)..T, f (pairStateDeriv (x t) (z t)) t :=
  rfl

/-- Extended-real interval integral $\int_0^T g(t)\,dt \in [-\infty, \infty]$ defined via the
Lebesgue integrals of the positive and negative parts with respect to `intervalMeasure T`. Returns
`⊥` when the negative part has infinite integral. -/
noncomputable def erealIntervalIntegral (T : ℝ) (g : ℝ → EReal) : EReal :=
  if ∫⁻ t, (-g t).toENNReal ∂(intervalMeasure T) = ⊤ then ⊥
  else ((∫⁻ t, (g t).toENNReal ∂(intervalMeasure T) : ℝ≥0∞) : EReal) -
    ((∫⁻ t, (-g t).toENNReal ∂(intervalMeasure T) : ℝ≥0∞) : EReal)

/-- Definitional characterization of `erealIntervalIntegral`. -/
lemma erealIntervalIntegral_def (T : ℝ) (g : ℝ → EReal) :
    erealIntervalIntegral T g =
      if ∫⁻ t, (-g t).toENNReal ∂(intervalMeasure T) = ⊤ then ⊥
      else ((∫⁻ t, (g t).toENNReal ∂(intervalMeasure T) : ℝ≥0∞) : EReal) -
        ((∫⁻ t, (-g t).toENNReal ∂(intervalMeasure T) : ℝ≥0∞) : EReal) :=
  rfl

/-- Monotonicity of `erealIntervalIntegral` under a.e. domination when the negative part of the
lower integrand is integrable on $[0, T]$. -/
lemma erealIntervalIntegral_mono_ae {T : ℝ} {g₁ g₂ : ℝ → EReal}
    (hle : ∀ᵐ t ∂(intervalMeasure T), g₁ t ≤ g₂ t)
    (hneg : ∫⁻ t, (-g₁ t).toENNReal ∂(intervalMeasure T) ≠ ⊤) :
    erealIntervalIntegral T g₁ ≤ erealIntervalIntegral T g₂ := by
  have hpos : ∫⁻ t, (g₁ t).toENNReal ∂(intervalMeasure T) ≤
      ∫⁻ t, (g₂ t).toENNReal ∂(intervalMeasure T) :=
    lintegral_mono_ae (hle.mono fun _ h ↦ EReal.toENNReal_le_toENNReal h)
  have hneg_le : ∫⁻ t, (-g₂ t).toENNReal ∂(intervalMeasure T) ≤
      ∫⁻ t, (-g₁ t).toENNReal ∂(intervalMeasure T) :=
    lintegral_mono_ae
      (hle.mono fun _ h ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h))
  have hneg₂ : ∫⁻ t, (-g₂ t).toENNReal ∂(intervalMeasure T) ≠ ⊤ :=
    (lt_of_le_of_lt hneg_le (lt_top_iff_ne_top.mpr hneg)).ne
  simp only [erealIntervalIntegral, hneg, hneg₂, ↓reduceIte]
  exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
    (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg_le))

private lemma lintegral_ofReal_lt_top_of_integrableOn {T : ℝ} {h : ℝ → ℝ}
    (hion : IntegrableOn h (Set.Icc 0 T) volume) :
    ∫⁻ t, ENNReal.ofReal (h t) ∂(intervalMeasure T) < ⊤ := by
  have hle : ∀ t : ℝ, ENNReal.ofReal (h t) ≤ ‖h t‖ₑ := fun t ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (h t))
  exact (lintegral_mono hle).trans_lt hion.hasFiniteIntegral

/-- For a real-valued `IntervalIntegrable` integrand on $[0, T]$ ($0 \le T$),
`erealIntervalIntegral` agrees with the Bochner interval integral. -/
lemma erealIntervalIntegral_coe_eq {T : ℝ} (hT : 0 ≤ T) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 T) :
    erealIntervalIntegral T (fun t ↦ (h t : EReal)) = ((∫ t in (0 : ℝ)..T, h t : ℝ) : EReal) := by
  have hion : IntegrableOn h (Set.Icc 0 T) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hh).congr_set_ae Ioc_ae_eq_Icc.symm
  have hpos_eq_lint :
      (∫⁻ t, ((h t : EReal)).toENNReal ∂(intervalMeasure T)) =
        ∫⁻ t, ENNReal.ofReal (h t) ∂(intervalMeasure T) :=
    lintegral_congr fun t ↦ EReal.real_coe_toENNReal (h t)
  have hneg_eq_lint :
      (∫⁻ t, (-(h t : EReal)).toENNReal ∂(intervalMeasure T)) =
        ∫⁻ t, ENNReal.ofReal (-h t) ∂(intervalMeasure T) :=
    lintegral_congr fun t ↦ by rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  have hpos_lt : ∫⁻ t, ((h t : EReal)).toENNReal ∂(intervalMeasure T) ≠ ⊤ := by
    rw [hpos_eq_lint]
    exact (lintegral_ofReal_lt_top_of_integrableOn hion).ne
  have hneg_lt : ∫⁻ t, (-(h t : EReal)).toENNReal ∂(intervalMeasure T) ≠ ⊤ := by
    rw [hneg_eq_lint]
    exact (lintegral_ofReal_lt_top_of_integrableOn hion.neg).ne
  rw [erealIntervalIntegral, ite_eq_right_iff.mpr fun hne ↦ absurd hne hneg_lt,
    hpos_eq_lint, hneg_eq_lint]
  rw [hpos_eq_lint] at hpos_lt
  rw [hneg_eq_lint] at hneg_lt
  rw [← EReal.coe_ennreal_toReal hpos_lt, ← EReal.coe_ennreal_toReal hneg_lt, ← EReal.coe_sub]
  congr 1
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, ← intervalMeasure_def]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hion).symm

/-- Shifting an `EReal` integrand bounded below a.e. by an `IntervalIntegrable` real function
$\ell$ splits off $\int_0^T \ell(t)\,dt$. -/
lemma erealIntervalIntegral_add_real_ae {T : ℝ} (hT : 0 ≤ T) {g : ℝ → EReal} {ℓ : ℝ → ℝ}
    (hg : AEMeasurable g (intervalMeasure T)) (hℓ : IntervalIntegrable ℓ volume 0 T)
    (hle : ∀ᵐ t ∂(intervalMeasure T), (ℓ t : EReal) ≤ g t) :
    erealIntervalIntegral T g =
      erealIntervalIntegral T (fun t ↦ g t - (ℓ t : EReal)) +
        ((∫ t in (0 : ℝ)..T, ℓ t : ℝ) : EReal) := by
  have hion : IntegrableOn ℓ (Set.Icc 0 T) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hℓ).congr_set_ae Ioc_ae_eq_Icc.symm
  have hℓ_meas : AEMeasurable ℓ (intervalMeasure T) := hion.aestronglyMeasurable.aemeasurable
  let ftilde : ℝ → EReal := fun t ↦ g t - (ℓ t : EReal)
  have hft_meas : AEMeasurable ftilde (intervalMeasure T) :=
    hg.sub (measurable_coe_real_ereal.comp_aemeasurable hℓ_meas)
  have hft_nn : ∀ᵐ t ∂(intervalMeasure T), 0 ≤ ftilde t := by
    filter_upwards [hle] with t ht
    exact (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr ht
  have hft_neg_zero : ∫⁻ t, (-ftilde t).toENNReal ∂(intervalMeasure T) = 0 := by
    refine (lintegral_eq_zero_iff' (measurable_id.ereal_toENNReal.comp_aemeasurable
      hft_meas.fun_neg)).mpr ?_
    filter_upwards [hft_nn] with t ht
    exact EReal.toENNReal_eq_zero_iff.mpr (EReal.neg_le_zero.mpr ht)
  have hft_neg_ne_top : ∫⁻ t, (-ftilde t).toENNReal ∂(intervalMeasure T) ≠ ⊤ := by
    rw [hft_neg_zero]
    exact ENNReal.zero_ne_top
  have hℓ_pos_lt : ∫⁻ t, ENNReal.ofReal (ℓ t) ∂(intervalMeasure T) < ⊤ :=
    lintegral_ofReal_lt_top_of_integrableOn hion
  have hℓ_neg_lt : ∫⁻ t, ENNReal.ofReal (-ℓ t) ∂(intervalMeasure T) < ⊤ :=
    lintegral_ofReal_lt_top_of_integrableOn hion.neg
  have hneg_g_lt : ∫⁻ t, (-g t).toENNReal ∂(intervalMeasure T) < ⊤ := by
    have hle_neg : ∀ᵐ t ∂(intervalMeasure T), (-g t).toENNReal ≤ ENNReal.ofReal (-ℓ t) := by
      filter_upwards [hle] with t ht
      calc
        (-g t).toENNReal ≤ (-(ℓ t : EReal)).toENNReal :=
          EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr ht)
        _ = ENNReal.ofReal (-ℓ t) := by rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    exact (lintegral_mono_ae hle_neg).trans_lt hℓ_neg_lt
  have hpt : ∀ᵐ t ∂(intervalMeasure T),
      (g t).toENNReal + ENNReal.ofReal (-ℓ t) =
        (ftilde t).toENNReal + (-g t).toENNReal + ENNReal.ofReal (ℓ t) := by
    filter_upwards [hft_nn] with t ht
    have hgt : g t = ftilde t + (ℓ t : EReal) := by
      dsimp only [ftilde]
      exact EReal.sub_add_cancel.symm
    rw [hgt]
    rcases eq_or_lt_of_le (le_top : ftilde t ≤ ⊤) with htop | hlt_top
    · rw [htop, EReal.top_add_coe, EReal.neg_top, EReal.toENNReal_top, EReal.toENNReal_bot]
      simp [top_add]
    · have hne_bot : ftilde t ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by simp) ht)
      lift ftilde t to ℝ using ⟨hlt_top.ne, hne_bot⟩ with a
      rw [← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        EReal.real_coe_toENNReal]
      have ha : 0 ≤ a := by exact_mod_cast ht
      rcases le_total 0 (ℓ t) with hℓ0 | hℓ0
      · have h1 : ENNReal.ofReal (-ℓ t) = 0 := ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hℓ0)
        have h2 : ENNReal.ofReal (-(a + ℓ t)) = 0 :=
          ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (add_nonneg ha hℓ0))
        rw [h1, h2, add_zero, add_zero, ← ENNReal.ofReal_add ha hℓ0]
      · have h1 : ENNReal.ofReal (ℓ t) = 0 := ENNReal.ofReal_of_nonpos hℓ0
        rw [h1, add_zero]
        rcases le_total 0 (a + ℓ t) with haℓ0 | haℓ0
        · have h2 : ENNReal.ofReal (-(a + ℓ t)) = 0 :=
            ENNReal.ofReal_of_nonpos (neg_nonpos.mpr haℓ0)
          rw [h2, add_zero, ← ENNReal.ofReal_add haℓ0 (neg_nonneg.mpr hℓ0)]
          congr 1
          ring
        · have h2 : ENNReal.ofReal (a + ℓ t) = 0 := ENNReal.ofReal_of_nonpos haℓ0
          rw [h2, zero_add, ← ENNReal.ofReal_add ha (neg_nonneg.mpr haℓ0)]
          congr 1
          ring
  have hint_eq := lintegral_congr_ae hpt
  have hl1 := lintegral_add_right' (fun t ↦ (g t).toENNReal)
    (ENNReal.measurable_ofReal.comp_aemeasurable hℓ_meas.fun_neg)
  have hl2 := lintegral_add_right' (fun t ↦ (ftilde t).toENNReal + (-g t).toENNReal)
    (ENNReal.measurable_ofReal.comp_aemeasurable hℓ_meas)
  have hl3 := lintegral_add_right' (fun t ↦ (ftilde t).toENNReal)
    (measurable_id.ereal_toENNReal.comp_aemeasurable hg.fun_neg)
  dsimp only [Function.comp_apply, id_eq] at hl1 hl2 hl3
  rw [hl1, hl2, hl3] at hint_eq
  rw [erealIntervalIntegral, ite_eq_right_iff.mpr fun hne ↦ absurd hne hneg_g_lt.ne,
    erealIntervalIntegral, ite_eq_right_iff.mpr fun hne ↦ absurd hne hft_neg_ne_top,
    hft_neg_zero, ENNReal.toEReal_zero, sub_zero,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hion, ← intervalMeasure_def]
  set Igp := ∫⁻ t, (g t).toENNReal ∂(intervalMeasure T)
  set Ign := ∫⁻ t, (-g t).toENNReal ∂(intervalMeasure T)
  set Ift := ∫⁻ t, (ftilde t).toENNReal ∂(intervalMeasure T)
  set Ilp := ∫⁻ t, ENNReal.ofReal (ℓ t) ∂(intervalMeasure T)
  set Iln := ∫⁻ t, ENNReal.ofReal (-ℓ t) ∂(intervalMeasure T)
  have hgn_eq : (Ign : EReal) = (Ign.toReal : EReal) :=
    (EReal.coe_ennreal_toReal hneg_g_lt.ne).symm
  by_cases hgp_top : Igp = ⊤
  · have hft_top : Ift = ⊤ := by
      by_contra hft_ne
      have h_lt : Ift + Ign + Ilp < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hft_ne, hneg_g_lt⟩,
          hℓ_pos_lt⟩
      rw [← hint_eq, hgp_top, top_add] at h_lt
      exact absurd h_lt (not_lt_of_ge le_top)
    rw [hgp_top, hft_top, hgn_eq, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_coe]
  · have hft_ne : Ift ≠ ⊤ := by
      intro hft_top
      have h_lt : Igp + Iln < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hgp_top, hℓ_neg_lt⟩
      rw [hint_eq, hft_top, top_add, top_add] at h_lt
      exact absurd h_lt (not_lt_of_ge le_top)
    have hsum : Igp.toReal + Iln.toReal = Ift.toReal + Ign.toReal + Ilp.toReal := by
      have h1 := congrArg ENNReal.toReal hint_eq
      rwa [ENNReal.toReal_add hgp_top hℓ_neg_lt.ne,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hft_ne, hneg_g_lt.ne⟩) hℓ_pos_lt.ne,
        ENNReal.toReal_add hft_ne hneg_g_lt.ne] at h1
    rw [← EReal.coe_ennreal_toReal hgp_top, ← EReal.coe_ennreal_toReal hft_ne, hgn_eq,
      ← EReal.coe_sub, ← EReal.coe_add]
    exact congrArg ((↑) : ℝ → EReal) (by linarith)

/-- The extended-real Bolza variational functional $\overline{J}(x) =
\int_0^T f(x(t), z(t), t)\,dt \in [-\infty, \infty]$ (`Theorem 1.1` & `Theorem 1.2`). -/
noncomputable def bolzaFunctionalEReal {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → EReal)
    (x z : ℝ → Eucl n) : EReal :=
  erealIntervalIntegral T (fun t ↦ f (pairStateDeriv (x t) (z t)) t)

/-- Definitional characterization of `bolzaFunctionalEReal`. -/
lemma bolzaFunctionalEReal_def {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → EReal)
    (x z : ℝ → Eucl n) :
    bolzaFunctionalEReal T f x z =
      erealIntervalIntegral T (fun t ↦ f (pairStateDeriv (x t) (z t)) t) :=
  rfl

/-- Two-point boundary constraints $x(0) = x_0$ and $x(T) = x_T$ (eq. `\label{2}`). -/
def HasBoundaryConditions {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (x : ℝ → Eucl n) : Prop :=
  x 0 = x₀ ∧ x T = xT

/-- Definitional characterization of `HasBoundaryConditions`. -/
lemma hasBoundaryConditions_def {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (x : ℝ → Eucl n) :
    HasBoundaryConditions T x₀ xT x ↔ x 0 = x₀ ∧ x T = xT :=
  Iff.rfl

/-- Product measurability of an integrand $f : \mathbb{R}^{2n} \times [0, T] \to (-\infty, \infty]$
with respect to $\mathcal{B}(\mathbb{R}^{2n}) \otimes \mathcal{L}([0, T])$
(`Theorem 1.1` condition 2, lines 199–200). -/
def IsBolzaMeasurable {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → EReal) : Prop :=
  @Measurable (StateDeriv n × NullMeasurableSpace ℝ (intervalMeasure T)) EReal
    (@Prod.instMeasurableSpace (StateDeriv n) (NullMeasurableSpace ℝ (intervalMeasure T))
      (borel (StateDeriv n)) _)
    _ (Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
      (fun p ↦ f p.1 (p.2 : ℝ)))

/-- Definitional characterization of `IsBolzaMeasurable`. -/
lemma isBolzaMeasurable_def {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → EReal) :
    IsBolzaMeasurable T f ↔
      @Measurable (StateDeriv n × NullMeasurableSpace ℝ (intervalMeasure T)) EReal
        (@Prod.instMeasurableSpace (StateDeriv n) (NullMeasurableSpace ℝ (intervalMeasure T))
          (borel (StateDeriv n)) _)
        _ (Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
          (fun p ↦ f p.1 (p.2 : ℝ))) :=
  Iff.rfl

/-- The Fenchel conjugate of $y \mapsto f(x, y, t)$ at $w \in \mathbb{R}^n$:
$h(x, w, t) = \sup_y \{ \langle w, y \rangle - f(x, y, t) \}$ (`Theorem 1.2`, line 225). -/
noncomputable def rockafellarConjugate {n : ℕ} (f : StateDeriv n → ℝ → EReal)
    (x w : Eucl n) (t : ℝ) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (Eucl n)) (fun y ↦ f (pairStateDeriv x y) t) w

/-- Definitional characterization of `rockafellarConjugate`. -/
lemma rockafellarConjugate_def {n : ℕ} (f : StateDeriv n → ℝ → EReal)
    (x w : Eucl n) (t : ℝ) :
    rockafellarConjugate f x w t =
      TauCeti.fenchelConjugate (innerₗ (Eucl n)) (fun y ↦ f (pairStateDeriv x y) t) w :=
  rfl

/-- Explicit supremum expression for `rockafellarConjugate` matching line 225. -/
lemma rockafellarConjugate_eq_iSup {n : ℕ} (f : StateDeriv n → ℝ → EReal)
    (x w : Eucl n) (t : ℝ) :
    rockafellarConjugate f x w t =
      ⨆ y : Eucl n, ((⟪w, y⟫_ℝ : ℝ) : EReal) - f (pairStateDeriv x y) t := by
  rw [rockafellarConjugate, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Pointwise upper-bound characterization of `rockafellarConjugate`. -/
lemma rockafellarConjugate_le_iff {n : ℕ} {f : StateDeriv n → ℝ → EReal}
    {x w : Eucl n} {t : ℝ} {a : EReal} :
    rockafellarConjugate f x w t ≤ a ↔
      ∀ y : Eucl n, ((⟪w, y⟫_ℝ : ℝ) : EReal) - f (pairStateDeriv x y) t ≤ a := by
  rw [rockafellarConjugate, TauCeti.fenchelConjugate_le_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Tonelli–Ioffe measurability, lower semicontinuity, convexity, and coercivity conditions on the
integrand $f(x, y, t) \in (-\infty, \infty]$ (`Theorem 1.1`, lines 195–218). -/
def IsIoffeBolzaIntegrand {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (f : StateDeriv n → ℝ → EReal) :
    Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ w : StateDeriv n, f w t ≠ ⊥) ∧
  IsBolzaMeasurable T f ∧
  (∀ t ∈ Set.Icc 0 T, LowerSemicontinuous (fun w : StateDeriv n ↦ f w t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : Eucl n,
    Convex ℝ {p : Eucl n × ℝ | f (pairStateDeriv x p.1) t ≤ (p.2 : EReal)}) ∧
  ∃ (p q r : ℝ → ℝ),
    (∀ ω ≥ 0, 0 ≤ p ω) ∧ p 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) p ∧
    (∀ ω ≥ 0, 0 ≤ q ω) ∧ ContinuousOn q (Set.Ici 0) ∧ MonotoneOn q (Set.Ici 0) ∧
    Tendsto (fun ω ↦ p ω / ω) atTop atTop ∧
    Tendsto (fun ω ↦ p (2 * ω / T) - q (max ‖x₀‖ ‖xT‖ + ω)) atTop atTop ∧
    IntervalIntegrable r volume 0 T ∧
    ∀ᵐ t ∂(intervalMeasure T), ∀ x y : Eucl n,
      ((p ‖y‖ - q ‖x‖ + r t : ℝ) : EReal) ≤ f (pairStateDeriv x y) t

/-- Rockafellar conjugate growth condition (`Theorem 1.2`, lines 222–229). -/
def IsRockafellarBolzaIntegrand {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → EReal) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ w : StateDeriv n, f w t ≠ ⊥) ∧
  IsBolzaMeasurable T f ∧
  (∀ t ∈ Set.Icc 0 T, LowerSemicontinuous (fun w : StateDeriv n ↦ f w t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : Eucl n,
    Convex ℝ {p : Eucl n × ℝ | f (pairStateDeriv x p.1) t ≤ (p.2 : EReal)}) ∧
  ∃ (μ : Eucl n → ℝ → ℝ) (σ ρ : ℝ → ℝ),
    (∀ t ∈ Set.Icc 0 T, 0 ≤ σ t ∧ 0 ≤ ρ t) ∧
    IntervalIntegrable σ volume 0 T ∧
    IntervalIntegrable ρ volume 0 T ∧
    (∀ w : Eucl n, IntervalIntegrable (μ w) volume 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x w : Eucl n,
      rockafellarConjugate f x w t ≤ ((μ w t + ‖x‖ * (σ t + ρ t * ‖w‖) : ℝ) : EReal)

end Papers.arxiv_2205_01093
