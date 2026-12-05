module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Ahmad,
   "Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators",
   arXiv:2210.04043 (v1), https://arxiv.org/abs/2210.04043. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Perception Pairs and Spaces of Group Equivariant Non-Expansive Operators

This module formalizes the foundational carriers, induced extended pseudometrics and metrics,
automorphism groups, group actions, natural pseudo-distances, and operator spaces of group
equivariant non-expansive operators (GENEOs) on bounded real-valued signals
$\ell^\infty(X, \mathbb{R})$.

## Main declarations

- **Bounded signal space and right composition**:
  - `PerceptionPair.compRight`, `PerceptionPair.compRight_def`, `PerceptionPair.compRight_apply`,
    `PerceptionPair.norm_compRight_le`, `PerceptionPair.norm_compRight_of_surjective`,
    `PerceptionPair.dist_compRight_of_surjective`, `PerceptionPair.edist_compRight_of_surjective`.
  - `PerceptionPair.dist_signal_eq_ciSup`, `PerceptionPair.edist_signal_eq_iSup`.
- **Induced domain distances, topologies, and signal-metric condition**:
  - `PerceptionPair.signalEDist`, `PerceptionPair.signalDist`,
    `PerceptionPair.signalEDist_ne_top_of_isBounded`, `PerceptionPair.signalDist_eq_ciSup`,
    `PerceptionPair.abs_sub_le_signalDist`.
  - `PerceptionPair.SignalDomain`, `PerceptionPair.toSignalDomain`,
    `PerceptionPair.boundedSpaceSignalDomainOfIsBounded`, `PerceptionPair.initialTopology`,
    `PerceptionPair.signalTopology`.
  - `PerceptionPair.IsSignalMetric`, `PerceptionPair.isSignalMetric_iff`,
    `PerceptionPair.isSignalMetric_of_isBounded_iff`,
    `PerceptionPair.instMetricSpaceSignalDomain`, `PerceptionPair.edist_signalDomain_eq`,
    `PerceptionPair.dist_signalDomain_eq`.
- **$\Phi$-operations, automorphisms, perception pairs, and natural pseudo-distance**:
  - `PerceptionPair.IsSignalOperation`, `PerceptionPair.IsInvertibleSignalOperation`,
    `PerceptionPair.signalAut`, `PerceptionPair.signalRightAction`.
  - `PerceptionPair.autEDist`, `PerceptionPair.autDist`, `PerceptionPair.uniformEDist`,
    `PerceptionPair.uniformDist`, `PerceptionPair.autEDist_eq_uniformEDist`,
    `PerceptionPair.autDist_eq_uniformDist`.
  - `PerceptionPair.AutSpace`, `PerceptionPair.toPerm`, `PerceptionPair.autSubgroup`.
  - `PerceptionPair`, `PerceptionPair.Domain`, `PerceptionPair.Signals`,
    `PerceptionPair.AutGroup`, `PerceptionPair.GroupSpace`, `PerceptionPair.act`,
    `PerceptionPair.IsCompact`, `PerceptionPair.natPseudoDist`.
- **Group equivariant non-expansive operators and induced distances**:
  - `PerceptionPair.IsGEO`, `PerceptionPair.IsGENEO`,
    `PerceptionPair.lipschitzWith_one_signals_iff`.
  - `GENEO`, `GENEO.instEMetricSpaceGENEO`, `GENEO.instMetricSpaceGENEO`,
    `GENEO.natPseudoEDist`, `GENEO.natPseudoDist`, `GENEO.observerPseudoDist`.
- **Metric completion sequential distance formula and concrete witness**:
  - `PerceptionPair.tendsto_dist_completion`.
  - `PerceptionPair.unitIntervalSignals`, `PerceptionPair.unitIntervalPair`,
    `PerceptionPair.unitIntervalFlipGENEO`.

## Source correspondence

Corresponds to Section 2 (, `lines 220–290`) of Faraz Ahmad,
*Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators*,
`arXiv:2210.04043v1`:

- Bounded signal space $(\mathbb{R}^X_b, \|\cdot\|_\infty)$ and signal metric $D_\Phi$
  (`lines 223–224`): `ℓ^∞(X, ℝ)`, `PerceptionPair.compRight`,
  `PerceptionPair.dist_signal_eq_ciSup`, `PerceptionPair.edist_signal_eq_iSup`.
- Induced extended pseudometric $D_X$, topologies $\tau_{D_X}$ and $\tau_{\mathrm{in}}$, and
  metric-inducing signal sets (`lines 224–226, 287, 307`): `PerceptionPair.signalEDist`,
  `PerceptionPair.signalDist`, `PerceptionPair.SignalDomain`, `PerceptionPair.initialTopology`,
  `PerceptionPair.signalTopology`, `PerceptionPair.IsSignalMetric`.
- Definition 1 ($\Phi$-operations and invertible $\Phi$-operations), $\mathrm{Aut}_\Phi(X)$, and
  right action $\rho$ (`lines 229–235`): `PerceptionPair.IsSignalOperation`,
  `PerceptionPair.IsInvertibleSignalOperation`, `PerceptionPair.signalAut`,
  `PerceptionPair.signalRightAction`.
- Uniform convergence distance $d_\infty$, automorphism distance $D_{\mathrm{Aut}}$, and coincidence
  $d_\infty|_{\mathrm{Aut}_\Phi(X)} = D_{\mathrm{Aut}}$ (`lines 238–240, 250, 255–264`):
  `PerceptionPair.uniformEDist`, `PerceptionPair.uniformDist`, `PerceptionPair.autEDist`,
  `PerceptionPair.autDist`, `PerceptionPair.autEDist_eq_uniformEDist`,
  `PerceptionPair.autDist_eq_uniformDist`, `PerceptionPair.AutSpace`.
- Definition 2 (perception pairs), Definition 3 (compact perception pairs), and natural
  pseudo-distance $d_G$ (`lines 242–248, 252–254`): `PerceptionPair`,
  `PerceptionPair.IsCompact`, `PerceptionPair.natPseudoDist`.
- Definition 4 (GENEOs and GEOs) and operator/observer distances $D_{\mathrm{GENEO}}$,
  $D_{\mathrm{GENEO}, H}$, and $D_{\mathcal{F}, \Phi}$ (`lines 266–278`):
  `PerceptionPair.IsGEO`, `PerceptionPair.IsGENEO`, `GENEO`, `GENEO.natPseudoEDist`,
  `GENEO.natPseudoDist`, `GENEO.observerPseudoDist`.
- Sequential distance formula on metric completions (`lines 287–290`):
  `PerceptionPair.tendsto_dist_completion`.

## Implementation notes

For arbitrary unbounded signal sets $\Phi \subseteq \ell^\infty(X, \mathbb{R})$, `AutSpace Φ`
carries an `EMetricSpace` under `[IsSignalMetric Φ]` and a finite `MetricSpace` under
`[IsSignalMetric Φ] [BoundedSpace (SignalDomain Φ)]`; likewise `GENEO P Q T` carries an
unconditional `EMetricSpace` and a finite `MetricSpace` under `[BoundedSpace P.Signals]`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04043

noncomputable section

open Filter Set UniformSpace
open scoped lp ENNReal NNReal Topology UniformConvergence

universe u v w

namespace PerceptionPair

/-! ### 1. Bounded signal space $\ell^\infty(X, \mathbb{R})$ and right composition -/

section CompRight

variable {X Y Z : Type*}

/-- Right composition $\varphi \circ g \in \ell^\infty(Y, \mathbb{R})$ of a bounded real-valued
signal $\varphi \in \ell^\infty(X, \mathbb{R})$ with a map $g : Y \to X$. -/
def compRight (φ : ℓ^∞(X, ℝ)) (g : Y → X) : ℓ^∞(Y, ℝ) :=
  ⟨fun y ↦ φ (g y), memℓp_infty <| (lp.memℓp φ).bddAbove.mono <| by
    rintro _ ⟨y, rfl⟩; exact ⟨g y, rfl⟩⟩

lemma compRight_def (φ : ℓ^∞(X, ℝ)) (g : Y → X) : ⇑(compRight φ g) = fun y ↦ φ (g y) := rfl

@[simp, grind =]
lemma compRight_apply (φ : ℓ^∞(X, ℝ)) (g : Y → X) (y : Y) : compRight φ g y = φ (g y) := rfl

@[simp, grind =]
lemma compRight_id (φ : ℓ^∞(X, ℝ)) : compRight φ id = φ := by ext; rfl

@[simp, grind =]
lemma compRight_comp (φ : ℓ^∞(X, ℝ)) (g : Y → X) (h : Z → Y) :
    compRight (compRight φ g) h = compRight φ (g ∘ h) := by ext; rfl

@[simp, grind =]
lemma compRight_zero (g : Y → X) : compRight (0 : ℓ^∞(X, ℝ)) g = 0 := by ext; rfl

@[simp, grind =]
lemma compRight_add (φ₁ φ₂ : ℓ^∞(X, ℝ)) (g : Y → X) :
    compRight (φ₁ + φ₂) g = compRight φ₁ g + compRight φ₂ g := by ext; rfl

@[simp, grind =]
lemma compRight_neg (φ : ℓ^∞(X, ℝ)) (g : Y → X) : compRight (-φ) g = -compRight φ g := by
  ext; rfl

@[simp, grind =]
lemma compRight_sub (φ₁ φ₂ : ℓ^∞(X, ℝ)) (g : Y → X) :
    compRight (φ₁ - φ₂) g = compRight φ₁ g - compRight φ₂ g := by ext; rfl

@[simp, grind =]
lemma compRight_smul (c : ℝ) (φ : ℓ^∞(X, ℝ)) (g : Y → X) :
    compRight (c • φ) g = c • compRight φ g := by ext; rfl

/-- Right composition with any map $g : Y \to X$ is norm non-expansive on $\ell^\infty$. -/
lemma norm_compRight_le (φ : ℓ^∞(X, ℝ)) (g : Y → X) : ‖compRight φ g‖ ≤ ‖φ‖ :=
  lp.norm_le_of_forall_le (norm_nonneg φ) fun y ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero φ (g y)

/-- Right composition with a surjective map preserves the $\ell^\infty$ norm. -/
lemma norm_compRight_of_surjective (φ : ℓ^∞(X, ℝ)) {g : Y → X} (hg : Function.Surjective g) :
    ‖compRight φ g‖ = ‖φ‖ :=
  le_antisymm (norm_compRight_le φ g) <|
    lp.norm_le_of_forall_le (norm_nonneg _) fun x ↦ by
      obtain ⟨y, rfl⟩ := hg x
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (compRight φ g) y

/-- Right composition with any map $g : Y \to X$ does not increase $\ell^\infty$ distance. -/
lemma dist_compRight_le (φ₁ φ₂ : ℓ^∞(X, ℝ)) (g : Y → X) :
    dist (compRight φ₁ g) (compRight φ₂ g) ≤ dist φ₁ φ₂ := by
  rw [dist_eq_norm, dist_eq_norm, ← compRight_sub]
  exact norm_compRight_le (φ₁ - φ₂) g

/-- Right composition with a surjective map preserves $\ell^\infty$ distance. -/
lemma dist_compRight_of_surjective (φ₁ φ₂ : ℓ^∞(X, ℝ)) {g : Y → X} (hg : Function.Surjective g) :
    dist (compRight φ₁ g) (compRight φ₂ g) = dist φ₁ φ₂ := by
  rw [dist_eq_norm, dist_eq_norm, ← compRight_sub]
  exact norm_compRight_of_surjective (φ₁ - φ₂) hg

/-- Right composition with any map $g : Y \to X$ does not increase extended $\ell^\infty$
distance. -/
lemma edist_compRight_le (φ₁ φ₂ : ℓ^∞(X, ℝ)) (g : Y → X) :
    edist (compRight φ₁ g) (compRight φ₂ g) ≤ edist φ₁ φ₂ := by
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_compRight_le φ₁ φ₂ g)

/-- Right composition with a surjective map preserves extended $\ell^\infty$ distance. -/
lemma edist_compRight_of_surjective (φ₁ φ₂ : ℓ^∞(X, ℝ)) {g : Y → X}
    (hg : Function.Surjective g) :
    edist (compRight φ₁ g) (compRight φ₂ g) = edist φ₁ φ₂ := by
  rw [edist_dist, edist_dist, dist_compRight_of_surjective φ₁ φ₂ hg]

@[simp, grind =]
lemma norm_compRight_equiv (φ : ℓ^∞(X, ℝ)) (e : Y ≃ X) : ‖compRight φ e‖ = ‖φ‖ :=
  norm_compRight_of_surjective φ e.surjective

@[simp, grind =]
lemma dist_compRight_equiv (φ₁ φ₂ : ℓ^∞(X, ℝ)) (e : Y ≃ X) :
    dist (compRight φ₁ e) (compRight φ₂ e) = dist φ₁ φ₂ :=
  dist_compRight_of_surjective φ₁ φ₂ e.surjective

@[simp, grind =]
lemma edist_compRight_equiv (φ₁ φ₂ : ℓ^∞(X, ℝ)) (e : Y ≃ X) :
    edist (compRight φ₁ e) (compRight φ₂ e) = edist φ₁ φ₂ :=
  edist_compRight_of_surjective φ₁ φ₂ e.surjective

private lemma bddAbove_range_abs_sub (φ₁ φ₂ : ℓ^∞(X, ℝ)) :
    BddAbove (Set.range fun x : X ↦ |φ₁ x - φ₂ x|) := by
  simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using (lp.memℓp (φ₁ - φ₂)).bddAbove

/-- On a nonempty domain $X$, the uniform distance on $\ell^\infty(X, \mathbb{R})$ equals the
supremum $\sup_{x \in X} |\varphi_1(x) - \varphi_2(x)|$. -/
theorem dist_signal_eq_ciSup [Nonempty X] (φ₁ φ₂ : ℓ^∞(X, ℝ)) :
    dist φ₁ φ₂ = ⨆ x : X, |φ₁ x - φ₂ x| :=
  ((isLUB_ciSup (bddAbove_range_abs_sub φ₁ φ₂)).unique <| by
    rw [dist_eq_norm]
    simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using lp.isLUB_norm (φ₁ - φ₂)).symm

/-- The extended uniform distance on $\ell^\infty(X, \mathbb{R})$ equals the supremum
$\sup_{x \in X} \mathrm{edist}(\varphi_1(x), \varphi_2(x))$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem edist_signal_eq_iSup (φ₁ φ₂ : ℓ^∞(X, ℝ)) :
    edist φ₁ φ₂ = ⨆ x : X, edist (φ₁ x) (φ₂ x) := by
  cases isEmpty_or_nonempty X
  · simp [Subsingleton.elim φ₁ φ₂]
  · rw [edist_dist, dist_signal_eq_ciSup]
    refine ENNReal.eq_of_forall_le_nnreal_iff fun r ↦ ?_
    rw [ENNReal.ofReal_le_coe, ciSup_le_iff (bddAbove_range_abs_sub φ₁ φ₂), iSup_le_iff]
    refine forall_congr' fun x ↦ ?_
    rw [← Real.dist_eq, ← edist_le_ofReal (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]

end CompRight

/-! ### 2. Induced domain distance $D_X$, `SignalDomain`, topologies, and `IsSignalMetric` -/

section SignalDomain

variable {X : Type*}

/-- The extended pseudometric $D_X(x_1, x_2) = \sup_{\varphi \in \Phi}
\mathrm{edist}(\varphi(x_1), \varphi(x_2))$ induced on $X$ by a set of signals
$\Phi \subseteq \ell^\infty(X, \mathbb{R})$. -/
def signalEDist (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : X) : ℝ≥0∞ :=
  ⨆ φ ∈ Φ, edist (φ x₁) (φ x₂)

lemma signalEDist_def (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : X) :
    signalEDist Φ x₁ x₂ = ⨆ φ ∈ Φ, edist (φ x₁) (φ x₂) := rfl

/-- Real-valued pseudodistance $D_X(x_1, x_2)$ induced on $X$ by
$\Phi \subseteq \ell^\infty(X, \mathbb{R})$. -/
def signalDist (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : X) : ℝ :=
  (signalEDist Φ x₁ x₂).toReal

lemma signalDist_def (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : X) :
    signalDist Φ x₁ x₂ = (signalEDist Φ x₁ x₂).toReal := rfl

/-- The real-valued signal distance `signalDist` is nonnegative. -/
lemma signalDist_nonneg (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : X) : 0 ≤ signalDist Φ x₁ x₂ :=
  ENNReal.toReal_nonneg

@[simp, grind =]
lemma signalEDist_self (Φ : Set ℓ^∞(X, ℝ)) (x : X) : signalEDist Φ x x = 0 := by
  simp [signalEDist]

/-- Symmetry of the extended pseudometric `signalEDist`. -/
lemma signalEDist_comm (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : X) :
    signalEDist Φ x₁ x₂ = signalEDist Φ x₂ x₁ := by
  simp_rw [signalEDist, edist_comm]

/-- Triangle inequality for the extended pseudometric `signalEDist`. -/
lemma signalEDist_triangle (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ x₃ : X) :
    signalEDist Φ x₁ x₃ ≤ signalEDist Φ x₁ x₂ + signalEDist Φ x₂ x₃ := by
  refine iSup₂_le fun φ hφ ↦ (edist_triangle (φ x₁) (φ x₂) (φ x₃)).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦ edist (ψ x₁) (ψ x₂)) φ hφ
  · exact le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦ edist (ψ x₂) (ψ x₃)) φ hφ

/-- Each signal $\varphi \in \Phi$ is $1$-Lipschitz in extended distance with respect to
`signalEDist Φ`. -/
lemma edist_apply_le_signalEDist {Φ : Set ℓ^∞(X, ℝ)} {φ : ℓ^∞(X, ℝ)} (hφ : φ ∈ Φ) (x₁ x₂ : X) :
    edist (φ x₁) (φ x₂) ≤ signalEDist Φ x₁ x₂ :=
  le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦ edist (ψ x₁) (ψ x₂)) φ hφ

@[simp, grind =]
lemma signalEDist_empty (x₁ x₂ : X) : signalEDist (∅ : Set ℓ^∞(X, ℝ)) x₁ x₂ = 0 := by
  simp [signalEDist]

/-- Monotonicity of `signalEDist` in the signal set $\Phi$. -/
lemma signalEDist_mono {Φ₁ Φ₂ : Set ℓ^∞(X, ℝ)} (h : Φ₁ ⊆ Φ₂) (x₁ x₂ : X) :
    signalEDist Φ₁ x₁ x₂ ≤ signalEDist Φ₂ x₁ x₂ :=
  iSup₂_le fun _ hφ ↦ edist_apply_le_signalEDist (h hφ) x₁ x₂

/-- Vanishing of `signalEDist Φ x₁ x₂` means every signal in $\Phi$ agrees at $x_1$ and $x_2$. -/
lemma signalEDist_eq_zero_iff {Φ : Set ℓ^∞(X, ℝ)} {x₁ x₂ : X} :
    signalEDist Φ x₁ x₂ = 0 ↔ ∀ φ ∈ Φ, φ x₁ = φ x₂ := by
  simp [signalEDist]

@[simp, grind =]
lemma signalDist_self (Φ : Set ℓ^∞(X, ℝ)) (x : X) : signalDist Φ x x = 0 := by
  simp [signalDist]

/-- Symmetry of `signalDist`. -/
lemma signalDist_comm (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : X) :
    signalDist Φ x₁ x₂ = signalDist Φ x₂ x₁ := by
  rw [signalDist, signalEDist_comm, ← signalDist]

/-- If $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ is bounded and $\varphi_0 \in \Phi$, then
`signalEDist Φ x₁ x₂` is uniformly bounded above by $2\|\varphi_0\|_\infty + 2\,\mathrm{diam}(\Phi)$
independently of $x_1, x_2 \in X$. -/
theorem signalEDist_le_of_isBounded_of_mem {Φ : Set ℓ^∞(X, ℝ)} (hΦ : Bornology.IsBounded Φ)
    {φ₀ : ℓ^∞(X, ℝ)} (hφ₀ : φ₀ ∈ Φ) (x₁ x₂ : X) :
    signalEDist Φ x₁ x₂ ≤ ENNReal.ofReal (2 * ‖φ₀‖ + 2 * Metric.diam Φ) := by
  refine iSup₂_le fun φ hφ ↦ ?_
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : |φ x₁ - φ₀ x₁| ≤ Metric.diam Φ := calc
    |φ x₁ - φ₀ x₁| = ‖(φ - φ₀) x₁‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ - φ₀‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (φ - φ₀) x₁
    _ = dist φ φ₀ := (dist_eq_norm φ φ₀).symm
    _ ≤ Metric.diam Φ := Metric.dist_le_diam_of_mem hΦ hφ hφ₀
  have h2 : |φ₀ x₂ - φ x₂| ≤ Metric.diam Φ := calc
    |φ₀ x₂ - φ x₂| = ‖(φ₀ - φ) x₂‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ₀ - φ‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (φ₀ - φ) x₂
    _ = dist φ₀ φ := (dist_eq_norm φ₀ φ).symm
    _ ≤ Metric.diam Φ := Metric.dist_le_diam_of_mem hΦ hφ₀ hφ
  have h3 : |φ₀ x₁| ≤ ‖φ₀‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero φ₀ x₁
  have h4 : |φ₀ x₂| ≤ ‖φ₀‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero φ₀ x₂
  have htri : |φ x₁ - φ x₂| ≤ |φ x₁ - φ₀ x₁| + |φ₀ x₁| + |φ₀ x₂| + |φ₀ x₂ - φ x₂| := calc
    |φ x₁ - φ x₂| = |(φ x₁ - φ₀ x₁) + φ₀ x₁ - φ₀ x₂ + (φ₀ x₂ - φ x₂)| := by ring_nf
    _ ≤ |(φ x₁ - φ₀ x₁) + φ₀ x₁ - φ₀ x₂| + |φ₀ x₂ - φ x₂| := abs_add_le _ _
    _ ≤ |(φ x₁ - φ₀ x₁) + φ₀ x₁| + |φ₀ x₂| + |φ₀ x₂ - φ x₂| := by gcongr; exact abs_sub _ _
    _ ≤ |φ x₁ - φ₀ x₁| + |φ₀ x₁| + |φ₀ x₂| + |φ₀ x₂ - φ x₂| := by gcongr; exact abs_add_le _ _
  linarith

/-- Whenever $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ is bounded, there exists a finite constant
$C \in \mathbb{R}_{\ge 0}$ uniformly bounding `signalEDist Φ x₁ x₂` for all $x_1, x_2 \in X$. -/
theorem exists_signalEDist_le_of_isBounded {Φ : Set ℓ^∞(X, ℝ)} (hΦ : Bornology.IsBounded Φ) :
    ∃ C : ℝ≥0, ∀ x₁ x₂ : X, signalEDist Φ x₁ x₂ ≤ C := by
  rcases Φ.eq_empty_or_nonempty with rfl | ⟨φ₀, hφ₀⟩
  · exact ⟨0, fun _ _ ↦ by simp⟩
  · let C : ℝ≥0 := ⟨2 * ‖φ₀‖ + 2 * Metric.diam Φ, by positivity⟩
    refine ⟨C, fun x₁ x₂ ↦ ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact signalEDist_le_of_isBounded_of_mem hΦ hφ₀ x₁ x₂

/-- Whenever $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ is bounded, `signalEDist Φ x₁ x₂` is
finite for all $x_1, x_2 \in X$. -/
theorem signalEDist_ne_top_of_isBounded {Φ : Set ℓ^∞(X, ℝ)} (hΦ : Bornology.IsBounded Φ)
    (x₁ x₂ : X) : signalEDist Φ x₁ x₂ ≠ ⊤ := by
  obtain ⟨C, hC⟩ := exists_signalEDist_le_of_isBounded hΦ
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x₁ x₂)

/-- When `signalEDist Φ` is everywhere finite, each signal $\varphi \in \Phi$ is $1$-Lipschitz with
respect to `signalDist Φ`. -/
theorem abs_sub_le_signalDist {Φ : Set ℓ^∞(X, ℝ)}
    (hfin : ∀ x₁ x₂ : X, signalEDist Φ x₁ x₂ ≠ ⊤) {φ : ℓ^∞(X, ℝ)} (hφ : φ ∈ Φ) (x₁ x₂ : X) :
    |φ x₁ - φ x₂| ≤ signalDist Φ x₁ x₂ := by
  rw [signalDist, ← ENNReal.ofReal_le_iff_le_toReal (hfin x₁ x₂), ← Real.dist_eq, ← edist_dist]
  exact edist_apply_le_signalEDist hφ x₁ x₂

/-- For a nonempty signal set $\Phi$ whose induced extended distance is everywhere finite,
`signalDist Φ x₁ x₂` equals the conditional supremum
$\sup_{\varphi \in \Phi} |\varphi(x_1) - \varphi(x_2)|$. -/
theorem signalDist_eq_ciSup {Φ : Set ℓ^∞(X, ℝ)} (hne : Φ.Nonempty)
    (hfin : ∀ x₁ x₂ : X, signalEDist Φ x₁ x₂ ≠ ⊤) (x₁ x₂ : X) :
    signalDist Φ x₁ x₂ = ⨆ φ : Φ, |φ.1 x₁ - φ.1 x₂| := by
  have : Nonempty Φ := hne.to_subtype
  have hbdd : BddAbove (Set.range fun φ : Φ ↦ |φ.1 x₁ - φ.1 x₂|) :=
    ⟨signalDist Φ x₁ x₂, by rintro _ ⟨φ, rfl⟩; exact abs_sub_le_signalDist hfin φ.2 x₁ x₂⟩
  refine le_antisymm ?_ (ciSup_le fun φ ↦ abs_sub_le_signalDist hfin φ.2 x₁ x₂)
  obtain ⟨φ₀⟩ := ‹Nonempty Φ›
  have hnonneg : 0 ≤ ⨆ φ : Φ, |φ.1 x₁ - φ.1 x₂| := (abs_nonneg _).trans (le_ciSup hbdd φ₀)
  refine ENNReal.toReal_le_of_le_ofReal hnonneg (iSup₂_le fun φ hφ ↦ ?_)
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨φ, hφ⟩)

/-- Type synonym for the common domain $X$ endowed with the extended pseudometric (and, under
`IsSignalMetric Φ`, metric) structure induced by $\Phi \subseteq \ell^\infty(X, \mathbb{R})$. -/
@[nolint unusedArguments]
def SignalDomain (_Φ : Set ℓ^∞(X, ℝ)) : Type _ := X

/-- Canonical bijection identifying $X$ with `SignalDomain Φ`. -/
def toSignalDomain (Φ : Set ℓ^∞(X, ℝ)) : X ≃ SignalDomain Φ := Equiv.refl X

@[simp, grind =]
lemma toSignalDomain_symm_apply (Φ : Set ℓ^∞(X, ℝ)) (x : X) :
    (toSignalDomain Φ).symm (toSignalDomain Φ x) = x := rfl

@[simp, grind =]
lemma toSignalDomain_apply_symm_apply (Φ : Set ℓ^∞(X, ℝ)) (x : SignalDomain Φ) :
    toSignalDomain Φ ((toSignalDomain Φ).symm x) = x := rfl

/-- `SignalDomain Φ` inherits nonemptiness from $X$. -/
instance instNonemptySignalDomain (Φ : Set ℓ^∞(X, ℝ)) [Nonempty X] : Nonempty (SignalDomain Φ) :=
  ‹Nonempty X›

/-- Unconditional extended pseudometric space structure on `SignalDomain Φ` with extended distance
`signalEDist Φ`. -/
instance instPseudoEMetricSpaceSignalDomain (Φ : Set ℓ^∞(X, ℝ)) :
    PseudoEMetricSpace (SignalDomain Φ) :=
  PseudoEMetricSpace.ofEDist (signalEDist Φ) (signalEDist_self Φ) (signalEDist_comm Φ)
    (signalEDist_triangle Φ)

/-- Definitional characterization of `edist` on `SignalDomain Φ`. -/
lemma edist_signalDomain_eq (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : SignalDomain Φ) :
    edist x₁ x₂ = signalEDist Φ ((toSignalDomain Φ).symm x₁) ((toSignalDomain Φ).symm x₂) := rfl

@[simp, grind =]
lemma edist_toSignalDomain (Φ : Set ℓ^∞(X, ℝ)) (x₁ x₂ : X) :
    edist (toSignalDomain Φ x₁) (toSignalDomain Φ x₂) = signalEDist Φ x₁ x₂ := rfl

/-- The initial topology $\tau_{\mathrm{in}}$ on $X$, defined as the coarsest topology making every
signal $\varphi \in \Phi$ continuous. -/
@[instance_reducible]
def initialTopology (Φ : Set ℓ^∞(X, ℝ)) : TopologicalSpace X :=
  ⨅ φ ∈ Φ, TopologicalSpace.induced (fun x ↦ φ x) inferInstance

lemma initialTopology_def (Φ : Set ℓ^∞(X, ℝ)) :
    initialTopology Φ = ⨅ φ ∈ Φ, TopologicalSpace.induced (fun x ↦ φ x) inferInstance := rfl

/-- The topology $\tau_{D_X}$ on $X$ induced by the extended pseudometric $D_X$ of
`SignalDomain Φ`. -/
@[instance_reducible]
def signalTopology (Φ : Set ℓ^∞(X, ℝ)) : TopologicalSpace X :=
  TopologicalSpace.induced (toSignalDomain Φ) inferInstance

lemma signalTopology_def (Φ : Set ℓ^∞(X, ℝ)) :
    signalTopology Φ = TopologicalSpace.induced (toSignalDomain Φ) inferInstance := rfl

/-- Predicate class stating that $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ endows $X$ with a
genuine finite metric structure via $D_X$: `signalEDist Φ` is everywhere finite and separates
distinct points of $X$. -/
class IsSignalMetric (Φ : Set ℓ^∞(X, ℝ)) : Prop where
  /-- Every pair of points in $X$ has finite `signalEDist`. -/
  edist_ne_top : ∀ x₁ x₂ : X, signalEDist Φ x₁ x₂ ≠ ⊤
  /-- Vanishing `signalEDist` implies equality of points in $X$. -/
  eq_of_edist_eq_zero : ∀ ⦃x₁ x₂ : X⦄, signalEDist Φ x₁ x₂ = 0 → x₁ = x₂

/-- Logical characterization of `IsSignalMetric Φ`. -/
theorem isSignalMetric_iff (Φ : Set ℓ^∞(X, ℝ)) :
    IsSignalMetric Φ ↔
      (∀ x₁ x₂ : X, signalEDist Φ x₁ x₂ ≠ ⊤) ∧
        (∀ ⦃x₁ x₂ : X⦄, signalEDist Φ x₁ x₂ = 0 → x₁ = x₂) :=
  ⟨fun h ↦ ⟨h.edist_ne_top, h.eq_of_edist_eq_zero⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- When $\Phi$ is bounded in $\ell^\infty(X, \mathbb{R})$, `IsSignalMetric Φ` holds if and only if
$\Phi$ separates points of $X$. -/
theorem isSignalMetric_of_isBounded_iff {Φ : Set ℓ^∞(X, ℝ)} (hΦ : Bornology.IsBounded Φ) :
    IsSignalMetric Φ ↔ ∀ ⦃x₁ x₂ : X⦄, (∀ φ ∈ Φ, φ x₁ = φ x₂) → x₁ = x₂ := by
  simp_rw [isSignalMetric_iff, signalEDist_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨signalEDist_ne_top_of_isBounded hΦ, h⟩⟩

/-- Metric space structure on `SignalDomain Φ` when `[IsSignalMetric Φ]`, constructed from
`instPseudoEMetricSpaceSignalDomain` so that `edist`, `UniformSpace`, and `TopologicalSpace` remain
definitionally equal. -/
instance instMetricSpaceSignalDomain {Φ : Set ℓ^∞(X, ℝ)} [hΦ : IsSignalMetric Φ] :
    MetricSpace (SignalDomain Φ) :=
  let pm : PseudoMetricSpace (SignalDomain Φ) :=
    PseudoEMetricSpace.toPseudoMetricSpaceOfDist (signalDist Φ) (signalDist_nonneg Φ)
      fun x₁ x₂ ↦ (ENNReal.ofReal_toReal (hΦ.edist_ne_top x₁ x₂)).symm
  @MetricSpace.ofT0PseudoMetricSpace (SignalDomain Φ) pm
    ⟨fun x₁ x₂ h ↦ by
      let _ : PseudoMetricSpace (SignalDomain Φ) := pm
      have hd : signalDist Φ x₁ x₂ = 0 := Metric.inseparable_iff.mp h
      have hed : signalEDist Φ x₁ x₂ = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hd |>.resolve_right (hΦ.edist_ne_top x₁ x₂)
      exact hΦ.eq_of_edist_eq_zero hed⟩

/-- Definitional characterization of `dist` on `SignalDomain Φ` under `[IsSignalMetric Φ]`. -/
lemma dist_signalDomain_eq (Φ : Set ℓ^∞(X, ℝ)) [IsSignalMetric Φ] (x₁ x₂ : SignalDomain Φ) :
    dist x₁ x₂ = signalDist Φ ((toSignalDomain Φ).symm x₁) ((toSignalDomain Φ).symm x₂) := rfl

@[simp, grind =]
lemma dist_toSignalDomain (Φ : Set ℓ^∞(X, ℝ)) [IsSignalMetric Φ] (x₁ x₂ : X) :
    dist (toSignalDomain Φ x₁) (toSignalDomain Φ x₂) = signalDist Φ x₁ x₂ := rfl

/-- Boundedness of $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ implies that `SignalDomain Φ` is a
bounded metric space. -/
theorem boundedSpaceSignalDomainOfIsBounded {Φ : Set ℓ^∞(X, ℝ)} [IsSignalMetric Φ]
    (hΦ : Bornology.IsBounded Φ) : BoundedSpace (SignalDomain Φ) := by
  obtain ⟨C, hC⟩ := exists_signalEDist_le_of_isBounded hΦ
  exact Metric.boundedSpace_iff_edist.mpr ⟨C, hC⟩

/-- When the signal subtype `↥Φ` is a bounded metric space, `SignalDomain Φ` is automatically a
bounded metric space. -/
instance instBoundedSpaceSignalDomain {Φ : Set ℓ^∞(X, ℝ)} [IsSignalMetric Φ] [BoundedSpace ↥Φ] :
    BoundedSpace (SignalDomain Φ) := by
  apply boundedSpaceSignalDomainOfIsBounded
  rw [Metric.isBounded_iff_ediam_ne_top]
  have h := (BoundedSpace.bounded_univ (α := ↥Φ)).ediam_ne_top
  simpa [Metric.ediam, iSup_subtype] using h

end SignalDomain

/-! ### 3. $\Phi$-operations, automorphisms, and $D_{\mathrm{Aut}} = d_\infty$ -/

section AutSpace

variable {X : Type*}

/-- A self-map $g : X \to X$ is a $\Phi$-operation if $\varphi \circ g \in \Phi$ for every
$\varphi \in \Phi$. -/
def IsSignalOperation (Φ : Set ℓ^∞(X, ℝ)) (g : X → X) : Prop :=
  ∀ φ ∈ Φ, compRight φ g ∈ Φ

lemma isSignalOperation_def (Φ : Set ℓ^∞(X, ℝ)) (g : X → X) :
    IsSignalOperation Φ g = (∀ φ ∈ Φ, compRight φ g ∈ Φ) := rfl

@[simp, grind =]
lemma isSignalOperation_iff {Φ : Set ℓ^∞(X, ℝ)} {g : X → X} :
    IsSignalOperation Φ g ↔ ∀ φ ∈ Φ, compRight φ g ∈ Φ := Iff.rfl

/-- The identity map on $X$ is a $\Phi$-operation. -/
lemma isSignalOperation_id (Φ : Set ℓ^∞(X, ℝ)) : IsSignalOperation Φ id := by
  intro φ hφ; simpa using hφ

/-- Composition of two $\Phi$-operations is a $\Phi$-operation. -/
lemma IsSignalOperation.comp {Φ : Set ℓ^∞(X, ℝ)} {f g : X → X}
    (hf : IsSignalOperation Φ f) (hg : IsSignalOperation Φ g) :
    IsSignalOperation Φ (f ∘ g) := by
  intro φ hφ
  rw [← compRight_comp]
  exact hg (compRight φ f) (hf φ hφ)

/-- A map $g : X \to X$ is an invertible $\Phi$-operation if $g$ arises from a bijection of $X$
such that both $g$ and $g^{-1}$ are $\Phi$-operations. -/
def IsInvertibleSignalOperation (Φ : Set ℓ^∞(X, ℝ)) (g : X → X) : Prop :=
  ∃ e : Equiv.Perm X, ⇑e = g ∧ IsSignalOperation Φ e ∧ IsSignalOperation Φ e.symm

lemma isInvertibleSignalOperation_def (Φ : Set ℓ^∞(X, ℝ)) (g : X → X) :
    IsInvertibleSignalOperation Φ g =
      (∃ e : Equiv.Perm X, ⇑e = g ∧ IsSignalOperation Φ e ∧ IsSignalOperation Φ e.symm) := rfl

@[simp, grind =]
lemma isInvertibleSignalOperation_iff {Φ : Set ℓ^∞(X, ℝ)} {g : X → X} :
    IsInvertibleSignalOperation Φ g ↔
      ∃ e : Equiv.Perm X, ⇑e = g ∧ IsSignalOperation Φ e ∧ IsSignalOperation Φ e.symm := Iff.rfl

/-- The group $\mathrm{Aut}_\Phi(X) \le \mathrm{Perm}(X)$ of invertible $\Phi$-operations under
function composition. -/
def signalAut (Φ : Set ℓ^∞(X, ℝ)) : Subgroup (Equiv.Perm X) where
  carrier := { g : Equiv.Perm X | IsSignalOperation Φ g ∧ IsSignalOperation Φ g.symm }
  one_mem' := ⟨isSignalOperation_id Φ, isSignalOperation_id Φ⟩
  mul_mem' hf hg := ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' hg := ⟨hg.2, hg.1⟩

@[simp, grind =]
lemma mem_signalAut_iff {Φ : Set ℓ^∞(X, ℝ)} {g : Equiv.Perm X} :
    g ∈ signalAut Φ ↔ IsSignalOperation Φ g ∧ IsSignalOperation Φ g.symm := Iff.rfl

/-- A permutation $e \in \mathrm{Perm}(X)$ defines an invertible $\Phi$-operation if and only if
$e \in \mathrm{Aut}_\Phi(X)$. -/
lemma isInvertibleSignalOperation_coe_iff {Φ : Set ℓ^∞(X, ℝ)} {e : Equiv.Perm X} :
    IsInvertibleSignalOperation Φ e ↔ e ∈ signalAut Φ := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ⟨e, rfl, h₁, h₂⟩⟩
  rintro ⟨e', he', h₁, h₂⟩
  obtain rfl : e' = e := Equiv.ext (congr_fun he')
  exact ⟨h₁, h₂⟩

/-- The canonical right action $\rho : \Phi \times \mathrm{Aut}_\Phi(X) \to \Phi$ given by
$(\varphi, g) \mapsto \varphi \circ g$. -/
def signalRightAction (Φ : Set ℓ^∞(X, ℝ)) (φ : Φ) (g : signalAut Φ) : Φ :=
  ⟨compRight φ.1 g.1, g.2.1 φ.1 φ.2⟩

lemma signalRightAction_def (Φ : Set ℓ^∞(X, ℝ)) (φ : Φ) (g : signalAut Φ) :
    signalRightAction Φ φ g = ⟨compRight φ.1 g.1, g.2.1 φ.1 φ.2⟩ := rfl

@[simp, grind =]
lemma signalRightAction_coe (Φ : Set ℓ^∞(X, ℝ)) (φ : Φ) (g : signalAut Φ) :
    (signalRightAction Φ φ g : ℓ^∞(X, ℝ)) = compRight φ.1 g.1 := rfl

@[simp, grind =]
lemma signalRightAction_one (Φ : Set ℓ^∞(X, ℝ)) (φ : Φ) :
    signalRightAction Φ φ 1 = φ := by ext; rfl

@[simp, grind =]
lemma signalRightAction_mul (Φ : Set ℓ^∞(X, ℝ)) (φ : Φ) (f g : signalAut Φ) :
    signalRightAction Φ φ (f * g) = signalRightAction Φ (signalRightAction Φ φ f) g := by ext; rfl

/-- Extended automorphism pseudometric $D_{\mathrm{Aut}}(f, g) =
\sup_{\varphi \in \Phi} \mathrm{edist}(\varphi \circ f, \varphi \circ g)$ on self-maps of $X$. -/
def autEDist (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) : ℝ≥0∞ :=
  ⨆ φ ∈ Φ, edist (compRight φ f) (compRight φ g)

lemma autEDist_def (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) :
    autEDist Φ f g = ⨆ φ ∈ Φ, edist (compRight φ f) (compRight φ g) := rfl

/-- Real-valued automorphism pseudodistance $D_{\mathrm{Aut}}(f, g)$ on self-maps of $X$. -/
def autDist (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) : ℝ :=
  (autEDist Φ f g).toReal

lemma autDist_def (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) :
    autDist Φ f g = (autEDist Φ f g).toReal := rfl

/-- Nonnegativity of `autDist`. -/
lemma autDist_nonneg (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) : 0 ≤ autDist Φ f g :=
  ENNReal.toReal_nonneg

/-- Extended uniform-convergence pseudometric $d_\infty(f, g) =
\sup_{x \in X} D_X(f(x), g(x))$ on self-maps of $X$. -/
def uniformEDist (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) : ℝ≥0∞ :=
  ⨆ x : X, signalEDist Φ (f x) (g x)

lemma uniformEDist_def (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) :
    uniformEDist Φ f g = ⨆ x : X, signalEDist Φ (f x) (g x) := rfl

/-- Real-valued uniform-convergence pseudodistance $d_\infty(f, g)$ on self-maps of $X$. -/
def uniformDist (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) : ℝ :=
  (uniformEDist Φ f g).toReal

lemma uniformDist_def (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) :
    uniformDist Φ f g = (uniformEDist Φ f g).toReal := rfl

/-- Nonnegativity of `uniformDist`. -/
lemma uniformDist_nonneg (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) : 0 ≤ uniformDist Φ f g :=
  ENNReal.toReal_nonneg

/-- Coincidence $D_{\mathrm{Aut}}(f, g) = d_\infty(f, g)$ in $\mathbb{R}_{\ge 0}^\infty$:
$\sup_{\varphi \in \Phi} \mathrm{edist}(\varphi \circ f, \varphi \circ g) =
\sup_{x \in X} D_X(f(x), g(x))$. -/
theorem autEDist_eq_uniformEDist (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) :
    autEDist Φ f g = uniformEDist Φ f g := by
  simp_rw [autEDist, edist_signal_eq_iSup, compRight_apply, uniformEDist, signalEDist]
  rw [iSup_comm]
  exact iSup_congr fun _ ↦ iSup_comm

/-- Coincidence $D_{\mathrm{Aut}}(f, g) = d_\infty(f, g)$ for the real-valued pseudodistances. -/
theorem autDist_eq_uniformDist (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) :
    autDist Φ f g = uniformDist Φ f g := by
  rw [autDist, uniformDist, autEDist_eq_uniformEDist]

@[simp, grind =]
lemma autEDist_self (Φ : Set ℓ^∞(X, ℝ)) (f : X → X) : autEDist Φ f f = 0 := by
  simp [autEDist]

/-- Symmetry of `autEDist`. -/
lemma autEDist_comm (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) :
    autEDist Φ f g = autEDist Φ g f := by
  simp_rw [autEDist, edist_comm]

/-- Triangle inequality for `autEDist`. -/
lemma autEDist_triangle (Φ : Set ℓ^∞(X, ℝ)) (f g h : X → X) :
    autEDist Φ f h ≤ autEDist Φ f g + autEDist Φ g h := by
  refine iSup₂_le fun φ hφ ↦
    (edist_triangle (compRight φ f) (compRight φ g) (compRight φ h)).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦ edist (compRight ψ f) (compRight ψ g)) φ hφ
  · exact le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦ edist (compRight ψ g) (compRight ψ h)) φ hφ

@[simp, grind =]
lemma uniformEDist_self (Φ : Set ℓ^∞(X, ℝ)) (f : X → X) : uniformEDist Φ f f = 0 := by
  simp [uniformEDist]

/-- Symmetry of `uniformEDist`. -/
lemma uniformEDist_comm (Φ : Set ℓ^∞(X, ℝ)) (f g : X → X) :
    uniformEDist Φ f g = uniformEDist Φ g f := by
  rw [← autEDist_eq_uniformEDist, ← autEDist_eq_uniformEDist, autEDist_comm]

/-- Triangle inequality for `uniformEDist`. -/
lemma uniformEDist_triangle (Φ : Set ℓ^∞(X, ℝ)) (f g h : X → X) :
    uniformEDist Φ f h ≤ uniformEDist Φ f g + uniformEDist Φ g h := by
  simp_rw [← autEDist_eq_uniformEDist]
  exact autEDist_triangle Φ f g h

/-- Type synonym for $\mathrm{Perm}(X)$ equipped with the extended pseudometric (and, under
`IsSignalMetric Φ`, extended metric / metric) $D_{\mathrm{Aut}} = d_\infty$ induced by $\Phi$. -/
@[nolint unusedArguments]
def AutSpace (_Φ : Set ℓ^∞(X, ℝ)) : Type _ := Equiv.Perm X

/-- Group structure on `AutSpace Φ` inherited from `Equiv.Perm X`. -/
instance instGroupAutSpace (Φ : Set ℓ^∞(X, ℝ)) : Group (AutSpace Φ) :=
  inferInstanceAs (Group (Equiv.Perm X))

/-- Canonical group isomorphism identifying `AutSpace Φ` with `Equiv.Perm X`. -/
def toPerm (Φ : Set ℓ^∞(X, ℝ)) : AutSpace Φ ≃* Equiv.Perm X :=
  MulEquiv.refl (Equiv.Perm X)

@[simp, grind =]
lemma toPerm_symm_apply (Φ : Set ℓ^∞(X, ℝ)) (g : AutSpace Φ) :
    (toPerm Φ).symm (toPerm Φ g) = g := rfl

@[simp, grind =]
lemma toPerm_apply_symm_apply (Φ : Set ℓ^∞(X, ℝ)) (g : Equiv.Perm X) :
    toPerm Φ ((toPerm Φ).symm g) = g := rfl

/-- Unconditional extended pseudometric space structure on `AutSpace Φ` with extended distance
$D_{\mathrm{Aut}}(f, g) = \mathrm{autEDist}\,\Phi\,f\,g$, pulled back from uniform convergence in
`Φ →ᵤ ℓ^∞(X, ℝ)`. -/
instance instPseudoEMetricSpaceAutSpace (Φ : Set ℓ^∞(X, ℝ)) :
    PseudoEMetricSpace (AutSpace Φ) :=
  (PseudoEMetricSpace.induced
    (fun g : AutSpace Φ ↦ UniformFun.ofFun (fun φ : Φ ↦ compRight φ.1 (toPerm Φ g)))
    inferInstance).replaceEDist
    (fun f g ↦ autEDist Φ (toPerm Φ f) (toPerm Φ g))
    (by
      ext f g
      exact (iSup_subtype (f := fun φ : Φ ↦
        edist (compRight φ.1 (toPerm Φ f)) (compRight φ.1 (toPerm Φ g)))).symm)

/-- Definitional characterization of `edist` on `AutSpace Φ`. -/
lemma edist_autSpace_eq (Φ : Set ℓ^∞(X, ℝ)) (f g : AutSpace Φ) :
    edist f g = autEDist Φ (toPerm Φ f) (toPerm Φ g) := rfl

/-- Upgrade of `AutSpace Φ` to an extended metric space when `[IsSignalMetric Φ]`: distinct
bijections of $X$ have positive $D_{\mathrm{Aut}}$ distance. -/
instance instEMetricSpaceAutSpace {Φ : Set ℓ^∞(X, ℝ)} [hΦ : IsSignalMetric Φ] :
    EMetricSpace (AutSpace Φ) where
  toPseudoEMetricSpace := instPseudoEMetricSpaceAutSpace Φ
  eq_of_edist_eq_zero {f g} hfg := by
    apply (toPerm Φ).injective
    ext x
    apply hΦ.eq_of_edist_eq_zero
    rw [← nonpos_iff_eq_zero]
    calc signalEDist Φ (toPerm Φ f x) (toPerm Φ g x)
      _ ≤ uniformEDist Φ (toPerm Φ f) (toPerm Φ g) :=
          le_iSup (fun y : X ↦ signalEDist Φ (toPerm Φ f y) (toPerm Φ g y)) x
      _ = edist f g := (autEDist_eq_uniformEDist Φ _ _).symm
      _ = 0 := hfg

/-- When `SignalDomain Φ` is bounded, `autEDist Φ f g` is finite for all maps $f, g : X \to X$. -/
theorem autEDist_ne_top_of_boundedSpace {Φ : Set ℓ^∞(X, ℝ)} [IsSignalMetric Φ]
    [BoundedSpace (SignalDomain Φ)] (f g : X → X) :
    autEDist Φ f g ≠ ⊤ := by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff_edist.mp ‹BoundedSpace (SignalDomain Φ)›
  rw [autEDist_eq_uniformEDist]
  have hle : uniformEDist Φ f g ≤ C :=
    iSup_le fun x ↦ hC (toSignalDomain Φ (f x)) (toSignalDomain Φ (g x))
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

/-- Upgrade of `AutSpace Φ` to a genuine `MetricSpace` when `[IsSignalMetric Φ]` and
`[BoundedSpace (SignalDomain Φ)]`, keeping `edist` and `UniformSpace` definitionally equal to
`instEMetricSpaceAutSpace`. -/
instance instMetricSpaceAutSpace {Φ : Set ℓ^∞(X, ℝ)} [IsSignalMetric Φ]
    [BoundedSpace (SignalDomain Φ)] : MetricSpace (AutSpace Φ) :=
  EMetricSpace.toMetricSpaceOfDist
    (fun f g ↦ autDist Φ (toPerm Φ f) (toPerm Φ g))
    (fun f g ↦ autDist_nonneg Φ (toPerm Φ f) (toPerm Φ g))
    fun f g ↦ (ENNReal.ofReal_toReal
      (autEDist_ne_top_of_boundedSpace (toPerm Φ f) (toPerm Φ g))).symm

/-- Definitional characterization of `dist` on `AutSpace Φ`. -/
lemma dist_autSpace_eq (Φ : Set ℓ^∞(X, ℝ)) [IsSignalMetric Φ] [BoundedSpace (SignalDomain Φ)]
    (f g : AutSpace Φ) : dist f g = autDist Φ (toPerm Φ f) (toPerm Φ g) := rfl

/-- Transport of a subgroup $G \le \mathrm{Perm}(X)$ into `AutSpace Φ` along `toPerm Φ`. -/
def autSubgroup (Φ : Set ℓ^∞(X, ℝ)) (G : Subgroup (Equiv.Perm X)) : Subgroup (AutSpace Φ) :=
  G.comap (toPerm Φ).toMonoidHom

lemma autSubgroup_def (Φ : Set ℓ^∞(X, ℝ)) (G : Subgroup (Equiv.Perm X)) :
    autSubgroup Φ G = G.comap (toPerm Φ).toMonoidHom := rfl

@[simp, grind =]
lemma mem_autSubgroup_iff {Φ : Set ℓ^∞(X, ℝ)} {G : Subgroup (Equiv.Perm X)} {g : AutSpace Φ} :
    g ∈ autSubgroup Φ G ↔ toPerm Φ g ∈ G := Iff.rfl

/-- Canonical group isomorphism between `autSubgroup Φ G` and $G$. -/
def autSubgroupMulEquiv (Φ : Set ℓ^∞(X, ℝ)) (G : Subgroup (Equiv.Perm X)) :
    autSubgroup Φ G ≃* G where
  toFun g := ⟨toPerm Φ g.1, g.2⟩
  invFun g := ⟨(toPerm Φ).symm g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end AutSpace

end PerceptionPair

/-! ### 4. Perception pairs, compactness, and natural pseudo-distance $d_G$ -/

/-- A perception pair $(\Phi, G)$ on a nonempty set $X$ consists of a set
$\Phi \subseteq \ell^\infty(X, \mathbb{R})$ of bounded real-valued signals on $X$ together with a
subgroup $G \le \mathrm{Aut}_\Phi(X)$ of invertible $\Phi$-operations. -/
@[ext]
structure PerceptionPair (X : Type u) [Nonempty X] where
  /-- The set $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ of admissible signals. -/
  signals : Set ℓ^∞(X, ℝ)
  /-- The equivariance transformation subgroup $G \le \mathrm{Perm}(X)$. -/
  group : Subgroup (Equiv.Perm X)
  /-- Inclusion $G \le \mathrm{Aut}_\Phi(X)$ ensuring every $g \in G$ and $g^{-1}$ preserve
  $\Phi$. -/
  group_le_aut : group ≤ PerceptionPair.signalAut signals

namespace PerceptionPair

section PairAPI

variable {X : Type u} [Nonempty X] (P : PerceptionPair X)

/-- The common domain $X$ of a perception pair `P` endowed with its signal distance $D_X$. -/
abbrev Domain : Type u := SignalDomain P.signals

/-- The metric space `↥P.signals` of admissible signals of a perception pair `P`. -/
abbrev Signals : Type u := ↥P.signals

/-- The full automorphism group $\mathrm{Aut}_\Phi(X)$ of `P` endowed with $D_{\mathrm{Aut}}$. -/
abbrev AutGroup : Type u := ↥(autSubgroup P.signals (signalAut P.signals))

/-- The equivariance group $G$ of `P` endowed with its group and $D_{\mathrm{Aut}}$ structures. -/
abbrev GroupSpace : Type u := ↥(autSubgroup P.signals P.group)

/-- Underlying permutation of $X$ associated with an element $g \in G$ of `P.GroupSpace`. -/
def groupPerm (g : P.GroupSpace) : Equiv.Perm X :=
  toPerm P.signals g.1

lemma groupPerm_def (g : P.GroupSpace) : P.groupPerm g = toPerm P.signals g.1 := rfl

@[simp, grind =]
lemma groupPerm_one : P.groupPerm 1 = 1 := rfl

@[simp, grind =]
lemma groupPerm_mul (f g : P.GroupSpace) : P.groupPerm (f * g) = P.groupPerm f * P.groupPerm g :=
  rfl

@[simp, grind =]
lemma groupPerm_inv (g : P.GroupSpace) : P.groupPerm g⁻¹ = (P.groupPerm g)⁻¹ := rfl

/-- Every `g : P.GroupSpace` belongs to `P.group`. -/
lemma groupPerm_mem_group (g : P.GroupSpace) : P.groupPerm g ∈ P.group := g.2

/-- Every `g : P.GroupSpace` belongs to `signalAut P.signals`. -/
lemma groupPerm_mem_signalAut (g : P.GroupSpace) :
    P.groupPerm g ∈ signalAut P.signals :=
  P.group_le_aut g.2

/-- Right action $(\varphi, g) \mapsto \varphi \circ g$ of `P.GroupSpace` on `P.Signals`. -/
def act (φ : P.Signals) (g : P.GroupSpace) : P.Signals :=
  ⟨compRight φ.1 (P.groupPerm g), (P.group_le_aut g.2).1 φ.1 φ.2⟩

lemma act_def (φ : P.Signals) (g : P.GroupSpace) :
    P.act φ g = ⟨compRight φ.1 (P.groupPerm g), (P.group_le_aut g.2).1 φ.1 φ.2⟩ := rfl

@[simp, grind =]
lemma act_coe (φ : P.Signals) (g : P.GroupSpace) :
    (P.act φ g : ℓ^∞(X, ℝ)) = compRight φ.1 (P.groupPerm g) := rfl

@[simp, grind =]
lemma act_one (φ : P.Signals) : P.act φ 1 = φ := by ext; rfl

@[simp, grind =]
lemma act_mul (φ : P.Signals) (f g : P.GroupSpace) :
    P.act φ (f * g) = P.act (P.act φ f) g := by ext; rfl

@[simp, grind =]
lemma act_mul_inv_cancel (φ : P.Signals) (g : P.GroupSpace) :
    P.act (P.act φ g) g⁻¹ = φ := by
  rw [← act_mul, mul_inv_cancel, act_one]

@[simp, grind =]
lemma act_inv_mul_cancel (φ : P.Signals) (g : P.GroupSpace) :
    P.act (P.act φ g⁻¹) g = φ := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp, grind =]
lemma dist_act_act (φ₁ φ₂ : P.Signals) (g : P.GroupSpace) :
    dist (P.act φ₁ g) (P.act φ₂ g) = dist φ₁ φ₂ :=
  dist_compRight_equiv φ₁.1 φ₂.1 (P.groupPerm g)

@[simp, grind =]
lemma edist_act_act (φ₁ φ₂ : P.Signals) (g : P.GroupSpace) :
    edist (P.act φ₁ g) (P.act φ₂ g) = edist φ₁ φ₂ :=
  edist_compRight_equiv φ₁.1 φ₂.1 (P.groupPerm g)

/-- A perception pair $(\Phi, G)$ with domain $X$ is compact if $\Phi$, $G$, and $(X, D_X)$ are all
compact topological spaces. -/
def IsCompact : Prop :=
  CompactSpace P.Signals ∧ CompactSpace P.GroupSpace ∧ CompactSpace P.Domain

lemma isCompact_def :
    P.IsCompact = (CompactSpace P.Signals ∧ CompactSpace P.GroupSpace ∧ CompactSpace P.Domain) :=
  rfl

@[simp, grind =]
lemma isCompact_iff :
    P.IsCompact ↔ CompactSpace P.Signals ∧ CompactSpace P.GroupSpace ∧ CompactSpace P.Domain :=
  Iff.rfl

/-- Natural pseudo-distance $d_G(\varphi_1, \varphi_2) = \inf_{g \in G} D_\Phi(\varphi_1,
\varphi_2 \circ g)$ associated with the equivariance group $G$ of `P`. -/
def natPseudoDist (φ₁ φ₂ : P.Signals) : ℝ :=
  ⨅ g : P.GroupSpace, dist φ₁ (P.act φ₂ g)

lemma natPseudoDist_def (φ₁ φ₂ : P.Signals) :
    P.natPseudoDist φ₁ φ₂ = ⨅ g : P.GroupSpace, dist φ₁ (P.act φ₂ g) := rfl

private lemma bddBelow_range_dist_act (φ₁ φ₂ : P.Signals) :
    BddBelow (Set.range fun g : P.GroupSpace ↦ dist φ₁ (P.act φ₂ g)) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩

/-- Nonnegativity of the natural pseudo-distance $d_G$. -/
lemma natPseudoDist_nonneg (φ₁ φ₂ : P.Signals) : 0 ≤ P.natPseudoDist φ₁ φ₂ :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

/-- Upper bound $d_G(\varphi_1, \varphi_2) \le D_\Phi(\varphi_1, \varphi_2 \circ g)$ for every
$g \in G$. -/
lemma natPseudoDist_le_dist_act (φ₁ φ₂ : P.Signals) (g : P.GroupSpace) :
    P.natPseudoDist φ₁ φ₂ ≤ dist φ₁ (P.act φ₂ g) :=
  ciInf_le (P.bddBelow_range_dist_act φ₁ φ₂) g

/-- The natural pseudo-distance $d_G$ is bounded above by the signal distance $D_\Phi$. -/
lemma natPseudoDist_le_dist (φ₁ φ₂ : P.Signals) : P.natPseudoDist φ₁ φ₂ ≤ dist φ₁ φ₂ := by
  simpa using P.natPseudoDist_le_dist_act φ₁ φ₂ 1

@[simp, grind =]
lemma natPseudoDist_self (φ : P.Signals) : P.natPseudoDist φ φ = 0 :=
  le_antisymm ((P.natPseudoDist_le_dist φ φ).trans_eq (dist_self φ)) (P.natPseudoDist_nonneg φ φ)

/-- Symmetry of the natural pseudo-distance $d_G$. -/
theorem natPseudoDist_comm (φ₁ φ₂ : P.Signals) :
    P.natPseudoDist φ₁ φ₂ = P.natPseudoDist φ₂ φ₁ := by
  suffices ∀ ψ₁ ψ₂ : P.Signals, P.natPseudoDist ψ₁ ψ₂ ≤ P.natPseudoDist ψ₂ ψ₁ from
    le_antisymm (this φ₁ φ₂) (this φ₂ φ₁)
  intro ψ₁ ψ₂
  refine le_ciInf fun g ↦ ?_
  calc P.natPseudoDist ψ₁ ψ₂
    _ ≤ dist ψ₁ (P.act ψ₂ g⁻¹) := P.natPseudoDist_le_dist_act ψ₁ ψ₂ g⁻¹
    _ = dist (P.act ψ₁ g) (P.act (P.act ψ₂ g⁻¹) g) := (P.dist_act_act _ _ g).symm
    _ = dist ψ₂ (P.act ψ₁ g) := by rw [act_inv_mul_cancel, dist_comm]

/-- Triangle inequality for the natural pseudo-distance $d_G$. -/
theorem natPseudoDist_triangle (φ₁ φ₂ φ₃ : P.Signals) :
    P.natPseudoDist φ₁ φ₃ ≤ P.natPseudoDist φ₁ φ₂ + P.natPseudoDist φ₂ φ₃ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hg⟩ := (ciInf_lt_iff (P.bddBelow_range_dist_act φ₁ φ₂)).mp
    (lt_add_of_pos_right (P.natPseudoDist φ₁ φ₂) hε2)
  obtain ⟨h, hh⟩ := (ciInf_lt_iff (P.bddBelow_range_dist_act φ₂ φ₃)).mp
    (lt_add_of_pos_right (P.natPseudoDist φ₂ φ₃) hε2)
  calc P.natPseudoDist φ₁ φ₃
    _ ≤ dist φ₁ (P.act φ₃ (h * g)) := P.natPseudoDist_le_dist_act φ₁ φ₃ (h * g)
    _ = dist φ₁ (P.act (P.act φ₃ h) g) := by rw [act_mul]
    _ ≤ dist φ₁ (P.act φ₂ g) + dist (P.act φ₂ g) (P.act (P.act φ₃ h) g) := dist_triangle _ _ _
    _ = dist φ₁ (P.act φ₂ g) + dist φ₂ (P.act φ₃ h) := by rw [dist_act_act]
    _ < P.natPseudoDist φ₁ φ₂ + P.natPseudoDist φ₂ φ₃ + ε := by linarith

/-- The natural pseudo-distance $d_G(\varphi_1, \varphi_2)$ vanishes whenever $\varphi_1$ and
$\varphi_2$ lie in the same $G$-orbit. -/
theorem natPseudoDist_eq_zero_of_orbit {φ₁ φ₂ : P.Signals}
    (h : ∃ g : P.GroupSpace, P.act φ₂ g = φ₁) :
    P.natPseudoDist φ₁ φ₂ = 0 := by
  obtain ⟨g, rfl⟩ := h
  exact le_antisymm ((P.natPseudoDist_le_dist_act _ _ g).trans_eq (dist_self _))
    (P.natPseudoDist_nonneg _ _)

@[simp, grind =]
lemma natPseudoDist_act_right (φ₁ φ₂ : P.Signals) (g : P.GroupSpace) :
    P.natPseudoDist φ₁ (P.act φ₂ g) = P.natPseudoDist φ₁ φ₂ := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun h ↦ ?_
    simpa only [act_mul, act_mul_inv_cancel] using
      P.natPseudoDist_le_dist_act φ₁ (P.act φ₂ g) (g⁻¹ * h)
  · refine le_ciInf fun h ↦ ?_
    simpa only [act_mul] using P.natPseudoDist_le_dist_act φ₁ φ₂ (g * h)

@[simp, grind =]
lemma natPseudoDist_act_left (φ₁ φ₂ : P.Signals) (g : P.GroupSpace) :
    P.natPseudoDist (P.act φ₁ g) φ₂ = P.natPseudoDist φ₁ φ₂ := by
  rw [natPseudoDist_comm, natPseudoDist_act_right, natPseudoDist_comm]

end PairAPI

/-! ### 5. GEO and GENEO predicates and metric completion sequential distance -/

section OperatorPredicates

variable {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]

/-- A map $F : \Phi \to \Psi$ is a group equivariant operator (GEO) with respect to a group
homomorphism $T : G \to H$ if $F(\varphi \circ g) = F(\varphi) \circ T(g)$ for all
$\varphi \in \Phi$ and $g \in G$. -/
def IsGEO (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.GroupSpace →* Q.GroupSpace)
    (F : P.Signals → Q.Signals) : Prop :=
  ∀ (φ : P.Signals) (g : P.GroupSpace), F (P.act φ g) = Q.act (F φ) (T g)

lemma isGEO_def (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.GroupSpace →* Q.GroupSpace)
    (F : P.Signals → Q.Signals) :
    IsGEO P Q T F = (∀ (φ : P.Signals) (g : P.GroupSpace), F (P.act φ g) = Q.act (F φ) (T g)) :=
  rfl

@[simp, grind =]
lemma isGEO_iff {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}
    {F : P.Signals → Q.Signals} :
    IsGEO P Q T F ↔ ∀ (φ : P.Signals) (g : P.GroupSpace), F (P.act φ g) = Q.act (F φ) (T g) :=
  Iff.rfl

/-- A map $F : \Phi \to \Psi$ is a group equivariant non-expansive operator (GENEO) with respect to
$T : G \to H$ if it is $T$-equivariant and $1$-Lipschitz. -/
def IsGENEO (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.GroupSpace →* Q.GroupSpace)
    (F : P.Signals → Q.Signals) : Prop :=
  IsGEO P Q T F ∧ LipschitzWith 1 F

lemma isGENEO_def (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.GroupSpace →* Q.GroupSpace)
    (F : P.Signals → Q.Signals) :
    IsGENEO P Q T F = (IsGEO P Q T F ∧ LipschitzWith 1 F) := rfl

@[simp, grind =]
lemma isGENEO_iff {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}
    {F : P.Signals → Q.Signals} :
    IsGENEO P Q T F ↔ IsGEO P Q T F ∧ LipschitzWith 1 F := Iff.rfl

/-- Non-expansiveness (`LipschitzWith 1`) of $F : \Phi \to \Psi$ is equivalent to the uniform-norm
inequality $\|F(\varphi_1) - F(\varphi_2)\|_\infty \le \|\varphi_1 - \varphi_2\|_\infty$ for all
$\varphi_1, \varphi_2 \in \Phi$. -/
theorem lipschitzWith_one_signals_iff {P : PerceptionPair X} {Q : PerceptionPair Y}
    {F : P.Signals → Q.Signals} :
    LipschitzWith 1 F ↔ ∀ φ₁ φ₂ : P.Signals, ‖(F φ₁).1 - (F φ₂).1‖ ≤ ‖φ₁.1 - φ₂.1‖ := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp [Subtype.dist_eq, dist_eq_norm]

end OperatorPredicates

section CompletionDist

/-- Sequential characterization of the metric on the uniform completion $\hat{M}$ of a metric
space $M$: if $(x_n)$ converges to $a$ and $(y_n)$ converges to $b$ in $\hat{M}$, then
$d_M(x_n, y_n) \to d_{\hat{M}}(a, b)$. -/
theorem tendsto_dist_completion {M : Type*} [MetricSpace M]
    {a b : UniformSpace.Completion M} {x y : ℕ → M}
    (hx : Tendsto (fun n ↦ (x n : UniformSpace.Completion M)) atTop (𝓝 a))
    (hy : Tendsto (fun n ↦ (y n : UniformSpace.Completion M)) atTop (𝓝 b)) :
    Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (dist a b)) := by
  simpa only [UniformSpace.Completion.dist_eq] using hx.dist hy

end CompletionDist

end PerceptionPair

/-! ### 6. Bundled GENEOs and induced operator and observer distances -/

/-- A bundled group equivariant non-expansive operator $(F, T) : (\Phi, G) \to (\Psi, H)$ between
perception pairs `P` and `Q` with respect to a group homomorphism
`T : P.GroupSpace →* Q.GroupSpace`. -/
@[ext]
structure GENEO {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.GroupSpace →* Q.GroupSpace) where
  /-- The underlying map between admissible signal spaces. -/
  toFun : P.Signals → Q.Signals
  /-- Equivariance of `toFun` with respect to `T`. -/
  equivariant : PerceptionPair.IsGEO P Q T toFun
  /-- Non-expansiveness (`1`-Lipschitzness) of `toFun`. -/
  lipschitz : LipschitzWith 1 toFun

namespace GENEO

section Basic

variable {X : Type u} {Y : Type v} {Z : Type w} [Nonempty X] [Nonempty Y] [Nonempty Z]
  {P : PerceptionPair X} {Q : PerceptionPair Y} {R : PerceptionPair Z}
  {T : P.GroupSpace →* Q.GroupSpace} {S : Q.GroupSpace →* R.GroupSpace}

/-- Function coercion for bundled GENEOs. -/
instance instFunLike : FunLike (GENEO P Q T) P.Signals Q.Signals where
  coe F := F.toFun
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr

@[simp, grind =]
lemma mk_apply (f : P.Signals → Q.Signals) (heq : PerceptionPair.IsGEO P Q T f)
    (hlip : LipschitzWith 1 f) (φ : P.Signals) :
    (⟨f, heq, hlip⟩ : GENEO P Q T) φ = f φ := rfl

/-- Every bundled `F : GENEO P Q T` satisfies `PerceptionPair.IsGENEO P Q T F`. -/
lemma isGENEO (F : GENEO P Q T) : PerceptionPair.IsGENEO P Q T F :=
  ⟨F.equivariant, F.lipschitz⟩

@[simp, grind =]
lemma map_act (F : GENEO P Q T) (φ : P.Signals) (g : P.GroupSpace) :
    F (P.act φ g) = Q.act (F φ) (T g) :=
  F.equivariant φ g

/-- Non-expansiveness of a GENEO in `dist`. -/
lemma dist_map_le (F : GENEO P Q T) (φ₁ φ₂ : P.Signals) :
    dist (F φ₁) (F φ₂) ≤ dist φ₁ φ₂ := by
  have h := F.lipschitz.dist_le_mul φ₁ φ₂
  rwa [NNReal.coe_one, one_mul] at h

/-- Non-expansiveness of a GENEO in `edist`. -/
lemma edist_map_le (F : GENEO P Q T) (φ₁ φ₂ : P.Signals) :
    edist (F φ₁) (F φ₂) ≤ edist φ₁ φ₂ := by
  have h := F.lipschitz φ₁ φ₂
  rwa [ENNReal.coe_one, one_mul] at h

/-- Non-expansiveness of a GENEO in uniform norm. -/
lemma norm_sub_map_le (F : GENEO P Q T) (φ₁ φ₂ : P.Signals) :
    ‖(F φ₁).1 - (F φ₂).1‖ ≤ ‖φ₁.1 - φ₂.1‖ := by
  simpa only [Subtype.dist_eq, dist_eq_norm] using F.dist_map_le φ₁ φ₂

/-- The identity GENEO on a perception pair `P`. -/
def id (P : PerceptionPair X) : GENEO P P (MonoidHom.id P.GroupSpace) where
  toFun := _root_.id
  equivariant _ _ := rfl
  lipschitz := LipschitzWith.id

@[simp, grind =]
lemma id_apply (P : PerceptionPair X) (φ : P.Signals) : GENEO.id P φ = φ := rfl

/-- Composition of GENEOs $(G, S) \circ (F, T) = (G \circ F, S \circ T)$. -/
def comp (G : GENEO Q R S) (F : GENEO P Q T) : GENEO P R (S.comp T) where
  toFun := G ∘ F
  equivariant φ g := by simp
  lipschitz := by
    have h := G.lipschitz.comp F.lipschitz
    rwa [mul_one] at h

@[simp, grind =]
lemma comp_apply (G : GENEO Q R S) (F : GENEO P Q T) (φ : P.Signals) :
    G.comp F φ = G (F φ) := rfl

/-- Unconditional extended metric space structure $D_{\mathrm{GENEO}}(F_1, F_2) =
\sup_{\varphi \in \Phi} \mathrm{edist}(F_1(\varphi), F_2(\varphi))$ on `GENEO P Q T`, induced from
uniform convergence on `P.Signals →ᵤ Q.Signals`. -/
instance instEMetricSpaceGENEO : EMetricSpace (GENEO P Q T) :=
  EMetricSpace.induced (fun F : GENEO P Q T ↦ UniformFun.ofFun ⇑F)
    (UniformFun.ofFun.injective.comp DFunLike.coe_injective) inferInstance

/-- Explicit supremum formula for `edist` on `GENEO P Q T`. -/
lemma edist_eq_iSup (F₁ F₂ : GENEO P Q T) :
    edist F₁ F₂ = ⨆ φ : P.Signals, edist (F₁ φ) (F₂ φ) := rfl

/-- Pointwise evaluation is $1$-Lipschitz in extended distance on `GENEO P Q T`. -/
lemma edist_apply_le_edist (F₁ F₂ : GENEO P Q T) (φ : P.Signals) :
    edist (F₁ φ) (F₂ φ) ≤ edist F₁ F₂ :=
  le_iSup (fun ψ : P.Signals ↦ edist (F₁ ψ) (F₂ ψ)) φ

/-- When `P.Signals` is bounded, the pointwise distances `dist (F₁ φ) (F₂ φ)` of any two GENEOs are
bounded above on `P.Signals`. -/
lemma bddAbove_range_dist [BoundedSpace P.Signals] (F₁ F₂ : GENEO P Q T) :
    BddAbove (Set.range fun φ : P.Signals ↦ dist (F₁ φ) (F₂ φ)) := by
  cases isEmpty_or_nonempty P.Signals
  · exact ⟨0, by rintro _ ⟨φ, _⟩; exact isEmptyElim φ⟩
  · obtain ⟨φ₀⟩ := ‹Nonempty P.Signals›
    refine ⟨dist (F₁ φ₀) (F₂ φ₀) + 2 * Metric.diam (Set.univ : Set P.Signals), ?_⟩
    rintro _ ⟨φ, rfl⟩
    have hdiam : dist φ φ₀ ≤ Metric.diam (Set.univ : Set P.Signals) :=
      Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ φ) (Set.mem_univ φ₀)
    have h1 : dist (F₁ φ) (F₁ φ₀) ≤ Metric.diam (Set.univ : Set P.Signals) :=
      (F₁.dist_map_le φ φ₀).trans hdiam
    have h2 : dist (F₂ φ₀) (F₂ φ) ≤ Metric.diam (Set.univ : Set P.Signals) := by
      rw [dist_comm]
      exact (F₂.dist_map_le φ φ₀).trans hdiam
    have htri := dist_triangle4 (F₁ φ) (F₁ φ₀) (F₂ φ₀) (F₂ φ)
    linarith

/-- Metric space structure $D_{\mathrm{GENEO}}(F_1, F_2) =
\sup_{\varphi \in \Phi} D_\Psi(F_1(\varphi), F_2(\varphi))$ on `GENEO P Q T` when
`[BoundedSpace P.Signals]`, keeping `edist` and `UniformSpace` definitionally equal to
`instEMetricSpaceGENEO`. -/
instance instMetricSpaceGENEO [BoundedSpace P.Signals] : MetricSpace (GENEO P Q T) :=
  EMetricSpace.toMetricSpaceOfDist
    (fun F₁ F₂ ↦ ⨆ φ : P.Signals, dist (F₁ φ) (F₂ φ))
    (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ dist_nonneg)
    fun F₁ F₂ ↦ by
      cases isEmpty_or_nonempty P.Signals
      · simp [edist_eq_iSup]
      · refine ENNReal.eq_of_forall_le_nnreal_iff fun r ↦ ?_
        simp [edist_eq_iSup, ciSup_le_iff (bddAbove_range_dist F₁ F₂)]

/-- Explicit supremum formula for `dist` on `GENEO P Q T` under `[BoundedSpace P.Signals]`. -/
lemma dist_eq_ciSup [BoundedSpace P.Signals] (F₁ F₂ : GENEO P Q T) :
    dist F₁ F₂ = ⨆ φ : P.Signals, dist (F₁ φ) (F₂ φ) := rfl

/-- Pointwise evaluation is $1$-Lipschitz in `dist` on `GENEO P Q T` when
`[BoundedSpace P.Signals]`. -/
lemma dist_apply_le_dist [BoundedSpace P.Signals] (F₁ F₂ : GENEO P Q T) (φ : P.Signals) :
    dist (F₁ φ) (F₂ φ) ≤ dist F₁ F₂ :=
  le_ciSup (bddAbove_range_dist F₁ F₂) φ

/-! #### Operator natural pseudo-distance $D_{\mathrm{GENEO}, H}$ -/

/-- Extended operator natural pseudo-distance $D_{\mathrm{GENEO}, H}(F_1, F_2) =
\sup_{\varphi \in \Phi} \mathrm{ofReal}(d_H(F_1(\varphi), F_2(\varphi)))$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def natPseudoEDist (F₁ F₂ : GENEO P Q T) : ℝ≥0∞ :=
  ⨆ φ : P.Signals, ENNReal.ofReal (Q.natPseudoDist (F₁ φ) (F₂ φ))

lemma natPseudoEDist_def (F₁ F₂ : GENEO P Q T) :
    natPseudoEDist F₁ F₂ = ⨆ φ : P.Signals, ENNReal.ofReal (Q.natPseudoDist (F₁ φ) (F₂ φ)) := rfl

/-- Real-valued operator natural pseudo-distance $D_{\mathrm{GENEO}, H}(F_1, F_2)$ on
`GENEO P Q T`. -/
def natPseudoDist (F₁ F₂ : GENEO P Q T) : ℝ :=
  (natPseudoEDist F₁ F₂).toReal

lemma natPseudoDist_def (F₁ F₂ : GENEO P Q T) :
    natPseudoDist F₁ F₂ = (natPseudoEDist F₁ F₂).toReal := rfl

/-- Nonnegativity of `GENEO.natPseudoDist`. -/
lemma natPseudoDist_nonneg (F₁ F₂ : GENEO P Q T) : 0 ≤ natPseudoDist F₁ F₂ :=
  ENNReal.toReal_nonneg

@[simp, grind =]
lemma natPseudoEDist_self (F : GENEO P Q T) : natPseudoEDist F F = 0 := by
  simp [natPseudoEDist]

/-- Symmetry of `GENEO.natPseudoEDist`. -/
lemma natPseudoEDist_comm (F₁ F₂ : GENEO P Q T) :
    natPseudoEDist F₁ F₂ = natPseudoEDist F₂ F₁ := by
  simp_rw [natPseudoEDist, Q.natPseudoDist_comm]

/-- Triangle inequality for `GENEO.natPseudoEDist`. -/
lemma natPseudoEDist_triangle (F₁ F₂ F₃ : GENEO P Q T) :
    natPseudoEDist F₁ F₃ ≤ natPseudoEDist F₁ F₂ + natPseudoEDist F₂ F₃ := by
  refine iSup_le fun φ ↦ ?_
  calc ENNReal.ofReal (Q.natPseudoDist (F₁ φ) (F₃ φ))
    _ ≤ ENNReal.ofReal (Q.natPseudoDist (F₁ φ) (F₂ φ) + Q.natPseudoDist (F₂ φ) (F₃ φ)) :=
        ENNReal.ofReal_le_ofReal (Q.natPseudoDist_triangle _ _ _)
    _ = ENNReal.ofReal (Q.natPseudoDist (F₁ φ) (F₂ φ)) +
          ENNReal.ofReal (Q.natPseudoDist (F₂ φ) (F₃ φ)) :=
        ENNReal.ofReal_add (Q.natPseudoDist_nonneg _ _) (Q.natPseudoDist_nonneg _ _)
    _ ≤ natPseudoEDist F₁ F₂ + natPseudoEDist F₂ F₃ :=
        add_le_add
          (le_iSup (fun ψ ↦ ENNReal.ofReal (Q.natPseudoDist (F₁ ψ) (F₂ ψ))) φ)
          (le_iSup (fun ψ ↦ ENNReal.ofReal (Q.natPseudoDist (F₂ ψ) (F₃ ψ))) φ)

/-- `GENEO.natPseudoEDist` is bounded above by the uniform operator distance `edist`. -/
lemma natPseudoEDist_le_edist (F₁ F₂ : GENEO P Q T) :
    natPseudoEDist F₁ F₂ ≤ edist F₁ F₂ :=
  iSup_mono fun φ ↦ by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (Q.natPseudoDist_le_dist (F₁ φ) (F₂ φ))

/-- Under `[BoundedSpace P.Signals]`, `GENEO.natPseudoEDist` is everywhere finite. -/
lemma natPseudoEDist_ne_top [BoundedSpace P.Signals] (F₁ F₂ : GENEO P Q T) :
    natPseudoEDist F₁ F₂ ≠ ⊤ :=
  ne_top_of_le_ne_top (edist_ne_top F₁ F₂) (natPseudoEDist_le_edist F₁ F₂)

@[simp, grind =]
lemma natPseudoDist_self (F : GENEO P Q T) : natPseudoDist F F = 0 := by
  simp [natPseudoDist]

/-- Symmetry of `GENEO.natPseudoDist`. -/
lemma natPseudoDist_comm (F₁ F₂ : GENEO P Q T) :
    natPseudoDist F₁ F₂ = natPseudoDist F₂ F₁ := by
  rw [natPseudoDist, natPseudoEDist_comm, ← natPseudoDist]

/-- Triangle inequality for `GENEO.natPseudoDist` under `[BoundedSpace P.Signals]`. -/
theorem natPseudoDist_triangle [BoundedSpace P.Signals] (F₁ F₂ F₃ : GENEO P Q T) :
    natPseudoDist F₁ F₃ ≤ natPseudoDist F₁ F₂ + natPseudoDist F₂ F₃ := by
  rw [natPseudoDist, natPseudoDist, natPseudoDist,
    ← ENNReal.toReal_add (natPseudoEDist_ne_top F₁ F₂) (natPseudoEDist_ne_top F₂ F₃)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨natPseudoEDist_ne_top F₁ F₂, natPseudoEDist_ne_top F₂ F₃⟩)
    (natPseudoEDist_triangle F₁ F₂ F₃)

/-- `GENEO.natPseudoDist` is bounded above by `dist` under `[BoundedSpace P.Signals]`. -/
lemma natPseudoDist_le_dist [BoundedSpace P.Signals] (F₁ F₂ : GENEO P Q T) :
    natPseudoDist F₁ F₂ ≤ dist F₁ F₂ := by
  rw [natPseudoDist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top F₁ F₂) (natPseudoEDist_le_edist F₁ F₂)

/-- On a nonempty bounded signal space `P.Signals`, `GENEO.natPseudoDist` equals
$\sup_{\varphi \in \Phi} d_H(F_1(\varphi), F_2(\varphi))$. -/
theorem natPseudoDist_eq_ciSup [BoundedSpace P.Signals] [Nonempty P.Signals]
    (F₁ F₂ : GENEO P Q T) :
    natPseudoDist F₁ F₂ = ⨆ φ : P.Signals, Q.natPseudoDist (F₁ φ) (F₂ φ) := by
  have hbdd : BddAbove (Set.range fun φ : P.Signals ↦ Q.natPseudoDist (F₁ φ) (F₂ φ)) :=
    ⟨dist F₁ F₂, by
      rintro _ ⟨φ, rfl⟩
      exact (Q.natPseudoDist_le_dist _ _).trans (dist_apply_le_dist F₁ F₂ φ)⟩
  have h_eq : natPseudoEDist F₁ F₂ =
      ENNReal.ofReal (⨆ φ : P.Signals, Q.natPseudoDist (F₁ φ) (F₂ φ)) := by
    refine (ENNReal.eq_of_forall_le_nnreal_iff fun r ↦ ?_).symm
    rw [ENNReal.ofReal_le_coe, ciSup_le_iff hbdd, natPseudoEDist, iSup_le_iff]
    exact forall_congr' fun _ ↦ ENNReal.ofReal_le_coe.symm
  obtain ⟨φ₀⟩ := ‹Nonempty P.Signals›
  have hnonneg : 0 ≤ ⨆ φ : P.Signals, Q.natPseudoDist (F₁ φ) (F₂ φ) :=
    (Q.natPseudoDist_nonneg _ _).trans (le_ciSup hbdd φ₀)
  rw [natPseudoDist, h_eq, ENNReal.toReal_ofReal hnonneg]

/-! #### Observer-induced signal pseudo-distance $D_{\mathcal{F}, \Phi}$ -/

/-- Observer-induced pseudometric $D_{\mathcal{F}, \Phi}(\varphi_1, \varphi_2) =
\sup_{F \in \mathcal{F}} D_\Psi(F(\varphi_1), F(\varphi_2))$ on `P.Signals` associated with a set
$\mathcal{F} \subseteq \mathcal{F}_T^{\mathrm{all}}$ of GENEOs. -/
def observerPseudoDist (𝓕 : Set (GENEO P Q T)) (φ₁ φ₂ : P.Signals) : ℝ :=
  (⨆ F ∈ 𝓕, edist (F φ₁) (F φ₂)).toReal

lemma observerPseudoDist_def (𝓕 : Set (GENEO P Q T)) (φ₁ φ₂ : P.Signals) :
    observerPseudoDist 𝓕 φ₁ φ₂ = (⨆ F ∈ 𝓕, edist (F φ₁) (F φ₂)).toReal := rfl

/-- Unconditional upper bound $\sup_{F \in \mathcal{F}} \mathrm{edist}(F(\varphi_1), F(\varphi_2))
\le \mathrm{edist}(\varphi_1, \varphi_2)$ from $1$-Lipschitzness of GENEOs. -/
theorem iSup_edist_apply_le_edist (𝓕 : Set (GENEO P Q T)) (φ₁ φ₂ : P.Signals) :
    (⨆ F ∈ 𝓕, edist (F φ₁) (F φ₂)) ≤ edist φ₁ φ₂ :=
  iSup₂_le fun F _ ↦ F.edist_map_le φ₁ φ₂

/-- Unconditional finiteness $\sup_{F \in \mathcal{F}} \mathrm{edist}(F(\varphi_1), F(\varphi_2))
< \top$. -/
theorem iSup_edist_apply_lt_top (𝓕 : Set (GENEO P Q T)) (φ₁ φ₂ : P.Signals) :
    (⨆ F ∈ 𝓕, edist (F φ₁) (F φ₂)) < ⊤ :=
  (iSup_edist_apply_le_edist 𝓕 φ₁ φ₂).trans_lt (edist_lt_top φ₁ φ₂)

/-- Nonnegativity of `GENEO.observerPseudoDist`. -/
lemma observerPseudoDist_nonneg (𝓕 : Set (GENEO P Q T)) (φ₁ φ₂ : P.Signals) :
    0 ≤ observerPseudoDist 𝓕 φ₁ φ₂ :=
  ENNReal.toReal_nonneg

/-- `GENEO.observerPseudoDist` is bounded above by the signal distance $D_\Phi(\varphi_1,
\varphi_2)$. -/
theorem observerPseudoDist_le_dist (𝓕 : Set (GENEO P Q T)) (φ₁ φ₂ : P.Signals) :
    observerPseudoDist 𝓕 φ₁ φ₂ ≤ dist φ₁ φ₂ := by
  rw [observerPseudoDist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top φ₁ φ₂) (iSup_edist_apply_le_edist 𝓕 φ₁ φ₂)

@[simp, grind =]
lemma observerPseudoDist_self (𝓕 : Set (GENEO P Q T)) (φ : P.Signals) :
    observerPseudoDist 𝓕 φ φ = 0 := by
  simp [observerPseudoDist]

/-- Symmetry of `GENEO.observerPseudoDist`. -/
theorem observerPseudoDist_comm (𝓕 : Set (GENEO P Q T)) (φ₁ φ₂ : P.Signals) :
    observerPseudoDist 𝓕 φ₁ φ₂ = observerPseudoDist 𝓕 φ₂ φ₁ := by
  simp_rw [observerPseudoDist, edist_comm]

/-- Triangle inequality for `GENEO.observerPseudoDist`. -/
theorem observerPseudoDist_triangle (𝓕 : Set (GENEO P Q T)) (φ₁ φ₂ φ₃ : P.Signals) :
    observerPseudoDist 𝓕 φ₁ φ₃ ≤
      observerPseudoDist 𝓕 φ₁ φ₂ + observerPseudoDist 𝓕 φ₂ φ₃ := by
  have h12 : (⨆ F ∈ 𝓕, edist (F φ₁) (F φ₂)) ≠ ⊤ := (iSup_edist_apply_lt_top 𝓕 φ₁ φ₂).ne
  have h23 : (⨆ F ∈ 𝓕, edist (F φ₂) (F φ₃)) ≠ ⊤ := (iSup_edist_apply_lt_top 𝓕 φ₂ φ₃).ne
  rw [observerPseudoDist, observerPseudoDist, observerPseudoDist, ← ENNReal.toReal_add h12 h23]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12, h23⟩) (iSup₂_le fun F hF ↦ ?_)
  refine (edist_triangle (F φ₁) (F φ₂) (F φ₃)).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun G (_ : G ∈ 𝓕) ↦ edist (G φ₁) (G φ₂)) F hF
  · exact le_iSup₂ (f := fun G (_ : G ∈ 𝓕) ↦ edist (G φ₂) (G φ₃)) F hF

/-- Every operator $F \in \mathcal{F}$ satisfies $D_\Psi(F(\varphi_1), F(\varphi_2)) \le
D_{\mathcal{F}, \Phi}(\varphi_1, \varphi_2)$. -/
lemma dist_apply_le_observerPseudoDist {𝓕 : Set (GENEO P Q T)} {F : GENEO P Q T} (hF : F ∈ 𝓕)
    (φ₁ φ₂ : P.Signals) :
    dist (F φ₁) (F φ₂) ≤ observerPseudoDist 𝓕 φ₁ φ₂ := by
  rw [dist_edist, observerPseudoDist]
  exact ENNReal.toReal_mono (iSup_edist_apply_lt_top 𝓕 φ₁ φ₂).ne
    (le_iSup₂ (f := fun G (_ : G ∈ 𝓕) ↦ edist (G φ₁) (G φ₂)) F hF)

/-- For a nonempty family $\mathcal{F}$ of GENEOs, `observerPseudoDist` equals
$\sup_{F \in \mathcal{F}} D_\Psi(F(\varphi_1), F(\varphi_2))$. -/
theorem observerPseudoDist_eq_ciSup {𝓕 : Set (GENEO P Q T)} (hne : 𝓕.Nonempty)
    (φ₁ φ₂ : P.Signals) :
    observerPseudoDist 𝓕 φ₁ φ₂ = ⨆ F : 𝓕, dist (F.1 φ₁) (F.1 φ₂) := by
  have : Nonempty 𝓕 := hne.to_subtype
  have hbdd : BddAbove (Set.range fun F : 𝓕 ↦ dist (F.1 φ₁) (F.1 φ₂)) :=
    ⟨dist φ₁ φ₂, by rintro _ ⟨F, rfl⟩; exact F.1.dist_map_le φ₁ φ₂⟩
  refine le_antisymm ?_ (ciSup_le fun F ↦ dist_apply_le_observerPseudoDist F.2 φ₁ φ₂)
  obtain ⟨F₀⟩ := ‹Nonempty 𝓕›
  have hnonneg : 0 ≤ ⨆ F : 𝓕, dist (F.1 φ₁) (F.1 φ₂) :=
    dist_nonneg.trans (le_ciSup hbdd F₀)
  refine ENNReal.toReal_le_of_le_ofReal hnonneg (iSup₂_le fun F hF ↦ ?_)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨F, hF⟩)

end Basic

end GENEO

/-! ### 7. Concrete non-vacuity witness on $[0, 1]$ -/

namespace PerceptionPair

section Witness

/-- Nonemptiness of the unit interval $[0, 1] \subset \mathbb{R}$. -/
scoped instance instNonemptyUnitIntervalIcc : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, by simp⟩⟩

/-- Coordinate signal $x \mapsto x$ in $\ell^\infty([0, 1], \mathbb{R})$. -/
def unitIntervalIdSignal : ℓ^∞(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ x.1, memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]
    exact x.2.2⟩⟩

/-- Reflected coordinate signal $x \mapsto 1 - x$ in $\ell^\infty([0, 1], \mathbb{R})$. -/
def unitIntervalReflSignal : ℓ^∞(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ 1 - x.1, memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr x.2.2)]
    exact sub_le_self 1 x.2.1⟩⟩

/-- Order-reversing involution $x \mapsto 1 - x$ as a permutation of $[0, 1]$. -/
def unitIntervalFlipPerm : Equiv.Perm (Set.Icc (0 : ℝ) 1) where
  toFun x := ⟨1 - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self 1 x.2.1⟩⟩
  invFun x := ⟨1 - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self 1 x.2.1⟩⟩
  left_inv x := Subtype.ext (by ring)
  right_inv x := Subtype.ext (by ring)

/-- Signal set $\Phi_0 = \{\mathrm{id}, 1 - \mathrm{id}\}$ on $[0, 1]$. -/
def unitIntervalSignals : Set ℓ^∞(Set.Icc (0 : ℝ) 1, ℝ) :=
  {unitIntervalIdSignal, unitIntervalReflSignal}

/-- Verification that `unitIntervalSignals` endows $[0, 1]$ with a genuine metric structure. -/
instance instIsSignalMetricUnitIntervalSignals : IsSignalMetric unitIntervalSignals := by
  have hb : Bornology.IsBounded unitIntervalSignals :=
    ((Set.finite_singleton unitIntervalReflSignal).insert unitIntervalIdSignal).isBounded
  rw [isSignalMetric_of_isBounded_iff hb]
  intro x₁ x₂ h
  exact Subtype.ext (h unitIntervalIdSignal (Set.mem_insert _ _))

/-- Verification that `unitIntervalFlipPerm` is an invertible $\Phi_0$-operation. -/
theorem unitIntervalFlipPerm_mem_signalAut :
    unitIntervalFlipPerm ∈ signalAut unitIntervalSignals := by
  have hop : IsSignalOperation unitIntervalSignals unitIntervalFlipPerm := by
    rintro φ (rfl | rfl)
    · right
      ext x
      rfl
    · left
      ext x
      change 1 - (1 - x.1) = x.1
      ring
  exact ⟨hop, hop⟩

/-- Concrete non-trivial perception pair on $[0, 1]$ with signals $\{\mathrm{id}, 1 - \mathrm{id}\}$
and reflection group $\langle x \mapsto 1 - x \rangle$. -/
def unitIntervalPair : PerceptionPair (Set.Icc (0 : ℝ) 1) where
  signals := unitIntervalSignals
  group := Subgroup.closure {unitIntervalFlipPerm}
  group_le_aut := (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
    unitIntervalFlipPerm_mem_signalAut)

/-- Reflection element inside `unitIntervalPair.GroupSpace`. -/
def unitIntervalFlipGroupElt : unitIntervalPair.GroupSpace :=
  ⟨(toPerm unitIntervalSignals).symm unitIntervalFlipPerm,
    Subgroup.subset_closure (Set.mem_singleton _)⟩

/-- Non-identity GENEO on `unitIntervalPair` interchanging $x \mapsto x$ and $x \mapsto 1 - x$. -/
def unitIntervalFlipGENEO :
    GENEO unitIntervalPair unitIntervalPair (MonoidHom.id unitIntervalPair.GroupSpace) where
  toFun φ := unitIntervalPair.act φ unitIntervalFlipGroupElt
  equivariant φ g := by
    dsimp only
    rw [MonoidHom.id_apply, ← act_mul, ← act_mul]
    have hcomm : g * unitIntervalFlipGroupElt = unitIntervalFlipGroupElt * g := by
      have hg : toPerm unitIntervalSignals g.1 ∈ Subgroup.closure {unitIntervalFlipPerm} := g.2
      apply Subtype.ext
      apply (toPerm unitIntervalSignals).injective
      change toPerm unitIntervalSignals g.1 * unitIntervalFlipPerm =
        unitIntervalFlipPerm * toPerm unitIntervalSignals g.1
      refine Subgroup.closure_induction (p := fun h _ ↦ h * unitIntervalFlipPerm =
          unitIntervalFlipPerm * h) ?_ (by simp) (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hg
      · rintro _ rfl
        rfl
      · rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      · calc a⁻¹ * unitIntervalFlipPerm
          _ = a⁻¹ * (unitIntervalFlipPerm * a) * a⁻¹ := by simp [mul_assoc]
          _ = a⁻¹ * (a * unitIntervalFlipPerm) * a⁻¹ := by rw [← ha]
          _ = unitIntervalFlipPerm * a⁻¹ := by simp
    rw [hcomm]
  lipschitz := (Isometry.of_dist_eq fun φ₁ φ₂ ↦ dist_act_act _ φ₁ φ₂ _).lipschitzWith

/-- Non-degeneracy witness: `unitIntervalFlipGENEO` is distinct from the identity GENEO on
`unitIntervalPair`. -/
theorem unitIntervalFlipGENEO_ne_id :
    unitIntervalFlipGENEO ≠ GENEO.id unitIntervalPair := by
  intro h
  have hval : ((unitIntervalFlipGENEO ⟨unitIntervalIdSignal, Set.mem_insert _ _⟩).1
      ⟨0, by simp⟩ : ℝ) =
      ((GENEO.id unitIntervalPair ⟨unitIntervalIdSignal, Set.mem_insert _ _⟩).1
        ⟨0, by simp⟩ : ℝ) := by rw [h]
  change (1 : ℝ) - 0 = 0 at hval
  norm_num at hval

end Witness

end PerceptionPair

end

end Papers.arxiv_2210_04043
