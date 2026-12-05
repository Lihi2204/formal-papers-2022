module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.UnderdampedLangevin
public import PaperLib.Probability.Diffusion.UnderdampedLangevinEuler

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Framework, Function Spaces, and Regularized Euler Kernels for `arXiv:2206.07202`

Formalizes the foundational notations, function spaces, continuous-time and discretized underdamped
Langevin dynamics, and Lyapunov/closeness-ball primitives from Sections 2.1, 2.2, and 3.1 of
Ruzayqat, Chada, and Jasra, *Unbiased Estimation Using Underdamped Langevin Dynamics*
(`arXiv:2206.07202`, `ub_under_damped_06_10.tex`).

## Main declarations

* `Papers.arxiv_2206_07202.IsBoundedMeasurable`, `Papers.arxiv_2206_07202.supNorm`:
  bounded measurable observables $\mathcal{B}_b(\mathsf{X})$ and supremum norm $\|\varphi\|$.
* `Papers.arxiv_2206_07202.IsMetricOn`, `Papers.arxiv_2206_07202.IsLipschitzWRT`,
  `Papers.arxiv_2206_07202.IsLipschitz`, `Papers.arxiv_2206_07202.lipSeminorm`,
  `Papers.arxiv_2206_07202.IsBoundedLipschitz`, `Papers.arxiv_2206_07202.blNorm`:
  metrics $\tilde{\mathsf{d}}$, Lipschitz observables
  $\mathrm{Lip}_{\tilde{\mathsf{d}}}(\mathsf{X})$, Lipschitz constant $\|\varphi\|_{\mathrm{Lip}}$,
  and combined norm $\|\varphi\| \vee \|\varphi\|_{\mathrm{Lip}}$.
* `Papers.arxiv_2206_07202.measureEval`, `Papers.arxiv_2206_07202.tensorFun`,
  `Papers.arxiv_2206_07202.kernelEval`, `Papers.arxiv_2206_07202.measureKernelComp`:
  integral pairing $\mu(\varphi)$, tensor product $\varphi \otimes \psi$, kernel action
  $K(\varphi)(x)$, and measure-kernel composition $\mu K$.
* `Papers.arxiv_2206_07202.PhaseSpace`, `Papers.arxiv_2206_07202.IsRegNoiseSeq`,
  `Papers.arxiv_2206_07202.IsPosRegNoiseSeq`, `Papers.arxiv_2206_07202.uldRegStepKernel`,
  `Papers.arxiv_2206_07202.uldRegUnitKernel`,
  `Papers.arxiv_2206_07202.measureEval_tensorFun_one_underdampedGibbsMeasure`:
  phase space, position-regularization noise schedule $\{\sigma_l\}_{l \in \mathbb{N}}$,
  discretized transition kernels $P_l$ and $K_l$, and kinetic Boltzmann–Gibbs marginal identity.
* `Papers.arxiv_2206_07202.fourTupleBall`, `Papers.arxiv_2206_07202.IsLyapunovFun`,
  `Papers.arxiv_2206_07202.MemLyapunovWeighted`, `Papers.arxiv_2206_07202.lyapunovNorm`,
  `Papers.arxiv_2206_07202.tensorLyapunov`:
  four-chain closeness ball $\mathsf{B}(C, \delta, \tilde{\mathsf{d}})$, Lyapunov functions
  $\mathscr{V} \ge 1$, weighted space $\mathcal{L}_{\mathscr{V}}$, norm $\|\cdot\|_{\mathscr{V}}$,
  and tensor Lyapunov function $\mathscr{V} \otimes \mathscr{V}$.

## Source correspondence

* `ub_under_damped_06_10.tex:232-267` (Section 2.1 Notations): `IsBoundedMeasurable`, `supNorm`,
  `IsMetricOn`, `IsLipschitzWRT`, `IsLipschitz`, `lipSeminorm`, `IsBoundedLipschitz`, `blNorm`,
  `measureEval`, `tensorFun`, `kernelEval`, `measureKernelComp`.
* `ub_under_damped_06_10.tex:269-298` (Section 2.2 Framework): `PhaseSpace`,
  `measureEval_tensorFun_one_underdampedGibbsMeasure`, `IsRegNoiseSeq`, `IsPosRegNoiseSeq`,
  `uldUnregUnitKernel`, `uldRegStepKernel`, `uldRegUnitKernel`.
* `ub_under_damped_06_10.tex:522-532, 593` (Section 3.1 Lyapunov & four-tuple closeness notation):
  `fourTupleIndex`, `fourTupleBall`, `IsLyapunovFun`, `MemLyapunovWeighted`, `lyapunovNorm`,
  `tensorLyapunov`.

## Formalization notes

None in these sections (the typographical `\|f\|_{\mathscr{V}} = |f(u)|/\mathscr{V}(u)` at line 531
is formalized as the supremum `⨆ u, |f u| / V u` matching line 530's definition of
`ℒ_V := {f : sup_u |f(u)|/V(u) < +∞}`).
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Bounded Measurable and Metric-Lipschitz Function Spaces (Section 2.1) -/

section FunctionSpaces

variable {X : Type*}

/-- Predicate for bounded Borel-measurable functions $\varphi \in \mathcal{B}_b(\mathsf{X})$. -/
def IsBoundedMeasurable [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∃ M : ℝ, ∀ x : X, |φ x| ≤ M

lemma isBoundedMeasurable_def [MeasurableSpace X] (φ : X → ℝ) :
    IsBoundedMeasurable φ = (Measurable φ ∧ ∃ M : ℝ, ∀ x : X, |φ x| ≤ M) := by rfl

@[simp]
lemma isBoundedMeasurable_iff [MeasurableSpace X] {φ : X → ℝ} :
    IsBoundedMeasurable φ ↔ Measurable φ ∧ ∃ M : ℝ, ∀ x : X, |φ x| ≤ M := by rfl

/-- Supremum norm $\|\varphi\| = \sup_{x \in \mathsf{X}} |\varphi(x)|$ on
$\mathcal{B}_b(\mathsf{X})$. -/
noncomputable def supNorm (φ : X → ℝ) : ℝ :=
  ⨆ x : X, |φ x|

lemma supNorm_def (φ : X → ℝ) : supNorm φ = ⨆ x : X, |φ x| := by rfl

lemma IsBoundedMeasurable.measurable [MeasurableSpace X] {φ : X → ℝ}
    (h : IsBoundedMeasurable φ) : Measurable φ := h.1

lemma IsBoundedMeasurable.bddAbove_range_abs [MeasurableSpace X] {φ : X → ℝ}
    (h : IsBoundedMeasurable φ) : BddAbove (range fun x : X ↦ |φ x|) := by
  rcases h.2 with ⟨M, hM⟩
  exact ⟨M, forall_mem_range.mpr hM⟩

/-- Pointwise bound $|\varphi(x)| \le \|\varphi\|$ for bounded functions. -/
theorem abs_le_supNorm_of_bdd {φ : X → ℝ} (hbdd : ∃ M : ℝ, ∀ x : X, |φ x| ≤ M) (x : X) :
    |φ x| ≤ supNorm φ := by
  rcases hbdd with ⟨M, hM⟩
  rw [supNorm_def]
  exact le_ciSup (f := fun w : X ↦ |φ w|) ⟨M, forall_mem_range.mpr hM⟩ x

theorem IsBoundedMeasurable.abs_le_supNorm [MeasurableSpace X] {φ : X → ℝ}
    (h : IsBoundedMeasurable φ) (x : X) : |φ x| ≤ supNorm φ :=
  abs_le_supNorm_of_bdd h.2 x

theorem supNorm_nonneg (φ : X → ℝ) : 0 ≤ supNorm φ := by
  rw [supNorm_def]
  exact Real.iSup_nonneg fun x ↦ abs_nonneg (φ x)

theorem supNorm_le_of_forall_le {φ : X → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : X, |φ x| ≤ M) : supNorm φ ≤ M := by
  rw [supNorm_def]
  by_cases hne : Nonempty X
  · exact ciSup_le hM
  · rw [not_nonempty_iff] at hne
    simp [hM0]

lemma isBoundedMeasurable_const [MeasurableSpace X] (c : ℝ) :
    IsBoundedMeasurable (fun _ : X ↦ c) :=
  ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩

lemma IsBoundedMeasurable.neg [MeasurableSpace X] {φ : X → ℝ} (h : IsBoundedMeasurable φ) :
    IsBoundedMeasurable (-φ) := by
  rcases h with ⟨hm, M, hM⟩
  exact ⟨hm.neg, M, fun x ↦ by simpa using hM x⟩

lemma IsBoundedMeasurable.add [MeasurableSpace X] {φ ψ : X → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) :
    IsBoundedMeasurable (φ + ψ) := by
  rcases hφ with ⟨hm₁, M₁, hM₁⟩
  rcases hψ with ⟨hm₂, M₂, hM₂⟩
  refine ⟨hm₁.add hm₂, M₁ + M₂, fun x ↦ ?_⟩
  exact (abs_add_le (φ x) (ψ x)).trans (add_le_add (hM₁ x) (hM₂ x))

lemma IsBoundedMeasurable.sub [MeasurableSpace X] {φ ψ : X → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) :
    IsBoundedMeasurable (φ - ψ) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

lemma IsBoundedMeasurable.const_mul [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsBoundedMeasurable φ) (c : ℝ) :
    IsBoundedMeasurable (fun x ↦ c * φ x) := by
  rcases hφ with ⟨hm, M, hM⟩
  refine ⟨hm.const_mul c, |c| * max M 0, fun x ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (abs_nonneg c)

/-- Every $\varphi \in \mathcal{B}_b(\mathsf{X})$ is integrable against any finite measure. -/
theorem IsBoundedMeasurable.integrable [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsBoundedMeasurable φ) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable φ μ := by
  refine Integrable.of_bound hφ.measurable.aestronglyMeasurable (supNorm φ) ?_
  exact Filter.Eventually.of_forall fun x ↦ hφ.abs_le_supNorm x

/-- Genuine metric axioms for an explicit distance $\tilde{\mathsf{d}} : X \to X \to \mathbb{R}$. -/
structure IsMetricOn (d : X → X → ℝ) : Prop where
  /-- Zero self-distance $\tilde{\mathsf{d}}(x, x) = 0$. -/
  self_eq_zero : ∀ x : X, d x x = 0
  /-- Symmetry $\tilde{\mathsf{d}}(x, y) = \tilde{\mathsf{d}}(y, x)$. -/
  symm : ∀ x y : X, d x y = d y x
  /-- Triangle inequality $\tilde{\mathsf{d}}(x, z) \le \tilde{\mathsf{d}}(x, y) +
  \tilde{\mathsf{d}}(y, z)$. -/
  triangle : ∀ x y z : X, d x z ≤ d x y + d y z
  /-- Identity of indiscernibles $\tilde{\mathsf{d}}(x, y) = 0 \implies x = y$. -/
  eq_of_eq_zero : ∀ x y : X, d x y = 0 → x = y

/-- Every metric $\tilde{\mathsf{d}}$ is automatically nonnegative everywhere. -/
theorem IsMetricOn.nonneg {d : X → X → ℝ} (hd : IsMetricOn d) (x y : X) : 0 ≤ d x y := by
  have h0 : 0 ≤ d x y + d y x := by
    rw [← hd.self_eq_zero x]
    exact hd.triangle x y x
  rw [hd.symm y x] at h0
  linarith

/-- The canonical distance `dist` of any `MetricSpace` satisfies `IsMetricOn`. -/
theorem isMetricOn_dist [MetricSpace X] : IsMetricOn (dist : X → X → ℝ) where
  self_eq_zero := dist_self
  symm := dist_comm
  triangle := dist_triangle
  eq_of_eq_zero := fun _ _ ↦ eq_of_dist_eq_zero

/-- Explicit $L$-Lipschitz condition $|\varphi(x) - \varphi(w)| \le L\,\tilde{\mathsf{d}}(x, w)$
with $L \ge 0$. -/
def IsLipschitzWRT (d : X → X → ℝ) (L : ℝ) (φ : X → ℝ) : Prop :=
  0 ≤ L ∧ ∀ x w : X, |φ x - φ w| ≤ L * d x w

lemma isLipschitzWRT_def (d : X → X → ℝ) (L : ℝ) (φ : X → ℝ) :
    IsLipschitzWRT d L φ = (0 ≤ L ∧ ∀ x w : X, |φ x - φ w| ≤ L * d x w) := by rfl

@[simp]
lemma isLipschitzWRT_iff {d : X → X → ℝ} {L : ℝ} {φ : X → ℝ} :
    IsLipschitzWRT d L φ ↔ 0 ≤ L ∧ ∀ x w : X, |φ x - φ w| ≤ L * d x w := by rfl

/-- Membership in $\mathrm{Lip}_{\tilde{\mathsf{d}}}(\mathsf{X})$ (finite Lipschitz constant). -/
def IsLipschitz (d : X → X → ℝ) (φ : X → ℝ) : Prop :=
  ∃ L : ℝ, IsLipschitzWRT d L φ

lemma isLipschitz_def (d : X → X → ℝ) (φ : X → ℝ) :
    IsLipschitz d φ = ∃ L : ℝ, IsLipschitzWRT d L φ := by rfl

@[simp]
lemma isLipschitz_iff {d : X → X → ℝ} {φ : X → ℝ} :
    IsLipschitz d φ ↔ ∃ L : ℝ, IsLipschitzWRT d L φ := by rfl

/-- Least Lipschitz constant
$\|\varphi\|_{\mathrm{Lip}} = \inf\{L \ge 0 : \mathrm{IsLipschitzWRT}\;d\;L\;\varphi\}$. -/
noncomputable def lipSeminorm (d : X → X → ℝ) (φ : X → ℝ) : ℝ :=
  sInf {L : ℝ | IsLipschitzWRT d L φ}

lemma lipSeminorm_def (d : X → X → ℝ) (φ : X → ℝ) :
    lipSeminorm d φ = sInf {L : ℝ | IsLipschitzWRT d L φ} := by rfl

theorem lipSeminorm_nonneg (d : X → X → ℝ) (φ : X → ℝ) : 0 ≤ lipSeminorm d φ := by
  rw [lipSeminorm_def]
  exact Real.sInf_nonneg fun L hL ↦ hL.1

theorem lipSeminorm_le_of_isLipschitzWRT {d : X → X → ℝ} {L : ℝ} {φ : X → ℝ}
    (hL : IsLipschitzWRT d L φ) : lipSeminorm d φ ≤ L := by
  rw [lipSeminorm_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ hL

/-- Fundamental Lipschitz bound
$|\varphi(x) - \varphi(w)| \le \|\varphi\|_{\mathrm{Lip}}\,\tilde{\mathsf{d}}(x, w)$ for every
$\varphi \in \mathrm{Lip}_{\tilde{\mathsf{d}}}(\mathsf{X})$. -/
theorem IsLipschitz.abs_sub_le_lipSeminorm {d : X → X → ℝ} (hd : IsMetricOn d) {φ : X → ℝ}
    (hφ : IsLipschitz d φ) (x w : X) :
    |φ x - φ w| ≤ lipSeminorm d φ * d x w := by
  have hd_nn : 0 ≤ d x w := hd.nonneg x w
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · rcases hφ with ⟨L₀, _, hL₀⟩
    have h0 : |φ x - φ w| ≤ 0 := by simpa [← hd0] using hL₀ x w
    have hEq0 : |φ x - φ w| = 0 := le_antisymm h0 (abs_nonneg _)
    simp [hEq0, ← hd0]
  · rw [← div_le_iff₀ hd_pos, lipSeminorm_def]
    exact le_csInf hφ fun L hL ↦ (div_le_iff₀ hd_pos).mpr (hL.2 x w)

theorem IsLipschitz.isLipschitzWRT_lipSeminorm {d : X → X → ℝ} (hd : IsMetricOn d)
    {φ : X → ℝ} (hφ : IsLipschitz d φ) :
    IsLipschitzWRT d (lipSeminorm d φ) φ :=
  ⟨lipSeminorm_nonneg d φ, hφ.abs_sub_le_lipSeminorm hd⟩

/-- Bridge between `LipschitzWith` on a `MetricSpace` and `IsLipschitzWRT dist`. -/
theorem lipschitzWith_iff_isLipschitzWRT_dist [MetricSpace X] {K : ℝ≥0} {φ : X → ℝ} :
    LipschitzWith K φ ↔ IsLipschitzWRT dist (K : ℝ) φ := by
  rw [isLipschitzWRT_iff, lipschitzWith_iff_dist_le_mul]
  refine ⟨fun h ↦ ⟨K.coe_nonneg, fun x w ↦ by simpa [Real.dist_eq] using h x w⟩,
    fun h x w ↦ by simpa [Real.dist_eq] using h.2 x w⟩

/-- Combined bounded and $\tilde{\mathsf{d}}$-Lipschitz class
$\mathcal{B}_b(\mathsf{X}) \cap \mathrm{Lip}_{\tilde{\mathsf{d}}}(\mathsf{X})$. -/
def IsBoundedLipschitz [MeasurableSpace X] (d : X → X → ℝ) (φ : X → ℝ) : Prop :=
  IsBoundedMeasurable φ ∧ IsLipschitz d φ

lemma isBoundedLipschitz_def [MeasurableSpace X] (d : X → X → ℝ) (φ : X → ℝ) :
    IsBoundedLipschitz d φ = (IsBoundedMeasurable φ ∧ IsLipschitz d φ) := by rfl

@[simp]
lemma isBoundedLipschitz_iff [MeasurableSpace X] {d : X → X → ℝ} {φ : X → ℝ} :
    IsBoundedLipschitz d φ ↔ IsBoundedMeasurable φ ∧ IsLipschitz d φ := by rfl

/-- Combined bounded-Lipschitz norm $\|\varphi\| \vee \|\varphi\|_{\mathrm{Lip}}$. -/
noncomputable def blNorm (d : X → X → ℝ) (φ : X → ℝ) : ℝ :=
  max (supNorm φ) (lipSeminorm d φ)

lemma blNorm_def (d : X → X → ℝ) (φ : X → ℝ) :
    blNorm d φ = max (supNorm φ) (lipSeminorm d φ) := by rfl

theorem blNorm_nonneg (d : X → X → ℝ) (φ : X → ℝ) : 0 ≤ blNorm d φ :=
  (supNorm_nonneg φ).trans (le_max_left _ _)

theorem supNorm_le_blNorm (d : X → X → ℝ) (φ : X → ℝ) : supNorm φ ≤ blNorm d φ :=
  le_max_left _ _

theorem lipSeminorm_le_blNorm (d : X → X → ℝ) (φ : X → ℝ) : lipSeminorm d φ ≤ blNorm d φ :=
  le_max_right _ _

end FunctionSpaces

/-! ### 2. Measure and Markov-Kernel Operator Notations (Section 2.1) -/

section TensorFunction

variable {X W : Type*}

/-- Tensor product of observables $(\varphi \otimes \psi)(x, w) = \varphi(x)\psi(w)$. -/
def tensorFun (φ : X → ℝ) (ψ : W → ℝ) (p : X × W) : ℝ :=
  φ p.1 * ψ p.2

lemma tensorFun_def (φ : X → ℝ) (ψ : W → ℝ) :
    tensorFun φ ψ = fun p : X × W ↦ φ p.1 * ψ p.2 := by rfl

@[simp]
lemma tensorFun_apply (φ : X → ℝ) (ψ : W → ℝ) (p : X × W) :
    tensorFun φ ψ p = φ p.1 * ψ p.2 := by rfl

end TensorFunction

section MeasureKernelNotation

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Integral pairing $\mu(\varphi) = \int_{\mathsf{X}} \varphi(x)\,\mu(\mathrm{d}x)$. -/
noncomputable def measureEval (μ : Measure X) (φ : X → ℝ) : ℝ :=
  ∫ x, φ x ∂μ

lemma measureEval_def (μ : Measure X) (φ : X → ℝ) :
    measureEval μ φ = ∫ x, φ x ∂μ := by rfl

@[simp]
lemma measureEval_apply (μ : Measure X) (φ : X → ℝ) :
    measureEval μ φ = ∫ x, φ x ∂μ := by rfl

/-- Markov kernel expectation operator $K(\varphi)(x) = \int \varphi(y)\,K(x, \mathrm{d}y)$. -/
noncomputable def kernelEval (K : Kernel X Y) (φ : Y → ℝ) (x : X) : ℝ :=
  ∫ y, φ y ∂(K x)

lemma kernelEval_def (K : Kernel X Y) (φ : Y → ℝ) (x : X) :
    kernelEval K φ x = ∫ y, φ y ∂(K x) := by rfl

@[simp]
lemma kernelEval_apply (K : Kernel X Y) (φ : Y → ℝ) (x : X) :
    kernelEval K φ x = ∫ y, φ y ∂(K x) := by rfl

/-- Measure-kernel pushforward
$\mu K(\mathrm{d}y) = \int_{\mathsf{X}} \mu(\mathrm{d}x)\,K(x, \mathrm{d}y)$. -/
noncomputable def measureKernelComp (μ : Measure X) (K : Kernel X Y) : Measure Y :=
  K ∘ₘ μ

lemma measureKernelComp_def (μ : Measure X) (K : Kernel X Y) :
    measureKernelComp μ K = K ∘ₘ μ := by rfl

@[simp]
lemma measureKernelComp_eq_bind (μ : Measure X) (K : Kernel X Y) :
    measureKernelComp μ K = K ∘ₘ μ := by rfl

/-- Pointwise bound $|K(\varphi)(x)| \le \|\varphi\|$ for $\varphi \in \mathcal{B}_b$ and
Markov $K$. -/
theorem abs_kernelEval_le_supNorm (K : Kernel X Y) [IsMarkovKernel K]
    {φ : Y → ℝ} (hφ : IsBoundedMeasurable φ) (x : X) :
    |kernelEval K φ x| ≤ supNorm φ := by
  rw [kernelEval_apply]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ y, |φ y| ∂(K x)
      ≤ ∫ _, supNorm φ ∂(K x) :=
        integral_mono (hφ.integrable (K x)).abs (integrable_const _) hφ.abs_le_supNorm
    _ = supNorm φ := by simp

/-- Bound $|\mu(\varphi)| \le \|\varphi\|$ for $\varphi \in \mathcal{B}_b$ and probability $\mu$. -/
theorem abs_measureEval_le_supNorm (μ : Measure X) [IsProbabilityMeasure μ]
    {φ : X → ℝ} (hφ : IsBoundedMeasurable φ) :
    |measureEval μ φ| ≤ supNorm φ := by
  rw [measureEval_apply]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ x, |φ x| ∂μ
      ≤ ∫ _, supNorm φ ∂μ :=
        integral_mono (hφ.integrable μ).abs (integrable_const _) hφ.abs_le_supNorm
    _ = supNorm φ := by simp

/-- Markov kernels preserve $\mathcal{B}_b$: if $\varphi \in \mathcal{B}_b(Y)$, then
$K(\varphi) \in \mathcal{B}_b(X)$. -/
theorem isBoundedMeasurable_kernelEval (K : Kernel X Y) [IsMarkovKernel K]
    {φ : Y → ℝ} (hφ : IsBoundedMeasurable φ) :
    IsBoundedMeasurable (kernelEval K φ) := by
  refine ⟨(hφ.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable,
    supNorm φ, ?_⟩
  exact abs_kernelEval_le_supNorm K hφ

/-- Fubini associativity $(\mu K)(\varphi) = \mu(K(\varphi))$ for $\varphi \in \mathcal{B}_b(Y)$. -/
theorem measureEval_measureKernelComp (μ : Measure X) [IsFiniteMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K] {φ : Y → ℝ} (hφ : IsBoundedMeasurable φ) :
    measureEval (measureKernelComp μ K) φ = measureEval μ (kernelEval K φ) := by
  simp only [measureEval_apply, measureKernelComp_eq_bind, kernelEval_apply]
  have hbind : K ∘ₘ μ = μ.bind K := rfl
  rw [hbind]
  exact Measure.integral_bind K.measurable.aemeasurable (hφ.integrable (μ.bind K))

end MeasureKernelNotation

/-! ### 3. Underdamped Langevin Phase Space, Gibbs Marginals, and Regularized Kernels -/

section UnderdampedGibbs

/-- Phase space $\mathsf{U} = E \times E$ where $E = \ell^2(\iota) \cong \mathbb{R}^d$. -/
abbrev PhaseSpace (ι : Type*) : Type _ :=
  EuclideanSpace ℝ ι × EuclideanSpace ℝ ι

/-- **Position-marginal expectation identity** (`ub_under_damped_06_10.tex:297`):
for conservative potential $U : E \to \mathbb{R}$ with integrable Boltzmann–Gibbs weight and
parameters $\kappa > 0, \sigma > 0$, $\pi(\Psi \otimes 1) = \tilde{\pi}(\Psi)$. -/
theorem measureEval_tensorFun_one_underdampedGibbsMeasure {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℝ ι → ℝ) {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (hint : Integrable (positionGibbsDensity U κ σ) volume) (Ψ : EuclideanSpace ℝ ι → ℝ) :
    measureEval (underdampedGibbsMeasure U κ σ) (tensorFun Ψ (fun _ ↦ 1)) =
      measureEval (positionGibbsMeasure U κ σ) Ψ := by
  simp only [measureEval_apply, tensorFun_apply, mul_one]
  exact integral_fst_underdampedGibbsMeasure hκ hσ hint Ψ

/-- Nonnegative, nonincreasing position-regularization noise schedule
$\{\sigma_l\}_{l \in \mathbb{N}}$ converging to $0$ (`ub_under_damped_06_10.tex:290-292`). -/
def IsRegNoiseSeq (σSeq : ℕ → ℝ) : Prop :=
  (∀ l : ℕ, 0 ≤ σSeq l) ∧ Antitone σSeq ∧ Tendsto σSeq atTop (𝓝 0)

lemma isRegNoiseSeq_def (σSeq : ℕ → ℝ) :
    IsRegNoiseSeq σSeq =
      ((∀ l : ℕ, 0 ≤ σSeq l) ∧ Antitone σSeq ∧ Tendsto σSeq atTop (𝓝 0)) := by rfl

@[simp]
lemma isRegNoiseSeq_iff {σSeq : ℕ → ℝ} :
    IsRegNoiseSeq σSeq ↔
      (∀ l : ℕ, 0 ≤ σSeq l) ∧ Antitone σSeq ∧ Tendsto σSeq atTop (𝓝 0) := by rfl

/-- Strictly positive decreasing regularization schedule ($\sigma_l > 0$, $\sigma_l \downarrow 0$),
ensuring nondegenerate $2d$-dimensional Gaussian one-step laws at every level $l$. -/
def IsPosRegNoiseSeq (σSeq : ℕ → ℝ) : Prop :=
  IsRegNoiseSeq σSeq ∧ ∀ l : ℕ, 0 < σSeq l

lemma isPosRegNoiseSeq_def (σSeq : ℕ → ℝ) :
    IsPosRegNoiseSeq σSeq = (IsRegNoiseSeq σSeq ∧ ∀ l : ℕ, 0 < σSeq l) := by rfl

@[simp]
lemma isPosRegNoiseSeq_iff {σSeq : ℕ → ℝ} :
    IsPosRegNoiseSeq σSeq ↔ IsRegNoiseSeq σSeq ∧ ∀ l : ℕ, 0 < σSeq l := by rfl

/-- Canonical dyadic regularization schedule $\sigma_l = c\,\Delta_l = c\,2^{-l}$ ($c > 0$)
satisfies `IsPosRegNoiseSeq`. -/
theorem isPosRegNoiseSeq_const_mul_dyadicStep {c : ℝ} (hc : 0 < c) :
    IsPosRegNoiseSeq (fun l ↦ c * dyadicStep l) := by
  refine ⟨⟨fun l ↦ mul_nonneg hc.le (dyadicStep_pos l).le, ?_, ?_⟩,
    fun l ↦ mul_pos hc (dyadicStep_pos l)⟩
  · intro l₁ l₂ hle
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [dyadicStep_def, dyadicStep_def]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
  · have hlim : Tendsto (fun l : ℕ ↦ ((2 : ℝ)⁻¹) ^ l) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have heq : (fun l : ℕ ↦ c * dyadicStep l) = fun l ↦ c * ((2 : ℝ)⁻¹) ^ l := by
      ext l; rw [dyadicStep_def, inv_pow]
    rw [heq]
    simpa using hlim.const_mul c

end UnderdampedGibbs

section UnderdampedKernels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unregularized unit-time Euler–Maruyama Markov kernel ($\sigma_{\mathrm{pos}} = 0$,
Equations `(2.3)`–`(2.4)`). -/
noncomputable def uldUnregUnitKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (l : ℕ) : Kernel (PhaseSpace ι) (PhaseSpace ι) :=
  uldUnitKernel b hb κ σ l 0

lemma uldUnregUnitKernel_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (l : ℕ) :
    uldUnregUnitKernel b hb κ σ l = uldUnitKernel b hb κ σ l 0 := by rfl

/-- Position-regularized single-step Euler–Maruyama Markov kernel $P_l$ at dyadic step $\Delta_l$
with position noise scale $\sigma_l$ (Equations `(2.4)`–`(2.5)`). -/
noncomputable def uldRegStepKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (PhaseSpace ι) (PhaseSpace ι) :=
  uldStepKernel b hb κ (dyadicStep l) (σSeq l) σ

lemma uldRegStepKernel_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldRegStepKernel b hb κ σ σSeq l =
      uldStepKernel b hb κ (dyadicStep l) (σSeq l) σ := by rfl

/-- Position-regularized unit-time Euler–Maruyama Markov kernel $K_l = P_l^{2^l}$
(Section 2.4.2, `ub_under_damped_06_10.tex:347-349`). -/
noncomputable def uldRegUnitKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (PhaseSpace ι) (PhaseSpace ι) :=
  uldUnitKernel b hb κ σ l (σSeq l)

lemma uldRegUnitKernel_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldRegUnitKernel b hb κ σ σSeq l = uldUnitKernel b hb κ σ l (σSeq l) := by rfl

lemma uldRegUnitKernel_eq_pow (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldRegUnitKernel b hb κ σ σSeq l = (uldRegStepKernel b hb κ σ σSeq l) ^ (2 ^ l) :=
  uldUnitKernel_def b hb κ σ l (σSeq l)

/-- `uldUnregUnitKernel` is a Markov transition kernel on phase space. -/
instance instIsMarkovKernelUldUnregUnitKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (l : ℕ) :
    IsMarkovKernel (uldUnregUnitKernel b hb κ σ l) := by
  rw [uldUnregUnitKernel_def]; infer_instance

/-- `uldRegStepKernel` is a Markov transition kernel on phase space. -/
instance instIsMarkovKernelUldRegStepKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldRegStepKernel b hb κ σ σSeq l) := by
  rw [uldRegStepKernel_def]; infer_instance

/-- `uldRegUnitKernel` is a Markov transition kernel on phase space. -/
instance instIsMarkovKernelUldRegUnitKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldRegUnitKernel b hb κ σ σSeq l) := by
  rw [uldRegUnitKernel_def]; infer_instance

end UnderdampedKernels

/-! ### 4. Four-Tuple Closeness Balls and Lyapunov Weighted Spaces (Section 3.1) -/

section LyapunovAndFourBall

variable {U : Type*}

/-- Indexing map $z = ((u_1, u_2), (u_3, u_4)) \mapsto (u_1, u_2, u_3, u_4)$ on $U^4$. -/
def fourTupleIndex (z : (U × U) × (U × U)) : Fin 4 → U
  | 0 => z.1.1
  | 1 => z.1.2
  | 2 => z.2.1
  | 3 => z.2.2

@[simp]
lemma fourTupleIndex_zero (z : (U × U) × (U × U)) : fourTupleIndex z 0 = z.1.1 := by rfl

@[simp]
lemma fourTupleIndex_one (z : (U × U) × (U × U)) : fourTupleIndex z 1 = z.1.2 := by rfl

@[simp]
lemma fourTupleIndex_two (z : (U × U) × (U × U)) : fourTupleIndex z 2 = z.2.1 := by rfl

@[simp]
lemma fourTupleIndex_three (z : (U × U) × (U × U)) : fourTupleIndex z 3 = z.2.2 := by rfl

/-- Four-tuple closeness set
$\mathsf{B}(C, \delta, \tilde{\mathsf{d}}) = \{u_{1:4} \in \mathsf{U}^4 : \forall i, j,
\tilde{\mathsf{d}}(u_i, u_j) \le C\delta\}$ (`ub_under_damped_06_10.tex:525`). -/
def fourTupleBall (C δ : ℝ) (d : U → U → ℝ) : Set ((U × U) × (U × U)) :=
  {z | ∀ i j : Fin 4, d (fourTupleIndex z i) (fourTupleIndex z j) ≤ C * δ}

lemma fourTupleBall_def (C δ : ℝ) (d : U → U → ℝ) :
    fourTupleBall C δ d =
      {z | ∀ i j : Fin 4, d (fourTupleIndex z i) (fourTupleIndex z j) ≤ C * δ} := by rfl

@[simp]
lemma mem_fourTupleBall_iff {C δ : ℝ} {d : U → U → ℝ} {z : (U × U) × (U × U)} :
    z ∈ fourTupleBall C δ d ↔
      ∀ i j : Fin 4, d (fourTupleIndex z i) (fourTupleIndex z j) ≤ C * δ := by rfl

/-- On $\mathsf{B}(C, \delta, \tilde{\mathsf{d}})$, the primary cross-level distance
$\tilde{\mathsf{d}}(u_l, u_{l-1})$ is at most $C\delta$. -/
theorem d_primary_le_of_mem_fourTupleBall {C δ : ℝ} {d : U → U → ℝ}
    {z : (U × U) × (U × U)} (hz : z ∈ fourTupleBall C δ d) :
    d z.1.1 z.2.1 ≤ C * δ := by
  simpa using hz 0 2

/-- On $\mathsf{B}(C, \delta, \tilde{\mathsf{d}})$, the lagged cross-level distance
$\tilde{\mathsf{d}}(\tilde{u}_l, \tilde{u}_{l-1})$ is at most $C\delta$. -/
theorem d_lagged_le_of_mem_fourTupleBall {C δ : ℝ} {d : U → U → ℝ}
    {z : (U × U) × (U × U)} (hz : z ∈ fourTupleBall C δ d) :
    d z.1.2 z.2.2 ≤ C * δ := by
  simpa using hz 1 3

theorem measurable_fourTupleIndex [MeasurableSpace U] (i : Fin 4) :
    Measurable (fun z : (U × U) × (U × U) ↦ fourTupleIndex z i) := by
  fin_cases i
  · exact measurable_fst.comp measurable_fst
  · exact measurable_snd.comp measurable_fst
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

/-- Whenever $\tilde{\mathsf{d}}$ is jointly measurable,
$\mathsf{B}(C, \delta, \tilde{\mathsf{d}})$ is a measurable subset of $U^4$. -/
theorem measurableSet_fourTupleBall [MeasurableSpace U] (C δ : ℝ) {d : U → U → ℝ}
    (hd : Measurable (Function.uncurry d)) :
    MeasurableSet (fourTupleBall C δ d) := by
  have heq : fourTupleBall C δ d =
      ⋂ (i : Fin 4) (j : Fin 4),
        {z | d (fourTupleIndex z i) (fourTupleIndex z j) ≤ C * δ} := by
    ext z; simp [fourTupleBall_def]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hm : Measurable fun z : (U × U) × (U × U) ↦
      d (fourTupleIndex z i) (fourTupleIndex z j) :=
    hd.comp ((measurable_fourTupleIndex i).prodMk (measurable_fourTupleIndex j))
  exact measurableSet_le hm measurable_const

/-- Lyapunov function $\mathscr{V} : \mathsf{U} \to [1, \infty)$
(`ub_under_damped_06_10.tex:529`). -/
def IsLyapunovFun [MeasurableSpace U] (V : U → ℝ) : Prop :=
  Measurable V ∧ ∀ u : U, 1 ≤ V u

lemma isLyapunovFun_def [MeasurableSpace U] (V : U → ℝ) :
    IsLyapunovFun V = (Measurable V ∧ ∀ u : U, 1 ≤ V u) := by rfl

@[simp]
lemma isLyapunovFun_iff [MeasurableSpace U] {V : U → ℝ} :
    IsLyapunovFun V ↔ Measurable V ∧ ∀ u : U, 1 ≤ V u := by rfl

lemma IsLyapunovFun.pos [MeasurableSpace U] {V : U → ℝ} (hV : IsLyapunovFun V) (u : U) :
    0 < V u := lt_of_lt_of_le zero_lt_one (hV.2 u)

lemma IsLyapunovFun.nonneg [MeasurableSpace U] {V : U → ℝ} (hV : IsLyapunovFun V) (u : U) :
    0 ≤ V u := (hV.pos u).le

/-- Weighted space
$\mathcal{L}_{\mathscr{V}} = \{f : \sup_{u \in \mathsf{U}} |f(u)|/\mathscr{V}(u) < \infty\}$
(`ub_under_damped_06_10.tex:530`). -/
def MemLyapunovWeighted [MeasurableSpace U] (V : U → ℝ) (f : U → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ u : U, |f u| ≤ M * V u

lemma memLyapunovWeighted_def [MeasurableSpace U] (V : U → ℝ) (f : U → ℝ) :
    MemLyapunovWeighted V f =
      (Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ u : U, |f u| ≤ M * V u) := by rfl

@[simp]
lemma memLyapunovWeighted_iff [MeasurableSpace U] {V : U → ℝ} {f : U → ℝ} :
    MemLyapunovWeighted V f ↔
      Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ u : U, |f u| ≤ M * V u := by rfl

/-- Weighted Lyapunov norm $\|f\|_{\mathscr{V}} = \sup_{u \in \mathsf{U}} |f(u)| / \mathscr{V}(u)$.
-/
noncomputable def lyapunovNorm (V : U → ℝ) (f : U → ℝ) : ℝ :=
  ⨆ u : U, |f u| / V u

lemma lyapunovNorm_def (V : U → ℝ) (f : U → ℝ) :
    lyapunovNorm V f = ⨆ u : U, |f u| / V u := by rfl

theorem lyapunovNorm_nonneg [MeasurableSpace U] {V : U → ℝ} (hV : IsLyapunovFun V)
    (f : U → ℝ) : 0 ≤ lyapunovNorm V f := by
  rw [lyapunovNorm_def]
  exact Real.iSup_nonneg fun u ↦ div_nonneg (abs_nonneg (f u)) (hV.nonneg u)

/-- Pointwise bound $|f(u)| \le \|f\|_{\mathscr{V}}\,\mathscr{V}(u)$ for
$f \in \mathcal{L}_{\mathscr{V}}$. -/
theorem MemLyapunovWeighted.abs_le_lyapunovNorm_mul [MeasurableSpace U] {V : U → ℝ}
    (hV : IsLyapunovFun V) {f : U → ℝ} (hf : MemLyapunovWeighted V f) (u : U) :
    |f u| ≤ lyapunovNorm V f * V u := by
  rcases hf.2 with ⟨M, _, hM⟩
  have hdiv : |f u| / V u ≤ lyapunovNorm V f := by
    rw [lyapunovNorm_def]
    refine le_ciSup (f := fun w : U ↦ |f w| / V w) ?_ u
    exact ⟨M, forall_mem_range.mpr fun w ↦ (div_le_iff₀ (hV.pos w)).mpr (hM w)⟩
  exact (div_le_iff₀ (hV.pos u)).mp hdiv

/-- Every $\varphi \in \mathcal{B}_b(\mathsf{U})$ belongs to $\mathcal{L}_{\mathscr{V}}$ with
$\|\varphi\|_{\mathscr{V}} \le \|\varphi\|$. -/
theorem IsBoundedMeasurable.memLyapunovWeighted_and_norm_le [MeasurableSpace U] {V : U → ℝ}
    (hV : IsLyapunovFun V) {φ : U → ℝ} (hφ : IsBoundedMeasurable φ) :
    MemLyapunovWeighted V φ ∧ lyapunovNorm V φ ≤ supNorm φ := by
  refine ⟨⟨hφ.measurable, supNorm φ, supNorm_nonneg φ, fun u ↦ ?_⟩, ?_⟩
  · calc |φ u|
        ≤ supNorm φ * 1 := by simp [hφ.abs_le_supNorm u]
      _ ≤ supNorm φ * V u := mul_le_mul_of_nonneg_left (hV.2 u) (supNorm_nonneg φ)
  · rw [lyapunovNorm_def]
    by_cases hne : Nonempty U
    · refine ciSup_le fun u ↦ (div_le_iff₀ (hV.pos u)).mpr ?_
      calc |φ u| ≤ supNorm φ * 1 := by simp [hφ.abs_le_supNorm u]
        _ ≤ supNorm φ * V u := mul_le_mul_of_nonneg_left (hV.2 u) (supNorm_nonneg φ)
    · rw [not_nonempty_iff] at hne
      simp [supNorm_nonneg φ]

/-- Product Lyapunov function
$(\mathscr{V} \otimes \mathscr{V})(u, w) = \mathscr{V}(u)\mathscr{V}(w)$ used in Assumption
`(A5).2` (`ub_under_damped_06_10.tex:593`). -/
def tensorLyapunov (V : U → ℝ) (p : U × U) : ℝ :=
  V p.1 * V p.2

lemma tensorLyapunov_def (V : U → ℝ) :
    tensorLyapunov V = fun p : U × U ↦ V p.1 * V p.2 := by rfl

@[simp]
lemma tensorLyapunov_apply (V : U → ℝ) (p : U × U) :
    tensorLyapunov V p = V p.1 * V p.2 := by rfl

theorem IsLyapunovFun.tensor [MeasurableSpace U] {V : U → ℝ} (hV : IsLyapunovFun V) :
    IsLyapunovFun (tensorLyapunov V) := by
  refine ⟨(hV.1.comp measurable_fst).mul (hV.1.comp measurable_snd), fun p ↦ ?_⟩
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ V p.1 * V p.2 := mul_le_mul (hV.2 p.1) (hV.2 p.2) zero_le_one (hV.nonneg p.1)

end LyapunovAndFourBall

end Papers.arxiv_2206_07202
