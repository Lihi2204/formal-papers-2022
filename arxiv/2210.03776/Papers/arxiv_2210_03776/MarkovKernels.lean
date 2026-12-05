module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James G Ronan, "Markov Kernels in Optimal
   Transport via Extending c-Cyclic Monotonicity", arXiv:2210.03776 (v1),
   https://arxiv.org/abs/2210.03776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2210_03776.BackgroundAndAC
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann

/-!
# Markov Kernels in Optimal Transport and $c$-Cyclic Monotonic Compatibility

This module formalizes Subsections 4.2 and 4.3 of James G. Ronan, *Markov Kernels in Optimal
Transport via Extending $c$-Cyclic Monotonicity* (`arXiv:2210.03776v1`), in Lean with standard
axioms.

Subsection 4.2 models transition kernels and Markov kernels via `ProbabilityTheory.Kernel` and
`ProbabilityTheory.IsMarkovKernel`. It establishes the standard action of transition kernels on
measurable functions and measures (`kernelLIntegral` and `K ∘ₘ μ`), the joint composition-product
measure (`generalCompProd` for arbitrary source measures and `μ ⊗ₘ K` for $\sigma$-finite source
measures, including $\sigma$-finiteness, evaluation on measurable rectangles, and rectangle
uniqueness), optimal transport kernels (`IsOptimalTransportKernelOn` and
`IsOptimalTransportKernel`), $c_X$-bounded Markov kernels (`IsCXBoundedKernel`) and preservation of
finite moments and finite transport cost, the bounded-density moment class $\mathscr{ACP}^b_c(\mu)$
  (`ACPBoundedMoment`), and the coupling-associated disintegration kernel
  $K^\gamma = \gamma.\mathrm{condKernel}$ whose action agrees with Radon–Nikodym reweighting
  (`pushedCoupling`).

Subsection 4.3 introduces $c$-cyclic monotonic compatibility (`AreCCMCompatible`) of transport
plans via `IsCyclicallyMonotone c (γ₁.support ∪ γ₂.support)`, proves that plans generated from a
common optimal transport kernel are $c$-CM compatible, establishes joint kernel realization when
two $c$-CM compatible finite plans have disjoint $X$-supports (via a general mutual-singularity
disintegration identity `compProd_add_condKernel_of_mutuallySingular`), records the Dirac
non-existence obstruction when $X$-supports overlap at an atom mapped to distinct targets, and
proves joint kernel realization for $c$-CM compatible plans sharing a reweighted middle component
with pairwise disjoint $X$-supports.

## Main declarations

* `Papers.arxiv_2210_03776.kernelLIntegral`,
  `Papers.arxiv_2210_03776.measurable_kernelLIntegral`,
  `Papers.arxiv_2210_03776.bind_apply_kernel`,
  `Papers.arxiv_2210_03776.lintegral_bind_kernel`, and
  `Papers.arxiv_2210_03776.integral_bind_kernel`:
  transition-kernel integral operator $(Kg)(x) = \int_Y g(y)\,K(x, \mathrm{d}y)$, pushforward
  measure $\mu K = K \circ_{\mathrm{m}} \mu$, and Fubini–Tonelli identities $(\mu K)g = \mu(Kg)$.
* `Papers.arxiv_2210_03776.generalCompProd`,
  `Papers.arxiv_2210_03776.lintegral_generalCompProd`,
  `Papers.arxiv_2210_03776.generalCompProd_eq_compProd`,
  `Papers.arxiv_2210_03776.sigmaFinite_compProd`,
  `Papers.arxiv_2210_03776.compProd_apply_prod_kernel`, and
  `Papers.arxiv_2210_03776.eq_compProd_of_forall_prod`:
  joint product measure $\mu \odot K$ for arbitrary and $\sigma$-finite source measures, together
  with rectangle uniqueness on $X \times Y$.
* `Papers.arxiv_2210_03776.isOptimalCoupling_finite_of_isCyclicallyMonotone` and
  `Papers.arxiv_2210_03776.isCyclicallyMonotone_support_of_isOptimalCoupling_finite`:
  equivalence ingredients between $c$-cyclic monotonicity and primal optimality for unnormalized
  finite couplings on Polish Borel spaces.
* `Papers.arxiv_2210_03776.IsOptimalTransportKernelOn`,
  `Papers.arxiv_2210_03776.IsOptimalTransportKernel`, and
  `Papers.arxiv_2210_03776.isOptimalTransportKernel_iff_probabilityMeasure`:
  scoped and global optimal transport kernels and reduction to probability measures.
* `IsCXBoundedKernel`,
  `kantorovichFunctional_ne_top_and_mem_probWithMoment_of_isCXBoundedKernel`, and
  `isOptimalCoupling_of_isCXBoundedKernel`:
  $c_X$-bounded Markov kernels, finiteness of the joint Kantorovich cost, target moment
  preservation $K \circ_{\mathrm{m}} \mu \in \mathscr{P}_c(Y)$, and optimality of
  $\mu \otimes_{\mathrm{m}} K$.
* `Papers.arxiv_2210_03776.ACPBoundedMoment`,
  `Papers.arxiv_2210_03776.compProd_condKernel_eq_pushedCoupling`,
  `Papers.arxiv_2210_03776.bind_condKernel_eq_snd_pushedCoupling`,
  `Papers.arxiv_2210_03776.isOptimalTransportKernelOn_condKernel`, and
  `Papers.arxiv_2210_03776.condKernel_optimal_and_mem_probWithMoment_on_acpBoundedMoment`:
  bounded-RN moment class $\mathscr{ACP}^b_c(\mu)$, identification of
  $\eta \otimes_{\mathrm{m}} \gamma.\mathrm{condKernel}$ with `pushedCoupling γ μ η`, and
  optimality and target-moment preservation of $K^\gamma$.
* `Papers.arxiv_2210_03776.AreCCMCompatible`,
  `Papers.arxiv_2210_03776.areCCMCompatible_compProd_of_isOptimalTransportKernelOn`, and
  `Papers.arxiv_2210_03776.areCCMCompatible_compProd_of_isOptimalTransportKernel`:
  $c$-cyclic monotonic compatibility and compatibility of plans induced by an optimal transport
  kernel.
* `Papers.arxiv_2210_03776.compProd_add_condKernel_of_mutuallySingular` and
  `Papers.arxiv_2210_03776.exists_optimalTransportKernelOn_of_disjoint_fst_support`:
  simultaneous disintegration of finite plans with mutually singular first marginals and joint
  optimal transport kernel realization under disjoint $X$-supports.
* `Papers.arxiv_2210_03776.areCCMCompatible_dirac` and
  `Papers.arxiv_2210_03776.not_exists_kernel_compProd_dirac_of_ne`:
  Dirac counterexample showing $c$-CM compatibility alone does not suffice for joint kernel
  realization when $X$-supports overlap.
* `Papers.arxiv_2210_03776.exists_optimalTransportKernelOn_of_shared_middle_component`:
  joint optimal transport kernel realization for $c$-CM compatible plans of the form
  $\gamma_1 = a\pi_1 + f(x)\pi_2$ and $\gamma_2 = g(x)\pi_2 + b\pi_3$ with pairwise disjoint
  $X$-supports.

## Source correspondence

* Subsection 4.2, Definition 4.1 and Theorem 4.1 (`thm:transkernel`, lines 337–363) —
  `kernelLIntegral`, `measurable_kernelLIntegral`, `bind_apply_kernel`, `lintegral_bind_kernel`,
  `integral_bind_kernel`.
* Subsection 4.2, Theorem 4.2 (`thm:productmeas`, lines 369–385) —
  `generalCompProd`, `lintegral_generalCompProd`, `generalCompProd_eq_compProd`,
  `sigmaFinite_compProd`, `compProd_apply_prod_kernel`, `eq_compProd_of_forall_prod`.
* Subsection 4.2, Definitions 4.2–4.3 and Theorem 4.3 (lines 388–426) —
  `IsOptimalTransportKernelOn`, `IsOptimalTransportKernel`,
  `isOptimalTransportKernel_iff_probabilityMeasure`, `IsCXBoundedKernel`,
  `kantorovichFunctional_ne_top_and_mem_probWithMoment_of_isCXBoundedKernel`,
  `isOptimalCoupling_of_isCXBoundedKernel`.
* Subsection 4.2, Definitions 4.4–4.5 and Theorem 4.4 (lines 432–470) —
  `ACPBoundedMoment`, `compProd_condKernel_eq_pushedCoupling`,
  `bind_condKernel_eq_snd_pushedCoupling`, `isOptimalTransportKernelOn_condKernel`,
  `condKernel_optimal_and_mem_probWithMoment_on_acpBoundedMoment`.
* Subsection 4.3, Definition 4.6 and Theorem 4.5 (lines 485–502) —
  `AreCCMCompatible`, `areCCMCompatible_compProd_of_isOptimalTransportKernelOn`,
  `areCCMCompatible_compProd_of_isOptimalTransportKernel`.
* Subsection 4.3, Theorem 4.6 (`thm:cCMprod`, lines 506–531) —
  `compProd_add_condKernel_of_mutuallySingular`,
  `exists_optimalTransportKernelOn_of_disjoint_fst_support`.
* Subsection 4.3, Dirac remark (lines 533–535) —
  `areCCMCompatible_dirac`, `not_exists_kernel_compProd_dirac_of_ne`.
* Subsection 4.3, Theorem 4.7 (lines 538–570) —
  `exists_optimalTransportKernelOn_of_shared_middle_component`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2210_03776

/-! ### Subsection 4.2: Transition Kernel Action and Joint Product Measure -/

/-- Action `(K g)(x) = ∫⁻ y, g y ∂(K x)` of a transition kernel `K : Kernel X Y` on an
extended-nonnegative function `g : Y → ℝ≥0∞`. -/
def kernelLIntegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (g : Y → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, g y ∂(K x)

/-- Characteristic function-level formula for `kernelLIntegral`. -/
theorem kernelLIntegral_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (g : Y → ℝ≥0∞) :
    kernelLIntegral K g = fun x ↦ ∫⁻ y, g y ∂(K x) := by
  rfl

/-- Pointwise evaluation of `kernelLIntegral`. -/
@[simp, grind =]
theorem kernelLIntegral_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (g : Y → ℝ≥0∞) (x : X) :
    kernelLIntegral K g x = ∫⁻ y, g y ∂(K x) := by
  rfl

/-- For any transition kernel `K` and measurable `g : Y → ℝ≥0∞`, `kernelLIntegral K g` is
measurable on `X`. -/
theorem measurable_kernelLIntegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    Measurable (kernelLIntegral K g) :=
  hg.lintegral_kernel

/-- Evaluation of the pushed-forward measure `K ∘ₘ μ` on a measurable set `B ⊆ Y` as
`∫⁻ x, K x B ∂μ`. -/
theorem bind_apply_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) {B : Set Y} (hB : MeasurableSet B) :
    (K ∘ₘ μ) B = ∫⁻ x, K x B ∂μ :=
  Measure.bind_apply hB K.aemeasurable

/-- Tonelli identity `(μ K) g = μ (K g)` for any measure `μ` on `X`, transition kernel `K`, and
measurable function `g : Y → ℝ≥0∞`. -/
theorem lintegral_bind_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(K ∘ₘ μ) = ∫⁻ x, kernelLIntegral K g x ∂μ :=
  Measure.lintegral_bind K.aemeasurable hg.aemeasurable

/-- Bochner integral counterpart `(μ K) g = ∫ x, (∫ y, g y ∂(K x)) ∂μ` for a real- or Banach-valued
function `g` integrable with respect to `K ∘ₘ μ`. -/
theorem integral_bind_kernel {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) (K : Kernel X Y) {g : Y → E}
    (hg : Integrable g (K ∘ₘ μ)) :
    ∫ y, g y ∂(K ∘ₘ μ) = ∫ x, ∫ y, g y ∂(K x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hg ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hg

/-- Joint product measure `(Kernel.id ×ₖ K) ∘ₘ μ` on `X × Y` associated with an arbitrary source
measure `μ : Measure X` (without requiring `[SFinite μ]`) and a transition kernel
`K : Kernel X Y`. -/
def generalCompProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) : Measure (X × Y) :=
  (Kernel.id ×ₖ K) ∘ₘ μ

/-- Characteristic formula for `generalCompProd`. -/
theorem generalCompProd_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) :
    generalCompProd μ K = (Kernel.id ×ₖ K) ∘ₘ μ := by
  rfl

/-- Evaluation of `generalCompProd μ K` on a measurable set `s ⊆ X × Y` for an s-finite kernel `K`
(in particular any Markov kernel). -/
@[simp, grind =]
theorem generalCompProd_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) [IsSFiniteKernel K] {s : Set (X × Y)} (hs : MeasurableSet s) :
    generalCompProd μ K s = ∫⁻ x, K x (Prod.mk x ⁻¹' s) ∂μ := by
  rw [generalCompProd_def, Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_congr fun x ↦ Kernel.id_prod_apply' K x hs

/-- For any measure `μ : Measure X`, s-finite kernel `K : Kernel X Y` (in particular any Markov
kernel), and measurable `f : X × Y → ℝ≥0∞`, the Lebesgue integral against `generalCompProd μ K` is
`∫⁻ x, ∫⁻ y, f (x, y) ∂(K x) ∂μ`. -/
theorem lintegral_generalCompProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) [IsSFiniteKernel K] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂generalCompProd μ K = ∫⁻ x, ∫⁻ y, f (x, y) ∂(K x) ∂μ := by
  rw [generalCompProd_def, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  exact lintegral_congr fun x ↦ Kernel.lintegral_id_prod hf K x

/-- When `μ` is s-finite and `K` is an s-finite kernel, `generalCompProd μ K` coincides with
Mathlib's composition-product `μ ⊗ₘ K`. -/
@[simp]
theorem generalCompProd_eq_compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K] :
    generalCompProd μ K = μ ⊗ₘ K :=
  (Measure.compProd_eq_comp_prod μ K).symm

/-- If `μ` is $\sigma$-finite and `K` is a Markov kernel, then the joint product measure `μ ⊗ₘ K`
is $\sigma$-finite (and hence also `SFinite`). -/
theorem sigmaFinite_compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (K : Kernel X Y) [IsMarkovKernel K] :
    SigmaFinite (μ ⊗ₘ K) :=
  ⟨⟨{
    set := fun n ↦ spanningSets μ n ×ˢ Set.univ
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.compProd_apply_prod (measurableSet_spanningSets μ n) MeasurableSet.univ]
      simp [measure_spanningSets_lt_top]
    spanning := by
      rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ] }⟩⟩

/-- If `μ` is s-finite and `K` is a Markov kernel, then `μ ⊗ₘ K` is s-finite and evaluates on
measurable rectangles `A ×ˢ B` via `∫⁻ x in A, K x B ∂μ`. -/
theorem compProd_apply_prod_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsMarkovKernel K]
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ ⊗ₘ K) (A ×ˢ B) = ∫⁻ x in A, K x B ∂μ :=
  Measure.compProd_apply_prod hA hB

/-- Uniqueness of the joint product measure on a $\sigma$-finite base space: if `μ` is
$\sigma$-finite and `K` is a Markov kernel, any measure `γ` on `X × Y` satisfying
`γ (A ×ˢ B) = ∫⁻ x in A, K x B ∂μ` for all measurable `A ⊆ X` and `B ⊆ Y` equals `μ ⊗ₘ K`. -/
theorem eq_compProd_of_forall_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (K : Kernel X Y) [IsMarkovKernel K]
    {γ : Measure (X × Y)}
    (hγ : ∀ A B, MeasurableSet A → MeasurableSet B → γ (A ×ˢ B) = ∫⁻ x in A, K x B ∂μ) :
    γ = μ ⊗ₘ K := by
  let E : ℕ → Set X := disjointed (spanningSets μ)
  have hEm : ∀ n, MeasurableSet (E n) := MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hE_disj : Pairwise (Disjoint on E) := disjoint_disjointed (spanningSets μ)
  have hE_union : (⋃ n, E n) = Set.univ :=
    (iUnion_disjointed (f := spanningSets μ)).trans (iUnion_spanningSets μ)
  have hE_fin : ∀ n, μ (E n) < ⊤ := fun n ↦
    lt_of_le_of_lt (measure_mono (disjointed_subset _ _)) (measure_spanningSets_lt_top μ n)
  let F : ℕ → Set (X × Y) := fun n ↦ E n ×ˢ Set.univ
  have hFm : ∀ n, MeasurableSet (F n) := fun n ↦ (hEm n).prod MeasurableSet.univ
  have hF_disj : Pairwise (Disjoint on F) := fun i j hij ↦
    Set.disjoint_iff.2 fun z ⟨hz1, hz2⟩ ↦ Set.disjoint_iff.1 (hE_disj hij) ⟨hz1.1, hz2.1⟩
  have hF_union : (⋃ n, F n) = Set.univ := by
    rw [← iUnion_prod_const, hE_union, univ_prod_univ]
  have h_restrict_eq : ∀ n, γ.restrict (F n) = (μ ⊗ₘ K).restrict (F n) := by
    intro n
    have hcomp_Fn : (μ ⊗ₘ K) (F n) < ⊤ := by
      rw [Measure.compProd_apply_prod (hEm n) MeasurableSet.univ]
      simpa using hE_fin n
    have : IsFiniteMeasure ((μ ⊗ₘ K).restrict (F n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hcomp_Fn⟩
    symm
    refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
    have h_inter : (A ×ˢ B) ∩ F n = (A ∩ E n) ×ˢ B := by
      ext ⟨x, y⟩
      simp only [F, mem_inter_iff, mem_prod, mem_univ, and_true]
      tauto
    rw [Measure.restrict_apply (hA.prod hB), Measure.restrict_apply (hA.prod hB), h_inter,
      Measure.compProd_apply_prod (hA.inter (hEm n)) hB, hγ (A ∩ E n) B (hA.inter (hEm n)) hB]
  ext s hs
  have hs_union : s = ⋃ n, s ∩ F n := by
    rw [← inter_iUnion, hF_union, inter_univ]
  rw [hs_union, measure_iUnion, measure_iUnion]
  · refine tsum_congr fun n ↦ ?_
    simpa [Measure.restrict_apply hs] using
      congrArg (fun ρ : Measure (X × Y) ↦ ρ s) (h_restrict_eq n)
  · exact fun i j hij ↦ (hF_disj hij).mono inter_subset_right inter_subset_right
  · exact fun n ↦ hs.inter (hFm n)
  · exact fun i j hij ↦ (hF_disj hij).mono inter_subset_right inter_subset_right
  · exact fun n ↦ hs.inter (hFm n)

/-! ### Subsection 4.2: Finite-Measure Cyclical Monotonicity and Optimal Transport Kernels -/

/-- On Polish Borel spaces, any coupling `π` of finite measures `μ` and `ν` that is concentrated on
a `c`-cyclically monotone set `S` for a finite-valued measurable cost `c : X × Y → ℝ≥0∞` is an
optimal coupling. -/
theorem isOptimalCoupling_finite_of_isCyclicallyMonotone {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [PolishSpace Y] [BorelSpace Y] {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    (hctop : ∀ z, c z ≠ ⊤) {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    [IsFiniteMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {S : Set (X × Y)}
    (hS : TauCeti.IsCyclicallyMonotone c S) (hπS : ∀ᵐ z ∂π, z ∈ S) :
    TauCeti.IsOptimalCoupling c π μ ν := by
  set m : ℝ≥0∞ := μ Set.univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp hm0
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp (hπ.measure_univ_eq.symm.trans hm0)
    have hπ0 : π = 0 := Measure.measure_univ_eq_zero.mp (hπ.measure_univ_left.symm.trans hm0)
    subst hμ0 hν0 hπ0
    exact TauCeti.isOptimalCoupling_iff.2 ⟨TauCeti.isCoupling_zero, fun _ _ ↦ by simp⟩
  · have hmtop : m ≠ ⊤ := measure_ne_top μ Set.univ
    have hminv_top : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hm0
    have hminv_mul : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hmtop
    have hmul_minv : m * m⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hmtop
    let μ' : Measure X := m⁻¹ • μ
    let ν' : Measure Y := m⁻¹ • ν
    let π' : Measure (X × Y) := m⁻¹ • π
    have : IsProbabilityMeasure μ' := ⟨by simp [μ', m, hminv_mul]⟩
    have hπ'_coup : TauCeti.IsCoupling π' μ' ν' := hπ.smul m⁻¹
    have : IsProbabilityMeasure ν' := hπ'_coup.isProbabilityMeasure_right
    have hπ'S : ∀ᵐ z ∂π', z ∈ S := Measure.ae_smul_measure hπS m⁻¹
    have hopt' : TauCeti.IsOptimalCoupling c π' μ' ν' :=
      hπ'_coup.isOptimalCoupling_of_isCyclicallyMonotone hc hctop hS hπ'S
    have hopt_scaled := hopt'.smul hmtop
    simpa only [π', μ', ν', smul_smul, hmul_minv, one_smul] using hopt_scaled

/-- Converse support characterization for finite measures: if `π` is an optimal coupling between
finite measures `μ` and `ν` with finite transport cost for a continuous cost `c : X × Y → ℝ≥0∞`,
then `π.support` is `c`-cyclically monotone. -/
theorem isCyclicallyMonotone_support_of_isOptimalCoupling_finite {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace (X × Y)] {c : X × Y → ℝ≥0∞} (hc : Continuous c)
    {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)} [IsFiniteMeasure μ]
    (hπ : TauCeti.IsOptimalCoupling c π μ ν) (hfin : TauCeti.transportCost c μ ν ≠ ⊤) :
    TauCeti.IsCyclicallyMonotone c π.support := by
  set m : ℝ≥0∞ := μ Set.univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hπ0 : π = 0 :=
      Measure.measure_univ_eq_zero.mp (hπ.toIsCoupling.measure_univ_left.symm.trans hm0)
    rw [hπ0, Measure.support_zero]
    exact TauCeti.isCyclicallyMonotone_empty c
  · have hmtop : m ≠ ⊤ := measure_ne_top μ Set.univ
    have hminv_ne0 : m⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hmtop
    have hminv_top : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hm0
    have hminv_mul : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hmtop
    let μ' : Measure X := m⁻¹ • μ
    let ν' : Measure Y := m⁻¹ • ν
    let π' : Measure (X × Y) := m⁻¹ • π
    have : IsProbabilityMeasure μ' := ⟨by simp [μ', m, hminv_mul]⟩
    have hopt' : TauCeti.IsOptimalCoupling c π' μ' ν' := hπ.smul hminv_top
    have : IsProbabilityMeasure ν' := hopt'.toIsCoupling.isProbabilityMeasure_right
    have hfin' : TauCeti.transportCost c μ' ν' ≠ ⊤ := by
      rw [TauCeti.transportCost_smul hminv_top]
      exact ENNReal.mul_ne_top hminv_top hfin
    have hsupp_eq : π.support = π'.support := by
      apply Subset.antisymm
      · have h_ac : π ≪ π' := by
          have h1 : m • π' = π := by
            simp [π', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
          rw [← h1]
          exact Measure.AbsolutelyContinuous.rfl.smul_left m
        exact h_ac.support_mono
      · exact (Measure.AbsolutelyContinuous.rfl.smul_left m⁻¹).support_mono
    rw [hsupp_eq]
    exact hopt'.isCyclicallyMonotone_support hc hfin'

/-- A Markov kernel `K : Kernel X Y` is an optimal transport kernel on a family `S` of source
measures if for every finite measure `μ ∈ S` for which the optimal transport cost between `μ` and
`K ∘ₘ μ` is finite, the joint measure `μ ⊗ₘ K` is an optimal coupling between `μ` and `K ∘ₘ μ`. -/
def IsOptimalTransportKernelOn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (K : Kernel X Y) (S : Set (Measure X)) : Prop :=
  IsMarkovKernel K ∧
    ∀ μ ∈ S, ∀ [IsFiniteMeasure μ],
      TauCeti.transportCost c μ (K ∘ₘ μ) ≠ ⊤ →
        TauCeti.IsOptimalCoupling c (μ ⊗ₘ K) μ (K ∘ₘ μ)

/-- Characteristic formula for `IsOptimalTransportKernelOn`. -/
theorem isOptimalTransportKernelOn_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (K : Kernel X Y) (S : Set (Measure X)) :
    IsOptimalTransportKernelOn c K S ↔
      IsMarkovKernel K ∧
        ∀ μ ∈ S, ∀ [IsFiniteMeasure μ],
          TauCeti.transportCost c μ (K ∘ₘ μ) ≠ ⊤ →
            TauCeti.IsOptimalCoupling c (μ ⊗ₘ K) μ (K ∘ₘ μ) := by
  rfl

/-- Unfolding equivalence for `IsOptimalTransportKernelOn`. -/
@[simp, grind =]
theorem isOptimalTransportKernelOn_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {K : Kernel X Y} {S : Set (Measure X)} :
    IsOptimalTransportKernelOn c K S ↔
      IsMarkovKernel K ∧
        ∀ μ ∈ S, ∀ [IsFiniteMeasure μ],
          TauCeti.transportCost c μ (K ∘ₘ μ) ≠ ⊤ →
            TauCeti.IsOptimalCoupling c (μ ⊗ₘ K) μ (K ∘ₘ μ) := by
  rfl

/-- Antimonotonicity of `IsOptimalTransportKernelOn` in the domain `S` of source measures. -/
theorem IsOptimalTransportKernelOn.mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {K : Kernel X Y} {S₁ S₂ : Set (Measure X)}
    (hK : IsOptimalTransportKernelOn c K S₂) (hsub : S₁ ⊆ S₂) :
    IsOptimalTransportKernelOn c K S₁ :=
  ⟨hK.1, fun μ hμ _ hfin ↦ hK.2 μ (hsub hμ) hfin⟩

/-- Global optimal transport kernel predicate on all finite source measures. -/
def IsOptimalTransportKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (K : Kernel X Y) : Prop :=
  IsOptimalTransportKernelOn c K Set.univ

/-- Characteristic formula for `IsOptimalTransportKernel`. -/
theorem isOptimalTransportKernel_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (K : Kernel X Y) :
    IsOptimalTransportKernel c K ↔ IsOptimalTransportKernelOn c K Set.univ := by
  rfl

/-- Unfolding equivalence for `IsOptimalTransportKernel`. -/
@[simp, grind =]
theorem isOptimalTransportKernel_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {K : Kernel X Y} :
    IsOptimalTransportKernel c K ↔
      IsMarkovKernel K ∧
        ∀ μ : Measure X, ∀ [IsFiniteMeasure μ],
          TauCeti.transportCost c μ (K ∘ₘ μ) ≠ ⊤ →
            TauCeti.IsOptimalCoupling c (μ ⊗ₘ K) μ (K ∘ₘ μ) := by
  simp [IsOptimalTransportKernel]

/-- By positive homogeneity of `⊗ₘ`, `∘ₘ`, and `TauCeti.transportCost`, being a global optimal
transport kernel on all finite measures is equivalent to checking the optimality condition on
probability measures. -/
theorem isOptimalTransportKernel_iff_probabilityMeasure {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ≥0∞} {K : Kernel X Y} :
    IsOptimalTransportKernel c K ↔
      IsMarkovKernel K ∧
        ∀ μ : Measure X, ∀ [IsProbabilityMeasure μ],
          TauCeti.transportCost c μ (K ∘ₘ μ) ≠ ⊤ →
            TauCeti.IsOptimalCoupling c (μ ⊗ₘ K) μ (K ∘ₘ μ) := by
  rw [isOptimalTransportKernel_iff]
  refine and_congr_right fun hMarkov ↦ ⟨fun h μ _ hfin ↦ h μ hfin, fun hprob μ _ hfin ↦ ?_⟩
  set m : ℝ≥0∞ := μ Set.univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp hm0
    subst hμ0
    have hbind0 : K ∘ₘ (0 : Measure X) = 0 := by simp
    rw [Measure.compProd_zero_left, hbind0]
    exact TauCeti.isOptimalCoupling_iff.2 ⟨TauCeti.isCoupling_zero, fun _ _ ↦ by simp⟩
  · have hmtop : m ≠ ⊤ := measure_ne_top μ Set.univ
    have hminv_top : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hm0
    have hminv_mul : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hmtop
    have hmul_minv : m * m⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hmtop
    let μ' : Measure X := m⁻¹ • μ
    have : IsProbabilityMeasure μ' := ⟨by simp [μ', m, hminv_mul]⟩
    have hfin' : TauCeti.transportCost c μ' (K ∘ₘ μ') ≠ ⊤ := by
      dsimp only [μ']
      rw [Measure.comp_smul, TauCeti.transportCost_smul hminv_top]
      exact ENNReal.mul_ne_top hminv_top hfin
    have hopt' := (hprob μ' hfin').smul hmtop
    simpa only [μ', Measure.comp_smul, Measure.compProd_smul_left, smul_smul, hmul_minv,
      one_smul] using hopt'

/-! ### Subsection 4.2: `c_X`-Bounded Kernels and Preservation of Finite Moments -/

/-- A Markov kernel `K : Kernel X Y` is `c_X`-bounded (with respect to `cX : X → ℝ` and
`cY : Y → ℝ`) if `cY` is integrable against `K x` for every `x` and
`∫ y, cY y ∂(K x) < A * cX x + B` for uniform real constants `A, B`. The explicit integrability
clause `Integrable cY (K x)` guards Mathlib's totalized Bochner integral on non-integrable
functions. -/
def IsCXBoundedKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (cX : X → ℝ) (cY : Y → ℝ) (K : Kernel X Y) : Prop :=
  IsMarkovKernel K ∧
    ∃ A B : ℝ, ∀ x, Integrable cY (K x) ∧ ∫ y, cY y ∂(K x) < A * cX x + B

/-- Characteristic formula for `IsCXBoundedKernel`. -/
theorem isCXBoundedKernel_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (cX : X → ℝ) (cY : Y → ℝ) (K : Kernel X Y) :
    IsCXBoundedKernel cX cY K ↔
      IsMarkovKernel K ∧
        ∃ A B : ℝ, ∀ x, Integrable cY (K x) ∧ ∫ y, cY y ∂(K x) < A * cX x + B := by
  rfl

/-- Unfolding equivalence for `IsCXBoundedKernel`. -/
@[simp, grind =]
theorem isCXBoundedKernel_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {cX : X → ℝ} {cY : Y → ℝ} {K : Kernel X Y} :
    IsCXBoundedKernel cX cY K ↔
      IsMarkovKernel K ∧
        ∃ A B : ℝ, ∀ x, Integrable cY (K x) ∧ ∫ y, cY y ∂(K x) < A * cX x + B := by
  rfl

/-- If `c` is a measurable nonnegative cost satisfying `c(x, y) ≤ cX(x) + cY(y)` with `cY`
measurable, `μ ∈ 𝒫_c(X)`, and `K` is a `c_X`-bounded Markov kernel, then the joint plan `μ ⊗ₘ K`
has finite Kantorovich cost and the pushed-forward measure `K ∘ₘ μ` belongs to `𝒫_c(Y)`. -/
theorem kantorovichFunctional_ne_top_and_mem_probWithMoment_of_isCXBoundedKernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_meas : Measurable c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    (hcY_meas : Measurable cY) {μ : Measure X} {K : Kernel X Y}
    (hμ : μ ∈ ProbWithMoment cX) (hK : IsCXBoundedKernel cX cY K) :
    kantorovichFunctional c (μ ⊗ₘ K) ≠ ⊤ ∧ (K ∘ₘ μ) ∈ ProbWithMoment cY := by
  obtain ⟨hMarkov, A, B, hK_bound⟩ := hK
  obtain ⟨hμ_prob, hμ_cX⟩ := mem_probWithMoment_iff.1 hμ
  have hne : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₀⟩ := hne
  have hcY_lower : ∀ y, -cX x₀ ≤ cY y := fun y ↦ by
    linarith [hc_nn (x₀, y), hc_le x₀ y]
  have hcY_abs_le : ∀ y, |cY y| ≤ (cY y + cX x₀) + |cX x₀| := fun y ↦ by
    have hnn : 0 ≤ cY y + cX x₀ := by linarith [hcY_lower y]
    calc
      |cY y| = |(cY y + cX x₀) - cX x₀| := by ring_nf
      _ ≤ |cY y + cX x₀| + |cX x₀| := abs_sub _ _
      _ = (cY y + cX x₀) + |cX x₀| := by rw [abs_of_nonneg hnn]
  let U : X → ℝ := fun x ↦ |A| * |cX x| + (|B| + cX x₀ + |cX x₀|)
  have hU_int : Integrable U μ :=
    (hμ_cX.abs.const_mul |A|).add (integrable_const (|B| + cX x₀ + |cX x₀|))
  have hKx_abs_le : ∀ x, ∫⁻ y, ENNReal.ofReal |cY y| ∂(K x) ≤ ENNReal.ofReal (U x) := by
    intro x
    have : IsProbabilityMeasure (K x) := hMarkov.isProbabilityMeasure x
    have h1_int : Integrable (fun y ↦ cY y + cX x₀) (K x) :=
      (hK_bound x).1.add (integrable_const (cX x₀))
    have hshift_int : Integrable (fun y ↦ (cY y + cX x₀) + |cX x₀|) (K x) :=
      h1_int.add (integrable_const |cX x₀|)
    have hshift_nn : ∀ y, 0 ≤ (cY y + cX x₀) + |cX x₀| := fun y ↦ by
      linarith [hcY_lower y, abs_nonneg (cX x₀)]
    calc
      ∫⁻ y, ENNReal.ofReal |cY y| ∂(K x)
          ≤ ∫⁻ y, ENNReal.ofReal ((cY y + cX x₀) + |cX x₀|) ∂(K x) :=
        lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hcY_abs_le y)
      _ = ENNReal.ofReal (∫ y, ((cY y + cX x₀) + |cX x₀|) ∂(K x)) :=
        (ofReal_integral_eq_lintegral_ofReal hshift_int (ae_of_all _ hshift_nn)).symm
      _ ≤ ENNReal.ofReal (U x) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hint_split : ∫ y, ((cY y + cX x₀) + |cX x₀|) ∂(K x) =
            (∫ y, cY y ∂(K x)) + cX x₀ + |cX x₀| := by
          calc
            ∫ y, ((cY y + cX x₀) + |cX x₀|) ∂(K x)
                = (∫ y, (cY y + cX x₀) ∂(K x)) + ∫ _, |cX x₀| ∂(K x) :=
              integral_add h1_int (integrable_const |cX x₀|)
            _ = ((∫ y, cY y ∂(K x)) + ∫ _, cX x₀ ∂(K x)) + ∫ _, |cX x₀| ∂(K x) := by
              rw [integral_add (hK_bound x).1 (integrable_const (cX x₀))]
            _ = (∫ y, cY y ∂(K x)) + cX x₀ + |cX x₀| := by
              simp [integral_const]
        rw [hint_split]
        have hAB : A * cX x + B ≤ |A| * |cX x| + |B| := by
          calc
            A * cX x + B ≤ |A * cX x + B| := le_abs_self _
            _ ≤ |A * cX x| + |B| := abs_add_le _ _
            _ = |A| * |cX x| + |B| := by rw [abs_mul]
        dsimp [U]
        linarith [(hK_bound x).2, hAB]
  have hcY_bind_int : Integrable cY (K ∘ₘ μ) := by
    refine ⟨hcY_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : (fun y ↦ ‖cY y‖ₑ) = fun y ↦ ENNReal.ofReal |cY y| := by
      ext y
      rw [Real.eNorm_eq_ofReal_abs]
    rw [henorm, Measure.lintegral_bind K.aemeasurable (by fun_prop)]
    exact lt_of_le_of_lt (lintegral_mono hKx_abs_le) hU_int.lintegral_lt_top
  have hbind_mem : (K ∘ₘ μ) ∈ ProbWithMoment cY :=
    mem_probWithMoment_iff.2 ⟨inferInstance, hcY_bind_int⟩
  have hcoup : TauCeti.IsCoupling (μ ⊗ₘ K) μ (K ∘ₘ μ) := TauCeti.isCoupling_compProd μ K
  have hcost_fin : kantorovichFunctional c (μ ⊗ₘ K) ≠ ⊤ := by
    have hsum_int : Integrable (fun z : X × Y ↦ cX z.1 + cY z.2) (μ ⊗ₘ K) :=
      hcoup.integrable_add_split hμ_cX hcY_bind_int
    have hc_int : Integrable c (μ ⊗ₘ K) := by
      refine hsum_int.abs.mono' hc_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hc_nn z)]
      exact (hc_le z.1 z.2).trans (le_abs_self _)
    rw [← ofReal_integral_eq_kantorovichFunctional hc_nn hc_int]
    exact ENNReal.ofReal_ne_top
  exact ⟨hcost_fin, hbind_mem⟩

/-- Scoped optimality corollary for `c_X`-bounded kernels: if `K` is both `c_X`-bounded and an
optimal transport kernel on `S`, and `μ ∈ S ∩ 𝒫_c(X)`, then `μ ⊗ₘ K` is an optimal coupling between
`μ` and `K ∘ₘ μ` with `(K ∘ₘ μ) ∈ 𝒫_c(Y)`. -/
theorem isOptimalCoupling_of_isCXBoundedKernelOn {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_meas : Measurable c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    (hcY_meas : Measurable cY) {μ : Measure X} {K : Kernel X Y} {S : Set (Measure X)}
    (hμ : μ ∈ ProbWithMoment cX) (hμS : μ ∈ S) (hK_bdd : IsCXBoundedKernel cX cY K)
    (hK_opt : IsOptimalTransportKernelOn (ennrealCost c) K S) :
    kantorovichFunctional c (μ ⊗ₘ K) ≠ ⊤ ∧
      (K ∘ₘ μ) ∈ ProbWithMoment cY ∧
      TauCeti.IsOptimalCoupling (ennrealCost c) (μ ⊗ₘ K) μ (K ∘ₘ μ) := by
  have : IsMarkovKernel K := hK_bdd.1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_mem_probWithMoment hμ
  obtain ⟨hcost, hmem⟩ :=
    kantorovichFunctional_ne_top_and_mem_probWithMoment_of_isCXBoundedKernel
      hc_meas hc_nn hc_le hcY_meas hμ hK_bdd
  have htc : TauCeti.transportCost (ennrealCost c) μ (K ∘ₘ μ) ≠ ⊤ := by
    have hcost' : ∫⁻ z, ennrealCost c z ∂(μ ⊗ₘ K) ≠ ⊤ := by
      rwa [← kantorovichFunctional_def]
    exact ne_top_of_le_ne_top hcost'
      (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_compProd μ K) (ennrealCost c))
  exact ⟨hcost, hmem, hK_opt.2 μ hμS htc⟩

/-- Global optimality corollary for `c_X`-bounded optimal transport kernels on `μ ∈ 𝒫_c(X)`. -/
theorem isOptimalCoupling_of_isCXBoundedKernel {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_meas : Measurable c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    (hcY_meas : Measurable cY) {μ : Measure X} {K : Kernel X Y}
    (hμ : μ ∈ ProbWithMoment cX) (hK_bdd : IsCXBoundedKernel cX cY K)
    (hK_opt : IsOptimalTransportKernel (ennrealCost c) K) :
    kantorovichFunctional c (μ ⊗ₘ K) ≠ ⊤ ∧
      (K ∘ₘ μ) ∈ ProbWithMoment cY ∧
      TauCeti.IsOptimalCoupling (ennrealCost c) (μ ⊗ₘ K) μ (K ∘ₘ μ) :=
  isOptimalCoupling_of_isCXBoundedKernelOn hc_meas hc_nn hc_le hcY_meas hμ trivial hK_bdd hK_opt

/-! ### Subsection 4.2: `ACP^b_c(μ)` and the Coupling-Associated Kernel `K^γ` -/

/-- The family `𝒜𝒞𝒫^b_c(μ)` of probability measures `η ∈ 𝒫_c(X)` that are absolutely continuous
with respect to `μ` with essentially bounded Radon–Nikodym derivative `(dη/dμ)(x) < M`. -/
def ACPBoundedMoment {X : Type*} [MeasurableSpace X] (cX : X → ℝ) (μ : Measure X) :
    Set (Measure X) :=
  {η | η ∈ ProbWithMoment cX ∧ η ≪ μ ∧ ∃ M : ℝ, ∀ᵐ x ∂μ, (η.rnDeriv μ x).toReal < M}

/-- Characteristic set-builder formula for `ACPBoundedMoment`. -/
theorem acpBoundedMoment_def {X : Type*} [MeasurableSpace X] (cX : X → ℝ) (μ : Measure X) :
    ACPBoundedMoment cX μ =
      {η | η ∈ ProbWithMoment cX ∧ η ≪ μ ∧ ∃ M : ℝ, ∀ᵐ x ∂μ, (η.rnDeriv μ x).toReal < M} := by
  rfl

/-- Membership equivalence for `ACPBoundedMoment`. -/
@[simp, grind =]
theorem mem_acpBoundedMoment_iff {X : Type*} [MeasurableSpace X] {cX : X → ℝ} {μ η : Measure X} :
    η ∈ ACPBoundedMoment cX μ ↔
      η ∈ ProbWithMoment cX ∧ η ≪ μ ∧ ∃ M : ℝ, ∀ᵐ x ∂μ, (η.rnDeriv μ x).toReal < M := by
  rfl

/-- Disintegration–density bridge (`η ⊙ K^γ = (dη/dμ)(x) γ(dx, dy)`): for a finite coupling `γ` of
`μ` and `ν` on a standard Borel target space `Y` and any finite measure `η ≪ μ`, composing `η`
with `γ.condKernel` equals `pushedCoupling γ μ η`. -/
theorem compProd_condKernel_eq_pushedCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {γ : Measure (X × Y)} {μ η : Measure X} {ν : Measure Y}
    [IsFiniteMeasure γ] [IsFiniteMeasure η] (hγ : TauCeti.IsCoupling γ μ ν) (hημ : η ≪ μ) :
    η ⊗ₘ γ.condKernel = pushedCoupling γ μ η := by
  have : IsFiniteMeasure μ := by rw [← hγ.fst_eq]; infer_instance
  calc
    η ⊗ₘ γ.condKernel = (μ.withDensity (η.rnDeriv μ)) ⊗ₘ γ.condKernel := by
      rw [Measure.withDensity_rnDeriv_eq η μ hημ]
    _ = (μ ⊗ₘ γ.condKernel).withDensity (fun z ↦ η.rnDeriv μ z.1) :=
      Measure.withDensity_compProd (η.measurable_rnDeriv μ)
    _ = pushedCoupling γ μ η := by
      rw [hγ.compProd_condKernel, pushedCoupling_def]

/-- Marginal pushforward bridge (`η K^γ = (proj_Y)_# ((dη/dμ)(x) γ(dx, dy))`): for a finite
coupling `γ` of `μ` and `ν` on a standard Borel target space `Y` and any finite measure `η ≪ μ`,
`γ.condKernel ∘ₘ η` equals `(pushedCoupling γ μ η).snd`. -/
theorem bind_condKernel_eq_snd_pushedCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {γ : Measure (X × Y)} {μ η : Measure X} {ν : Measure Y}
    [IsFiniteMeasure γ] [IsFiniteMeasure η] (hγ : TauCeti.IsCoupling γ μ ν) (hημ : η ≪ μ) :
    γ.condKernel ∘ₘ η = (pushedCoupling γ μ η).snd := by
  rw [← Measure.snd_compProd, compProd_condKernel_eq_pushedCoupling hγ hημ]

/-- Whenever a finite coupling `γ` of `μ` and `ν` on Polish Borel spaces has `c`-cyclically
monotone support for a nonnegative continuous real cost `c`, its regular conditional kernel
`γ.condKernel` is an optimal transport kernel on all finite measures `η ≪ μ`. -/
theorem isOptimalTransportKernelOn_condKernel_of_isCyclicallyMonotone_support {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y] {c : X × Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) {γ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} [IsFiniteMeasure γ] (hγ : TauCeti.IsCoupling γ μ ν)
    (hsupp : TauCeti.IsCyclicallyMonotone c γ.support) :
    IsOptimalTransportKernelOn (ennrealCost c) γ.condKernel {η | η ≪ μ} := by
  refine ⟨inferInstance, fun η hημ _ _ ↦ ?_⟩
  have hcomp_eq : η ⊗ₘ γ.condKernel = pushedCoupling γ μ η :=
    compProd_condKernel_eq_pushedCoupling hγ hημ
  have hac_γ : η ⊗ₘ γ.condKernel ≪ γ :=
    hcomp_eq ▸ pushedCoupling_absolutelyContinuous γ μ η
  have hsupp_enn : TauCeti.IsCyclicallyMonotone (ennrealCost c) γ.support := by
    rw [ennrealCost_def]
    exact (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).2 hsupp
  have hae : ∀ᵐ z ∂(η ⊗ₘ γ.condKernel), z ∈ γ.support :=
    hac_γ.ae_le Measure.support_mem_ae
  exact isOptimalCoupling_finite_of_isCyclicallyMonotone
    (measurable_ennrealCost hc_cont.measurable) (ennrealCost_ne_top c)
    (TauCeti.isCoupling_compProd η γ.condKernel) hsupp_enn hae

/-- If `γ` is a finite optimal coupling of finite Kantorovich cost for a nonnegative continuous
real cost `c` on Polish Borel spaces, then `γ.condKernel` is an optimal transport kernel on all
finite measures `η ≪ μ`. -/
theorem isOptimalTransportKernelOn_condKernel {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [PolishSpace Y] [BorelSpace Y] [Nonempty Y] {c : X × Y → ℝ} (hc_cont : Continuous c)
    (hc_nn : ∀ z, 0 ≤ c z) {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure γ] (hγ : TauCeti.IsOptimalCoupling (ennrealCost c) γ μ ν)
    (hfin : kantorovichFunctional c γ ≠ ⊤) :
    IsOptimalTransportKernelOn (ennrealCost c) γ.condKernel {η | η ≪ μ} := by
  have : IsFiniteMeasure μ := by rw [← hγ.toIsCoupling.fst_eq]; infer_instance
  have hfin' : ∫⁻ z, ennrealCost c z ∂γ ≠ ⊤ := by rwa [← kantorovichFunctional_def]
  have htc : TauCeti.transportCost (ennrealCost c) μ ν ≠ ⊤ := hγ.lintegral_eq ▸ hfin'
  have hsupp_enn : TauCeti.IsCyclicallyMonotone (ennrealCost c) γ.support :=
    isCyclicallyMonotone_support_of_isOptimalCoupling_finite (continuous_ennrealCost hc_cont) hγ htc
  have hsupp_real : TauCeti.IsCyclicallyMonotone c γ.support := by
    rw [ennrealCost_def] at hsupp_enn
    exact (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).1 hsupp_enn
  exact isOptimalTransportKernelOn_condKernel_of_isCyclicallyMonotone_support
    hc_cont hc_nn hγ.toIsCoupling hsupp_real

/-- If `γ` is an optimal coupling between `μ ∈ 𝒫_c(X)` and `ν ∈ 𝒫_c(Y)` on Polish Borel spaces for
a nonnegative continuous cost `c(x, y) ≤ cX(x) + cY(y)`, then `γ.condKernel` is an optimal
transport kernel on `ACPBoundedMoment cX μ`, and for every `η ∈ ACPBoundedMoment cX μ` the plan
`η ⊗ₘ γ.condKernel` has finite Kantorovich cost, is optimal between `η` and `γ.condKernel ∘ₘ η`,
and sends `η` into `𝒫_c(Y)`. -/
theorem condKernel_optimal_and_mem_probWithMoment_on_acpBoundedMoment {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y]
    {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)} [IsFiniteMeasure γ]
    (hμ : μ ∈ ProbWithMoment cX) (hν : ν ∈ ProbWithMoment cY)
    (hγ : TauCeti.IsOptimalCoupling (ennrealCost c) γ μ ν) :
    IsOptimalTransportKernelOn (ennrealCost c) γ.condKernel (ACPBoundedMoment cX μ) ∧
      ∀ η ∈ ACPBoundedMoment cX μ,
        kantorovichFunctional c (η ⊗ₘ γ.condKernel) ≠ ⊤ ∧
          TauCeti.IsOptimalCoupling (ennrealCost c) (η ⊗ₘ γ.condKernel) η (γ.condKernel ∘ₘ η) ∧
          (γ.condKernel ∘ₘ η) ∈ ProbWithMoment cY := by
  obtain ⟨hμ_prob, hμ_cX⟩ := mem_probWithMoment_iff.1 hμ
  obtain ⟨_, hν_cY⟩ := mem_probWithMoment_iff.1 hν
  have hγ_fin : kantorovichFunctional c γ ≠ ⊤ := by
    rw [kantorovichFunctional_def]
    have hx_m : AEMeasurable (fun x ↦ ENNReal.ofReal |cX x|) μ :=
      hμ_cX.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hy_m : AEMeasurable (fun y ↦ ENNReal.ofReal |cY y|) ν :=
      hν_cY.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hx_γ : AEMeasurable (fun z : X × Y ↦ ENNReal.ofReal |cX z.1|) γ :=
      hx_m.comp_quasiMeasurePreserving hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving
    have hle : ∫⁻ z, ennrealCost c z ∂γ ≤
        (∫⁻ x, ENNReal.ofReal |cX x| ∂μ) + ∫⁻ y, ENNReal.ofReal |cY y| ∂ν := by
      calc
        ∫⁻ z, ennrealCost c z ∂γ
            ≤ ∫⁻ z, (ENNReal.ofReal |cX z.1| + ENNReal.ofReal |cY z.2|) ∂γ := by
          refine lintegral_mono fun z ↦ ?_
          rw [ennrealCost_apply]
          have hz : c z ≤ |cX z.1| + |cY z.2| :=
            (hc_le z.1 z.2).trans (add_le_add (le_abs_self _) (le_abs_self _))
          exact (ENNReal.ofReal_le_ofReal hz).trans ENNReal.ofReal_add_le
        _ = (∫⁻ z, ENNReal.ofReal |cX z.1| ∂γ) + ∫⁻ z, ENNReal.ofReal |cY z.2| ∂γ :=
          lintegral_add_left' hx_γ _
        _ = (∫⁻ x, ENNReal.ofReal |cX x| ∂μ) + ∫⁻ y, ENNReal.ofReal |cY y| ∂ν := by
          rw [hγ.toIsCoupling.lintegral_comp_fst hx_m, hγ.toIsCoupling.lintegral_comp_snd hy_m]
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨hμ_cX.abs.lintegral_lt_top.ne, hν_cY.abs.lintegral_lt_top.ne⟩) hle
  have hK_ac : IsOptimalTransportKernelOn (ennrealCost c) γ.condKernel {η | η ≪ μ} :=
    isOptimalTransportKernelOn_condKernel hc_cont hc_nn hγ hγ_fin
  have hK_acp : IsOptimalTransportKernelOn (ennrealCost c) γ.condKernel (ACPBoundedMoment cX μ) :=
    hK_ac.mono fun _ hη ↦ hη.2.1
  refine ⟨hK_acp, fun η ⟨hη_mom, hημ, M, hM⟩ ↦ ?_⟩
  have : IsProbabilityMeasure η := isProbabilityMeasure_of_mem_probWithMoment hη_mom
  obtain ⟨_, hω_fin, hω_opt⟩ :=
    isOptimalCoupling_pushedCoupling_of_rnDeriv_lt hc_cont hc_nn hc_le hμ hν hγ hη_mom hημ hM
  have hcomp_eq : η ⊗ₘ γ.condKernel = pushedCoupling γ μ η :=
    compProd_condKernel_eq_pushedCoupling hγ.toIsCoupling hημ
  have hbind_eq : γ.condKernel ∘ₘ η = (pushedCoupling γ μ η).snd :=
    bind_condKernel_eq_snd_pushedCoupling hγ.toIsCoupling hημ
  rw [← hcomp_eq] at hω_fin hω_opt
  rw [Measure.snd_compProd] at hω_opt
  have hω_le : pushedCoupling γ μ η ≤ ENNReal.ofReal M • γ := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have hrn_μ : ∀ᵐ x ∂μ, η.rnDeriv μ x ≤ ENNReal.ofReal M := by
      filter_upwards [Measure.rnDeriv_lt_top η μ, hM] with x hx_top hx_lt
      rw [← ENNReal.ofReal_toReal hx_top.ne]
      exact ENNReal.ofReal_le_ofReal hx_lt.le
    have hrn_γ := hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae hrn_μ
    calc
      pushedCoupling γ μ η s = ∫⁻ z in s, η.rnDeriv μ z.1 ∂γ := pushedCoupling_apply γ μ η hs
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal M ∂γ :=
        setLIntegral_mono_ae' hs (hrn_γ.mono fun _ hz _ ↦ hz)
      _ = (ENNReal.ofReal M • γ) s := by simp [lintegral_const]
  have hsnd_le : γ.condKernel ∘ₘ η ≤ ENNReal.ofReal M • ν := by
    rw [hbind_eq, ← hγ.toIsCoupling.snd_eq]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.snd_apply hs, smul_apply, smul_eq_mul, Measure.snd_apply hs]
    calc
      pushedCoupling γ μ η (Prod.snd ⁻¹' s)
          ≤ (ENNReal.ofReal M • γ) (Prod.snd ⁻¹' s) := hω_le (Prod.snd ⁻¹' s)
      _ = ENNReal.ofReal M * γ (Prod.snd ⁻¹' s) := by simp
  have hcY_int : Integrable cY (γ.condKernel ∘ₘ η) :=
    (hν_cY.smul_measure ENNReal.ofReal_ne_top).mono_measure hsnd_le
  exact ⟨hω_fin, hω_opt, mem_probWithMoment_iff.2 ⟨inferInstance, hcY_int⟩⟩

/-! ### Subsection 4.3: `c`-Cyclic Monotonic Compatibility -/

/-- Two measures `γ₁, γ₂` on `X × Y` are `c`-cyclically monotonically compatible (`c`-CM
compatible) if the union `γ₁.support ∪ γ₂.support` of their topological supports is `c`-cyclically
monotone. -/
def AreCCMCompatible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ) (γ₁ γ₂ : Measure (X × Y)) : Prop :=
  TauCeti.IsCyclicallyMonotone c (γ₁.support ∪ γ₂.support)

/-- Characteristic formula for `AreCCMCompatible`. -/
theorem areCCMCompatible_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ) (γ₁ γ₂ : Measure (X × Y)) :
    AreCCMCompatible c γ₁ γ₂ ↔
      TauCeti.IsCyclicallyMonotone c (γ₁.support ∪ γ₂.support) := by
  rfl

/-- Unfolding equivalence for `AreCCMCompatible`. -/
@[simp, grind =]
theorem areCCMCompatible_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {c : X × Y → ℝ} {γ₁ γ₂ : Measure (X × Y)} :
    AreCCMCompatible c γ₁ γ₂ ↔
      TauCeti.IsCyclicallyMonotone c (γ₁.support ∪ γ₂.support) := by
  rfl

/-- Symmetry of `AreCCMCompatible`. -/
@[symm]
theorem AreCCMCompatible.symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {c : X × Y → ℝ} {γ₁ γ₂ : Measure (X × Y)}
    (h : AreCCMCompatible c γ₁ γ₂) : AreCCMCompatible c γ₂ γ₁ := by
  rwa [areCCMCompatible_iff, union_comm]

/-- Equivalence between `AreCCMCompatible c γ₁ γ₂` and `c`-cyclic monotonicity of
`(γ₁ + γ₂).support`. -/
theorem areCCMCompatible_iff_support_add {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {c : X × Y → ℝ} {γ₁ γ₂ : Measure (X × Y)} :
    AreCCMCompatible c γ₁ γ₂ ↔ TauCeti.IsCyclicallyMonotone c (γ₁ + γ₂).support := by
  rw [areCCMCompatible_iff, Measure.support_add]

/-- Scoped compatibility theorem: if `K` is an optimal transport kernel on `S` for a nonnegative
continuous cost `c` on Polish Borel spaces and `μ₁ + μ₂ ∈ S` (or `(1 / 2 : ℝ≥0∞) • (μ₁ + μ₂) ∈ S`),
then finite-cost plans `μ₁ ⊗ₘ K` and `μ₂ ⊗ₘ K` are `c`-CM compatible. -/
theorem areCCMCompatible_compProd_of_isOptimalTransportKernelOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] {c : X × Y → ℝ} (hc_cont : Continuous c)
    (hc_nn : ∀ z, 0 ≤ c z) {K : Kernel X Y} {S : Set (Measure X)}
    (hK : IsOptimalTransportKernelOn (ennrealCost c) K S)
    {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hmem : μ₁ + μ₂ ∈ S ∨ (1 / 2 : ℝ≥0∞) • (μ₁ + μ₂) ∈ S)
    (hfin₁ : kantorovichFunctional c (μ₁ ⊗ₘ K) ≠ ⊤)
    (hfin₂ : kantorovichFunctional c (μ₂ ⊗ₘ K) ≠ ⊤) :
    AreCCMCompatible c (μ₁ ⊗ₘ K) (μ₂ ⊗ₘ K) := by
  have : IsMarkovKernel K := hK.1
  have hsum_fin : kantorovichFunctional c ((μ₁ + μ₂) ⊗ₘ K) ≠ ⊤ := by
    rw [Measure.compProd_add_left, kantorovichFunctional_add]
    exact ENNReal.add_ne_top.2 ⟨hfin₁, hfin₂⟩
  rcases hmem with hsumS | havgS
  · have hsum_fin' : ∫⁻ z, ennrealCost c z ∂((μ₁ + μ₂) ⊗ₘ K) ≠ ⊤ := by
      rwa [← kantorovichFunctional_def]
    have htc : TauCeti.transportCost (ennrealCost c) (μ₁ + μ₂) (K ∘ₘ (μ₁ + μ₂)) ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_fin'
        (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_compProd (μ₁ + μ₂) K)
          (ennrealCost c))
    have hopt := hK.2 (μ₁ + μ₂) hsumS htc
    have hsupp_enn := isCyclicallyMonotone_support_of_isOptimalCoupling_finite
      (continuous_ennrealCost hc_cont) hopt htc
    rw [Measure.compProd_add_left, Measure.support_add, ennrealCost_def] at hsupp_enn
    exact (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).1 hsupp_enn
  · set μ₃ : Measure X := (1 / 2 : ℝ≥0∞) • (μ₁ + μ₂)
    have hhalf_ne0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hhalf_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have : IsFiniteMeasure μ₃ :=
      ⟨by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top hhalf_top.lt_top (measure_lt_top (μ₁ + μ₂) Set.univ)⟩
    have hμ₃_fin : kantorovichFunctional c (μ₃ ⊗ₘ K) ≠ ⊤ := by
      dsimp [μ₃]
      rw [Measure.compProd_smul_left, kantorovichFunctional_smul]
      exact ENNReal.mul_ne_top hhalf_top hsum_fin
    have hμ₃_fin' : ∫⁻ z, ennrealCost c z ∂(μ₃ ⊗ₘ K) ≠ ⊤ := by
      rwa [← kantorovichFunctional_def]
    have htc₃ : TauCeti.transportCost (ennrealCost c) μ₃ (K ∘ₘ μ₃) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ₃_fin'
        (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_compProd μ₃ K) (ennrealCost c))
    have hopt₃ := hK.2 μ₃ havgS htc₃
    have hsupp₃_enn := isCyclicallyMonotone_support_of_isOptimalCoupling_finite
      (continuous_ennrealCost hc_cont) hopt₃ htc₃
    rw [ennrealCost_def] at hsupp₃_enn
    have hsub : (μ₁ ⊗ₘ K).support ∪ (μ₂ ⊗ₘ K).support ⊆ (μ₃ ⊗ₘ K).support := by
      rw [← Measure.support_add, ← Measure.compProd_add_left]
      have hac : (μ₁ + μ₂) ⊗ₘ K ≪ μ₃ ⊗ₘ K := by
        dsimp [μ₃]
        rw [Measure.compProd_smul_left]
        exact Measure.absolutelyContinuous_smul hhalf_ne0
      exact hac.support_mono
    exact ((TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).1 hsupp₃_enn).mono hsub

/-- Global compatibility theorem: if `K` is an optimal transport kernel for a nonnegative
continuous cost `c` on Polish Borel spaces, then any two finite-cost plans `μ₁ ⊗ₘ K` and `μ₂ ⊗ₘ K`
generated by finite measures `μ₁, μ₂` are `c`-CM compatible. -/
theorem areCCMCompatible_compProd_of_isOptimalTransportKernel {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] {c : X × Y → ℝ} (hc_cont : Continuous c)
    (hc_nn : ∀ z, 0 ≤ c z) {K : Kernel X Y} (hK : IsOptimalTransportKernel (ennrealCost c) K)
    {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hfin₁ : kantorovichFunctional c (μ₁ ⊗ₘ K) ≠ ⊤)
    (hfin₂ : kantorovichFunctional c (μ₂ ⊗ₘ K) ≠ ⊤) :
    AreCCMCompatible c (μ₁ ⊗ₘ K) (μ₂ ⊗ₘ K) :=
  areCCMCompatible_compProd_of_isOptimalTransportKernelOn hc_cont hc_nn hK (Or.inl trivial)
    hfin₁ hfin₂

/-! ### Subsection 4.3: Joint Kernel Realization under Mutually Singular / Disjoint `X`-Supports -/

/-- Simultaneous disintegration of finite measures with mutually singular first marginals: if
`γ₁, γ₂` are finite measures on `X × Y` (`Y` standard Borel and nonempty) satisfying
`γ₁.fst ⟂ₘ γ₂.fst`, then `(γ₁ + γ₂).condKernel` simultaneously reconstructs both `γ₁` and `γ₂` from
their first marginals. -/
theorem compProd_add_condKernel_of_mutuallySingular {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {γ₁ γ₂ : Measure (X × Y)}
    [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₂] (hperp : γ₁.fst ⟂ₘ γ₂.fst) :
    γ₁.fst ⊗ₘ (γ₁ + γ₂).condKernel = γ₁ ∧ γ₂.fst ⊗ₘ (γ₁ + γ₂).condKernel = γ₂ := by
  have aux : ∀ {ρ₁ ρ₂ : Measure (X × Y)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      ρ₁.fst ⟂ₘ ρ₂.fst → ρ₁.fst ⊗ₘ (ρ₁ + ρ₂).condKernel = ρ₁ := by
    intro ρ₁ ρ₂ _ _ hms
    let s : Set X := hms.nullSet
    have hs : MeasurableSet s := hms.measurableSet_nullSet
    have hρ₁s : ρ₁.fst s = 0 := hms.measure_nullSet
    have hρ₂sc : ρ₂.fst sᶜ = 0 := hms.measure_compl_nullSet
    have hsum_coup : TauCeti.IsCoupling (ρ₁ + ρ₂) (ρ₁.fst + ρ₂.fst) (ρ₁.snd + ρ₂.snd) :=
      ⟨Measure.fst_add, Measure.snd_add⟩
    have hac : ρ₁.fst ≪ ρ₁.fst + ρ₂.fst := Measure.AbsolutelyContinuous.rfl.add_right ρ₂.fst
    rw [compProd_condKernel_eq_pushedCoupling hsum_coup hac]
    have hpush_fin : IsFiniteMeasure (pushedCoupling (ρ₁ + ρ₂) (ρ₁.fst + ρ₂.fst) ρ₁.fst) :=
      (isCoupling_pushedCoupling hsum_coup hac).isFiniteMeasure
    refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
    have hρ₁_prod_s : ρ₁ ((A ∩ s) ×ˢ B) = 0 := by
      refine measure_mono_null (Set.prod_mono inter_subset_right (subset_univ B)) ?_
      rw [prod_univ, ← Measure.fst_apply hs, hρ₁s]
    have hρ₂_prod_sc : ρ₂ ((A ∩ sᶜ) ×ˢ B) = 0 := by
      refine measure_mono_null (Set.prod_mono inter_subset_right (subset_univ B)) ?_
      rw [prod_univ, ← Measure.fst_apply hs.compl, hρ₂sc]
    have hrn_sc : ρ₁.fst.rnDeriv (ρ₁.fst + ρ₂.fst) =ᵐ[ρ₁.fst.restrict sᶜ] 1 := by
      have h1 : ρ₁.fst.rnDeriv (ρ₁.fst + ρ₂.fst) =ᵐ[ρ₁.fst] ρ₁.fst.rnDeriv ρ₁.fst :=
        Measure.rnDeriv_add_right_of_mutuallySingular hms
      exact ae_restrict_of_ae (h1.trans (Measure.rnDeriv_self ρ₁.fst))
    have hpush_s : pushedCoupling (ρ₁ + ρ₂) (ρ₁.fst + ρ₂.fst) ρ₁.fst ((A ∩ s) ×ˢ B) = 0 := by
      refine measure_mono_null (Set.prod_mono inter_subset_right (subset_univ B)) ?_
      rw [prod_univ, ← Measure.fst_apply hs, fst_pushedCoupling hsum_coup hac, hρ₁s]
    have hpush_sc :
        pushedCoupling (ρ₁ + ρ₂) (ρ₁.fst + ρ₂.fst) ρ₁.fst ((A ∩ sᶜ) ×ˢ B) =
          ρ₁ ((A ∩ sᶜ) ×ˢ B) := by
      have hrect_m : MeasurableSet ((A ∩ sᶜ) ×ˢ B) := (hA.inter hs.compl).prod hB
      rw [pushedCoupling_apply _ _ _ hrect_m, Measure.restrict_add, lintegral_add_measure]
      have hρ₂_zero : ∫⁻ z in (A ∩ sᶜ) ×ˢ B, ρ₁.fst.rnDeriv (ρ₁.fst + ρ₂.fst) z.1 ∂ρ₂ = 0 := by
        rw [setLIntegral_measure_zero _ _ hρ₂_prod_sc]
      rw [hρ₂_zero, add_zero]
      have hrn_ρ₁ : ∀ᵐ z ∂(ρ₁.restrict ((A ∩ sᶜ) ×ˢ B)),
          ρ₁.fst.rnDeriv (ρ₁.fst + ρ₂.fst) z.1 = 1 := by
        have hrn_all : ∀ᵐ x ∂ρ₁.fst, x ∈ sᶜ → ρ₁.fst.rnDeriv (ρ₁.fst + ρ₂.fst) x = 1 :=
          (ae_restrict_iff' hs.compl).1 hrn_sc
        have hrn_pull : ∀ᵐ z ∂ρ₁, z.1 ∈ sᶜ → ρ₁.fst.rnDeriv (ρ₁.fst + ρ₂.fst) z.1 = 1 :=
          (MeasurePreserving.mk measurable_fst rfl :
            MeasurePreserving Prod.fst ρ₁ ρ₁.fst).quasiMeasurePreserving.ae hrn_all
        rw [ae_restrict_iff' hrect_m]
        filter_upwards [hrn_pull] with z hz hz_mem
        exact hz hz_mem.1.2
      calc
        ∫⁻ z in (A ∩ sᶜ) ×ˢ B, ρ₁.fst.rnDeriv (ρ₁.fst + ρ₂.fst) z.1 ∂ρ₁
            = ∫⁻ _ in (A ∩ sᶜ) ×ˢ B, (1 : ℝ≥0∞) ∂ρ₁ := lintegral_congr_ae hrn_ρ₁
        _ = ρ₁ ((A ∩ sᶜ) ×ˢ B) := by simp
    have hsplit : A ×ˢ B = ((A ∩ s) ×ˢ B) ∪ ((A ∩ sᶜ) ×ˢ B) := by
      rw [← union_prod, inter_union_compl]
    have hdisj : Disjoint ((A ∩ s) ×ˢ B) ((A ∩ sᶜ) ×ˢ B) :=
      Set.disjoint_iff.2 fun z ⟨hz1, hz2⟩ ↦ hz2.1.2 hz1.1.2
    rw [hsplit, measure_union hdisj ((hA.inter hs.compl).prod hB),
      measure_union hdisj ((hA.inter hs.compl).prod hB), hpush_s, hpush_sc, hρ₁_prod_s]
  have h1 := aux hperp
  refine ⟨h1, ?_⟩
  have hsum : (γ₁ + γ₂).fst ⊗ₘ (γ₁ + γ₂).condKernel = γ₁ + γ₂ :=
    Measure.disintegrate (γ₁ + γ₂) (γ₁ + γ₂).condKernel
  rw [Measure.fst_add, Measure.compProd_add_left, h1] at hsum
  ext s hs
  have hs_eq : γ₁ s + (γ₂.fst ⊗ₘ (γ₁ + γ₂).condKernel) s = γ₁ s + γ₂ s := by
    simpa only [add_apply] using congrArg (fun ρ : Measure (X × Y) ↦ ρ s) hsum
  exact (ENNReal.add_right_inj (measure_ne_top γ₁ s)).1 hs_eq

/-- Disjoint topological supports on a hereditarily Lindelöf Borel space imply mutual singularity
of the measures. -/
theorem mutuallySingular_of_disjoint_support {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₁ μ₂ : Measure X} (hdisj : Disjoint μ₁.support μ₂.support) :
    μ₁ ⟂ₘ μ₂ := by
  refine ⟨μ₁.supportᶜ, Measure.isClosed_support.isOpen_compl.measurableSet,
    Measure.measure_compl_support, measure_mono_null ?_ (Measure.measure_compl_support (μ := μ₂))⟩
  rw [compl_compl]
  exact hdisj.subset_compl_right

/-- Joint optimal transport kernel realization under disjoint `X`-supports: if `γ₁, γ₂` are finite
measures on `X × Y` (`X, Y` Polish Borel spaces, `Y` nonempty) that are `c`-CM compatible for a
nonnegative continuous cost `c` and have disjoint `X`-supports `γ₁.fst.support` and
`γ₂.fst.support`, then there exist a Markov kernel `K` (`= (γ₁ + γ₂).condKernel`) and finite
marginals `μ₁ = γ₁.fst` and `μ₂ = γ₂.fst` such that `K` is an optimal transport kernel on all
finite measures `η ≪ μ₁ + μ₂` and `μ₁ ⊗ₘ K = γ₁`, `μ₂ ⊗ₘ K = γ₂`. -/
theorem exists_optimalTransportKernelOn_of_disjoint_fst_support {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y] {c : X × Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) {γ₁ γ₂ : Measure (X × Y)}
    [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₂] (hcompat : AreCCMCompatible c γ₁ γ₂)
    (hdisj : Disjoint γ₁.fst.support γ₂.fst.support) :
    ∃ K : Kernel X Y,
      IsOptimalTransportKernelOn (ennrealCost c) K {η | η ≪ γ₁.fst + γ₂.fst} ∧
        γ₁.fst ⊗ₘ K = γ₁ ∧ γ₂.fst ⊗ₘ K = γ₂ := by
  refine ⟨(γ₁ + γ₂).condKernel, ?_, ?_⟩
  · have hsum_coup : TauCeti.IsCoupling (γ₁ + γ₂) (γ₁.fst + γ₂.fst) (γ₁.snd + γ₂.snd) :=
      ⟨Measure.fst_add, Measure.snd_add⟩
    have hsupp_sum : TauCeti.IsCyclicallyMonotone c (γ₁ + γ₂).support :=
      areCCMCompatible_iff_support_add.1 hcompat
    exact isOptimalTransportKernelOn_condKernel_of_isCyclicallyMonotone_support
      hc_cont hc_nn hsum_coup hsupp_sum
  · exact compProd_add_condKernel_of_mutuallySingular (mutuallySingular_of_disjoint_support hdisj)

/-! ### Subsection 4.3: Dirac Non-Existence Obstruction for Overlapping `X`-Supports -/

/-- Two Dirac couplings `δ_{(x, y₁)}` and `δ_{(x, y₂)}` with a shared source point `x` are
`c`-CM compatible for every real cost `c` (on `T1` spaces), because permuting targets of pairs all
sharing the first coordinate `x` leaves `∑ᵢ c(x, y_{σ(i)}) = ∑ᵢ c(x, yᵢ)` unchanged. -/
theorem areCCMCompatible_dirac {X Y : Type*} [TopologicalSpace X] [T1Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [T1Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (c : X × Y → ℝ) (x : X) (y₁ y₂ : Y) :
    AreCCMCompatible c (Measure.dirac (x, y₁)) (Measure.dirac (x, y₂)) := by
  have hsub : ∀ z₀ : X × Y, (Measure.dirac z₀).support ⊆ {z₀} := fun z₀ ↦
    Measure.support_subset_of_isClosed isClosed_singleton
      (ae_iff.2 (by simp))
  have hunion_sub :
      (Measure.dirac (x, y₁)).support ∪ (Measure.dirac (x, y₂)).support ⊆
        {(x, y₁), (x, y₂)} := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (mem_singleton_iff.1 (hsub (x, y₁) hz))
    · exact Or.inr (mem_singleton_iff.1 (hsub (x, y₂) hz))
  refine TauCeti.IsCyclicallyMonotone.mono ?_ hunion_sub
  rw [TauCeti.isCyclicallyMonotone_iff]
  intro n xs ys hmem σ
  have hxs : ∀ i, xs i = x := by
    intro i
    rcases hmem i with hi | hi
    · exact (Prod.mk.inj hi).1
    · exact (Prod.mk.inj (mem_singleton_iff.1 hi)).1
  simp_rw [hxs]
  exact (Equiv.sum_comp σ fun i ↦ c (x, ys i)).ge

/-- Obstruction when `X`-supports are not disjoint: for any `x : X` and distinct `y₁ ≠ y₂` in a
measurable-singleton target `Y`, there exist no s-finite kernel `K : Kernel X Y` and s-finite
measures `μ₁, μ₂ : Measure X` satisfying `μ₁ ⊗ₘ K = Measure.dirac (x, y₁)` and
`μ₂ ⊗ₘ K = Measure.dirac (x, y₂)`. -/
theorem not_exists_kernel_compProd_dirac_of_ne {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (x : X) {y₁ y₂ : Y} (hne : y₁ ≠ y₂) :
    ¬ ∃ (K : Kernel X Y) (μ₁ μ₂ : Measure X),
      IsMarkovKernel K ∧ SFinite μ₁ ∧ SFinite μ₂ ∧
        μ₁ ⊗ₘ K = Measure.dirac (x, y₁) ∧ μ₂ ⊗ₘ K = Measure.dirac (x, y₂) := by
  rintro ⟨K, μ₁, μ₂, hMarkov, hμ₁_sf, hμ₂_sf, h1, h2⟩
  have hfst1 : μ₁ = Measure.dirac x := by
    have hf := congrArg Measure.fst h1
    rw [Measure.fst_compProd, Measure.fst, Measure.map_dirac' measurable_fst] at hf
    exact hf
  have hfst2 : μ₂ = Measure.dirac x := by
    have hf := congrArg Measure.fst h2
    rw [Measure.fst_compProd, Measure.fst, Measure.map_dirac' measurable_fst] at hf
    exact hf
  subst hfst1 hfst2
  have heq : (Measure.dirac (x, y₁) : Measure (X × Y)) = Measure.dirac (x, y₂) :=
    h1.symm.trans h2
  have heval := congrArg (fun ρ : Measure (X × Y) ↦ ρ ((Set.univ : Set X) ×ˢ ({y₁} : Set Y))) heq
  have hm : MeasurableSet ((Set.univ : Set X) ×ˢ ({y₁} : Set Y)) :=
    MeasurableSet.univ.prod (measurableSet_singleton y₁)
  rw [Measure.dirac_apply' (x, y₁) hm, Measure.dirac_apply' (x, y₂) hm] at heval
  simp [hne.symm] at heval

/-! ### Subsection 4.3: Shared Middle Component Realization -/

private theorem fst_withDensity_comp_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) {w : X → ℝ≥0∞} (hw : Measurable w) :
    (π.withDensity (fun z ↦ w z.1)).fst = π.fst.withDensity w := by
  ext s hs
  have hpre : (Prod.fst ⁻¹' s).indicator (fun z : X × Y ↦ w z.1) =
      fun z ↦ s.indicator w z.1 := rfl
  rw [Measure.fst_apply hs, withDensity_apply _ (hs.preimage measurable_fst),
    ← lintegral_indicator (hs.preimage measurable_fst), hpre,
    withDensity_apply _ hs, ← lintegral_indicator hs, Measure.fst,
    lintegral_map (hw.indicator hs) measurable_fst]

private theorem pushedCoupling_eq_on_shared_middle {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {π₁ π₂ π₃ : Measure (X × Y)}
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂]
    {S₁ S₂ S₃ : Set X} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃)
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃)
    (hπ₁_compl : π₁.fst S₁ᶜ = 0) (hπ₂_compl : π₂.fst S₂ᶜ = 0) (hπ₃_compl : π₃.fst S₃ᶜ = 0)
    {a b : ℝ≥0∞} {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (a • π₁ + π₂.withDensity (fun z ↦ f z.1))]
    [IsFiniteMeasure (π₂.withDensity (fun z ↦ g z.1) + b • π₃)] :
    let γ₁ := a • π₁ + π₂.withDensity (fun z ↦ f z.1)
    let γ₂ := π₂.withDensity (fun z ↦ g z.1) + b • π₃
    pushedCoupling (γ₁ + γ₂) (γ₁.fst + γ₂.fst) γ₁.fst = γ₁ := by
  set γ₁ : Measure (X × Y) := a • π₁ + π₂.withDensity (fun z ↦ f z.1)
  set γ₂ : Measure (X × Y) := π₂.withDensity (fun z ↦ g z.1) + b • π₃
  set γ : Measure (X × Y) := γ₁ + γ₂
  set μ₁ : Measure X := γ₁.fst
  set μ₂ : Measure X := γ₂.fst
  set μ : Measure X := μ₁ + μ₂
  have : IsFiniteMeasure μ₁ := inferInstance
  have : IsFiniteMeasure μ₂ := inferInstance
  have : IsFiniteMeasure μ := inferInstance
  have : IsFiniteMeasure γ := inferInstance
  have hfst_smul : ∀ (r : ℝ≥0∞) (ρ : Measure (X × Y)), (r • ρ).fst = r • ρ.fst := by
    intro r ρ
    rw [Measure.fst, Measure.map_smul r measurable_fst.aemeasurable, ← Measure.fst]
  have hμ₁_eq : μ₁ = a • π₁.fst + π₂.fst.withDensity f := by
    dsimp [μ₁, γ₁]
    rw [Measure.fst_add, hfst_smul, fst_withDensity_comp_fst π₂ hf]
  have hμ₂_eq : μ₂ = π₂.fst.withDensity g + b • π₃.fst := by
    dsimp [μ₂, γ₂]
    rw [Measure.fst_add, fst_withDensity_comp_fst π₂ hg, hfst_smul]
  have hγ_eq : γ = a • π₁ + π₂.withDensity (fun z ↦ (f z.1 + g z.1)) + b • π₃ := by
    dsimp [γ, γ₁, γ₂]
    have hwd_add : π₂.withDensity (fun z ↦ f z.1) + π₂.withDensity (fun z ↦ g z.1) =
        π₂.withDensity (fun z ↦ f z.1 + g z.1) :=
      (withDensity_add_left (μ := π₂) (hf.comp measurable_fst) (fun z ↦ g z.1)).symm
    rw [add_assoc (a • π₁), ← add_assoc (π₂.withDensity (fun z ↦ f z.1)), hwd_add, add_assoc]
  have hμ_eq : μ = a • π₁.fst + π₂.fst.withDensity (f + g) + b • π₃.fst := by
    dsimp [μ]
    rw [hμ₁_eq, hμ₂_eq]
    have hwd_add : π₂.fst.withDensity f + π₂.fst.withDensity g = π₂.fst.withDensity (f + g) :=
      (withDensity_add_left (μ := π₂.fst) hf g).symm
    rw [add_assoc (a • π₁.fst), ← add_assoc (π₂.fst.withDensity f), hwd_add, add_assoc]
  have hac_μ₁ : μ₁ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hγ_coup : TauCeti.IsCoupling γ μ (γ₁.snd + γ₂.snd) := ⟨Measure.fst_add, Measure.snd_add⟩
  have hpush_fin : IsFiniteMeasure (pushedCoupling γ μ μ₁) :=
    (isCoupling_pushedCoupling hγ_coup hac_μ₁).isFiniteMeasure
  have hπ₁_null_of_disj : ∀ {A : Set X} {B : Set Y}, Disjoint A S₁ → π₁ (A ×ˢ B) = 0 := by
    intro A B hdisj
    refine measure_mono_null (t := S₁ᶜ ×ˢ Set.univ)
      (fun z hz ↦ ⟨hdisj.subset_compl_right hz.1, trivial⟩) ?_
    rw [prod_univ, ← Measure.fst_apply hS₁.compl, hπ₁_compl]
  have hπ₂_null_of_disj : ∀ {A : Set X} {B : Set Y}, Disjoint A S₂ → π₂ (A ×ˢ B) = 0 := by
    intro A B hdisj
    refine measure_mono_null (t := S₂ᶜ ×ˢ Set.univ)
      (fun z hz ↦ ⟨hdisj.subset_compl_right hz.1, trivial⟩) ?_
    rw [prod_univ, ← Measure.fst_apply hS₂.compl, hπ₂_compl]
  have hπ₃_null_of_disj : ∀ {A : Set X} {B : Set Y}, Disjoint A S₃ → π₃ (A ×ˢ B) = 0 := by
    intro A B hdisj
    refine measure_mono_null (t := S₃ᶜ ×ˢ Set.univ)
      (fun z hz ↦ ⟨hdisj.subset_compl_right hz.1, trivial⟩) ?_
    rw [prod_univ, ← Measure.fst_apply hS₃.compl, hπ₃_compl]
  have hμ₁_S₁ : μ₁.restrict S₁ = (a • π₁.fst).restrict S₁ := by
    rw [hμ₁_eq, Measure.restrict_add]
    have h2 : (π₂.fst.withDensity f).restrict S₁ = 0 := by
      rw [Measure.restrict_eq_zero, withDensity_apply _ hS₁]
      exact setLIntegral_measure_zero S₁ f (measure_mono_null h12.subset_compl_right hπ₂_compl)
    rw [h2, add_zero]
  have hμ_S₁ : μ.restrict S₁ = (a • π₁.fst).restrict S₁ := by
    rw [hμ_eq, Measure.restrict_add, Measure.restrict_add]
    have h2 : (π₂.fst.withDensity (f + g)).restrict S₁ = 0 := by
      rw [Measure.restrict_eq_zero, withDensity_apply _ hS₁]
      exact setLIntegral_measure_zero S₁ _ (measure_mono_null h12.subset_compl_right hπ₂_compl)
    have h3 : (b • π₃.fst).restrict S₁ = 0 := by
      rw [Measure.restrict_eq_zero, smul_apply, smul_eq_mul,
        measure_mono_null h13.subset_compl_right hπ₃_compl, mul_zero]
    rw [h2, h3, add_zero, add_zero]
  have hμ₁_S₂ : μ₁.restrict S₂ = (π₂.fst.withDensity f).restrict S₂ := by
    rw [hμ₁_eq, Measure.restrict_add]
    have h1 : (a • π₁.fst).restrict S₂ = 0 := by
      rw [Measure.restrict_eq_zero, smul_apply, smul_eq_mul,
        measure_mono_null h12.symm.subset_compl_right hπ₁_compl, mul_zero]
    rw [h1, zero_add]
  have hμ_S₂ : μ.restrict S₂ = (π₂.fst.withDensity (f + g)).restrict S₂ := by
    rw [hμ_eq, Measure.restrict_add, Measure.restrict_add]
    have h1 : (a • π₁.fst).restrict S₂ = 0 := by
      rw [Measure.restrict_eq_zero, smul_apply, smul_eq_mul,
        measure_mono_null h12.symm.subset_compl_right hπ₁_compl, mul_zero]
    have h3 : (b • π₃.fst).restrict S₂ = 0 := by
      rw [Measure.restrict_eq_zero, smul_apply, smul_eq_mul,
        measure_mono_null h23.subset_compl_right hπ₃_compl, mul_zero]
    rw [h1, h3, zero_add, add_zero]
  have hrn_S₂ : (fun x ↦ (f x + g x) * μ₁.rnDeriv μ x) =ᵐ[π₂.fst] f := by
    have h_wd_eq : π₂.fst.withDensity (fun x ↦ (f x + g x) * μ₁.rnDeriv μ x) =
        π₂.fst.withDensity f := by
      ext E hE
      have hES₂_compl : π₂.fst (E ∩ S₂ᶜ) = 0 :=
        measure_mono_null inter_subset_right hπ₂_compl
      have hsplitE : E = (E ∩ S₂) ∪ (E ∩ S₂ᶜ) := (inter_union_compl E S₂).symm
      have hdisjE : Disjoint (E ∩ S₂) (E ∩ S₂ᶜ) :=
        Set.disjoint_iff.2 fun x ⟨hx1, hx2⟩ ↦ hx2.2 hx1.2
      rw [hsplitE, measure_union hdisjE (hE.inter hS₂.compl),
        measure_union hdisjE (hE.inter hS₂.compl)]
      have hnull1 : π₂.fst.withDensity (fun x ↦ (f x + g x) * μ₁.rnDeriv μ x) (E ∩ S₂ᶜ) = 0 := by
        rw [withDensity_apply _ (hE.inter hS₂.compl)]
        exact setLIntegral_measure_zero _ _ hES₂_compl
      have hnull2 : π₂.fst.withDensity f (E ∩ S₂ᶜ) = 0 := by
        rw [withDensity_apply _ (hE.inter hS₂.compl)]
        exact setLIntegral_measure_zero _ _ hES₂_compl
      rw [hnull1, hnull2, add_zero, add_zero]
      have hmul_eq : (fun x ↦ (f x + g x) * μ₁.rnDeriv μ x) = (f + g) * μ₁.rnDeriv μ := rfl
      have hmeas_inter : (((π₂.fst.withDensity (f + g)).withDensity (μ₁.rnDeriv μ)).restrict S₂) E =
          ((π₂.fst.withDensity f).restrict S₂) E := by
        rw [restrict_withDensity hS₂, ← hμ_S₂, ← restrict_withDensity hS₂,
          Measure.withDensity_rnDeriv_eq μ₁ μ hac_μ₁, hμ₁_S₂]
      rw [hmul_eq, withDensity_mul (μ := π₂.fst) (hf.add hg) (μ₁.measurable_rnDeriv μ),
        ← Measure.restrict_apply hE, ← Measure.restrict_apply hE, hmeas_inter]
    exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((hf.add hg).mul (μ₁.measurable_rnDeriv μ)) hf fun s hs _ ↦ by
        rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, h_wd_eq]
  have hrn_S₁ : μ₁.rnDeriv μ =ᵐ[a • π₁.fst] 1 := by
    have h_wd_eq : (a • π₁.fst).withDensity (μ₁.rnDeriv μ) = (a • π₁.fst).withDensity 1 := by
      ext E hE
      rw [withDensity_one]
      have hES₁_compl : (a • π₁.fst) (E ∩ S₁ᶜ) = 0 := by
        rw [smul_apply, smul_eq_mul, measure_mono_null inter_subset_right hπ₁_compl, mul_zero]
      have hsplitE : E = (E ∩ S₁) ∪ (E ∩ S₁ᶜ) := (inter_union_compl E S₁).symm
      have hdisjE : Disjoint (E ∩ S₁) (E ∩ S₁ᶜ) :=
        Set.disjoint_iff.2 fun x ⟨hx1, hx2⟩ ↦ hx2.2 hx1.2
      rw [hsplitE, measure_union hdisjE (hE.inter hS₁.compl),
        measure_union hdisjE (hE.inter hS₁.compl)]
      have hnull1 : (a • π₁.fst).withDensity (μ₁.rnDeriv μ) (E ∩ S₁ᶜ) = 0 := by
        rw [withDensity_apply _ (hE.inter hS₁.compl)]
        exact setLIntegral_measure_zero _ _ hES₁_compl
      rw [hnull1, hES₁_compl, add_zero, add_zero]
      have hmeas_inter : (((a • π₁.fst).withDensity (μ₁.rnDeriv μ)).restrict S₁) E =
          ((a • π₁.fst).restrict S₁) E := by
        have hstep : ((a • π₁.fst).withDensity (μ₁.rnDeriv μ)).restrict S₁ =
            (a • π₁.fst).restrict S₁ := by
          calc
            ((a • π₁.fst).withDensity (μ₁.rnDeriv μ)).restrict S₁
                = ((a • π₁.fst).restrict S₁).withDensity (μ₁.rnDeriv μ) :=
              restrict_withDensity hS₁ _
            _ = (μ.restrict S₁).withDensity (μ₁.rnDeriv μ) := by rw [hμ_S₁]
            _ = (μ.withDensity (μ₁.rnDeriv μ)).restrict S₁ :=
              (restrict_withDensity hS₁ _).symm
            _ = μ₁.restrict S₁ := by rw [Measure.withDensity_rnDeriv_eq μ₁ μ hac_μ₁]
            _ = (a • π₁.fst).restrict S₁ := hμ₁_S₁
        rw [hstep]
      rw [← Measure.restrict_apply hE, ← Measure.restrict_apply hE, hmeas_inter]
    have : IsFiniteMeasure (a • π₁.fst) :=
      isFiniteMeasure_of_le μ₁ (hμ₁_eq ▸ Measure.le_add_right le_rfl)
    exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (μ₁.measurable_rnDeriv μ) measurable_const fun s hs _ ↦ by
        rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, h_wd_eq]
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  let R : Set X := (S₁ ∪ S₂ ∪ S₃)ᶜ
  have hR : MeasurableSet R := ((hS₁.union hS₂).union hS₃).compl
  have heq_S₁ : pushedCoupling γ μ μ₁ ((A ∩ S₁) ×ˢ B) = γ₁ ((A ∩ S₁) ×ˢ B) := by
    have hm : MeasurableSet ((A ∩ S₁) ×ˢ B) := (hA.inter hS₁).prod hB
    have hd12 : Disjoint (A ∩ S₁) S₂ := h12.mono_left inter_subset_right
    have hd13 : Disjoint (A ∩ S₁) S₃ := h13.mono_left inter_subset_right
    have hπ₂_0 : π₂ ((A ∩ S₁) ×ˢ B) = 0 := hπ₂_null_of_disj hd12
    have hπ₃_0 : π₃ ((A ∩ S₁) ×ˢ B) = 0 := hπ₃_null_of_disj hd13
    rw [pushedCoupling_apply _ _ _ hm, hγ_eq, Measure.restrict_add, Measure.restrict_add,
      lintegral_add_measure, lintegral_add_measure]
    have hterm2 : ∫⁻ z in (A ∩ S₁) ×ˢ B, μ₁.rnDeriv μ z.1
        ∂(π₂.withDensity fun z ↦ f z.1 + g z.1) = 0 := by
      refine setLIntegral_measure_zero _ _ ?_
      rw [withDensity_apply _ hm]
      exact setLIntegral_measure_zero _ _ hπ₂_0
    have hterm3 : ∫⁻ z in (A ∩ S₁) ×ˢ B, μ₁.rnDeriv μ z.1 ∂(b • π₃) = 0 := by
      refine setLIntegral_measure_zero _ _ ?_
      rw [smul_apply, smul_eq_mul, hπ₃_0, mul_zero]
    rw [hterm2, hterm3, add_zero, add_zero]
    have hrn_pull : ∀ᵐ z ∂(a • π₁), μ₁.rnDeriv μ z.1 = 1 := by
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · have h_ae_π₁ : μ₁.rnDeriv μ =ᵐ[π₁.fst] 1 :=
          (Measure.absolutelyContinuous_smul ha0).ae_le hrn_S₁
        have hrn_z : ∀ᵐ z ∂π₁, μ₁.rnDeriv μ z.1 = 1 :=
          (MeasurePreserving.mk measurable_fst rfl :
            MeasurePreserving Prod.fst π₁ π₁.fst).quasiMeasurePreserving.ae h_ae_π₁
        exact Measure.ae_smul_measure hrn_z a
    have hterm1 : ∫⁻ z in (A ∩ S₁) ×ˢ B, μ₁.rnDeriv μ z.1 ∂(a • π₁) =
        (a • π₁) ((A ∩ S₁) ×ˢ B) := by
      calc
        ∫⁻ z in (A ∩ S₁) ×ˢ B, μ₁.rnDeriv μ z.1 ∂(a • π₁)
            = ∫⁻ _ in (A ∩ S₁) ×ˢ B, (1 : ℝ≥0∞) ∂(a • π₁) :=
          lintegral_congr_ae (ae_restrict_of_ae hrn_pull)
        _ = (a • π₁) ((A ∩ S₁) ×ˢ B) := by simp
    rw [hterm1]
    dsimp [γ₁]
    rw [add_apply]
    have hγ₁_2 : π₂.withDensity (fun z ↦ f z.1) ((A ∩ S₁) ×ˢ B) = 0 := by
      rw [withDensity_apply _ hm]
      exact setLIntegral_measure_zero _ _ hπ₂_0
    rw [hγ₁_2, add_zero]
  have heq_S₂ : pushedCoupling γ μ μ₁ ((A ∩ S₂) ×ˢ B) = γ₁ ((A ∩ S₂) ×ˢ B) := by
    have hm : MeasurableSet ((A ∩ S₂) ×ˢ B) := (hA.inter hS₂).prod hB
    have hd21 : Disjoint (A ∩ S₂) S₁ := h12.symm.mono_left inter_subset_right
    have hd23 : Disjoint (A ∩ S₂) S₃ := h23.mono_left inter_subset_right
    have hπ₁_0 : π₁ ((A ∩ S₂) ×ˢ B) = 0 := hπ₁_null_of_disj hd21
    have hπ₃_0 : π₃ ((A ∩ S₂) ×ˢ B) = 0 := hπ₃_null_of_disj hd23
    rw [pushedCoupling_apply _ _ _ hm, hγ_eq, Measure.restrict_add, Measure.restrict_add,
      lintegral_add_measure, lintegral_add_measure]
    have hterm1 : ∫⁻ z in (A ∩ S₂) ×ˢ B, μ₁.rnDeriv μ z.1 ∂(a • π₁) = 0 := by
      refine setLIntegral_measure_zero _ _ ?_
      rw [smul_apply, smul_eq_mul, hπ₁_0, mul_zero]
    have hterm3 : ∫⁻ z in (A ∩ S₂) ×ˢ B, μ₁.rnDeriv μ z.1 ∂(b • π₃) = 0 := by
      refine setLIntegral_measure_zero _ _ ?_
      rw [smul_apply, smul_eq_mul, hπ₃_0, mul_zero]
    rw [hterm1, hterm3, zero_add, add_zero,
      setLIntegral_withDensity_eq_setLIntegral_mul π₂
        (f := fun z : X × Y ↦ f z.1 + g z.1) (g := fun z : X × Y ↦ μ₁.rnDeriv μ z.1)
        ((hf.add hg).comp measurable_fst) ((μ₁.measurable_rnDeriv μ).comp measurable_fst) hm]
    have hrn_π₂ : ∀ᵐ z ∂π₂, (f z.1 + g z.1) * μ₁.rnDeriv μ z.1 = f z.1 :=
      (MeasurePreserving.mk measurable_fst rfl :
        MeasurePreserving Prod.fst π₂ π₂.fst).quasiMeasurePreserving.ae hrn_S₂
    have hterm2 : ∫⁻ z in (A ∩ S₂) ×ˢ B,
        ((fun z : X × Y ↦ f z.1 + g z.1) * fun z : X × Y ↦ μ₁.rnDeriv μ z.1) z ∂π₂ =
          π₂.withDensity (fun z ↦ f z.1) ((A ∩ S₂) ×ˢ B) := by
      rw [withDensity_apply _ hm]
      exact lintegral_congr_ae (ae_restrict_of_ae hrn_π₂)
    rw [hterm2]
    dsimp [γ₁]
    rw [add_apply, smul_apply, smul_eq_mul, hπ₁_0, mul_zero, zero_add]
  have heq_S₃ : pushedCoupling γ μ μ₁ ((A ∩ S₃) ×ˢ B) = γ₁ ((A ∩ S₃) ×ˢ B) := by
    have hm : MeasurableSet ((A ∩ S₃) ×ˢ B) := (hA.inter hS₃).prod hB
    have hd31 : Disjoint (A ∩ S₃) S₁ := h13.symm.mono_left inter_subset_right
    have hd32 : Disjoint (A ∩ S₃) S₂ := h23.symm.mono_left inter_subset_right
    have hπ₁_0 : π₁ ((A ∩ S₃) ×ˢ B) = 0 := hπ₁_null_of_disj hd31
    have hπ₂_0 : π₂ ((A ∩ S₃) ×ˢ B) = 0 := hπ₂_null_of_disj hd32
    have hμ₁_AS₃ : μ₁ (A ∩ S₃) = 0 := by
      rw [hμ₁_eq, add_apply, smul_apply, smul_eq_mul,
        measure_mono_null hd31.subset_compl_right hπ₁_compl, mul_zero, zero_add,
        withDensity_apply _ (hA.inter hS₃)]
      exact setLIntegral_measure_zero _ _ (measure_mono_null hd32.subset_compl_right hπ₂_compl)
    have hpush_0 : pushedCoupling γ μ μ₁ ((A ∩ S₃) ×ˢ B) = 0 := by
      refine measure_mono_null (Set.prod_mono Subset.rfl (subset_univ B)) ?_
      rw [prod_univ, ← Measure.fst_apply (hA.inter hS₃), fst_pushedCoupling hγ_coup hac_μ₁,
        hμ₁_AS₃]
    have hγ₁_0 : γ₁ ((A ∩ S₃) ×ˢ B) = 0 := by
      dsimp [γ₁]
      rw [add_apply, smul_apply, smul_eq_mul, hπ₁_0, mul_zero, zero_add,
        withDensity_apply _ hm]
      exact setLIntegral_measure_zero _ _ hπ₂_0
    rw [hpush_0, hγ₁_0]
  have heq_R : pushedCoupling γ μ μ₁ ((A ∩ R) ×ˢ B) = γ₁ ((A ∩ R) ×ˢ B) := by
    have hm : MeasurableSet ((A ∩ R) ×ˢ B) := (hA.inter hR).prod hB
    have hdR1 : Disjoint (A ∩ R) S₁ :=
      Set.disjoint_iff.2 fun x ⟨hxR, hx1⟩ ↦ hxR.2 (Or.inl (Or.inl hx1))
    have hdR2 : Disjoint (A ∩ R) S₂ :=
      Set.disjoint_iff.2 fun x ⟨hxR, hx2⟩ ↦ hxR.2 (Or.inl (Or.inr hx2))
    have hdR3 : Disjoint (A ∩ R) S₃ :=
      Set.disjoint_iff.2 fun x ⟨hxR, hx3⟩ ↦ hxR.2 (Or.inr hx3)
    have hπ₁_0 : π₁ ((A ∩ R) ×ˢ B) = 0 := hπ₁_null_of_disj hdR1
    have hπ₂_0 : π₂ ((A ∩ R) ×ˢ B) = 0 := hπ₂_null_of_disj hdR2
    have hπ₃_0 : π₃ ((A ∩ R) ×ˢ B) = 0 := hπ₃_null_of_disj hdR3
    have hγ_0 : γ ((A ∩ R) ×ˢ B) = 0 := by
      rw [hγ_eq, add_apply, add_apply, smul_apply, smul_eq_mul, hπ₁_0,
        mul_zero, zero_add, smul_apply, smul_eq_mul, hπ₃_0, mul_zero, add_zero,
        withDensity_apply _ hm]
      exact setLIntegral_measure_zero _ _ hπ₂_0
    have hpush_0 : pushedCoupling γ μ μ₁ ((A ∩ R) ×ˢ B) = 0 :=
      pushedCoupling_absolutelyContinuous γ μ μ₁ hγ_0
    have hγ₁_0 : γ₁ ((A ∩ R) ×ˢ B) = 0 := by
      dsimp [γ₁]
      rw [add_apply, smul_apply, smul_eq_mul, hπ₁_0, mul_zero, zero_add,
        withDensity_apply _ hm]
      exact setLIntegral_measure_zero _ _ hπ₂_0
    rw [hpush_0, hγ₁_0]
  let P₁ := (A ∩ S₁) ×ˢ B
  let P₂ := (A ∩ S₂) ×ˢ B
  let P₃ := (A ∩ S₃) ×ˢ B
  let P₄ := (A ∩ R) ×ˢ B
  have hP₂m : MeasurableSet P₂ := (hA.inter hS₂).prod hB
  have hP₃m : MeasurableSet P₃ := (hA.inter hS₃).prod hB
  have hP₄m : MeasurableSet P₄ := (hA.inter hR).prod hB
  have hP_union : A ×ˢ B = ((P₁ ∪ P₂) ∪ P₃) ∪ P₄ := by
    ext ⟨x, y⟩
    simp only [P₁, P₂, P₃, P₄, R, mem_union, mem_prod, mem_inter_iff, mem_compl_iff]
    tauto
  have hd_12 : Disjoint P₁ P₂ :=
    Set.disjoint_iff.2 fun z ⟨hz1, hz2⟩ ↦ Set.disjoint_iff.1 h12 ⟨hz1.1.2, hz2.1.2⟩
  have hd_12_3 : Disjoint (P₁ ∪ P₂) P₃ :=
    Set.disjoint_iff.2 fun z ⟨hz12, hz3⟩ ↦ by
      rcases hz12 with hz1 | hz2
      · exact Set.disjoint_iff.1 h13 ⟨hz1.1.2, hz3.1.2⟩
      · exact Set.disjoint_iff.1 h23 ⟨hz2.1.2, hz3.1.2⟩
  have hd_123_4 : Disjoint ((P₁ ∪ P₂) ∪ P₃) P₄ :=
    Set.disjoint_iff.2 fun z ⟨hz123, hz4⟩ ↦ by
      rcases hz123 with (hz1 | hz2) | hz3
      · exact hz4.1.2 (Or.inl (Or.inl hz1.1.2))
      · exact hz4.1.2 (Or.inl (Or.inr hz2.1.2))
      · exact hz4.1.2 (Or.inr hz3.1.2)
  rw [hP_union,
    measure_union hd_123_4 hP₄m, measure_union hd_12_3 hP₃m, measure_union hd_12 hP₂m,
    measure_union hd_123_4 hP₄m, measure_union hd_12_3 hP₃m, measure_union hd_12 hP₂m,
    heq_S₁, heq_S₂, heq_S₃, heq_R]

/-- Joint optimal transport kernel realization for plans sharing a reweighted middle component: let
`π₁, π₂, π₃` be finite measures on `X × Y` (`X, Y` Polish Borel spaces, `Y` nonempty) with pairwise
disjoint `X`-supports, `a, b : ℝ≥0∞`, and measurable `f, g : X → ℝ≥0∞` such that
`γ₁ = a • π₁ + π₂.withDensity (fun z ↦ f z.1)` and
`γ₂ = π₂.withDensity (fun z ↦ g z.1) + b • π₃` are finite and `c`-CM compatible for a nonnegative
continuous cost `c`. Then `K = (γ₁ + γ₂).condKernel` is an optimal transport kernel on all finite
measures `η ≪ γ₁.fst + γ₂.fst` and satisfies `γ₁.fst ⊗ₘ K = γ₁` and `γ₂.fst ⊗ₘ K = γ₂`. -/
theorem exists_optimalTransportKernelOn_of_shared_middle_component {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y] {c : X × Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) {π₁ π₂ π₃ : Measure (X × Y)}
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂]
    (h12 : Disjoint π₁.fst.support π₂.fst.support)
    (h13 : Disjoint π₁.fst.support π₃.fst.support)
    (h23 : Disjoint π₂.fst.support π₃.fst.support)
    {a b : ℝ≥0∞} {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [hfin₁ : IsFiniteMeasure (a • π₁ + π₂.withDensity (fun z ↦ f z.1))]
    [hfin₂ : IsFiniteMeasure (π₂.withDensity (fun z ↦ g z.1) + b • π₃)]
    (hcompat : AreCCMCompatible c
      (a • π₁ + π₂.withDensity (fun z ↦ f z.1))
      (π₂.withDensity (fun z ↦ g z.1) + b • π₃)) :
    let γ₁ := a • π₁ + π₂.withDensity (fun z ↦ f z.1)
    let γ₂ := π₂.withDensity (fun z ↦ g z.1) + b • π₃
    ∃ K : Kernel X Y,
      IsOptimalTransportKernelOn (ennrealCost c) K {η | η ≪ γ₁.fst + γ₂.fst} ∧
        γ₁.fst ⊗ₘ K = γ₁ ∧ γ₂.fst ⊗ₘ K = γ₂ := by
  set γ₁ : Measure (X × Y) := a • π₁ + π₂.withDensity (fun z ↦ f z.1)
  set γ₂ : Measure (X × Y) := π₂.withDensity (fun z ↦ g z.1) + b • π₃
  have hsum_coup : TauCeti.IsCoupling (γ₁ + γ₂) (γ₁.fst + γ₂.fst) (γ₁.snd + γ₂.snd) :=
    ⟨Measure.fst_add, Measure.snd_add⟩
  have hac₁ : γ₁.fst ≪ γ₁.fst + γ₂.fst := Measure.AbsolutelyContinuous.rfl.add_right γ₂.fst
  have h1 : γ₁.fst ⊗ₘ (γ₁ + γ₂).condKernel = γ₁ := by
    rw [compProd_condKernel_eq_pushedCoupling hsum_coup hac₁]
    exact pushedCoupling_eq_on_shared_middle
      Measure.isClosed_support.measurableSet
      Measure.isClosed_support.measurableSet
      Measure.isClosed_support.measurableSet
      h12 h13 h23
      Measure.measure_compl_support
      Measure.measure_compl_support
      Measure.measure_compl_support
      hf hg
  refine ⟨(γ₁ + γ₂).condKernel, ?_, h1, ?_⟩
  · exact isOptimalTransportKernelOn_condKernel_of_isCyclicallyMonotone_support
      hc_cont hc_nn hsum_coup (areCCMCompatible_iff_support_add.1 hcompat)
  · have hdis : (γ₁ + γ₂).fst ⊗ₘ (γ₁ + γ₂).condKernel = γ₁ + γ₂ :=
      Measure.disintegrate (γ₁ + γ₂) (γ₁ + γ₂).condKernel
    rw [Measure.fst_add, Measure.compProd_add_left, h1] at hdis
    ext s hs
    have hs_eq : γ₁ s + (γ₂.fst ⊗ₘ (γ₁ + γ₂).condKernel) s = γ₁ s + γ₂ s := by
      simpa only [add_apply] using congrArg (fun ρ : Measure (X × Y) ↦ ρ s) hdis
    exact (ENNReal.add_right_inj (measure_ne_top γ₁ s)).1 hs_eq

end Papers.arxiv_2210_03776

end

end
