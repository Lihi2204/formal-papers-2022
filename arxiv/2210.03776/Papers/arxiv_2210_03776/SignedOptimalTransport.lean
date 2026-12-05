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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2210_03776.MarkovKernels

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Support

/-!
# Signed Optimal Transport via Markov Kernels

This module formalizes Subsection 5.1 of James G. Ronan, *Markov Kernels in Optimal Transport via
Extending $c$-Cyclic Monotonicity* (`arXiv:2210.03776v1`), under standard Lean axioms.

Subsection 5.1 extends the action of a Markov kernel $K : X \rightsquigarrow Y$ to signed
measures $a = a^+ - a^-$ via $aK = K \circ_{\mathrm{m}} a^+ - K \circ_{\mathrm{m}} a^-$
(`signedKernelBind`) and defines the joint signed product measure
$a \odot K = (a^+ \otimes_{\mathrm{m}} K) - (a^- \otimes_{\mathrm{m}} K)$ (`signedCompProd`),
showing that Markov kernels automatically preserve the net integral $(aK)(Y) = a(X)$.
Definition 5.1 defines optimal signed couplings (`IsOptimalSignedCouplingOn`,
`IsOptimalSignedCoupling`) and optimal-transport kernel connectedness between signed measures
(`AreConnectedByOptimalTransportKernelOn`, `AreConnectedByOptimalTransportKernel`).

Theorem 5.1 (`thm:kernelsandsignedmeasures`) characterizes when two signed measures $a, b$ of
equal total-variation mass, equal net integral, and finite moments are connected by an optimal
transport kernel: this holds if and only if there exist optimal couplings $\gamma^+$ between $a^+$
and $b^+$ and $\gamma^-$ between $a^-$ and $b^-$ that are $c$-cyclically monotonically compatible
(`AreCCMCompatible c γPos γNeg`). Finally, Example 5.1 (`ex:kernhigherdims`) exhibits three
two-point signed measures $a_1, a_2, a_3$ on $\mathbb{R}^2$ under quadratic cost
$c(x, y) = \|y - x\|^2$ such that $a_1$ connects to $a_3$ and $a_3$ connects to $a_2$, yet no
optimal transport kernel connects $a_1$ to $a_2$, demonstrating non-transitivity in dimension
$d \ge 2$.

## Main declarations

* `Papers.arxiv_2210_03776.signedKernelBind` and
  `Papers.arxiv_2210_03776.signedCompProd`:
  signed measure pushforward $aK$ and joint signed product measure $a \odot K$, with linearity on
  differences of finite measures and net-integral preservation $(aK)(Y) = a(X)$.
* `Papers.arxiv_2210_03776.SignedMeasureWithMoment`:
  signed measures $a$ with finite total-variation moment
  $\int_X c_X(x)\,\mathrm{d}\|a\|(x) < \infty$.
* `Papers.arxiv_2210_03776.IsOptimalSignedCouplingOn`,
  `Papers.arxiv_2210_03776.IsOptimalSignedCoupling`,
  `Papers.arxiv_2210_03776.AreConnectedByOptimalTransportKernelOn`, and
  `Papers.arxiv_2210_03776.AreConnectedByOptimalTransportKernel`:
  optimal signed couplings and kernel connectedness between signed measures.
* `Papers.arxiv_2210_03776.posPart_univ_eq_of_eq_mass_eq_integral` and
  `Papers.arxiv_2210_03776.negPart_univ_eq_of_eq_mass_eq_integral`:
  equality of positive and negative Jordan masses $\|a^+\| = \|b^+\|$ and $\|a^-\| = \|b^-\|$
  from equal total variation and equal net integral.
* `areConnectedByOptimalTransportKernelOn_iff_exists_compatible_optimalCouplings`,
  `areConnectedByOptimalTransportKernelOn_ac_iff_exists_compatible_optimalCouplings`, and
  `exists_optimalSignedCouplingOn_iff_exists_compatible_optimalCouplings`:
  Theorem 5.1 characterizing kernel connectedness and optimal signed couplings via $c$-CM
  compatible Jordan couplings.
* `Papers.arxiv_2210_03776.higherDimNonTransitivity_example`:
  Example 5.1 showing non-transitivity of optimal transport kernel connectedness on
  $\mathbb{R}^2$ with quadratic cost.

## Source correspondence

* Subsection 5.1, lines 589–616 — `signedKernelBind`, `signedCompProd`,
  `signedKernelBind_toSignedMeasure_sub`, `signedCompProd_toSignedMeasure_sub`,
  `signedKernelBind_univ`, `SignedMeasureWithMoment`.
* Subsection 5.1, Definition 5.1 (lines 604–606) — `IsOptimalSignedCouplingOn`,
  `IsOptimalSignedCoupling`, `AreConnectedByOptimalTransportKernelOn`,
  `AreConnectedByOptimalTransportKernel`.
* Subsection 5.1, Theorem 5.1 (`thm:kernelsandsignedmeasures`, lines 620–665) —
  `posPart_univ_eq_of_eq_mass_eq_integral`, `negPart_univ_eq_of_eq_mass_eq_integral`,
  `areConnectedByOptimalTransportKernelOn_iff_exists_compatible_optimalCouplings`,
  `areConnectedByOptimalTransportKernelOn_ac_iff_exists_compatible_optimalCouplings`,
  `exists_optimalSignedCouplingOn_iff_exists_compatible_optimalCouplings`.
* Subsection 5.1, Example 5.1 (`ex:kernhigherdims`, lines 672–681) —
  `higherDimNonTransitivity_example`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2210_03776

/-! ### Subsection 5.1: Signed Measure Kernel Pushforward and Joint Product Measure -/

/-- Pushforward `a K = (K ∘ₘ a⁺) - (K ∘ₘ a⁻)` of a signed measure `a` along a Markov kernel
`K : Kernel X Y`, defined via the Jordan decomposition `a = a⁺ - a⁻`. -/
def signedKernelBind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : SignedMeasure X) (K : Kernel X Y) [IsMarkovKernel K] : SignedMeasure Y :=
  (K ∘ₘ a.toJordanDecomposition.posPart).toSignedMeasure -
    (K ∘ₘ a.toJordanDecomposition.negPart).toSignedMeasure

/-- Characteristic formula for `signedKernelBind`. -/
theorem signedKernelBind_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : SignedMeasure X) (K : Kernel X Y) [IsMarkovKernel K] :
    signedKernelBind a K =
      (K ∘ₘ a.toJordanDecomposition.posPart).toSignedMeasure -
        (K ∘ₘ a.toJordanDecomposition.negPart).toSignedMeasure := by
  rfl

/-- Evaluation of `signedKernelBind a K` on a measurable set `B ⊆ Y`. -/
@[simp, grind =]
theorem signedKernelBind_apply_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : SignedMeasure X) (K : Kernel X Y) [IsMarkovKernel K] {B : Set Y}
    (hB : MeasurableSet B) :
    signedKernelBind a K B =
      (K ∘ₘ a.toJordanDecomposition.posPart).real B -
        (K ∘ₘ a.toJordanDecomposition.negPart).real B := by
  rw [signedKernelBind_def, sub_apply, Measure.toSignedMeasure_apply_measurable hB,
    Measure.toSignedMeasure_apply_measurable hB]

/-- Net-integral preservation `(a K)(Y) = a(X)` for any signed measure `a` and Markov kernel
`K`. -/
theorem signedKernelBind_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : SignedMeasure X) (K : Kernel X Y) [IsMarkovKernel K] :
    signedKernelBind a K Set.univ = a Set.univ := by
  rw [signedKernelBind_apply_measurable a K MeasurableSet.univ,
    a.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  simp [measureReal_def, Measure.bind_apply MeasurableSet.univ K.aemeasurable]

/-- Joint signed product measure `a ⊙ K = (a⁺ ⊗ₘ K) - (a⁻ ⊗ₘ K)` on `X × Y` associated with a
signed measure `a` and a Markov kernel `K : Kernel X Y`. -/
def signedCompProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : SignedMeasure X) (K : Kernel X Y) [IsMarkovKernel K] : SignedMeasure (X × Y) :=
  (a.toJordanDecomposition.posPart ⊗ₘ K).toSignedMeasure -
    (a.toJordanDecomposition.negPart ⊗ₘ K).toSignedMeasure

/-- Characteristic formula for `signedCompProd`. -/
theorem signedCompProd_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : SignedMeasure X) (K : Kernel X Y) [IsMarkovKernel K] :
    signedCompProd a K =
      (a.toJordanDecomposition.posPart ⊗ₘ K).toSignedMeasure -
        (a.toJordanDecomposition.negPart ⊗ₘ K).toSignedMeasure := by
  rfl

/-- Evaluation of `signedCompProd a K` on a measurable set `s ⊆ X × Y`. -/
@[simp, grind =]
theorem signedCompProd_apply_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : SignedMeasure X) (K : Kernel X Y) [IsMarkovKernel K] {s : Set (X × Y)}
    (hs : MeasurableSet s) :
    signedCompProd a K s =
      (a.toJordanDecomposition.posPart ⊗ₘ K).real s -
        (a.toJordanDecomposition.negPart ⊗ₘ K).real s := by
  rw [signedCompProd_def, sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs]

/-- Evaluation of `signedCompProd a K` on a measurable rectangle `A ×ˢ B`. -/
theorem signedCompProd_apply_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : SignedMeasure X) (K : Kernel X Y) [IsMarkovKernel K]
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    signedCompProd a K (A ×ˢ B) =
      (∫⁻ x in A, K x B ∂a.toJordanDecomposition.posPart).toReal -
        (∫⁻ x in A, K x B ∂a.toJordanDecomposition.negPart).toReal := by
  rw [signedCompProd_apply_measurable a K (hA.prod hB), measureReal_def, measureReal_def,
    Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB]

private theorem add_jordan_eq_of_toSignedMeasure_sub {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart =
      ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
  set a : SignedMeasure X := μ.toSignedMeasure - ν.toSignedMeasure
  have hj : a.toJordanDecomposition.posPart.toSignedMeasure -
      a.toJordanDecomposition.negPart.toSignedMeasure =
        μ.toSignedMeasure - ν.toSignedMeasure :=
    a.toSignedMeasure_toJordanDecomposition
  have hadd : (μ + a.toJordanDecomposition.negPart).toSignedMeasure =
      (ν + a.toJordanDecomposition.posPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      add_comm ν.toSignedMeasure]
    exact (sub_eq_sub_iff_add_eq_add.1 hj).symm
  exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 hadd

private theorem bind_add_measure_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (K : Kernel X Y) :
    K ∘ₘ (μ + ν) = (K ∘ₘ μ) + (K ∘ₘ ν) := by
  ext B hB
  rw [add_apply, Measure.bind_apply hB K.aemeasurable, Measure.bind_apply hB K.aemeasurable,
    Measure.bind_apply hB K.aemeasurable, lintegral_add_measure]

/-- Difference invariance of `signedKernelBind`: pushing `μ - ν` through a Markov kernel `K`
equals `(K ∘ₘ μ) - (K ∘ₘ ν)` for any two finite measures `μ, ν`. -/
theorem signedKernelBind_toSignedMeasure_sub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Kernel X Y) [IsMarkovKernel K] :
    signedKernelBind (μ.toSignedMeasure - ν.toSignedMeasure) K =
      (K ∘ₘ μ).toSignedMeasure - (K ∘ₘ ν).toSignedMeasure := by
  set a : SignedMeasure X := μ.toSignedMeasure - ν.toSignedMeasure
  have hbal : μ + a.toJordanDecomposition.negPart = ν + a.toJordanDecomposition.posPart :=
    add_jordan_eq_of_toSignedMeasure_sub μ ν
  have hbind : (K ∘ₘ μ) + (K ∘ₘ a.toJordanDecomposition.negPart) =
      (K ∘ₘ ν) + (K ∘ₘ a.toJordanDecomposition.posPart) := by
    rw [← bind_add_measure_left, ← bind_add_measure_left, hbal]
  have hs := Measure.toSignedMeasure_congr hbind
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
    add_comm (K ∘ₘ ν).toSignedMeasure] at hs
  rw [signedKernelBind_def]
  exact (sub_eq_sub_iff_add_eq_add.2 hs).symm

/-- Difference invariance of `signedCompProd`: forming the signed product measure of `μ - ν`
with a Markov kernel `K` equals `(μ ⊗ₘ K) - (ν ⊗ₘ K)` for any two finite measures `μ, ν`. -/
theorem signedCompProd_toSignedMeasure_sub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Kernel X Y) [IsMarkovKernel K] :
    signedCompProd (μ.toSignedMeasure - ν.toSignedMeasure) K =
      (μ ⊗ₘ K).toSignedMeasure - (ν ⊗ₘ K).toSignedMeasure := by
  set a : SignedMeasure X := μ.toSignedMeasure - ν.toSignedMeasure
  have hbal : μ + a.toJordanDecomposition.negPart = ν + a.toJordanDecomposition.posPart :=
    add_jordan_eq_of_toSignedMeasure_sub μ ν
  have hcp : (μ ⊗ₘ K) + (a.toJordanDecomposition.negPart ⊗ₘ K) =
      (ν ⊗ₘ K) + (a.toJordanDecomposition.posPart ⊗ₘ K) := by
    rw [← Measure.compProd_add_left, ← Measure.compProd_add_left, hbal]
  have hs := Measure.toSignedMeasure_congr hcp
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
    add_comm (ν ⊗ₘ K).toSignedMeasure] at hs
  rw [signedCompProd_def]
  exact (sub_eq_sub_iff_add_eq_add.2 hs).symm

/-- The class of signed measures `a` on `X` with finite `cX`-moment
`∫_X cX(x) d‖a‖(x) < ∞` (in addition to finite integral and finite total-variation mass, which
hold automatically for every `MeasureTheory.SignedMeasure`). -/
def SignedMeasureWithMoment {X : Type*} [MeasurableSpace X] (cX : X → ℝ) :
    Set (SignedMeasure X) :=
  {a | Integrable cX a.totalVariation}

/-- Characteristic set-builder formula for `SignedMeasureWithMoment`. -/
theorem signedMeasureWithMoment_def {X : Type*} [MeasurableSpace X] (cX : X → ℝ) :
    SignedMeasureWithMoment cX = {a | Integrable cX a.totalVariation} := by
  rfl

/-- Membership equivalence for `SignedMeasureWithMoment`. -/
@[simp, grind =]
theorem mem_signedMeasureWithMoment_iff {X : Type*} [MeasurableSpace X] {cX : X → ℝ}
    {a : SignedMeasure X} :
    a ∈ SignedMeasureWithMoment cX ↔ Integrable cX a.totalVariation := by
  rfl

private theorem integrable_totalVariation_iff {X : Type*} [MeasurableSpace X] {cX : X → ℝ}
    {a : SignedMeasure X} :
    Integrable cX a.totalVariation ↔
      Integrable cX a.toJordanDecomposition.posPart ∧
        Integrable cX a.toJordanDecomposition.negPart := by
  rw [SignedMeasure.totalVariation, integrable_add_measure]

/-! ### Subsection 5.1: Optimal Signed Couplings and Optimal Transport Kernel Connectedness -/

/-- Definition 5.1 (scoped): `g` is an optimal signed coupling between `a` and `b` on a domain
`S ⊆ Measure X` if `g = signedCompProd a K` for a Markov kernel `K` that is an optimal transport
kernel on `S`, satisfies `a.totalVariation ∈ S` with finite total-variation transport cost, and
pushes `a` to `b` (`signedKernelBind a K = b`). -/
def IsOptimalSignedCouplingOn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (S : Set (Measure X)) (g : SignedMeasure (X × Y))
    (a : SignedMeasure X) (b : SignedMeasure Y) : Prop :=
  ∃ K : Kernel X Y, ∃ _ : IsMarkovKernel K,
    IsOptimalTransportKernelOn (ennrealCost c) K S ∧
      a.totalVariation ∈ S ∧
      kantorovichFunctional c (a.totalVariation ⊗ₘ K) ≠ ⊤ ∧
      signedKernelBind a K = b ∧
      g = signedCompProd a K

/-- Characteristic formula for `IsOptimalSignedCouplingOn`. -/
theorem isOptimalSignedCouplingOn_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (S : Set (Measure X)) (g : SignedMeasure (X × Y))
    (a : SignedMeasure X) (b : SignedMeasure Y) :
    IsOptimalSignedCouplingOn c S g a b ↔
      ∃ K : Kernel X Y, ∃ _ : IsMarkovKernel K,
        IsOptimalTransportKernelOn (ennrealCost c) K S ∧
          a.totalVariation ∈ S ∧
          kantorovichFunctional c (a.totalVariation ⊗ₘ K) ≠ ⊤ ∧
          signedKernelBind a K = b ∧
          g = signedCompProd a K := by
  rfl

/-- Unfolding equivalence for `IsOptimalSignedCouplingOn`. -/
@[simp, grind =]
theorem isOptimalSignedCouplingOn_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {S : Set (Measure X)} {g : SignedMeasure (X × Y)}
    {a : SignedMeasure X} {b : SignedMeasure Y} :
    IsOptimalSignedCouplingOn c S g a b ↔
      ∃ K : Kernel X Y, ∃ _ : IsMarkovKernel K,
        IsOptimalTransportKernelOn (ennrealCost c) K S ∧
          a.totalVariation ∈ S ∧
          kantorovichFunctional c (a.totalVariation ⊗ₘ K) ≠ ⊤ ∧
          signedKernelBind a K = b ∧
          g = signedCompProd a K := by
  rfl

/-- Definition 5.1 (global): `g` is an optimal signed coupling between `a` and `b` if it is an
optimal signed coupling on `Set.univ`. -/
def IsOptimalSignedCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (g : SignedMeasure (X × Y))
    (a : SignedMeasure X) (b : SignedMeasure Y) : Prop :=
  IsOptimalSignedCouplingOn c Set.univ g a b

/-- Characteristic formula for `IsOptimalSignedCoupling`. -/
theorem isOptimalSignedCoupling_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (g : SignedMeasure (X × Y))
    (a : SignedMeasure X) (b : SignedMeasure Y) :
    IsOptimalSignedCoupling c g a b ↔ IsOptimalSignedCouplingOn c Set.univ g a b := by
  rfl

/-- Unfolding equivalence for `IsOptimalSignedCoupling`. -/
@[simp, grind =]
theorem isOptimalSignedCoupling_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {g : SignedMeasure (X × Y)}
    {a : SignedMeasure X} {b : SignedMeasure Y} :
    IsOptimalSignedCoupling c g a b ↔ IsOptimalSignedCouplingOn c Set.univ g a b := by
  rfl

/-- Two signed measures `a` and `b` are connected by an optimal transport kernel on `S` if there
exists an optimal transport kernel `K` on `S` with `a.totalVariation ∈ S` and finite
total-variation cost such that `signedKernelBind a K = b`. -/
def AreConnectedByOptimalTransportKernelOn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (S : Set (Measure X))
    (a : SignedMeasure X) (b : SignedMeasure Y) : Prop :=
  ∃ K : Kernel X Y, ∃ _ : IsMarkovKernel K,
    IsOptimalTransportKernelOn (ennrealCost c) K S ∧
      a.totalVariation ∈ S ∧
      kantorovichFunctional c (a.totalVariation ⊗ₘ K) ≠ ⊤ ∧
      signedKernelBind a K = b

/-- Characteristic formula for `AreConnectedByOptimalTransportKernelOn`. -/
theorem areConnectedByOptimalTransportKernelOn_def {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (c : X × Y → ℝ) (S : Set (Measure X))
    (a : SignedMeasure X) (b : SignedMeasure Y) :
    AreConnectedByOptimalTransportKernelOn c S a b ↔
      ∃ K : Kernel X Y, ∃ _ : IsMarkovKernel K,
        IsOptimalTransportKernelOn (ennrealCost c) K S ∧
          a.totalVariation ∈ S ∧
          kantorovichFunctional c (a.totalVariation ⊗ₘ K) ≠ ⊤ ∧
          signedKernelBind a K = b := by
  rfl

/-- Unfolding equivalence for `AreConnectedByOptimalTransportKernelOn`. -/
@[simp, grind =]
theorem areConnectedByOptimalTransportKernelOn_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {S : Set (Measure X)}
    {a : SignedMeasure X} {b : SignedMeasure Y} :
    AreConnectedByOptimalTransportKernelOn c S a b ↔
      ∃ K : Kernel X Y, ∃ _ : IsMarkovKernel K,
        IsOptimalTransportKernelOn (ennrealCost c) K S ∧
          a.totalVariation ∈ S ∧
          kantorovichFunctional c (a.totalVariation ⊗ₘ K) ≠ ⊤ ∧
          signedKernelBind a K = b := by
  rfl

/-- Global optimal-transport kernel connectedness between two signed measures `a` and `b`. -/
def AreConnectedByOptimalTransportKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (a : SignedMeasure X) (b : SignedMeasure Y) : Prop :=
  AreConnectedByOptimalTransportKernelOn c Set.univ a b

/-- Characteristic formula for `AreConnectedByOptimalTransportKernel`. -/
theorem areConnectedByOptimalTransportKernel_def {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (c : X × Y → ℝ) (a : SignedMeasure X) (b : SignedMeasure Y) :
    AreConnectedByOptimalTransportKernel c a b ↔
      AreConnectedByOptimalTransportKernelOn c Set.univ a b := by
  rfl

/-- Unfolding equivalence for `AreConnectedByOptimalTransportKernel`. -/
@[simp, grind =]
theorem areConnectedByOptimalTransportKernel_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {a : SignedMeasure X} {b : SignedMeasure Y} :
    AreConnectedByOptimalTransportKernel c a b ↔
      AreConnectedByOptimalTransportKernelOn c Set.univ a b := by
  rfl

/-- Every optimal signed coupling witnesses kernel connectedness between its marginals. -/
theorem IsOptimalSignedCouplingOn.areConnectedByOptimalTransportKernelOn {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {c : X × Y → ℝ} {S : Set (Measure X)}
    {g : SignedMeasure (X × Y)} {a : SignedMeasure X} {b : SignedMeasure Y}
    (hg : IsOptimalSignedCouplingOn c S g a b) :
    AreConnectedByOptimalTransportKernelOn c S a b := by
  obtain ⟨K, hMarkov, hK_opt, haS, hfin, hbind, _⟩ := hg
  exact ⟨K, hMarkov, hK_opt, haS, hfin, hbind⟩

/-- Existence of an optimal signed coupling between `a` and `b` on `S` is equivalent to `a` and
`b` being connected by an optimal transport kernel on `S`. -/
theorem exists_isOptimalSignedCouplingOn_iff_areConnectedByOptimalTransportKernelOn {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ) (S : Set (Measure X))
    (a : SignedMeasure X) (b : SignedMeasure Y) :
    (∃ g, IsOptimalSignedCouplingOn c S g a b) ↔
      AreConnectedByOptimalTransportKernelOn c S a b := by
  refine ⟨fun ⟨_, hg⟩ ↦ hg.areConnectedByOptimalTransportKernelOn, ?_⟩
  rintro ⟨K, hMarkov, hK_opt, haS, hfin, hbind⟩
  exact ⟨signedCompProd a K, K, hMarkov, hK_opt, haS, hfin, hbind, rfl⟩

/-- Global equivalence between existence of an optimal signed coupling and kernel connectedness. -/
theorem exists_isOptimalSignedCoupling_iff_areConnectedByOptimalTransportKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ)
    (a : SignedMeasure X) (b : SignedMeasure Y) :
    (∃ g, IsOptimalSignedCoupling c g a b) ↔ AreConnectedByOptimalTransportKernel c a b :=
  exists_isOptimalSignedCouplingOn_iff_areConnectedByOptimalTransportKernelOn c Set.univ a b

/-- Restricting the domain `S₂` to a subset `S₁` containing `a.totalVariation` preserves
optimal-transport kernel connectedness. -/
theorem AreConnectedByOptimalTransportKernelOn.mono {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {S₁ S₂ : Set (Measure X)}
    {a : SignedMeasure X} {b : SignedMeasure Y}
    (h : AreConnectedByOptimalTransportKernelOn c S₂ a b)
    (hsub : S₁ ⊆ S₂) (haS₁ : a.totalVariation ∈ S₁) :
    AreConnectedByOptimalTransportKernelOn c S₁ a b := by
  obtain ⟨K, hMarkov, hK_opt, _, hfin, hbind⟩ := h
  exact ⟨K, hMarkov, hK_opt.mono hsub, haS₁, hfin, hbind⟩

/-! ### Subsection 5.1: Jordan Marginal Identities and Theorem 5.1 -/

private theorem jordan_pos_neg_univ_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {a : SignedMeasure X} {b : SignedMeasure Y}
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hint : a Set.univ = b Set.univ) :
    a.toJordanDecomposition.posPart Set.univ = b.toJordanDecomposition.posPart Set.univ ∧
      a.toJordanDecomposition.negPart Set.univ = b.toJordanDecomposition.negPart Set.univ := by
  have hsum_enn :
      a.toJordanDecomposition.posPart Set.univ + a.toJordanDecomposition.negPart Set.univ =
        b.toJordanDecomposition.posPart Set.univ + b.toJordanDecomposition.negPart Set.univ := by
    simpa only [SignedMeasure.totalVariation, add_apply] using hmass
  have hsum_real : (a.toJordanDecomposition.posPart Set.univ).toReal +
      (a.toJordanDecomposition.negPart Set.univ).toReal =
        (b.toJordanDecomposition.posPart Set.univ).toReal +
          (b.toJordanDecomposition.negPart Set.univ).toReal := by
    have h := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  have hdiff_real : (a.toJordanDecomposition.posPart Set.univ).toReal -
      (a.toJordanDecomposition.negPart Set.univ).toReal =
        (b.toJordanDecomposition.posPart Set.univ).toReal -
          (b.toJordanDecomposition.negPart Set.univ).toReal := by
    rw [a.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ,
      b.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ] at hint
    simpa only [measureReal_def] using hint
  have hpos_real : (a.toJordanDecomposition.posPart Set.univ).toReal =
      (b.toJordanDecomposition.posPart Set.univ).toReal := by linarith
  have hneg_real : (a.toJordanDecomposition.negPart Set.univ).toReal =
      (b.toJordanDecomposition.negPart Set.univ).toReal := by linarith
  exact ⟨(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hpos_real,
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hneg_real⟩

/-- If signed measures `a` and `b` have the same total-variation mass and the same net integral,
then their positive Jordan parts have equal total mass `a⁺(X) = b⁺(Y)`. -/
theorem posPart_univ_eq_of_eq_mass_eq_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {a : SignedMeasure X} {b : SignedMeasure Y}
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hint : a Set.univ = b Set.univ) :
    a.toJordanDecomposition.posPart Set.univ = b.toJordanDecomposition.posPart Set.univ :=
  (jordan_pos_neg_univ_eq hmass hint).1

/-- If signed measures `a` and `b` have the same total-variation mass and the same net integral,
then their negative Jordan parts have equal total mass `a⁻(X) = b⁻(Y)`. -/
theorem negPart_univ_eq_of_eq_mass_eq_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {a : SignedMeasure X} {b : SignedMeasure Y}
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hint : a Set.univ = b Set.univ) :
    a.toJordanDecomposition.negPart Set.univ = b.toJordanDecomposition.negPart Set.univ :=
  (jordan_pos_neg_univ_eq hmass hint).2

private theorem eq_of_le_of_measure_univ_eq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] (hle : μ ≤ ν) (huniv : μ Set.univ = ν Set.univ) :
    μ = ν := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hle
  ext s hs
  have h1 : μ s + μ sᶜ = ν s + ν sᶜ := by
    rw [measure_add_measure_compl hs, measure_add_measure_compl hs, huniv]
  have h1_real : (μ s).toReal + (μ sᶜ).toReal = (ν s).toReal + (ν sᶜ).toReal := by
    have h := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  have hle1 : (μ s).toReal ≤ (ν s).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hle s)
  have hle2 : (μ sᶜ).toReal ≤ (ν sᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hle sᶜ)
  have heq_real : (μ s).toReal = (ν s).toReal := by linarith
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 heq_real

private theorem optimalSignedCouplingOn_ac_of_compatible
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y]
    {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    {a : SignedMeasure X} {b : SignedMeasure Y}
    (ha_mom : Integrable cX a.totalVariation) (hb_mom : Integrable cY b.totalVariation)
    {γPos γNeg : Measure (X × Y)} [IsFiniteMeasure γPos] [IsFiniteMeasure γNeg]
    (hoptPos : TauCeti.IsOptimalCoupling (ennrealCost c) γPos
      a.toJordanDecomposition.posPart b.toJordanDecomposition.posPart)
    (hoptNeg : TauCeti.IsOptimalCoupling (ennrealCost c) γNeg
      a.toJordanDecomposition.negPart b.toJordanDecomposition.negPart)
    (hcompat : AreCCMCompatible c γPos γNeg) :
    IsOptimalSignedCouplingOn c {η | η ≪ a.totalVariation}
      (γPos.toSignedMeasure - γNeg.toSignedMeasure) a b := by
  let γ : Measure (X × Y) := γPos + γNeg
  have hγ_fst : γ.fst = a.totalVariation := by
    dsimp [γ]
    rw [Measure.fst_add, hoptPos.toIsCoupling.fst_eq, hoptNeg.toIsCoupling.fst_eq,
      SignedMeasure.totalVariation]
  have hγ_snd : γ.snd = b.totalVariation := by
    dsimp [γ]
    rw [Measure.snd_add, hoptPos.toIsCoupling.snd_eq, hoptNeg.toIsCoupling.snd_eq,
      SignedMeasure.totalVariation]
  have hγ_coup : TauCeti.IsCoupling γ a.totalVariation b.totalVariation := ⟨hγ_fst, hγ_snd⟩
  have hK_opt : IsOptimalTransportKernelOn (ennrealCost c) γ.condKernel
      {η | η ≪ a.totalVariation} :=
    isOptimalTransportKernelOn_condKernel_of_isCyclicallyMonotone_support
      hc_cont hc_nn hγ_coup (areCCMCompatible_iff_support_add.1 hcompat)
  have hdis : a.totalVariation ⊗ₘ γ.condKernel = γ := by
    rw [← hγ_fst]
    exact Measure.disintegrate γ γ.condKernel
  have hfin : kantorovichFunctional c (a.totalVariation ⊗ₘ γ.condKernel) ≠ ⊤ := by
    rw [hdis]
    have hsum_int : Integrable (fun z : X × Y ↦ cX z.1 + cY z.2) γ :=
      hγ_coup.integrable_add_split ha_mom hb_mom
    have hc_int : Integrable c γ := by
      refine hsum_int.abs.mono' hc_cont.measurable.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hc_nn z)]
      exact (hc_le z.1 z.2).trans (le_abs_self _)
    rw [← ofReal_integral_eq_kantorovichFunctional hc_nn hc_int]
    exact ENNReal.ofReal_ne_top
  have hperp : γPos.fst ⟂ₘ γNeg.fst := by
    rw [hoptPos.toIsCoupling.fst_eq, hoptNeg.toIsCoupling.fst_eq]
    exact a.toJordanDecomposition.mutuallySingular
  obtain ⟨hcp_pos, hcp_neg⟩ := compProd_add_condKernel_of_mutuallySingular hperp
  rw [hoptPos.toIsCoupling.fst_eq] at hcp_pos
  rw [hoptNeg.toIsCoupling.fst_eq] at hcp_neg
  have hbind_pos : γ.condKernel ∘ₘ a.toJordanDecomposition.posPart =
      b.toJordanDecomposition.posPart := by
    rw [← Measure.snd_compProd, hcp_pos, hoptPos.toIsCoupling.snd_eq]
  have hbind_neg : γ.condKernel ∘ₘ a.toJordanDecomposition.negPart =
      b.toJordanDecomposition.negPart := by
    rw [← Measure.snd_compProd, hcp_neg, hoptNeg.toIsCoupling.snd_eq]
  have hbind : signedKernelBind a γ.condKernel = b := by
    rw [signedKernelBind_def, Measure.toSignedMeasure_congr hbind_pos,
      Measure.toSignedMeasure_congr hbind_neg]
    exact b.toSignedMeasure_toJordanDecomposition
  have hg_eq : γPos.toSignedMeasure - γNeg.toSignedMeasure = signedCompProd a γ.condKernel := by
    rw [signedCompProd_def, Measure.toSignedMeasure_congr hcp_pos,
      Measure.toSignedMeasure_congr hcp_neg]
  exact ⟨γ.condKernel, inferInstance, hK_opt, Measure.AbsolutelyContinuous.rfl, hfin, hbind, hg_eq⟩

/-- Theorem 5.1 (`thm:kernelsandsignedmeasures`): let `a` and `b` be signed measures on Polish
Borel spaces `X, Y` (`Y` nonempty) with equal total-variation mass, equal net integral, and
finite `cX`- and `cY`-moments for a continuous nonnegative cost `c(x, y) ≤ cX(x) + cY(y)`.
Then `a` and `b` are connected by an optimal transport kernel on some domain `S` (equivalently, on
`{η | η ≪ a.totalVariation}`) if and only if there exist $c$-CM compatible optimal couplings
`γPos` between `a⁺` and `b⁺` and `γNeg` between `a⁻` and `b⁻`. -/
theorem areConnectedByOptimalTransportKernelOn_iff_exists_compatible_optimalCouplings
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y]
    {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    {a : SignedMeasure X} {b : SignedMeasure Y}
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hint : a Set.univ = b Set.univ)
    (ha_mom : Integrable cX a.totalVariation) (hb_mom : Integrable cY b.totalVariation) :
    (∃ S, AreConnectedByOptimalTransportKernelOn c S a b) ↔
      ∃ (γPos γNeg : Measure (X × Y)) (_ : IsFiniteMeasure γPos) (_ : IsFiniteMeasure γNeg),
        TauCeti.IsOptimalCoupling (ennrealCost c) γPos
          a.toJordanDecomposition.posPart b.toJordanDecomposition.posPart ∧
        TauCeti.IsOptimalCoupling (ennrealCost c) γNeg
          a.toJordanDecomposition.negPart b.toJordanDecomposition.negPart ∧
        AreCCMCompatible c γPos γNeg := by
  constructor
  · rintro ⟨S, K, hMarkov, hK_opt, haS, hfin, hbind⟩
    have hbind_bal : (K ∘ₘ a.toJordanDecomposition.posPart) + b.toJordanDecomposition.negPart =
        (K ∘ₘ a.toJordanDecomposition.negPart) + b.toJordanDecomposition.posPart := by
      have hs :
          ((K ∘ₘ a.toJordanDecomposition.posPart) +
            b.toJordanDecomposition.negPart).toSignedMeasure =
            (b.toJordanDecomposition.posPart +
              (K ∘ₘ a.toJordanDecomposition.negPart)).toSignedMeasure := by
        rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
        refine sub_eq_sub_iff_add_eq_add.1 ?_
        calc
          (K ∘ₘ a.toJordanDecomposition.posPart).toSignedMeasure -
              (K ∘ₘ a.toJordanDecomposition.negPart).toSignedMeasure
              = signedKernelBind a K := rfl
          _ = b := hbind
          _ = b.toJordanDecomposition.posPart.toSignedMeasure -
                b.toJordanDecomposition.negPart.toSignedMeasure :=
              b.toSignedMeasure_toJordanDecomposition.symm
      have hs' :
          ((K ∘ₘ a.toJordanDecomposition.posPart) +
            b.toJordanDecomposition.negPart).toSignedMeasure =
            ((K ∘ₘ a.toJordanDecomposition.negPart) +
              b.toJordanDecomposition.posPart).toSignedMeasure :=
        hs.trans (Measure.toSignedMeasure_congr
          (add_comm b.toJordanDecomposition.posPart (K ∘ₘ a.toJordanDecomposition.negPart)))
      exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 hs'
    obtain ⟨E, hEm, hbE, hbEc⟩ := b.toJordanDecomposition.mutuallySingular
    have hneg_le : b.toJordanDecomposition.negPart ≤ K ∘ₘ a.toJordanDecomposition.negPart := by
      refine Measure.le_iff.2 fun B hB ↦ ?_
      have hsplit : B = (B ∩ E) ∪ (B ∩ Eᶜ) := (inter_union_compl B E).symm
      have hdisj : Disjoint (B ∩ E) (B ∩ Eᶜ) :=
        Set.disjoint_iff.2 fun y ⟨hy1, hy2⟩ ↦ hy2.2 hy1.2
      have hEc_zero : b.toJordanDecomposition.negPart (B ∩ Eᶜ) = 0 :=
        measure_mono_null inter_subset_right hbEc
      have hbpos_zero : b.toJordanDecomposition.posPart (B ∩ E) = 0 :=
        measure_mono_null inter_subset_right hbE
      have hbal_eval := congrArg (fun ρ : Measure Y ↦ ρ (B ∩ E)) hbind_bal
      simp only [add_apply, hbpos_zero, add_zero] at hbal_eval
      calc
        b.toJordanDecomposition.negPart B
            = b.toJordanDecomposition.negPart (B ∩ E) +
                b.toJordanDecomposition.negPart (B ∩ Eᶜ) := by
              rw [← measure_union hdisj (hB.inter hEm.compl), ← hsplit]
        _ = b.toJordanDecomposition.negPart (B ∩ E) := by rw [hEc_zero, add_zero]
        _ ≤ (K ∘ₘ a.toJordanDecomposition.posPart) (B ∩ E) +
              b.toJordanDecomposition.negPart (B ∩ E) := le_add_self
        _ = (K ∘ₘ a.toJordanDecomposition.negPart) (B ∩ E) := hbal_eval
        _ ≤ (K ∘ₘ a.toJordanDecomposition.negPart) B := measure_mono inter_subset_left
    have hneg_univ : (K ∘ₘ a.toJordanDecomposition.negPart) Set.univ =
        b.toJordanDecomposition.negPart Set.univ := by
      rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
      simp [negPart_univ_eq_of_eq_mass_eq_integral hmass hint]
    have hbind_neg : K ∘ₘ a.toJordanDecomposition.negPart = b.toJordanDecomposition.negPart :=
      (eq_of_le_of_measure_univ_eq hneg_le hneg_univ.symm).symm
    have hbind_pos : K ∘ₘ a.toJordanDecomposition.posPart = b.toJordanDecomposition.posPart := by
      rw [hbind_neg] at hbind_bal
      ext B hB
      have h := congrArg (fun ρ : Measure Y ↦ ρ B) hbind_bal
      simp only [add_apply] at h
      exact (ENNReal.add_right_inj (measure_ne_top _ B)).1 ((add_comm _ _).trans h)
    let γPos : Measure (X × Y) := a.toJordanDecomposition.posPart ⊗ₘ K
    let γNeg : Measure (X × Y) := a.toJordanDecomposition.negPart ⊗ₘ K
    have hsum_comp : γPos + γNeg = a.totalVariation ⊗ₘ K := by
      dsimp [γPos, γNeg]
      rw [← Measure.compProd_add_left, SignedMeasure.totalVariation]
    have hfin' : ∫⁻ z, ennrealCost c z ∂(a.totalVariation ⊗ₘ K) ≠ ⊤ := by
      rwa [← kantorovichFunctional_def]
    have htc : TauCeti.transportCost (ennrealCost c)
        a.totalVariation (K ∘ₘ a.totalVariation) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin'
        (TauCeti.transportCost_le_lintegral
          (TauCeti.isCoupling_compProd a.totalVariation K) (ennrealCost c))
    have hopt_tot := (isOptimalTransportKernelOn_iff.1 hK_opt).2 a.totalVariation haS htc
    have hsupp_enn := isCyclicallyMonotone_support_of_isOptimalCoupling_finite
      (continuous_ennrealCost hc_cont) hopt_tot htc
    rw [← hsum_comp, Measure.support_add, ennrealCost_def] at hsupp_enn
    have hcompat : AreCCMCompatible c γPos γNeg :=
      areCCMCompatible_iff.2 ((TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).1 hsupp_enn)
    have hsupp_pos : TauCeti.IsCyclicallyMonotone (ennrealCost c) γPos.support := by
      rw [ennrealCost_def]
      exact (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).2
        ((areCCMCompatible_iff.1 hcompat).mono subset_union_left)
    have hsupp_neg : TauCeti.IsCyclicallyMonotone (ennrealCost c) γNeg.support := by
      rw [ennrealCost_def]
      exact (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).2
        ((areCCMCompatible_iff.1 hcompat).mono subset_union_right)
    have hcoup_pos : TauCeti.IsCoupling γPos
        a.toJordanDecomposition.posPart b.toJordanDecomposition.posPart := by
      rw [← hbind_pos]
      exact TauCeti.isCoupling_compProd a.toJordanDecomposition.posPart K
    have hcoup_neg : TauCeti.IsCoupling γNeg
        a.toJordanDecomposition.negPart b.toJordanDecomposition.negPart := by
      rw [← hbind_neg]
      exact TauCeti.isCoupling_compProd a.toJordanDecomposition.negPart K
    have hopt_pos := isOptimalCoupling_finite_of_isCyclicallyMonotone
      (measurable_ennrealCost hc_cont.measurable) (ennrealCost_ne_top c)
      hcoup_pos hsupp_pos Measure.support_mem_ae
    have hopt_neg := isOptimalCoupling_finite_of_isCyclicallyMonotone
      (measurable_ennrealCost hc_cont.measurable) (ennrealCost_ne_top c)
      hcoup_neg hsupp_neg Measure.support_mem_ae
    exact ⟨γPos, γNeg, inferInstance, inferInstance, hopt_pos, hopt_neg, hcompat⟩
  · rintro ⟨γPos, γNeg, _, _, hoptPos, hoptNeg, hcompat⟩
    exact ⟨{η | η ≪ a.totalVariation},
      (optimalSignedCouplingOn_ac_of_compatible hc_cont hc_nn hc_le ha_mom hb_mom
        hoptPos hoptNeg hcompat).areConnectedByOptimalTransportKernelOn⟩

/-- Specialization of Theorem 5.1 to the canonical absolutely-continuous domain
`{η | η ≪ a.totalVariation}`: `a` and `b` are connected by an optimal transport kernel on
`{η | η ≪ a.totalVariation}` if and only if there exist $c$-CM compatible optimal couplings
between `(a⁺, b⁺)` and `(a⁻, b⁻)`. -/
theorem areConnectedByOptimalTransportKernelOn_ac_iff_exists_compatible_optimalCouplings
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y]
    {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    {a : SignedMeasure X} {b : SignedMeasure Y}
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hint : a Set.univ = b Set.univ)
    (ha_mom : Integrable cX a.totalVariation) (hb_mom : Integrable cY b.totalVariation) :
    AreConnectedByOptimalTransportKernelOn c {η | η ≪ a.totalVariation} a b ↔
      ∃ (γPos γNeg : Measure (X × Y)) (_ : IsFiniteMeasure γPos) (_ : IsFiniteMeasure γNeg),
        TauCeti.IsOptimalCoupling (ennrealCost c) γPos
          a.toJordanDecomposition.posPart b.toJordanDecomposition.posPart ∧
        TauCeti.IsOptimalCoupling (ennrealCost c) γNeg
          a.toJordanDecomposition.negPart b.toJordanDecomposition.negPart ∧
        AreCCMCompatible c γPos γNeg := by
  refine ⟨fun h ↦ (areConnectedByOptimalTransportKernelOn_iff_exists_compatible_optimalCouplings
    hc_cont hc_nn hc_le hmass hint ha_mom hb_mom).1 ⟨{η | η ≪ a.totalVariation}, h⟩, ?_⟩
  rintro ⟨γPos, γNeg, _, _, hoptPos, hoptNeg, hcompat⟩
  exact (optimalSignedCouplingOn_ac_of_compatible hc_cont hc_nn hc_le ha_mom hb_mom
    hoptPos hoptNeg hcompat).areConnectedByOptimalTransportKernelOn

/-- Optimal-signed-coupling counterpart to Theorem 5.1: existence of an optimal signed coupling
`g` between `a` and `b` on some domain `S` (equivalently, on `{η | η ≪ a.totalVariation}`) is
equivalent to the existence of $c$-CM compatible optimal couplings `γPos` between `a⁺` and `b⁺`
and `γNeg` between `a⁻` and `b⁻`, in which case `g = γPos.toSignedMeasure - γNeg.toSignedMeasure`
witnesses optimality on `{η | η ≪ a.totalVariation}`. -/
theorem exists_optimalSignedCouplingOn_iff_exists_compatible_optimalCouplings
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y]
    {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    {a : SignedMeasure X} {b : SignedMeasure Y}
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hint : a Set.univ = b Set.univ)
    (ha_mom : Integrable cX a.totalVariation) (hb_mom : Integrable cY b.totalVariation) :
    (∃ S g, IsOptimalSignedCouplingOn c S g a b) ↔
      ∃ (γPos γNeg : Measure (X × Y)) (_ : IsFiniteMeasure γPos) (_ : IsFiniteMeasure γNeg),
        TauCeti.IsOptimalCoupling (ennrealCost c) γPos
          a.toJordanDecomposition.posPart b.toJordanDecomposition.posPart ∧
        TauCeti.IsOptimalCoupling (ennrealCost c) γNeg
          a.toJordanDecomposition.negPart b.toJordanDecomposition.negPart ∧
        AreCCMCompatible c γPos γNeg ∧
        IsOptimalSignedCouplingOn c {η | η ≪ a.totalVariation}
          (γPos.toSignedMeasure - γNeg.toSignedMeasure) a b := by
  have hthm := areConnectedByOptimalTransportKernelOn_iff_exists_compatible_optimalCouplings
    hc_cont hc_nn hc_le hmass hint ha_mom hb_mom
  refine ⟨?_, ?_⟩
  · rintro ⟨S, g, hg⟩
    obtain ⟨γPos, γNeg, hfinPos, hfinNeg, hoptPos, hoptNeg, hcompat⟩ :=
      hthm.1 ⟨S, hg.areConnectedByOptimalTransportKernelOn⟩
    exact ⟨γPos, γNeg, hfinPos, hfinNeg, hoptPos, hoptNeg, hcompat,
      optimalSignedCouplingOn_ac_of_compatible hc_cont hc_nn hc_le ha_mom hb_mom
        hoptPos hoptNeg hcompat⟩
  · rintro ⟨γPos, γNeg, _, _, _, _, _, hg⟩
    exact ⟨{η | η ≪ a.totalVariation}, γPos.toSignedMeasure - γNeg.toSignedMeasure, hg⟩

/-! ### Subsection 5.1: Example 5.1 — Non-Transitivity in Dimension `≥ 2` -/

/-- Point `(u, v) ∈ EuclideanSpace ℝ (Fin 2)` constructed from Cartesian coordinates `u, v : ℝ`. -/
def r2Point (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u, v]

/-- Characteristic formula for `r2Point`. -/
theorem r2Point_def (u v : ℝ) :
    r2Point u v = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u, v] := by
  rfl

/-- First coordinate of `r2Point u v`. -/
@[simp, grind =]
theorem r2Point_apply_zero (u v : ℝ) : r2Point u v 0 = u := by
  simp [r2Point_def]

/-- Second coordinate of `r2Point u v`. -/
@[simp, grind =]
theorem r2Point_apply_one (u v : ℝ) : r2Point u v 1 = v := by
  simp [r2Point_def]

private theorem r2Point_ne_of_fst_ne {u₁ v₁ u₂ v₂ : ℝ} (h : u₁ ≠ u₂) :
    r2Point u₁ v₁ ≠ r2Point u₂ v₂ := by
  intro heq
  apply h
  simpa only [r2Point_apply_zero] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq

private theorem quadCost_r2Point (u₁ v₁ u₂ v₂ : ℝ) :
    ‖r2Point u₂ v₂ - r2Point u₁ v₁‖ ^ 2 = (u₂ - u₁) ^ 2 + (v₂ - v₁) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [r2Point_apply_zero, r2Point_apply_one, Real.norm_eq_abs, sq_abs]

private theorem isCyclicallyMonotone_pair {X Y : Type*} (c : X × Y → ℝ)
    {x₀ x₁ : X} {y₀ y₁ : Y} (hx : x₀ ≠ x₁)
    (hswap : c (x₀, y₀) + c (x₁, y₁) ≤ c (x₀, y₁) + c (x₁, y₀)) :
    TauCeti.IsCyclicallyMonotone c {(x₀, y₀), (x₁, y₁)} := by
  classical
  rw [TauCeti.isCyclicallyMonotone_iff]
  intro n xs ys hmem σ
  let p₀ : X × Y := (x₀, y₀)
  let p₁ : X × Y := (x₁, y₁)
  have hp_ne : p₀ ≠ p₁ := fun h ↦ hx (Prod.mk.inj h).1
  let U : Finset (Fin n) := Finset.univ
  let A : Finset (Fin n) := U.filter fun i ↦ (xs i, ys i) = p₀
  let B : Finset (Fin n) := U.filter fun i ↦ (xs i, ys i) = p₁
  have hpart : ∀ i ∈ U, (xs i, ys i) = p₀ ∨ (xs i, ys i) = p₁ := by
    intro i _
    simpa [p₀, p₁] using hmem i
  have hdisj_AB : Disjoint A B :=
    Finset.disjoint_filter.2 fun i _ h0 h1 ↦ hp_ne (h0.symm.trans h1)
  have hunion_AB : A ∪ B = U := by
    ext i
    simp only [A, B, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hpart i (Finset.mem_univ i)⟩
  let A₀ : Finset (Fin n) := A.filter fun i ↦ (xs (σ i), ys (σ i)) = p₀
  let A₁ : Finset (Fin n) := A.filter fun i ↦ (xs (σ i), ys (σ i)) = p₁
  let B₀ : Finset (Fin n) := B.filter fun i ↦ (xs (σ i), ys (σ i)) = p₀
  let B₁ : Finset (Fin n) := B.filter fun i ↦ (xs (σ i), ys (σ i)) = p₁
  have hA_disj : Disjoint A₀ A₁ :=
    Finset.disjoint_filter.2 fun i _ h0 h1 ↦ hp_ne (h0.symm.trans h1)
  have hA_union : A₀ ∪ A₁ = A := by
    ext i
    simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
    rcases hpart (σ i) (Finset.mem_univ _) with h0 | h1
    · exact Or.inl ⟨hi, h0⟩
    · exact Or.inr ⟨hi, h1⟩
  have hB_disj : Disjoint B₀ B₁ :=
    Finset.disjoint_filter.2 fun i _ h0 h1 ↦ hp_ne (h0.symm.trans h1)
  have hB_union : B₀ ∪ B₁ = B := by
    ext i
    simp only [B₀, B₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
    rcases hpart (σ i) (Finset.mem_univ _) with h0 | h1
    · exact Or.inl ⟨hi, h0⟩
    · exact Or.inr ⟨hi, h1⟩
  have hσ_A : (A₀ ∪ B₀).image σ = A := by
    ext j
    simp only [A₀, B₀, A, B, U, Finset.mem_image, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩⟩
    · rintro ⟨i, ⟨_, h0⟩ | ⟨_, h0⟩, rfl⟩ <;> exact h0
    · rw [σ.apply_symm_apply]
      rcases hpart (σ.symm j) (Finset.mem_univ _) with h0 | h1
      · exact Or.inl ⟨h0, hj⟩
      · exact Or.inr ⟨h1, hj⟩
  have hdisj_A₀B₀ : Disjoint A₀ B₀ := by
    refine Finset.disjoint_left.2 fun i hiA hiB ↦ ?_
    exact Finset.disjoint_left.1 hdisj_AB (Finset.mem_filter.1 hiA).1 (Finset.mem_filter.1 hiB).1
  have hcard_A : A₀.card + A₁.card = A.card := by
    rw [← Finset.card_union_of_disjoint hA_disj, hA_union]
  have hcard_σA : A₀.card + B₀.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj_A₀B₀, ← hσ_A,
      Finset.card_image_of_injective _ σ.injective]
  have hcard_eq : A₁.card = B₀.card := by omega
  have hsum_lhs : ∑ i : Fin n, c (xs i, ys i) =
      (A₀.card : ℝ) * c (x₀, y₀) + (B₁.card : ℝ) * c (x₁, y₁) +
        (A₁.card : ℝ) * (c (x₀, y₀) + c (x₁, y₁)) := by
    have h1 : ∑ i : Fin n, c (xs i, ys i) =
        (∑ i ∈ A, c (xs i, ys i)) + ∑ i ∈ B, c (xs i, ys i) := by
      rw [← Finset.sum_union hdisj_AB, hunion_AB]
    have hA_sum : ∑ i ∈ A, c (xs i, ys i) = (A.card : ℝ) * c (x₀, y₀) := by
      have hc : ∀ i ∈ A, c (xs i, ys i) = c (x₀, y₀) := fun i hi ↦ by
        have h := (Finset.mem_filter.1 hi).2
        simp only [p₀, Prod.mk.injEq] at h
        rw [h.1, h.2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hB_sum : ∑ i ∈ B, c (xs i, ys i) = (B.card : ℝ) * c (x₁, y₁) := by
      have hc : ∀ i ∈ B, c (xs i, ys i) = c (x₁, y₁) := fun i hi ↦ by
        have h := (Finset.mem_filter.1 hi).2
        simp only [p₁, Prod.mk.injEq] at h
        rw [h.1, h.2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hB_card : B₀.card + B₁.card = B.card := by
      rw [← Finset.card_union_of_disjoint hB_disj, hB_union]
    rw [h1, hA_sum, hB_sum, ← hcard_A, ← hB_card, ← hcard_eq]
    push_cast
    ring
  have hsum_rhs : ∑ i : Fin n, c (xs i, ys (σ i)) =
      (A₀.card : ℝ) * c (x₀, y₀) + (B₁.card : ℝ) * c (x₁, y₁) +
        (A₁.card : ℝ) * (c (x₀, y₁) + c (x₁, y₀)) := by
    have h1 : ∑ i : Fin n, c (xs i, ys (σ i)) =
        ((∑ i ∈ A₀, c (xs i, ys (σ i))) + ∑ i ∈ A₁, c (xs i, ys (σ i))) +
          ((∑ i ∈ B₀, c (xs i, ys (σ i))) + ∑ i ∈ B₁, c (xs i, ys (σ i))) := by
      rw [← Finset.sum_union hA_disj, hA_union, ← Finset.sum_union hB_disj, hB_union,
        ← Finset.sum_union hdisj_AB, hunion_AB]
    have hA₀_s : ∑ i ∈ A₀, c (xs i, ys (σ i)) = (A₀.card : ℝ) * c (x₀, y₀) := by
      have hc : ∀ i ∈ A₀, c (xs i, ys (σ i)) = c (x₀, y₀) := fun i hi ↦ by
        obtain ⟨hiA, hi0⟩ := Finset.mem_filter.1 hi
        have hx0 := (Prod.mk.inj (Finset.mem_filter.1 hiA).2).1
        have hy0 := (Prod.mk.inj hi0).2
        rw [hx0, hy0]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hA₁_s : ∑ i ∈ A₁, c (xs i, ys (σ i)) = (A₁.card : ℝ) * c (x₀, y₁) := by
      have hc : ∀ i ∈ A₁, c (xs i, ys (σ i)) = c (x₀, y₁) := fun i hi ↦ by
        obtain ⟨hiA, hi1⟩ := Finset.mem_filter.1 hi
        have hx0 := (Prod.mk.inj (Finset.mem_filter.1 hiA).2).1
        have hy1 := (Prod.mk.inj hi1).2
        rw [hx0, hy1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hB₀_s : ∑ i ∈ B₀, c (xs i, ys (σ i)) = (B₀.card : ℝ) * c (x₁, y₀) := by
      have hc : ∀ i ∈ B₀, c (xs i, ys (σ i)) = c (x₁, y₀) := fun i hi ↦ by
        obtain ⟨hiB, hi0⟩ := Finset.mem_filter.1 hi
        have hx1 := (Prod.mk.inj (Finset.mem_filter.1 hiB).2).1
        have hy0 := (Prod.mk.inj hi0).2
        rw [hx1, hy0]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hB₁_s : ∑ i ∈ B₁, c (xs i, ys (σ i)) = (B₁.card : ℝ) * c (x₁, y₁) := by
      have hc : ∀ i ∈ B₁, c (xs i, ys (σ i)) = c (x₁, y₁) := fun i hi ↦ by
        obtain ⟨hiB, hi1⟩ := Finset.mem_filter.1 hi
        have hx1 := (Prod.mk.inj (Finset.mem_filter.1 hiB).2).1
        have hy1 := (Prod.mk.inj hi1).2
        rw [hx1, hy1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rw [h1, hA₀_s, hA₁_s, hB₀_s, hB₁_s, ← hcard_eq]
    ring
  rw [hsum_lhs, hsum_rhs]
  nlinarith [Nat.cast_nonneg (α := ℝ) A₁.card]

private theorem isCoupling_dirac_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {u : X} {v : Y} {γ : Measure (X × Y)}
    (hγ : TauCeti.IsCoupling γ (Measure.dirac u) (Measure.dirac v)) :
    γ = Measure.dirac (u, v) := by
  have hγ_univ : γ Set.univ = 1 := by
    rw [← preimage_univ (f := Prod.fst), ← Measure.fst_apply MeasurableSet.univ, hγ.fst_eq]
    simp
  have : IsProbabilityMeasure γ := ⟨hγ_univ⟩
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  by_cases hu : u ∈ A
  · by_cases hv : v ∈ B
    · have hAc_zero : γ (Aᶜ ×ˢ Set.univ) = 0 := by
        rw [prod_univ, ← Measure.fst_apply hA.compl, hγ.fst_eq,
          Measure.dirac_apply' u hA.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hu)]
      have hBc_zero : γ (Set.univ ×ˢ Bᶜ) = 0 := by
        rw [univ_prod, ← Measure.snd_apply hB.compl, hγ.snd_eq,
          Measure.dirac_apply' v hB.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hv)]
      have hABc_zero : γ (A ×ˢ Bᶜ) = 0 :=
        measure_mono_null (Set.prod_mono (subset_univ A) Subset.rfl) hBc_zero
      have huniv_split : (Set.univ : Set (X × Y)) = (A ×ˢ B) ∪ ((A ×ˢ Bᶜ) ∪ (Aᶜ ×ˢ Set.univ)) := by
        ext ⟨x, y⟩
        simp only [mem_univ, mem_union, mem_prod, mem_compl_iff, true_iff]
        tauto
      have hdisj1 : Disjoint (A ×ˢ B) ((A ×ˢ Bᶜ) ∪ (Aᶜ ×ˢ Set.univ)) :=
        Set.disjoint_iff.2 fun z ⟨hz1, hz2⟩ ↦ by
          rcases hz2 with hz2 | hz2
          · exact hz2.2 hz1.2
          · exact hz2.1 hz1.1
      have hdisj2 : Disjoint (A ×ˢ Bᶜ) (Aᶜ ×ˢ Set.univ) :=
        Set.disjoint_iff.2 fun z ⟨hz1, hz2⟩ ↦ hz2.1 hz1.1
      have h1 : γ Set.univ = γ (A ×ˢ B) := by
        rw [huniv_split,
          measure_union hdisj1 ((hA.prod hB.compl).union (hA.compl.prod MeasurableSet.univ)),
          measure_union hdisj2 (hA.compl.prod MeasurableSet.univ), hABc_zero, hAc_zero,
          add_zero, add_zero]
      rw [← h1, hγ_univ, Measure.dirac_apply' (u, v) (hA.prod hB)]
      simp [hu, hv]
    · have hzero : γ (A ×ˢ B) = 0 := by
        refine measure_mono_null (Set.prod_mono (subset_univ A) Subset.rfl) ?_
        rw [univ_prod, ← Measure.snd_apply hB, hγ.snd_eq, Measure.dirac_apply' v hB,
          Set.indicator_of_notMem hv]
      rw [hzero, Measure.dirac_apply' (u, v) (hA.prod hB)]
      simp [hv]
  · have hzero : γ (A ×ˢ B) = 0 := by
      refine measure_mono_null (Set.prod_mono Subset.rfl (subset_univ B)) ?_
      rw [prod_univ, ← Measure.fst_apply hA, hγ.fst_eq, Measure.dirac_apply' u hA,
        Set.indicator_of_notMem hu]
    rw [hzero, Measure.dirac_apply' (u, v) (hA.prod hB)]
    simp [hu]

private theorem jordan_dirac_sub {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {u v : X} (hne : u ≠ v) :
    ((Measure.dirac u).toSignedMeasure -
      (Measure.dirac v).toSignedMeasure).toJordanDecomposition.posPart = Measure.dirac u ∧
    ((Measure.dirac u).toSignedMeasure -
      (Measure.dirac v).toSignedMeasure).toJordanDecomposition.negPart = Measure.dirac v := by
  have hms : Measure.dirac u ⟂ₘ Measure.dirac v := by
    refine ⟨{v}, measurableSet_singleton v, ?_, ?_⟩
    · rw [Measure.dirac_apply' u (measurableSet_singleton v), Set.indicator_of_notMem hne]
    · rw [Measure.dirac_apply' v (measurableSet_singleton v).compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_singleton v))]
  let j : JordanDecomposition X :=
    { posPart := Measure.dirac u
      negPart := Measure.dirac v
      mutuallySingular := hms }
  have hj : ((Measure.dirac u).toSignedMeasure -
      (Measure.dirac v).toSignedMeasure).toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq (j := j) rfl
  exact ⟨congrArg JordanDecomposition.posPart hj, congrArg JordanDecomposition.negPart hj⟩

private theorem support_dirac_eq {α : Type*} [TopologicalSpace α] [T1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (z₀ : α) :
    (Measure.dirac z₀).support = {z₀} := by
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed isClosed_singleton (ae_iff.2 (by simp))) ?_
  intro z hz
  rw [mem_singleton_iff.1 hz, Measure.mem_support_iff]
  intro hsmall
  obtain ⟨U, hU_nhds, hU_null⟩ := Filter.eventually_smallSets.1 hsmall
  obtain ⟨V, hV_sub, hV_open, hz₀V⟩ := mem_nhds_iff.1 hU_nhds
  apply hU_null V hV_sub
  calc
    (0 : ℝ≥0∞) < 1 := zero_lt_one
    _ = Measure.dirac z₀ V := by
      rw [Measure.dirac_apply' z₀ hV_open.measurableSet]
      simp [hz₀V]

/-- Example 5.1 (`ex:kernhigherdims`): on `X = EuclideanSpace ℝ (Fin 2)` with quadratic cost
`c(x, y) = ‖y - x‖ ^ 2`, consider the three signed measures
`a₁ = δ_{(1, 1/2)} - δ_{(-1, -1/2)}`, `a₂ = δ_{(-1, 1/2)} - δ_{(1, -1/2)}`, and
`a₃ = δ_{(0, 1)} - δ_{(0, -1)}`. Then `a₁` is connected to `a₃` by an optimal transport kernel,
`a₃` is connected to `a₂` by an optimal transport kernel, and yet for every domain `S` there is
no optimal transport kernel connecting `a₁` to `a₂`. -/
theorem higherDimNonTransitivity_example :
    let X := EuclideanSpace ℝ (Fin 2)
    let c : X × X → ℝ := fun z ↦ ‖z.2 - z.1‖ ^ 2
    let a₁ : SignedMeasure X :=
      (Measure.dirac (r2Point 1 (1 / 2))).toSignedMeasure -
        (Measure.dirac (r2Point (-1) (-1 / 2))).toSignedMeasure
    let a₂ : SignedMeasure X :=
      (Measure.dirac (r2Point (-1) (1 / 2))).toSignedMeasure -
        (Measure.dirac (r2Point 1 (-1 / 2))).toSignedMeasure
    let a₃ : SignedMeasure X :=
      (Measure.dirac (r2Point 0 1)).toSignedMeasure -
        (Measure.dirac (r2Point 0 (-1))).toSignedMeasure
    AreConnectedByOptimalTransportKernelOn c {η | η ≪ a₁.totalVariation} a₁ a₃ ∧
      AreConnectedByOptimalTransportKernelOn c {η | η ≪ a₃.totalVariation} a₃ a₂ ∧
      ∀ S, ¬ AreConnectedByOptimalTransportKernelOn c S a₁ a₂ := by
  intro X c a₁ a₂ a₃
  let x₁Pos := r2Point 1 (1 / 2)
  let x₁Neg := r2Point (-1) (-1 / 2)
  let x₂Pos := r2Point (-1) (1 / 2)
  let x₂Neg := r2Point 1 (-1 / 2)
  let x₃Pos := r2Point 0 1
  let x₃Neg := r2Point 0 (-1)
  have hne₁ : x₁Pos ≠ x₁Neg := r2Point_ne_of_fst_ne (by norm_num)
  have hne₂ : x₂Pos ≠ x₂Neg := r2Point_ne_of_fst_ne (by norm_num)
  have hne₃ : x₃Pos ≠ x₃Neg := by
    intro h
    have h1 := congrArg (fun x : X ↦ x 1) h
    simp [x₃Pos, x₃Neg, r2Point_apply_one] at h1
    norm_num at h1
  obtain ⟨ha₁_pos, ha₁_neg⟩ := jordan_dirac_sub hne₁
  obtain ⟨ha₂_pos, ha₂_neg⟩ := jordan_dirac_sub hne₂
  obtain ⟨ha₃_pos, ha₃_neg⟩ := jordan_dirac_sub hne₃
  let cX : X → ℝ := fun x ↦ 2 * ‖x‖ ^ 2
  have hc_cont : Continuous c := (continuous_snd.sub continuous_fst).norm.pow 2
  have hc_nn : ∀ z, 0 ≤ c z := fun z ↦ sq_nonneg _
  have hc_le : ∀ x y : X, c (x, y) ≤ cX x + cX y := fun x y ↦ by
    dsimp [c, cX]
    have htri : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using norm_add_le y (-x)
    have hsq : ‖y - x‖ ^ 2 ≤ (‖y‖ + ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖y‖ - ‖x‖)]
  have hdirac_univ : ∀ u : X, (Measure.dirac u) Set.univ = 1 := fun u ↦ by
    rw [Measure.dirac_apply' u MeasurableSet.univ]
    simp
  have hdirac_real_univ : ∀ u : X, (Measure.dirac u).real Set.univ = 1 := fun u ↦ by
    simp [measureReal_def, hdirac_univ u]
  have ha₁_mass : a₁.totalVariation Set.univ = 2 := by
    rw [SignedMeasure.totalVariation, add_apply, ha₁_pos, ha₁_neg,
      hdirac_univ, hdirac_univ]
    norm_num
  have ha₂_mass : a₂.totalVariation Set.univ = 2 := by
    rw [SignedMeasure.totalVariation, add_apply, ha₂_pos, ha₂_neg,
      hdirac_univ, hdirac_univ]
    norm_num
  have ha₃_mass : a₃.totalVariation Set.univ = 2 := by
    rw [SignedMeasure.totalVariation, add_apply, ha₃_pos, ha₃_neg,
      hdirac_univ, hdirac_univ]
    norm_num
  have ha₁_int : a₁ Set.univ = 0 := by
    rw [a₁.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, ha₁_pos, ha₁_neg,
      hdirac_real_univ, hdirac_real_univ, sub_self]
  have ha₂_int : a₂ Set.univ = 0 := by
    rw [a₂.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, ha₂_pos, ha₂_neg,
      hdirac_real_univ, hdirac_real_univ, sub_self]
  have ha₃_int : a₃ Set.univ = 0 := by
    rw [a₃.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, ha₃_pos, ha₃_neg,
      hdirac_real_univ, hdirac_real_univ, sub_self]
  have ha₁_mom : Integrable cX a₁.totalVariation := by
    rw [SignedMeasure.totalVariation, ha₁_pos, ha₁_neg]
    exact Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))
  have ha₂_mom : Integrable cX a₂.totalVariation := by
    rw [SignedMeasure.totalVariation, ha₂_pos, ha₂_neg]
    exact Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))
  have ha₃_mom : Integrable cX a₃.totalVariation := by
    rw [SignedMeasure.totalVariation, ha₃_pos, ha₃_neg]
    exact Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))
  have hopt_dirac : ∀ u v : X,
      TauCeti.IsOptimalCoupling (ennrealCost c) (Measure.dirac (u, v))
        (Measure.dirac u) (Measure.dirac v) := fun u v ↦ by
    have hcoup : TauCeti.IsCoupling (Measure.dirac (u, v)) (Measure.dirac u) (Measure.dirac v) :=
      ⟨by rw [Measure.fst, Measure.map_dirac' measurable_fst],
       by rw [Measure.snd, Measure.map_dirac' measurable_snd]⟩
    have hcm : TauCeti.IsCyclicallyMonotone (ennrealCost c) (Measure.dirac (u, v)).support := by
      rw [support_dirac_eq, ennrealCost_def,
        TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn, TauCeti.isCyclicallyMonotone_iff]
      intro n xs ys hmem σ
      have hxs : ∀ i, xs i = u := fun i ↦ (Prod.mk.inj (mem_singleton_iff.1 (hmem i))).1
      have hys : ∀ i, ys i = v := fun i ↦ (Prod.mk.inj (mem_singleton_iff.1 (hmem i))).2
      simp_rw [hxs, hys]
      exact le_rfl
    exact isOptimalCoupling_finite_of_isCyclicallyMonotone
      (measurable_ennrealCost hc_cont.measurable) (ennrealCost_ne_top c)
      hcoup hcm Measure.support_mem_ae
  have hconn₁₃ : AreConnectedByOptimalTransportKernelOn c {η | η ≪ a₁.totalVariation} a₁ a₃ := by
    refine (areConnectedByOptimalTransportKernelOn_ac_iff_exists_compatible_optimalCouplings
      hc_cont hc_nn hc_le (ha₁_mass.trans ha₃_mass.symm) (ha₁_int.trans ha₃_int.symm)
      ha₁_mom ha₃_mom).2 ?_
    refine ⟨Measure.dirac (x₁Pos, x₃Pos), Measure.dirac (x₁Neg, x₃Neg),
      inferInstance, inferInstance, ?_, ?_, ?_⟩
    · rw [ha₁_pos, ha₃_pos]; exact hopt_dirac x₁Pos x₃Pos
    · rw [ha₁_neg, ha₃_neg]; exact hopt_dirac x₁Neg x₃Neg
    · rw [areCCMCompatible_iff, support_dirac_eq, support_dirac_eq, singleton_union]
      refine isCyclicallyMonotone_pair c hne₁ ?_
      dsimp [c, x₁Pos, x₁Neg, x₃Pos, x₃Neg]
      rw [quadCost_r2Point, quadCost_r2Point, quadCost_r2Point, quadCost_r2Point]
      norm_num
  have hconn₃₂ : AreConnectedByOptimalTransportKernelOn c {η | η ≪ a₃.totalVariation} a₃ a₂ := by
    refine (areConnectedByOptimalTransportKernelOn_ac_iff_exists_compatible_optimalCouplings
      hc_cont hc_nn hc_le (ha₃_mass.trans ha₂_mass.symm) (ha₃_int.trans ha₂_int.symm)
      ha₃_mom ha₂_mom).2 ?_
    refine ⟨Measure.dirac (x₃Pos, x₂Pos), Measure.dirac (x₃Neg, x₂Neg),
      inferInstance, inferInstance, ?_, ?_, ?_⟩
    · rw [ha₃_pos, ha₂_pos]; exact hopt_dirac x₃Pos x₂Pos
    · rw [ha₃_neg, ha₂_neg]; exact hopt_dirac x₃Neg x₂Neg
    · rw [areCCMCompatible_iff, support_dirac_eq, support_dirac_eq, singleton_union]
      refine isCyclicallyMonotone_pair c hne₃ ?_
      dsimp [c, x₃Pos, x₃Neg, x₂Pos, x₂Neg]
      rw [quadCost_r2Point, quadCost_r2Point, quadCost_r2Point, quadCost_r2Point]
      norm_num
  have hnot₁₂ : ∀ S, ¬ AreConnectedByOptimalTransportKernelOn c S a₁ a₂ := by
    intro S hS
    obtain ⟨γPos, γNeg, _, _, hoptPos, hoptNeg, hcompat⟩ :=
      (areConnectedByOptimalTransportKernelOn_iff_exists_compatible_optimalCouplings
        hc_cont hc_nn hc_le (ha₁_mass.trans ha₂_mass.symm) (ha₁_int.trans ha₂_int.symm)
        ha₁_mom ha₂_mom).1 ⟨S, hS⟩
    have hcoupPos : TauCeti.IsCoupling γPos (Measure.dirac x₁Pos) (Measure.dirac x₂Pos) := by
      rw [← ha₁_pos, ← ha₂_pos]; exact hoptPos.toIsCoupling
    have hcoupNeg : TauCeti.IsCoupling γNeg (Measure.dirac x₁Neg) (Measure.dirac x₂Neg) := by
      rw [← ha₁_neg, ← ha₂_neg]; exact hoptNeg.toIsCoupling
    have hγPos_eq : γPos = Measure.dirac (x₁Pos, x₂Pos) := isCoupling_dirac_eq hcoupPos
    have hγNeg_eq : γNeg = Measure.dirac (x₁Neg, x₂Neg) := isCoupling_dirac_eq hcoupNeg
    rw [areCCMCompatible_iff, hγPos_eq, hγNeg_eq, support_dirac_eq,
      support_dirac_eq, singleton_union] at hcompat
    have hswap := hcompat.add_le_add_swap
      (Set.mem_insert (x₁Pos, x₂Pos) {(x₁Neg, x₂Neg)})
      (Set.mem_insert_of_mem _ (Set.mem_singleton (x₁Neg, x₂Neg)))
    dsimp [c, x₁Pos, x₁Neg, x₂Pos, x₂Neg] at hswap
    rw [quadCost_r2Point, quadCost_r2Point, quadCost_r2Point, quadCost_r2Point] at hswap
    norm_num at hswap
  exact ⟨hconn₁₃, hconn₃₂, hnot₁₂⟩

end Papers.arxiv_2210_03776

end

end
