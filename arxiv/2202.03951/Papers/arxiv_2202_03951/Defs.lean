module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "On Sibson's $\alpha$-Mutual Information", arXiv:2202.03951
   (v1), https://arxiv.org/abs/2202.03951. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.MutualInformation
public import PaperLib.InformationTheory.Renyi.NegativeDivergence
public import Mathlib.Probability.Independence.Basic

/-!
# Definitions for Negative-Order Sibson $\alpha$-Mutual Information (`arXiv:2202.03951v1`)

This module introduces the foundational definitions from Sections II and III of Amedeo Roberto
Esposito, Adrien Vandenbroucque, and Michael Gastpar, *"On Sibson's $\alpha$-Mutual Information"*
(`arXiv:2202.03951v1`), formalized under standard Lean axioms on canonical `Mathlib` and
`PaperLib` probability and information-theoretic carriers:

- Sibson's information radius of order $\alpha \ge 1$ (`sibsonInfoRadius`).
- Positive-order Sibson $\alpha$-mutual information for arbitrary joint probability measures and
  random variables (`posSibsonMI`, `rvPosSibsonMI`) and maximal leakage at $\alpha = +\infty$
  (`maximalLeakage`, `rvMaximalLeakage`).
- Negative-order Sibson $\alpha$-mutual information (`negSibsonMI`, `rvNegSibsonMI`) defined for
  $\alpha < 0$ via $I_\alpha(X, Y) = -\sup_{Q_Y} D_\alpha(P_{XY} \Vert P_X \times Q_Y)$ in `ℝ≥0∞`,
  its kernel specialization (`negSibsonMutualInfo`), and its unified real-order wrapper
  (`realSibsonMI`).
- Maximal-cost leakage (`maximalCostLeakage`, `negInftySibsonMI`, `rvNegInftySibsonMI`) at
  $\alpha = -\infty$.
- Kernel-based Markov chain factorization (`IsMarkovTriple`) for three random variables $X - Y - Z$.

## Main declarations

- `Papers.arxiv_2202_03951.sibsonInfoRadius`: Sibson's information radius of order $\alpha \ge 1$.
- `Papers.arxiv_2202_03951.posSibsonMI`, `Papers.arxiv_2202_03951.rvPosSibsonMI`:
  positive-order Sibson $\alpha$-mutual information for joint measures and random variables.
- `Papers.arxiv_2202_03951.maximalLeakage`, `Papers.arxiv_2202_03951.rvMaximalLeakage`:
  maximal leakage $\mathcal{L}(X \to Y) = I_\infty(X, Y)$.
- `Papers.arxiv_2202_03951.negSibsonMI`, `Papers.arxiv_2202_03951.rvNegSibsonMI`,
  `Papers.arxiv_2202_03951.negSibsonMutualInfo`: negative-order Sibson $\alpha$-mutual
  information for $\alpha < 0$.
- `Papers.arxiv_2202_03951.realSibsonMI`: unified Sibson $\alpha$-mutual information across
  $\alpha \in \mathbb{R} \setminus \{0\}$.
- `Papers.arxiv_2202_03951.negInftySibsonMI`, `Papers.arxiv_2202_03951.maximalCostLeakage`,
  `Papers.arxiv_2202_03951.rvNegInftySibsonMI`, `Papers.arxiv_2202_03951.rvMaximalCostLeakage`:
  Sibson $(-\infty)$-mutual information $I_{-\infty}(X, Y)$ and maximal-cost leakage
  $\mathcal{L}^c(X \to Y)$.
- `Papers.arxiv_2202_03951.IsMarkovTriple`: Markov chain condition $X - Y - Z$ via Markov
  transition kernels.

## Source correspondence

- Definition 1 (`conference_041818.tex:125-130`): canonical `InformationTheory.renyiDiv` and
  `InformationTheory.hellingerIntegral` from `PaperLib.InformationTheory.Renyi.Divergence`,
  with measure-independence re-exported and verified in `Background.lean`.
- Definition 2,  (`conference_041818.tex:139-144`):
  `sibsonInfoRadius`, `sibsonInfoRadius_def`, `sibsonInfoRadius_one`.
- Equation (2),  (`conference_041818.tex:147-149`) and Maximal Leakage
  (`conference_041818.tex:151`): `posSibsonMI`, `rvPosSibsonMI`, `maximalLeakage`,
  `rvMaximalLeakage`.
- Definition 3,  (`conference_041818.tex:202-208`):
  `negSibsonMI`, `rvNegSibsonMI`, `negSibsonMutualInfo`.
- Remark 4 (`conference_041818.tex:267-273`): `negInftySibsonMI`, `maximalCostLeakage`,
  `rvNegInftySibsonMI`, `rvMaximalCostLeakage`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for full paper notes).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2202_03951

/-! ### Joint and marginal laws for pairs of random variables -/

section JointLaw

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Joint pushforward measure $P_{XY} = P \circ (X, Y)^{-1}$ on $X \times Y$ of two random
variables $X : \Omega \to X$ and $Y : \Omega \to Y$ under $P$. -/
noncomputable def jointLaw (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) : Measure (X × Y) :=
  P.map (fun ω ↦ (X_rv ω, Y_rv ω))

/-- Definitional unfolding of `jointLaw`. -/
theorem jointLaw_def (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    jointLaw P X_rv Y_rv = P.map (fun ω ↦ (X_rv ω, Y_rv ω)) :=
  (rfl)

/-- First marginal of `jointLaw P X_rv Y_rv` equals `P.map X_rv` for measurable random variables. -/
@[simp, grind =]
theorem fst_jointLaw (P : Measure Ω) {X_rv : Ω → X} {Y_rv : Ω → Y}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    (jointLaw P X_rv Y_rv).fst = P.map X_rv := by
  rw [Measure.fst, jointLaw_def, Measure.map_map measurable_fst (hX.prodMk hY)]
  rfl

/-- Second marginal of `jointLaw P X_rv Y_rv` equals `P.map Y_rv` for measurable random variables.
-/
@[simp, grind =]
theorem snd_jointLaw (P : Measure Ω) {X_rv : Ω → X} {Y_rv : Ω → Y}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    (jointLaw P X_rv Y_rv).snd = P.map Y_rv := by
  rw [Measure.snd, jointLaw_def, Measure.map_map measurable_snd (hX.prodMk hY)]
  rfl

/-- `jointLaw P X_rv Y_rv` is a probability measure whenever `P` is a probability measure and
`X_rv`, `Y_rv` are measurable. -/
theorem isProbabilityMeasure_jointLaw (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    IsProbabilityMeasure (jointLaw P X_rv Y_rv) :=
  ⟨by rw [jointLaw_def, Measure.map_apply (hX.prodMk hY) MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- Two measurable random variables are independent (`IndepFun X_rv Y_rv P`) if and only if their
joint law equals the product of its marginals. -/
theorem indepFun_iff_jointLaw_eq_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    IndepFun X_rv Y_rv P ↔
      jointLaw P X_rv Y_rv = (jointLaw P X_rv Y_rv).fst.prod (jointLaw P X_rv Y_rv).snd := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    fst_jointLaw P hX hY, snd_jointLaw P hX hY, jointLaw_def]

end JointLaw

/-! ### Sibson's information radius and positive-order Sibson $\alpha$-mutual information -/

section PositiveSibson

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Weighted mixture $\sum_{i} w_i \mu_i$ of a finite family of measures on $X$. -/
noncomputable def weightedMeasureSum {n : ℕ} (w : Fin n → ℝ≥0) (μ : Fin n → Measure X) :
    Measure X :=
  ∑ i : Fin n, (w i : ℝ≥0∞) • μ i

/-- Definitional unfolding of `weightedMeasureSum`. -/
theorem weightedMeasureSum_def {n : ℕ} (w : Fin n → ℝ≥0) (μ : Fin n → Measure X) :
    weightedMeasureSum w μ = ∑ i : Fin n, (w i : ℝ≥0∞) • μ i :=
  (rfl)

/-- **Sibson's information radius** (`Definition 2`, ) of order
$\alpha \ge 1$ for a finite family of probability measures $(\mu_1, \ldots, \mu_n)$ and weights
$(w_1, \ldots, w_n)$:
for $\alpha > 1$,
$$\frac{1}{\alpha - 1} \inf_{\nu \ll \sum_i w_i \mu_i}
  \log \left(\frac{\sum_i w_i \exp((\alpha - 1) D_\alpha(\mu_i \Vert \nu))}{\sum_i w_i}\right)$$
(which reduces to
$\frac{1}{\alpha - 1}\inf_{\nu} \log(\sum_i w_i \exp((\alpha - 1)D_\alpha(\mu_i\Vert\nu)))$
when $\sum_i w_i = 1$, and at $\alpha = 1$ equals the Jensen–Shannon radius
$\inf_{\nu \ll \sum_i w_i \mu_i} \sum_i \frac{w_i}{\sum_j w_j} D_{\mathrm{KL}}(\mu_i \Vert \nu)$).
For unnormalized weights, we also provide `sibsonInfoRadiusRaw` matching the exact formula
$\frac{1}{\alpha - 1} \inf_{\nu \ll \sum_i w_i \mu_i}
  \log(\sum_i w_i \exp((\alpha - 1) D_\alpha(\mu_i \Vert \nu)))$
for $\alpha > 1$. -/
noncomputable def sibsonInfoRadiusRaw {n : ℕ} (α : ℝ) (w : Fin n → ℝ≥0)
    (μ : Fin n → Measure X) : EReal :=
  sInf ((fun ν : Measure X ↦
      (((α - 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∑ i : Fin n, (w i : ℝ≥0∞) *
          EReal.exp (((α - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)))) ''
    {ν : Measure X | IsProbabilityMeasure ν ∧ ν ≪ weightedMeasureSum w μ})

/-- Definitional unfolding of `sibsonInfoRadiusRaw`. -/
theorem sibsonInfoRadiusRaw_def {n : ℕ} (α : ℝ) (w : Fin n → ℝ≥0)
    (μ : Fin n → Measure X) :
    sibsonInfoRadiusRaw α w μ =
      sInf ((fun ν : Measure X ↦
          (((α - 1)⁻¹ : ℝ) : EReal) *
            ENNReal.log (∑ i : Fin n, (w i : ℝ≥0∞) *
              EReal.exp (((α - 1 : ℝ) : EReal) *
                (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)))) ''
        {ν : Measure X | IsProbabilityMeasure ν ∧ ν ≪ weightedMeasureSum w μ}) :=
  (rfl)

/-- Normalized Sibson information radius across all $\alpha \ge 1$ (including $\alpha = 1$ by
continuity), taking values in `ℝ≥0∞`: for $\alpha = 1$,
$\inf_{\nu} (\sum_j w_j)^{-1} \sum_i w_i D_{\mathrm{KL}}(\mu_i \Vert \nu)$, and for $\alpha \ne 1$,
`((sibsonInfoRadiusRaw α (w / ∑ w) μ)).toENNReal`. -/
noncomputable def sibsonInfoRadius {n : ℕ} (α : ℝ) (w : Fin n → ℝ≥0)
    (μ : Fin n → Measure X) : ℝ≥0∞ :=
  let W : ℝ≥0∞ := ∑ i : Fin n, (w i : ℝ≥0∞)
  if α = 1 then
    sInf ((fun ν : Measure X ↦ W⁻¹ * ∑ i : Fin n, (w i : ℝ≥0∞) * klDiv (μ i) ν) ''
      {ν : Measure X | IsProbabilityMeasure ν ∧ ν ≪ weightedMeasureSum w μ})
  else
    sInf ((fun ν : Measure X ↦
        ((((α - 1)⁻¹ : ℝ) : EReal) *
          ENNReal.log (W⁻¹ * ∑ i : Fin n, (w i : ℝ≥0∞) *
            EReal.exp (((α - 1 : ℝ) : EReal) *
              (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)))).toENNReal) ''
      {ν : Measure X | IsProbabilityMeasure ν ∧ ν ≪ weightedMeasureSum w μ})

/-- Definitional unfolding of `sibsonInfoRadius`. -/
theorem sibsonInfoRadius_def {n : ℕ} (α : ℝ) (w : Fin n → ℝ≥0)
    (μ : Fin n → Measure X) :
    sibsonInfoRadius α w μ =
      let W : ℝ≥0∞ := ∑ i : Fin n, (w i : ℝ≥0∞)
      if α = 1 then
        sInf ((fun ν : Measure X ↦ W⁻¹ * ∑ i : Fin n, (w i : ℝ≥0∞) * klDiv (μ i) ν) ''
          {ν : Measure X | IsProbabilityMeasure ν ∧ ν ≪ weightedMeasureSum w μ})
      else
        sInf ((fun ν : Measure X ↦
            ((((α - 1)⁻¹ : ℝ) : EReal) *
              ENNReal.log (W⁻¹ * ∑ i : Fin n, (w i : ℝ≥0∞) *
                EReal.exp (((α - 1 : ℝ) : EReal) *
                  (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)))).toENNReal) ''
          {ν : Measure X | IsProbabilityMeasure ν ∧ ν ≪ weightedMeasureSum w μ}) :=
  (rfl)

/-- At $\alpha = 1$, `sibsonInfoRadius` evaluates to the weighted Kullback–Leibler information
radius. -/
@[simp, grind =]
theorem sibsonInfoRadius_one {n : ℕ} (w : Fin n → ℝ≥0) (μ : Fin n → Measure X) :
    sibsonInfoRadius 1 w μ =
      sInf ((fun ν : Measure X ↦
          (∑ i : Fin n, (w i : ℝ≥0∞))⁻¹ * ∑ i : Fin n, (w i : ℝ≥0∞) * klDiv (μ i) ν) ''
        {ν : Measure X | IsProbabilityMeasure ν ∧ ν ≪ weightedMeasureSum w μ}) := by
  simp [sibsonInfoRadius]

/-- **Positive-order Sibson $\alpha$-mutual information for a joint measure** $P_{XY}$ on
$X \times Y$ (`Equation (2)`, ):
$$I_\alpha(P_{XY}) = \inf_{Q_Y} D_\alpha(P_{XY} \Vert P_X \times Q_Y)$$
for $\alpha \in [0, \infty]$. -/
noncomputable def posSibsonMI (α : ℝ≥0∞) (PXY : Measure (X × Y)) : ℝ≥0∞ :=
  sInf ((fun QY : Measure Y ↦ renyiDiv α PXY (PXY.fst.prod QY)) ''
    {QY : Measure Y | IsProbabilityMeasure QY})

/-- Definitional unfolding of `posSibsonMI`. -/
theorem posSibsonMI_def (α : ℝ≥0∞) (PXY : Measure (X × Y)) :
    posSibsonMI α PXY =
      sInf ((fun QY : Measure Y ↦ renyiDiv α PXY (PXY.fst.prod QY)) ''
        {QY : Measure Y | IsProbabilityMeasure QY}) :=
  (rfl)

/-- Bridge between `posSibsonMI` on a kernel composition-product $\mu \otimes \kappa$ and the
canonical `InformationTheory.sibsonMutualInfo` from `PaperLib`. -/
@[simp, grind =]
theorem posSibsonMI_compProd (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    posSibsonMI α (μ ⊗ₘ κ) = sibsonMutualInfo α μ κ := by
  rw [posSibsonMI_def, sibsonMutualInfo_def, Measure.fst_compProd]

/-- Positive-order Sibson $\alpha$-mutual information $I_\alpha(X, Y)$ of two random variables
$X : \Omega \to X$ and $Y : \Omega \to Y$ under $P$. -/
noncomputable def rvPosSibsonMI (α : ℝ≥0∞) (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    ℝ≥0∞ :=
  posSibsonMI α (jointLaw P X_rv Y_rv)

/-- Definitional unfolding of `rvPosSibsonMI`. -/
theorem rvPosSibsonMI_def (α : ℝ≥0∞) (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    rvPosSibsonMI α P X_rv Y_rv = posSibsonMI α (jointLaw P X_rv Y_rv) :=
  (rfl)

/-- **Maximal leakage** $\mathcal{L}(X \to Y) = I_\infty(P_{XY})$ for a joint measure $P_{XY}$ on
$X \times Y$ (`conference_041818.tex:151`). -/
noncomputable def maximalLeakage (PXY : Measure (X × Y)) : ℝ≥0∞ :=
  posSibsonMI ∞ PXY

/-- Definitional unfolding of `maximalLeakage`. -/
theorem maximalLeakage_def (PXY : Measure (X × Y)) :
    maximalLeakage PXY = posSibsonMI ∞ PXY :=
  (rfl)

/-- Maximal leakage $\mathcal{L}(X \to Y)$ for two random variables $X, Y$ under $P$. -/
noncomputable def rvMaximalLeakage (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) : ℝ≥0∞ :=
  maximalLeakage (jointLaw P X_rv Y_rv)

/-- Definitional unfolding of `rvMaximalLeakage`. -/
theorem rvMaximalLeakage_def (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    rvMaximalLeakage P X_rv Y_rv = maximalLeakage (jointLaw P X_rv Y_rv) :=
  (rfl)

end PositiveSibson

/-! ### Negative-order Sibson $\alpha$-mutual information and maximal-cost leakage -/

section NegativeSibson

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Negative-order Sibson $\alpha$-mutual information for a joint measure** $P_{XY}$ on
$X \times Y$ (`Definition 3`, , `conference_041818.tex:202-208`):
for $\alpha \in (-\infty, 0)$,
$$I_\alpha(P_{XY}) = -\sup_{Q_Y} D_\alpha(P_{XY} \Vert P_X \times Q_Y)
  = \inf_{Q_Y} \bigl(-D_\alpha(P_{XY} \Vert P_X \times Q_Y)\bigr) \in [0, \infty].$$
Valued in `ℝ≥0∞` via `EReal.toENNReal` (since $-D_\alpha \ge 0$ for probability measures when
$\alpha < 0$, and equal to $\infty$ (`⊤`) on an empty codomain $Y$ where no probability measure
exists, because `sSup ∅ = ⊥` in `EReal` and `(-⊥).toENNReal = ⊤`). -/
noncomputable def negSibsonMI (α : ℝ) (PXY : Measure (X × Y)) : ℝ≥0∞ :=
  (-(sSup ((fun QY : Measure Y ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
    {QY : Measure Y | IsProbabilityMeasure QY}))).toENNReal

/-- Definitional unfolding of `negSibsonMI` directly in terms of `-sSup` of `negRenyiDiv`. -/
theorem negSibsonMI_def (α : ℝ) (PXY : Measure (X × Y)) :
    negSibsonMI α PXY =
      (-(sSup ((fun QY : Measure Y ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
        {QY : Measure Y | IsProbabilityMeasure QY}))).toENNReal :=
  (rfl)

/-- Every candidate output probability measure $Q_Y$ yields an upper bound
`negSibsonMI α PXY ≤ (-negRenyiDiv α PXY (PXY.fst.prod QY)).toENNReal`. -/
theorem negSibsonMI_le_of_isProbabilityMeasure (α : ℝ) (PXY : Measure (X × Y))
    (QY : Measure Y) [IsProbabilityMeasure QY] :
    negSibsonMI α PXY ≤ (-negRenyiDiv α PXY (PXY.fst.prod QY)).toENNReal := by
  rw [negSibsonMI_def]
  exact EReal.toENNReal_le_toENNReal
    (EReal.neg_le_neg_iff.2 (le_sSup ⟨QY, ‹IsProbabilityMeasure QY›, rfl⟩))

/-- Equivalently, in `EReal`, for nonempty $Y$ and $\alpha < 0$,
`-(negSibsonMI α PXY : EReal) = sSup_{QY} negRenyiDiv α PXY (PXY.fst.prod QY)`. -/
theorem neg_coe_negSibsonMI_eq_sSup {α : ℝ} (hα : α < 0) (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] :
    -(negSibsonMI α PXY : EReal) =
      sSup ((fun QY : Measure Y ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
        {QY : Measure Y | IsProbabilityMeasure QY}) := by
  set S : Set EReal := (fun QY : Measure Y ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
    {QY : Measure Y | IsProbabilityMeasure QY}
  have hS_le : sSup S ≤ 0 := by
    refine sSup_le ?_
    rintro _ ⟨QY, hQY, rfl⟩
    have : IsProbabilityMeasure QY := hQY
    exact negRenyiDiv_nonpos hα
  have hneg_nn : 0 ≤ -sSup S := EReal.neg_nonneg.2 hS_le
  rw [negSibsonMI_def, EReal.coe_toENNReal hneg_nn, neg_neg]

/-- Negative-order Sibson $\alpha$-mutual information $I_\alpha(\mu, \kappa)$ for an input
measure $\mu$ on $X$ and transition kernel $\kappa : X \to Y$. -/
noncomputable def negSibsonMutualInfo (α : ℝ) (μ : Measure X) (κ : Kernel X Y) : ℝ≥0∞ :=
  (-(sSup ((fun QY : Measure Y ↦ negRenyiDiv α (μ ⊗ₘ κ) (μ.prod QY)) ''
    {QY : Measure Y | IsProbabilityMeasure QY}))).toENNReal

/-- Definitional unfolding of `negSibsonMutualInfo`. -/
theorem negSibsonMutualInfo_def (α : ℝ) (μ : Measure X) (κ : Kernel X Y) :
    negSibsonMutualInfo α μ κ =
      (-(sSup ((fun QY : Measure Y ↦ negRenyiDiv α (μ ⊗ₘ κ) (μ.prod QY)) ''
        {QY : Measure Y | IsProbabilityMeasure QY}))).toENNReal :=
  (rfl)

/-- `negSibsonMI` on $\mu \otimes \kappa$ coincides with `negSibsonMutualInfo α μ κ`. -/
@[simp, grind =]
theorem negSibsonMI_compProd (α : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    negSibsonMI α (μ ⊗ₘ κ) = negSibsonMutualInfo α μ κ := by
  rw [negSibsonMI_def, negSibsonMutualInfo_def, Measure.fst_compProd]

/-- **Negative-order Sibson $\alpha$-mutual information for random variables** $X : \Omega \to X$
and $Y : \Omega \to Y$ under $P$ (`Definition 3`, ). -/
noncomputable def rvNegSibsonMI (α : ℝ) (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) : ℝ≥0∞ :=
  negSibsonMI α (jointLaw P X_rv Y_rv)

/-- Definitional unfolding of `rvNegSibsonMI`. -/
theorem rvNegSibsonMI_def (α : ℝ) (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    rvNegSibsonMI α P X_rv Y_rv = negSibsonMI α (jointLaw P X_rv Y_rv) :=
  (rfl)

/-- **Unified real-order Sibson $\alpha$-mutual information** for $\alpha \in \mathbb{R}$:
equals `negSibsonMI α PXY` for $\alpha < 0$ and `posSibsonMI (ENNReal.ofReal α) PXY` for
$\alpha \ge 0$ (used in Corollary 1, , covering both $\alpha < 0$
and $0 < \alpha < 1$). -/
noncomputable def realSibsonMI (α : ℝ) (PXY : Measure (X × Y)) : ℝ≥0∞ :=
  if α < 0 then negSibsonMI α PXY else posSibsonMI (ENNReal.ofReal α) PXY

/-- Definitional unfolding of `realSibsonMI`. -/
theorem realSibsonMI_def (α : ℝ) (PXY : Measure (X × Y)) :
    realSibsonMI α PXY =
      if α < 0 then negSibsonMI α PXY else posSibsonMI (ENNReal.ofReal α) PXY :=
  (rfl)

/-- For $\alpha < 0$, `realSibsonMI α PXY = negSibsonMI α PXY`. -/
@[simp, grind =]
theorem realSibsonMI_of_neg {α : ℝ} (hα : α < 0) (PXY : Measure (X × Y)) :
    realSibsonMI α PXY = negSibsonMI α PXY := by
  simp [realSibsonMI, hα]

/-- For $\alpha \ge 0$, `realSibsonMI α PXY = posSibsonMI (ENNReal.ofReal α) PXY`. -/
@[simp, grind =]
theorem realSibsonMI_of_nonneg {α : ℝ} (hα : 0 ≤ α) (PXY : Measure (X × Y)) :
    realSibsonMI α PXY = posSibsonMI (ENNReal.ofReal α) PXY := by
  simp [realSibsonMI, not_lt.2 hα]

/-- Unified real-order Sibson $\alpha$-mutual information for random variables $X, Y$ under $P$. -/
noncomputable def rvRealSibsonMI (α : ℝ) (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) : ℝ≥0∞ :=
  realSibsonMI α (jointLaw P X_rv Y_rv)

/-- Definitional unfolding of `rvRealSibsonMI`. -/
theorem rvRealSibsonMI_def (α : ℝ) (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    rvRealSibsonMI α P X_rv Y_rv = realSibsonMI α (jointLaw P X_rv Y_rv) :=
  (rfl)

/-- **Sibson $(-\infty)$-mutual information** (`Remark 4`, `conference_041818.tex:268-272`):
$$I_{-\infty}(P_{XY}) = -\sup_{Q_Y} D_{-\infty}(P_{XY} \Vert P_X \times Q_Y)$$
where $D_{-\infty}(\nu \Vert \mu) = \mathrm{extRenyiDiv}\,\bot\,\nu\,\mu
  = -D_\infty(\mu \Vert \nu)$. -/
noncomputable def negInftySibsonMI (PXY : Measure (X × Y)) : ℝ≥0∞ :=
  (-(sSup ((fun QY : Measure Y ↦ extRenyiDiv ⊥ PXY (PXY.fst.prod QY)) ''
    {QY : Measure Y | IsProbabilityMeasure QY}))).toENNReal

/-- Definitional unfolding of `negInftySibsonMI`. -/
theorem negInftySibsonMI_def (PXY : Measure (X × Y)) :
    negInftySibsonMI PXY =
      (-(sSup ((fun QY : Measure Y ↦ extRenyiDiv ⊥ PXY (PXY.fst.prod QY)) ''
        {QY : Measure Y | IsProbabilityMeasure QY}))).toENNReal :=
  (rfl)

/-- **Maximal-cost leakage**
$\mathcal{L}^c(X \to Y) = \inf_{Q_Y} D_\infty(P_X \times Q_Y \Vert P_{XY})$
(`Issa–Wagner–Kamath 2020, Theorem 15, Eq. (95)`; `Remark 4`,
`conference_041818.tex:267-273`). -/
noncomputable def maximalCostLeakage (PXY : Measure (X × Y)) : ℝ≥0∞ :=
  sInf ((fun QY : Measure Y ↦ maxDiv (PXY.fst.prod QY) PXY) ''
    {QY : Measure Y | IsProbabilityMeasure QY})

/-- Definitional unfolding of `maximalCostLeakage`. -/
theorem maximalCostLeakage_def (PXY : Measure (X × Y)) :
    maximalCostLeakage PXY =
      sInf ((fun QY : Measure Y ↦ maxDiv (PXY.fst.prod QY) PXY) ''
        {QY : Measure Y | IsProbabilityMeasure QY}) :=
  (rfl)

/-- Kernel-form maximal-cost leakage $\mathcal{L}^c(\mu, \kappa) =
\inf_{Q_Y} D_\infty(\mu \times Q_Y \Vert \mu \otimes \kappa)$. -/
noncomputable def kernelMaximalCostLeakage (μ : Measure X) (κ : Kernel X Y) : ℝ≥0∞ :=
  sInf ((fun QY : Measure Y ↦ maxDiv (μ.prod QY) (μ ⊗ₘ κ)) ''
    {QY : Measure Y | IsProbabilityMeasure QY})

/-- Definitional unfolding of `kernelMaximalCostLeakage`. -/
theorem kernelMaximalCostLeakage_def (μ : Measure X) (κ : Kernel X Y) :
    kernelMaximalCostLeakage μ κ =
      sInf ((fun QY : Measure Y ↦ maxDiv (μ.prod QY) (μ ⊗ₘ κ)) ''
        {QY : Measure Y | IsProbabilityMeasure QY}) :=
  (rfl)

/-- `maximalCostLeakage` on $\mu \otimes \kappa$ coincides with `kernelMaximalCostLeakage μ κ`. -/
@[simp, grind =]
theorem maximalCostLeakage_compProd (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    maximalCostLeakage (μ ⊗ₘ κ) = kernelMaximalCostLeakage μ κ := by
  rw [maximalCostLeakage_def, kernelMaximalCostLeakage_def, Measure.fst_compProd]

/-- Sibson $(-\infty)$-mutual information $I_{-\infty}(X, Y)$ for random variables $X, Y$ under $P$.
-/
noncomputable def rvNegInftySibsonMI (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) : ℝ≥0∞ :=
  negInftySibsonMI (jointLaw P X_rv Y_rv)

/-- Definitional unfolding of `rvNegInftySibsonMI`. -/
theorem rvNegInftySibsonMI_def (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    rvNegInftySibsonMI P X_rv Y_rv = negInftySibsonMI (jointLaw P X_rv Y_rv) :=
  (rfl)

/-- Maximal-cost leakage $\mathcal{L}^c(X \to Y)$ for random variables $X, Y$ under $P$. -/
noncomputable def rvMaximalCostLeakage (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) : ℝ≥0∞ :=
  maximalCostLeakage (jointLaw P X_rv Y_rv)

/-- Definitional unfolding of `rvMaximalCostLeakage`. -/
theorem rvMaximalCostLeakage_def (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    rvMaximalCostLeakage P X_rv Y_rv = maximalCostLeakage (jointLaw P X_rv Y_rv) :=
  (rfl)

/-- **Equality $I_{-\infty}(P_{XY}) = \mathcal{L}^c(P_{XY})$** (`Remark 4`,
`conference_041818.tex:269-272`):
$-\sup_{Q_Y} D_{-\infty}(P_{XY}\Vert P_X Q_Y) = \inf_{Q_Y} D_\infty(P_X Q_Y \Vert P_{XY})$. -/
theorem negInftySibsonMI_eq_maximalCostLeakage (PXY : Measure (X × Y)) :
    negInftySibsonMI PXY = maximalCostLeakage PXY := by
  rw [negInftySibsonMI_def, maximalCostLeakage_def]
  set T : Set ℝ≥0∞ := (fun QY : Measure Y ↦ maxDiv (PXY.fst.prod QY) PXY) ''
    {QY : Measure Y | IsProbabilityMeasure QY}
  have himg : ((fun QY : Measure Y ↦ extRenyiDiv ⊥ PXY (PXY.fst.prod QY)) ''
      {QY : Measure Y | IsProbabilityMeasure QY}) = (fun d : ℝ≥0∞ ↦ -(d : EReal)) '' T := by
    ext z
    simp only [T, mem_image, Set.mem_ofPred_eq, extRenyiDiv_bot]
    constructor
    · rintro ⟨QY, hQY, rfl⟩
      exact ⟨maxDiv (PXY.fst.prod QY) PXY, ⟨QY, hQY, rfl⟩, rfl⟩
    · rintro ⟨d, ⟨QY, hQY, rfl⟩, rfl⟩
      exact ⟨QY, hQY, rfl⟩
  rw [himg]
  have hsSup : sSup ((fun d : ℝ≥0∞ ↦ -(d : EReal)) '' T) = -((sInf T : ℝ≥0∞) : EReal) := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨d, hd, rfl⟩
      exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (sInf_le hd))
    · rw [EReal.neg_le]
      set b : EReal := -sSup ((fun d : ℝ≥0∞ ↦ -(d : EReal)) '' T)
      have hb_nn : 0 ≤ b := by
        have hsSup_le : sSup ((fun d : ℝ≥0∞ ↦ -(d : EReal)) '' T) ≤ 0 := by
          refine sSup_le ?_
          rintro _ ⟨d, _, rfl⟩
          rw [EReal.neg_le, neg_zero]
          exact EReal.coe_ennreal_nonneg d
        exact EReal.neg_nonneg.2 hsSup_le
      have hb_le : ∀ d ∈ T, b.toENNReal ≤ d := fun d hd ↦ by
        have h1 : -(d : EReal) ≤ sSup ((fun d' : ℝ≥0∞ ↦ -(d' : EReal)) '' T) :=
          le_sSup ⟨d, hd, rfl⟩
        have h2 : b ≤ (d : EReal) := by
          have := EReal.neg_le_neg_iff.2 h1
          simpa [b] using this
        simpa using EReal.toENNReal_le_toENNReal h2
      have hbinf : b.toENNReal ≤ sInf T := le_sInf hb_le
      calc b = ((b.toENNReal : ℝ≥0∞) : EReal) := (EReal.coe_toENNReal hb_nn).symm
        _ ≤ ((sInf T : ℝ≥0∞) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 hbinf
  rw [hsSup, neg_neg, EReal.toENNReal_coe]

end NegativeSibson

/-! ### Markov chain condition $X - Y - Z$ -/

section MarkovTriple

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- **Markov chain triple** $X - Y - Z$ (`Section IV, Property 5`,
`conference_041818.tex:283,304-317`): three random variables $X : \Omega \to X$,
$Y : \Omega \to Y$, $Z : \Omega \to Z$ under $P$ form a Markov chain $X - Y - Z$ if there exist
Markov kernels $\kappa_{XY} : X \to Y$ and $\kappa_{YZ} : Y \to Z$ such that the joint law of
$(X, Y, Z)$ factors as
$$P_{XYZ} = (P_X \otimes \kappa_{XY}) \otimes \mathrm{prodMkLeft}(X, \kappa_{YZ}).$$
In particular, $P_{XY} = P_X \otimes \kappa_{XY}$, $P_{YZ} = P_Y \otimes \kappa_{YZ}$, and
$P_{XZ} = P_X \otimes (\kappa_{YZ} \circ \kappa_{XY})$. -/
def IsMarkovTriple (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) (Z_rv : Ω → Z) : Prop :=
  Measurable X_rv ∧ Measurable Y_rv ∧ Measurable Z_rv ∧
    ∃ (κXY : Kernel X Y) (κYZ : Kernel Y Z),
      IsMarkovKernel κXY ∧ IsMarkovKernel κYZ ∧
      P.map (fun ω ↦ ((X_rv ω, Y_rv ω), Z_rv ω)) =
        ((P.map X_rv) ⊗ₘ κXY) ⊗ₘ (κYZ.prodMkLeft X)

/-- Definitional unfolding of `IsMarkovTriple`. -/
theorem isMarkovTriple_iff (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) (Z_rv : Ω → Z) :
    IsMarkovTriple P X_rv Y_rv Z_rv ↔
      Measurable X_rv ∧ Measurable Y_rv ∧ Measurable Z_rv ∧
        ∃ (κXY : Kernel X Y) (κYZ : Kernel Y Z),
          IsMarkovKernel κXY ∧ IsMarkovKernel κYZ ∧
          P.map (fun ω ↦ ((X_rv ω, Y_rv ω), Z_rv ω)) =
            ((P.map X_rv) ⊗ₘ κXY) ⊗ₘ (κYZ.prodMkLeft X) :=
  Iff.rfl

end MarkovTriple

end Papers.arxiv_2202_03951
