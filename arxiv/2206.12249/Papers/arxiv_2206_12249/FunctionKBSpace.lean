module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.VectorLattice.Archimedean
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Basic
public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Instances.EReal.Lemmas

import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Function KB-Spaces, Stochastic Operators, and Extended $L^0$ Complete Lattice

This module formalizes the Riesz-space, Banach-lattice, stochastic-operator, function KB-space,
and extended-$L^0$ order-extension foundations in Lean with standard axioms for
Étienne Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy inequality for
Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`:

1. **Riesz spaces, stochastic operators, and function KB-space witnesses**:
   - `positiveCone`, `riesz_abs_eq_posPart_add_negPart`, `riesz_eq_posPart_sub_negPart`: positive
     cone and Riesz positive/negative-part decompositions.
   - `IsStochasticOperator`: continuous positive linear operators preserving the norm on the
     positive cone, closed under identity, composition, and powers, with operator-norm bounds
     `IsStochasticOperator.opNorm_le_one` and `IsStochasticOperator.opNorm_eq_one` on Banach
     lattices.
   - `not_orderIdeal_boundedContinuousFunction_real`,
     `not_orderIdeal_zeroAtInftyContinuousFunction_real`: concrete witnesses on `(ℝ, volume)`
     showing that neither bounded continuous functions nor continuous functions vanishing at
     infinity form an order ideal in $L^0(\mathbb{R})$.
   - `lp_isFunctionKBSpace`: every Lebesgue space `MeasureTheory.Lp ℝ p μ` for `1 ≤ p < ∞` is
     simultaneously a Köthe function space (`MeasureTheory.KoetheFunctionSpace`) and a
     Kantorovich–Banach space (`IsKBSpace`).
   - `tendsto_of_antitone_norm_bdd_of_isKBSpace`: norm convergence of decreasing norm-bounded
     sequences in a KB-space.
2. **Extended $L^0(X, \Sigma, \mu; \overline{\mathbb{R}})$ (`X →ₘ[μ] EReal`) as a complete
   lattice**:
   - `coeERealAEEqFun`, `toERealAEEqFun`: canonical order-reflecting lattice embeddings from
     `X →ₘ[μ] ℝ` and any Köthe function space `E` into `X →ₘ[μ] EReal`.
   - `countableSupAEEqFun`, `countableInfAEEqFun`: countable suprema and infima in `X →ₘ[μ] EReal`
     represented almost everywhere by pointwise suprema and infima, without `SigmaFinite`.
   - `essSupAEEqFun`, `essInfAEEqFun`, `instCompleteLatticeAEEqFunEReal`: complete lattice
     structure on `X →ₘ[μ] EReal` for `[SigmaFinite μ]` via integral maximization with respect to
     an equivalent finite measure, together with `coeFn_iSup_countable`, `coeFn_iInf_countable`,
     and upward-directed sequential attainment `exists_monotone_seq_mem_ae_eq_sSup`.
3. **Canonical extension $\tilde{U}$ of positive operators and KB-space zero-locus domination**:
   - `extPosOp`: order supremum extension $\tilde{U} f = \sup \{ U g : g \in E,\; g \le f \}$ from
     `X₁ →ₘ[μ₁] EReal` into `X₂ →ₘ[μ₂] EReal`, agreeing with `U` on `E`
     (`extPosOp_toERealAEEqFun`) and realized almost everywhere along a monotone sequence in `E`
     (`exists_monotone_seq_le_ae_eq_extPosOp`).
   - `ae_eq_zero_of_apply_eq_zero_of_isKBSpace`, `ae_apply_indicator_compl_eq_zero_of_isKBSpace`,
     `ae_apply_eq_apply_indicator_of_isKBSpace`: truncation convergence `g ⊓ (n • f) → g` in a
     function KB-space and preservation of almost-everywhere zero-locus domination by positive
     continuous linear operators.

## Main declarations

- `Papers.arxiv_2206_12249.positiveCone`, `Papers.arxiv_2206_12249.IsStochasticOperator`,
  `Papers.arxiv_2206_12249.riesz_abs_eq_posPart_add_negPart`,
  `Papers.arxiv_2206_12249.IsStochasticOperator.opNorm_le_one`,
  `Papers.arxiv_2206_12249.IsStochasticOperator.opNorm_eq_one`,
  `Papers.arxiv_2206_12249.koetheFunctionSpace_orderIdeal`,
  `Papers.arxiv_2206_12249.isSolid_range_toAEEqFun`,
  `Papers.arxiv_2206_12249.not_orderIdeal_boundedContinuousFunction_real`,
  `Papers.arxiv_2206_12249.not_orderIdeal_zeroAtInftyContinuousFunction_real`,
  `Papers.arxiv_2206_12249.lp_isFunctionKBSpace`,
  `Papers.arxiv_2206_12249.tendsto_of_antitone_norm_bdd_of_isKBSpace`
- `Papers.arxiv_2206_12249.coeERealAEEqFun`, `Papers.arxiv_2206_12249.toERealAEEqFun`,
  `Papers.arxiv_2206_12249.countableSupAEEqFun`, `Papers.arxiv_2206_12249.countableInfAEEqFun`,
  `Papers.arxiv_2206_12249.essSupAEEqFun`, `Papers.arxiv_2206_12249.essInfAEEqFun`,
  `Papers.arxiv_2206_12249.instCompleteLatticeAEEqFunEReal`,
  `Papers.arxiv_2206_12249.coeFn_iSup_countable`,
  `Papers.arxiv_2206_12249.coeFn_iInf_countable`,
  `Papers.arxiv_2206_12249.exists_monotone_seq_mem_ae_eq_sSup`
- `Papers.arxiv_2206_12249.extPosOp`, `Papers.arxiv_2206_12249.extPosOp_toERealAEEqFun`,
  `Papers.arxiv_2206_12249.exists_monotone_seq_le_ae_eq_extPosOp`,
  `Papers.arxiv_2206_12249.ae_eq_zero_of_apply_eq_zero_of_isKBSpace`,
  `Papers.arxiv_2206_12249.ae_apply_eq_apply_indicator_of_isKBSpace`

## Source correspondence

- `GREArXiv.tex`, Section 2:
  - Lines 147–153 (ordered vector spaces, positive cone $E_+$, Riesz spaces, $|x| = x^+ + x^-$,
    solid subsets, order ideals, Banach lattices, and stochastic operators): `positiveCone`,
    `riesz_abs_eq_posPart_add_negPart`, `koetheFunctionSpace_orderIdeal`,
    `isSolid_range_toAEEqFun`, `IsStochasticOperator`, `IsStochasticOperator.opNorm_le_one`,
    `IsStochasticOperator.opNorm_eq_one`.
  - Lines 154–158 (KB-spaces, $L^0(X, \Sigma, \mu)$, non-ideal witness for continuous functions,
    and function KB-spaces $L^p$ for $1 \le p < \infty$):
    `tendsto_of_antitone_norm_bdd_of_isKBSpace`,
    `not_orderIdeal_boundedContinuousFunction_real`,
    `not_orderIdeal_zeroAtInftyContinuousFunction_real`, `lp_isFunctionKBSpace`.
  - Lines 160–163 (extended $L^0$ supremum and positive operator extension
    $\tilde{U} f = \sup \{ U g : g \in E,\; g \le f \}$): `coeERealAEEqFun`, `toERealAEEqFun`,
    `essSupAEEqFun`, `instCompleteLatticeAEEqFunEReal`, `extPosOp`, `extPosOp_toERealAEEqFun`,
    `exists_monotone_seq_le_ae_eq_extPosOp`, `ae_eq_zero_of_apply_eq_zero_of_isKBSpace`.
-/

public noncomputable section

namespace Papers.arxiv_2206_12249

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction ZeroAtInfty

/-! ### Positive Cones, Riesz Decompositions, and Stochastic Operators -/

section RieszAndStochastic

/-- The positive cone `{x : E | 0 ≤ x}` of a type equipped with `0` and `≤`, reusing
`VectorLattice.positiveCone`. -/
abbrev positiveCone (E : Type*) [Zero E] [LE E] : Set E :=
  VectorLattice.positiveCone E
/-- Defining identity for `positiveCone`. -/
theorem positiveCone_def (E : Type*) [Zero E] [LE E] : positiveCone E = {x : E | 0 ≤ x} := rfl
/-- Membership in `positiveCone E` is equivalent to `0 ≤ x`. -/
theorem mem_positiveCone_iff {E : Type*} [Zero E] [LE E] {x : E} :
    x ∈ positiveCone E ↔ 0 ≤ x := Iff.rfl
/-- Zero belongs to the positive cone of any preordered type with zero. -/
theorem zero_mem_positiveCone (E : Type*) [Zero E] [Preorder E] :
    (0 : E) ∈ positiveCone E := le_rfl
/-- The positive cone of any preordered type with zero is nonempty. -/
theorem positiveCone_nonempty (E : Type*) [Zero E] [Preorder E] : (positiveCone E).Nonempty :=
  ⟨0, le_rfl⟩
/-- The positive cone is closed under addition in an ordered additive monoid. -/
theorem add_mem_positiveCone {E : Type*} [AddZeroClass E] [Preorder E] [AddLeftMono E]
    {x y : E} (hx : x ∈ positiveCone E) (hy : y ∈ positiveCone E) : x + y ∈ positiveCone E :=
  add_nonneg hx hy
/-- The positive cone is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_positiveCone {E : Type*} [Zero E] [Preorder E] [SMulZeroClass ℝ E]
    [PosSMulMono ℝ E] {c : ℝ} {x : E} (hc : 0 ≤ c) (hx : x ∈ positiveCone E) :
    c • x ∈ positiveCone E := smul_nonneg hc hx
/-- In a normed lattice-ordered group with solid norm, `positiveCone E` is norm-closed. -/
theorem isClosed_positiveCone (E : Type*) [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] : IsClosed (positiveCone E) :=
  MeasureTheory.KoetheFunctionSpace.isClosed_nonneg

/-- In any lattice-ordered abelian group (Riesz space), the lattice modulus decomposes as the sum
of positive and negative parts: `|x| = x⁺ + x⁻`. -/
theorem riesz_abs_eq_posPart_add_negPart {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (x : E) : |x| = x⁺ + x⁻ := (posPart_add_negPart x).symm

/-- In any lattice-ordered abelian group (Riesz space), every vector decomposes as the difference
of its positive and negative parts: `x = x⁺ - x⁻`. -/
theorem riesz_eq_posPart_sub_negPart {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (x : E) : x = x⁺ - x⁻ := (posPart_sub_negPart x).symm

section StochasticBasic
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]

/-- A continuous linear operator `U : E →L[ℝ] F` between seminormed partially ordered real spaces
is *stochastic* if it preserves the positive cone (`0 ≤ x → 0 ≤ U x`) and is isometric on the
positive cone (`0 ≤ x → ‖U x‖ = ‖x‖`). -/
@[expose] def IsStochasticOperator (U : E →L[ℝ] F) : Prop :=
  (∀ x : E, 0 ≤ x → 0 ≤ U x) ∧ (∀ x : E, 0 ≤ x → ‖U x‖ = ‖x‖)
/-- Defining identity for `IsStochasticOperator`. -/
theorem isStochasticOperator_def (U : E →L[ℝ] F) :
    IsStochasticOperator U =
      ((∀ x : E, 0 ≤ x → 0 ≤ U x) ∧ (∀ x : E, 0 ≤ x → ‖U x‖ = ‖x‖)) := rfl
/-- Defining equivalence for `IsStochasticOperator`. -/
@[simp, grind =] theorem isStochasticOperator_iff (U : E →L[ℝ] F) :
    IsStochasticOperator U ↔
      (∀ x : E, 0 ≤ x → 0 ≤ U x) ∧ (∀ x : E, 0 ≤ x → ‖U x‖ = ‖x‖) := Iff.rfl
/-- A stochastic operator preserves nonnegativity. -/
theorem IsStochasticOperator.apply_nonneg {U : E →L[ℝ] F} (hU : IsStochasticOperator U)
    {x : E} (hx : 0 ≤ x) : 0 ≤ U x := hU.1 x hx
/-- A stochastic operator preserves norms on the positive cone. -/
theorem IsStochasticOperator.norm_apply_of_nonneg {U : E →L[ℝ] F} (hU : IsStochasticOperator U)
    {x : E} (hx : 0 ≤ x) : ‖U x‖ = ‖x‖ := hU.2 x hx
/-- Every stochastic operator between ordered additive groups is order-monotone. -/
theorem IsStochasticOperator.monotone [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    {U : E →L[ℝ] F} (hU : IsStochasticOperator U) : Monotone U :=
  fun _ _ hab ↦ sub_nonneg.mp (by simpa only [map_sub] using hU.apply_nonneg (sub_nonneg.mpr hab))
/-- The identity continuous linear operator is stochastic. -/
theorem isStochasticOperator_id : IsStochasticOperator (ContinuousLinearMap.id ℝ E) :=
  ⟨fun _ hx ↦ hx, fun _ _ ↦ rfl⟩
/-- The composition of two stochastic operators is stochastic. -/
theorem IsStochasticOperator.comp {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    [PartialOrder G] {V : F →L[ℝ] G} {U : E →L[ℝ] F}
    (hV : IsStochasticOperator V) (hU : IsStochasticOperator U) :
    IsStochasticOperator (V.comp U) :=
  ⟨fun _ hx ↦ hV.apply_nonneg (hU.apply_nonneg hx),
    fun _ hx ↦ (hV.norm_apply_of_nonneg (hU.apply_nonneg hx)).trans (hU.norm_apply_of_nonneg hx)⟩
/-- All natural-number iterates `U ^ n` of a stochastic endomorphism `U : E →L[ℝ] E` are
stochastic. -/
theorem IsStochasticOperator.iterate {U : E →L[ℝ] E} (hU : IsStochasticOperator U) (n : ℕ) :
    IsStochasticOperator (U ^ n) := by
  induction n with
  | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact isStochasticOperator_id
  | succ _ ih => rw [pow_succ, ContinuousLinearMap.mul_def]; exact ih.comp hU
end StochasticBasic

/-- Pointwise modulus sublinearity `|U x| ≤ U |x|` for a stochastic operator between normed
lattices. -/
theorem IsStochasticOperator.abs_apply_le {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    {U : E →L[ℝ] F} (hU : IsStochasticOperator U) (x : E) : |U x| ≤ U |x| := by
  have hxp : 0 ≤ U x⁺ := hU.apply_nonneg (posPart_nonneg x)
  have hxm : 0 ≤ U x⁻ := hU.apply_nonneg (negPart_nonneg x)
  have hdecomp : U x = U x⁺ - U x⁻ := by conv_lhs => rw [riesz_eq_posPart_sub_negPart x, map_sub]
  have habs : U |x| = U x⁺ + U x⁻ := by rw [riesz_abs_eq_posPart_add_negPart x, map_add]
  refine sup_le ?_ ?_
  · rw [hdecomp, habs, sub_eq_add_neg]
    exact add_le_add_right (neg_le_of_neg_le ((neg_nonpos.mpr hxm).trans hxm)) (U x⁺)
  · rw [hdecomp, neg_sub, habs, sub_eq_add_neg, add_comm (U x⁺)]
    exact add_le_add_right (neg_le_of_neg_le ((neg_nonpos.mpr hxp).trans hxp)) (U x⁻)

section StochasticNormedLattice
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- Every stochastic operator between normed lattices with solid norms is a norm contraction:
`‖U x‖ ≤ ‖x‖` for all `x : E`. -/
theorem IsStochasticOperator.norm_apply_le {U : E →L[ℝ] F} (hU : IsStochasticOperator U)
    (x : E) : ‖U x‖ ≤ ‖x‖ := by
  have h0 : 0 ≤ U |x| := hU.apply_nonneg (abs_nonneg x)
  have hsolid : ‖U x‖ ≤ ‖U |x|‖ :=
    HasSolidNorm.solid ((hU.abs_apply_le x).trans_eq (abs_of_nonneg h0).symm)
  exact hsolid.trans_eq ((hU.norm_apply_of_nonneg (abs_nonneg x)).trans (norm_abs_eq_norm x))
/-- Every stochastic operator between normed lattices with solid norms has operator norm at most
`1`. -/
theorem IsStochasticOperator.opNorm_le_one {U : E →L[ℝ] F} (hU : IsStochasticOperator U) :
    ‖U‖ ≤ 1 :=
  U.opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul]; exact hU.norm_apply_le x
/-- When the domain contains a nonzero positive vector, every stochastic operator between normed
lattices with solid norms has operator norm equal to `1`. -/
theorem IsStochasticOperator.opNorm_eq_one {U : E →L[ℝ] F} (hU : IsStochasticOperator U)
    (hne : ∃ x : E, 0 ≤ x ∧ x ≠ 0) : ‖U‖ = 1 := by
  obtain ⟨x, hx0, hxne⟩ := hne
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  have hmul : 1 * ‖x‖ ≤ ‖U‖ * ‖x‖ := calc
    1 * ‖x‖ = ‖U x‖ := by rw [one_mul, hU.norm_apply_of_nonneg hx0]
    _ ≤ ‖U‖ * ‖x‖ := U.le_opNorm x
  exact le_antisymm hU.opNorm_le_one (le_of_mul_le_mul_right hmul hxpos)
end StochasticNormedLattice

private lemma not_continuous_ae_eq_indicator_Icc :
    ¬ ∃ (h : ℝ → ℝ) (hh : Continuous h),
      (AEEqFun.mk ((Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.indicator measurableSet_Icc) : ℝ →ₘ[volume] ℝ) =
        AEEqFun.mk h hh.aestronglyMeasurable := by
  let fRaw : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  rintro ⟨h, hcont, hfeq⟩
  have hae : fRaw =ᵐ[volume] h := AEEqFun.mk_eq_mk.mp hfeq
  have hneg_zero : Set.EqOn h (fun _ ↦ (0 : ℝ)) (Set.Iio (0 : ℝ)) := fun x hx ↦ by
    by_contra hne
    let U : Set ℝ := Set.Iio (0 : ℝ) ∩ {y : ℝ | h y ≠ 0}
    have hUopen : IsOpen U := isOpen_Iio.inter (isOpen_ne_fun hcont continuous_const)
    have hUsub : U ⊆ {y : ℝ | fRaw y ≠ h y} := fun y hy ↦ by
      have hy_not : y ∉ Set.Icc (0 : ℝ) 1 := fun hyIcc ↦ not_le_of_gt hy.1 hyIcc.1
      simpa [fRaw, hy_not] using hy.2.symm
    exact hUopen.measure_ne_zero volume ⟨x, hx, hne⟩ (measure_mono_null hUsub (ae_iff.mp hae))
  have hpos_one : Set.EqOn h (fun _ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ by
    by_contra hne
    let V : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ {y : ℝ | h y ≠ 1}
    have hVopen : IsOpen V := isOpen_Ioo.inter (isOpen_ne_fun hcont continuous_const)
    have hVsub : V ⊆ {y : ℝ | fRaw y ≠ h y} := fun y hy ↦ by
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.1.le, hy.1.2.le⟩
      simpa [fRaw, hy_mem] using hy.2.symm
    exact hVopen.measure_ne_zero volume ⟨x, hx, hne⟩ (measure_mono_null hVsub (ae_iff.mp hae))
  have hh0_zero : h 0 = 0 :=
    hneg_zero.closure hcont continuous_const (by rw [closure_Iio]; exact le_rfl)
  have hh0_one : h 0 = 1 :=
    hpos_one.closure hcont continuous_const
      (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  linarith

/-- Concrete witness on `(ℝ, volume)` that bounded continuous functions do not form an order ideal
in $L^0(\mathbb{R})$: the indicator class of `[0, 1]` satisfies `0 ≤ f ≤ 1`, yet admits no
continuous representative anywhere on `ℝ`. -/
theorem not_orderIdeal_boundedContinuousFunction_real :
    ∃ (g : ℝ →ᵇ ℝ) (f : ℝ →ₘ[volume] ℝ),
      0 ≤ g ∧ 0 ≤ f ∧ f ≤ AEEqFun.mk g g.continuous.aestronglyMeasurable ∧
        ¬ ∃ (h : ℝ → ℝ) (hh : Continuous h), f = AEEqFun.mk h hh.aestronglyMeasurable := by
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ (1 : ℝ)
  let fRaw : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  have hfMeas : AEStronglyMeasurable fRaw volume :=
    aestronglyMeasurable_const.indicator measurableSet_Icc
  let f : ℝ →ₘ[volume] ℝ := AEEqFun.mk fRaw hfMeas
  refine ⟨g, f, fun _ ↦ zero_le_one, ?_, ?_, not_continuous_ae_eq_indicator_Icc⟩
  · rw [← AEEqFun.coeFn_le]
    filter_upwards [(AEEqFun.coeFn_zero : ((0 : ℝ →ₘ[volume] ℝ) : ℝ → ℝ) =ᵐ[volume] 0),
      AEEqFun.coeFn_mk fRaw hfMeas] with x h0 hx
    rw [h0, Pi.zero_apply, hx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · rw [AEEqFun.mk_le_mk]
    exact Eventually.of_forall fun x ↦ by
      change fRaw x ≤ (1 : ℝ); by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [fRaw, hx]

/-- Concrete witness on `(ℝ, volume)` that continuous functions vanishing at infinity (`C₀(ℝ, ℝ)`)
do not form an order ideal in $L^0(\mathbb{R})$: the indicator class of `[0, 1]` is dominated by
a nonnegative compactly supported tent function in `C₀(ℝ, ℝ)`, yet admits no continuous
representative anywhere on `ℝ`. -/
theorem not_orderIdeal_zeroAtInftyContinuousFunction_real :
    ∃ (g : C₀(ℝ, ℝ)) (f : ℝ →ₘ[volume] ℝ),
      0 ≤ g ∧ 0 ≤ f ∧ f ≤ AEEqFun.mk g g.continuous.aestronglyMeasurable ∧
        ¬ ∃ (h : ℝ → ℝ) (hh : Continuous h), f = AEEqFun.mk h hh.aestronglyMeasurable := by
  let gRaw : ℝ → ℝ := fun x ↦ max 0 (min 1 (min (x + 1) (2 - x)))
  have hgCont : Continuous gRaw := by fun_prop
  have hgVanish : Tendsto gRaw (cocompact ℝ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 2)).compl_mem_cocompact] with x hx
    simp only [gRaw]
    rw [eq_comm, max_eq_left_iff]
    refine (min_le_right _ _).trans ?_
    rcases not_and_or.mp hx with hlt | hgt
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  let g : C₀(ℝ, ℝ) := ⟨⟨gRaw, hgCont⟩, hgVanish⟩
  let fRaw : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  have hfMeas : AEStronglyMeasurable fRaw volume :=
    aestronglyMeasurable_const.indicator measurableSet_Icc
  let f : ℝ →ₘ[volume] ℝ := AEEqFun.mk fRaw hfMeas
  refine ⟨g, f, ZeroAtInftyContinuousMap.le_def.mpr fun _ ↦ le_max_left _ _, ?_, ?_,
    not_continuous_ae_eq_indicator_Icc⟩
  · rw [← AEEqFun.coeFn_le]
    filter_upwards [(AEEqFun.coeFn_zero : ((0 : ℝ →ₘ[volume] ℝ) : ℝ → ℝ) =ᵐ[volume] 0),
      AEEqFun.coeFn_mk fRaw hfMeas] with x h0 hx
    rw [h0, Pi.zero_apply, hx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · rw [AEEqFun.mk_le_mk]
    refine Eventually.of_forall fun x ↦ ?_
    change fRaw x ≤ gRaw x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [fRaw, Set.indicator_of_mem hx, gRaw]
      exact le_max_of_le_right (le_min le_rfl (le_min (by linarith [hx.1]) (by linarith [hx.2])))
    · simp only [fRaw, Set.indicator_of_notMem hx]
      exact le_max_left _ _

/-- Every Lebesgue space `MeasureTheory.Lp ℝ p μ` with `1 ≤ p < ∞` is a function KB-space: it
carries both a canonical `MeasureTheory.KoetheFunctionSpace` order-ideal structure in $L^0(\mu)$
and the Kantorovich–Banach (`IsKBSpace`) norm-convergence property. -/
theorem lp_isFunctionKBSpace {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Nonempty (MeasureTheory.KoetheFunctionSpace μ (MeasureTheory.Lp ℝ p μ)) ∧
      IsKBSpace (MeasureTheory.Lp ℝ p μ) :=
  ⟨⟨inferInstance⟩, MeasureTheory.Lp.isKBSpace hp⟩

/-- Every Köthe function space `E` over `(X, μ)` is an order ideal in $L^0(\mu)$: if `0 ≤ f` and
`f ≤ KoetheFunctionSpace.toAEEqFun (μ := μ) g` in `X →ₘ[μ] ℝ`, then `f` lies in the image of `E`. -/
theorem koetheFunctionSpace_orderIdeal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E] {g : E} {f : X →ₘ[μ] ℝ} (hf0 : 0 ≤ f)
    (hfg : f ≤ KoetheFunctionSpace.toAEEqFun (μ := μ) g) :
    ∃ h : E, KoetheFunctionSpace.toAEEqFun (μ := μ) h = f := by
  have hf_abs : |f| = f := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_abs f, AEEqFun.coeFn_le.mpr hf0,
      (AEEqFun.coeFn_zero : ((0 : X →ₘ[μ] ℝ) : X → ℝ) =ᵐ[μ] 0)] with ω habs hfω h0ω
    rw [h0ω, Pi.zero_apply] at hfω
    rw [habs, abs_of_nonneg hfω]
  have hg : 0 ≤ g := (KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mp (hf0.trans hfg)
  have hg_abs : |KoetheFunctionSpace.toAEEqFun (μ := μ) g| =
      KoetheFunctionSpace.toAEEqFun (μ := μ) g := by
    rw [← KoetheFunctionSpace.toAEEqFun_abs, abs_of_nonneg hg]
  have habs : |f| ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) g| := by
    rwa [hf_abs, hg_abs]
  exact ⟨KoetheFunctionSpace.ofAbsLe habs, KoetheFunctionSpace.toAEEqFun_ofAbsLe habs⟩

/-- The embedded image `Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := E))` of any Köthe
function space `E` is a solid subset of `X →ₘ[μ] ℝ`. -/
theorem isSolid_range_toAEEqFun {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E] :
    LatticeOrderedAddCommGroup.IsSolid
      (Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := E))) := by
  rintro _ ⟨g, rfl⟩ h habs
  exact ⟨KoetheFunctionSpace.ofAbsLe habs, KoetheFunctionSpace.toAEEqFun_ofAbsLe habs⟩

/-- In a KB-space normed ordered group, every norm-bounded decreasing sequence converges in norm.
-/
theorem tendsto_of_antitone_norm_bdd_of_isKBSpace (E : Type*) [NormedAddCommGroup E]
    [PartialOrder E] [IsOrderedAddMonoid E] [IsKBSpace E] {x : ℕ → E}
    (hx_anti : Antitone x) (hx_bdd : Bornology.IsBounded (Set.range x)) :
    ∃ u : E, Tendsto x atTop (𝓝 u) := by
  have hneg_mono : Monotone (fun n ↦ -x n) := fun _ _ hmn ↦ neg_le_neg (hx_anti hmn)
  have hneg_bdd : Bornology.IsBounded (Set.range fun n ↦ -x n) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
    exact isBounded_iff_forall_norm_le.mpr
      ⟨C, by rintro _ ⟨n, rfl⟩; simpa only [norm_neg] using hC (x n) ⟨n, rfl⟩⟩
  obtain ⟨v, hv⟩ := tendsto_of_monotone_norm_bdd_of_isKBSpace hneg_mono hneg_bdd
  exact ⟨-v, by simpa only [neg_neg] using hv.neg⟩

end RieszAndStochastic

/-! ### Extended $L^0(X, \Sigma, \mu; \overline{\mathbb{R}})$ Embeddings and Countable Suprema -/

section ExtendedL0Embeddings
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma measurable_coeFn_ereal (f : X →ₘ[μ] EReal) : Measurable f := by
  let _ : TopologicalSpace.MetrizableSpace EReal :=
    EReal.expHomeomorph.isEmbedding.metrizableSpace
  exact f.measurable

private lemma aestronglyMeasurable_of_measurable_ereal {g : X → EReal} (hg : Measurable g) :
    AEStronglyMeasurable g μ := by
  let _ : TopologicalSpace.MetrizableSpace EReal :=
    EReal.expHomeomorph.isEmbedding.metrizableSpace
  exact hg.aestronglyMeasurable

/-- Canonical embedding of `X →ₘ[μ] ℝ` into the extended almost-everywhere space `X →ₘ[μ] EReal`
induced by the continuous coercion `ℝ → EReal`. -/
@[expose] def coeERealAEEqFun (f : X →ₘ[μ] ℝ) : X →ₘ[μ] EReal :=
  AEEqFun.comp (fun r : ℝ ↦ (r : EReal)) continuous_coe_real_ereal f
/-- Defining identity for `coeERealAEEqFun`. -/
theorem coeERealAEEqFun_def (f : X →ₘ[μ] ℝ) :
    coeERealAEEqFun f = AEEqFun.comp (fun r : ℝ ↦ (r : EReal)) continuous_coe_real_ereal f := rfl
/-- Almost-everywhere representative characterization of `coeERealAEEqFun`. -/
theorem coeFn_coeERealAEEqFun (f : X →ₘ[μ] ℝ) :
    (coeERealAEEqFun f : X → EReal) =ᵐ[μ] fun x ↦ (f x : EReal) := AEEqFun.coeFn_comp _ _ _

/-- Order preservation and reflection for `coeERealAEEqFun`. -/
@[simp, grind =] theorem coeERealAEEqFun_le_coeERealAEEqFun {f g : X →ₘ[μ] ℝ} :
    coeERealAEEqFun f ≤ coeERealAEEqFun g ↔ f ≤ g := by
  rw [← AEEqFun.coeFn_le, ← AEEqFun.coeFn_le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, coeFn_coeERealAEEqFun f, coeFn_coeERealAEEqFun g] with _ hx hf hg
    rwa [hf, hg, EReal.coe_le_coe_iff] at hx
  · filter_upwards [h, coeFn_coeERealAEEqFun f, coeFn_coeERealAEEqFun g] with _ hx hf hg
    rwa [hf, hg, EReal.coe_le_coe_iff]

/-- Injectivity equivalence for `coeERealAEEqFun`. -/
@[simp, grind =] theorem coeERealAEEqFun_inj {f g : X →ₘ[μ] ℝ} :
    coeERealAEEqFun f = coeERealAEEqFun g ↔ f = g := by
  rw [le_antisymm_iff, le_antisymm_iff, coeERealAEEqFun_le_coeERealAEEqFun,
    coeERealAEEqFun_le_coeERealAEEqFun]

/-- `coeERealAEEqFun` sends `0` to `0`. -/
@[simp, grind =] theorem coeERealAEEqFun_zero : coeERealAEEqFun (0 : X →ₘ[μ] ℝ) = 0 := by
  apply AEEqFun.ext
  filter_upwards [coeFn_coeERealAEEqFun (0 : X →ₘ[μ] ℝ),
    (AEEqFun.coeFn_zero : ((0 : X →ₘ[μ] ℝ) : X → ℝ) =ᵐ[μ] 0),
    (AEEqFun.coeFn_zero : ((0 : X →ₘ[μ] EReal) : X → EReal) =ᵐ[μ] 0)] with _ hc h0r h0e
  rw [hc, h0r, h0e, Pi.zero_apply, Pi.zero_apply, EReal.coe_zero]

/-- Nonnegativity of `coeERealAEEqFun f` is equivalent to `0 ≤ f`. -/
@[simp, grind =] theorem coeERealAEEqFun_nonneg {f : X →ₘ[μ] ℝ} :
    0 ≤ coeERealAEEqFun f ↔ 0 ≤ f := by
  rw [← coeERealAEEqFun_zero, coeERealAEEqFun_le_coeERealAEEqFun]

/-- `coeERealAEEqFun` preserves binary suprema. -/
theorem coeERealAEEqFun_sup (f g : X →ₘ[μ] ℝ) :
    coeERealAEEqFun (f ⊔ g) = coeERealAEEqFun f ⊔ coeERealAEEqFun g := by
  apply AEEqFun.ext
  filter_upwards [coeFn_coeERealAEEqFun (f ⊔ g), AEEqFun.coeFn_sup f g,
    AEEqFun.coeFn_sup (coeERealAEEqFun f) (coeERealAEEqFun g),
    coeFn_coeERealAEEqFun f, coeFn_coeERealAEEqFun g] with _ h1 h2 h3 hf hg
  rw [h1, h2, h3, hf, hg]; exact EReal.coe_strictMono.monotone.map_max

/-- `coeERealAEEqFun` preserves binary infima. -/
theorem coeERealAEEqFun_inf (f g : X →ₘ[μ] ℝ) :
    coeERealAEEqFun (f ⊓ g) = coeERealAEEqFun f ⊓ coeERealAEEqFun g := by
  apply AEEqFun.ext
  filter_upwards [coeFn_coeERealAEEqFun (f ⊓ g), AEEqFun.coeFn_inf f g,
    AEEqFun.coeFn_inf (coeERealAEEqFun f) (coeERealAEEqFun g),
    coeFn_coeERealAEEqFun f, coeFn_coeERealAEEqFun g] with _ h1 h2 h3 hf hg
  rw [h1, h2, h3, hf, hg]; exact EReal.coe_strictMono.monotone.map_min

/-- Pointwise countable supremum in `X →ₘ[μ] EReal` (valid for any measure `μ`, without
`SigmaFinite`). -/
def countableSupAEEqFun {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) : X →ₘ[μ] EReal :=
  AEEqFun.mk (fun x ↦ ⨆ i, u i x)
    (aestronglyMeasurable_of_measurable_ereal
      (Measurable.iSup fun i ↦ measurable_coeFn_ereal (u i)))

/-- Representative formula for `countableSupAEEqFun`: almost everywhere equal to the pointwise
countable supremum `fun x ↦ ⨆ i, u i x`. -/
theorem coeFn_countableSupAEEqFun {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) :
    (countableSupAEEqFun u : X → EReal) =ᵐ[μ] fun x ↦ ⨆ i, u i x := AEEqFun.coeFn_mk _ _

/-- Each `u i` is bounded above by `countableSupAEEqFun u`. -/
theorem le_countableSupAEEqFun {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) (i : ι) :
    u i ≤ countableSupAEEqFun u := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [coeFn_countableSupAEEqFun u] with x hx
  exact (le_iSup (fun j ↦ u j x) i).trans_eq hx.symm

/-- `countableSupAEEqFun u` is bounded above by any common upper bound of the family `u`. -/
theorem countableSupAEEqFun_le {ι : Type*} [Countable ι] {u : ι → X →ₘ[μ] EReal}
    {w : X →ₘ[μ] EReal} (hw : ∀ i, u i ≤ w) : countableSupAEEqFun u ≤ w := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [coeFn_countableSupAEEqFun u,
    ae_all_iff.mpr fun i ↦ AEEqFun.coeFn_le.mpr (hw i)] with _ hx hwx
  exact hx.trans_le (iSup_le hwx)

/-- `countableSupAEEqFun u` is the least upper bound of `Set.range u` in `X →ₘ[μ] EReal`. -/
theorem isLUB_countableSupAEEqFun {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) :
    IsLUB (Set.range u) (countableSupAEEqFun u) :=
  ⟨Set.forall_mem_range.mpr (le_countableSupAEEqFun u),
    fun _ hw ↦ countableSupAEEqFun_le fun i ↦ hw (Set.mem_range_self i)⟩

/-- Pointwise countable infimum in `X →ₘ[μ] EReal` (valid for any measure `μ`, without
`SigmaFinite`). -/
def countableInfAEEqFun {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) : X →ₘ[μ] EReal :=
  AEEqFun.mk (fun x ↦ ⨅ i, u i x)
    (aestronglyMeasurable_of_measurable_ereal
      (Measurable.iInf fun i ↦ measurable_coeFn_ereal (u i)))

/-- Representative formula for `countableInfAEEqFun`: almost everywhere equal to the pointwise
countable infimum `fun x ↦ ⨅ i, u i x`. -/
theorem coeFn_countableInfAEEqFun {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) :
    (countableInfAEEqFun u : X → EReal) =ᵐ[μ] fun x ↦ ⨅ i, u i x := AEEqFun.coeFn_mk _ _

/-- `countableInfAEEqFun u` is a lower bound of each `u i`. -/
theorem countableInfAEEqFun_le {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) (i : ι) :
    countableInfAEEqFun u ≤ u i := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [coeFn_countableInfAEEqFun u] with x hx
  exact hx.trans_le (iInf_le (fun j ↦ u j x) i)

/-- Any common lower bound of `u` lies below `countableInfAEEqFun u`. -/
theorem le_countableInfAEEqFun {ι : Type*} [Countable ι] {u : ι → X →ₘ[μ] EReal}
    {w : X →ₘ[μ] EReal} (hw : ∀ i, w ≤ u i) : w ≤ countableInfAEEqFun u := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [coeFn_countableInfAEEqFun u,
    ae_all_iff.mpr fun i ↦ AEEqFun.coeFn_le.mpr (hw i)] with _ hx hwx
  exact (le_iInf hwx).trans_eq hx.symm

/-- `countableInfAEEqFun u` is the greatest lower bound of `Set.range u` in `X →ₘ[μ] EReal`. -/
theorem isGLB_countableInfAEEqFun {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) :
    IsGLB (Set.range u) (countableInfAEEqFun u) :=
  ⟨Set.forall_mem_range.mpr (countableInfAEEqFun_le u),
    fun _ hw ↦ le_countableInfAEEqFun fun i ↦ hw (Set.mem_range_self i)⟩

end ExtendedL0Embeddings

section KoetheEmbedding
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Canonical order-reflecting embedding of a Köthe function space `E` over `(X, μ)` into
`X →ₘ[μ] EReal`. -/
@[expose] def toERealAEEqFun {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MeasureTheory.KoetheFunctionSpace μ E] (x : E) : X →ₘ[μ] EReal :=
  coeERealAEEqFun (MeasureTheory.KoetheFunctionSpace.toAEEqFun (μ := μ) x)
/-- Defining identity for `toERealAEEqFun`. -/
theorem toERealAEEqFun_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MeasureTheory.KoetheFunctionSpace μ E] (x : E) :
    toERealAEEqFun μ x =
      coeERealAEEqFun (MeasureTheory.KoetheFunctionSpace.toAEEqFun (μ := μ) x) := rfl
/-- Almost-everywhere representative characterization of `toERealAEEqFun`. -/
theorem coeFn_toERealAEEqFun {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MeasureTheory.KoetheFunctionSpace μ E] (x : E) :
    (toERealAEEqFun μ x : X → EReal) =ᵐ[μ]
      fun ω ↦ (MeasureTheory.KoetheFunctionSpace.toAEEqFun (μ := μ) x ω : EReal) :=
  coeFn_coeERealAEEqFun _
/-- Order preservation and reflection for `toERealAEEqFun`. -/
@[simp, grind =] theorem toERealAEEqFun_le_toERealAEEqFun {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [MeasureTheory.KoetheFunctionSpace μ E] {x y : E} :
    toERealAEEqFun μ x ≤ toERealAEEqFun μ y ↔ x ≤ y := by
  rw [toERealAEEqFun_def, toERealAEEqFun_def, coeERealAEEqFun_le_coeERealAEEqFun,
    MeasureTheory.KoetheFunctionSpace.toAEEqFun_le_toAEEqFun]
/-- Injectivity equivalence for `toERealAEEqFun`. -/
@[simp, grind =] theorem toERealAEEqFun_inj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [MeasureTheory.KoetheFunctionSpace μ E] {x y : E} :
    toERealAEEqFun μ x = toERealAEEqFun μ y ↔ x = y := by
  rw [toERealAEEqFun_def, toERealAEEqFun_def, coeERealAEEqFun_inj,
    MeasureTheory.KoetheFunctionSpace.toAEEqFun_inj]
/-- `toERealAEEqFun` sends `0` to `0`. -/
@[simp, grind =] theorem toERealAEEqFun_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MeasureTheory.KoetheFunctionSpace μ E] : toERealAEEqFun μ (0 : E) = 0 := by
  rw [toERealAEEqFun_def, map_zero, coeERealAEEqFun_zero]
/-- Nonnegativity of `toERealAEEqFun μ x` is equivalent to `0 ≤ x`. -/
@[simp, grind =] theorem toERealAEEqFun_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [MeasureTheory.KoetheFunctionSpace μ E] {x : E} : 0 ≤ toERealAEEqFun μ x ↔ 0 ≤ x := by
  rw [← toERealAEEqFun_zero (E := E) μ, toERealAEEqFun_le_toERealAEEqFun]
/-- `toERealAEEqFun` preserves binary suprema. -/
theorem toERealAEEqFun_sup {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MeasureTheory.KoetheFunctionSpace μ E] (x y : E) :
    toERealAEEqFun μ (x ⊔ y) = toERealAEEqFun μ x ⊔ toERealAEEqFun μ y := by
  rw [toERealAEEqFun_def, MeasureTheory.KoetheFunctionSpace.toAEEqFun_sup, coeERealAEEqFun_sup,
    ← toERealAEEqFun_def, ← toERealAEEqFun_def]
/-- `toERealAEEqFun` preserves binary infima. -/
theorem toERealAEEqFun_inf {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MeasureTheory.KoetheFunctionSpace μ E] (x y : E) :
    toERealAEEqFun μ (x ⊓ y) = toERealAEEqFun μ x ⊓ toERealAEEqFun μ y := by
  rw [toERealAEEqFun_def, MeasureTheory.KoetheFunctionSpace.toAEEqFun_inf, coeERealAEEqFun_inf,
    ← toERealAEEqFun_def, ← toERealAEEqFun_def]

end KoetheEmbedding

/-! ### Complete Lattice Structure on `X →ₘ[μ] EReal` for `[SigmaFinite μ]` -/

section ExtendedL0CompleteLattice
variable {X : Type*} [MeasurableSpace X]

private def equivFiniteWeight (μ : Measure X) [SigmaFinite μ] (n : ℕ) : ℝ≥0∞ :=
  ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) * (1 + sfiniteSeq μ n Set.univ)⁻¹

private lemma equivFiniteWeight_ne_zero (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    equivFiniteWeight μ n ≠ 0 :=
  mul_ne_zero (pow_ne_zero (n + 1) (by simp)) <| ENNReal.inv_ne_zero.mpr <|
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top (sfiniteSeq μ n) Set.univ⟩

private def equivFiniteMeasure (μ : Measure X) [SigmaFinite μ] : Measure X :=
  Measure.sum fun n : ℕ ↦ equivFiniteWeight μ n • sfiniteSeq μ n

private lemma equivFiniteMeasure_univ_le_one (μ : Measure X) [SigmaFinite μ] :
    equivFiniteMeasure μ Set.univ ≤ 1 := by
  rw [equivFiniteMeasure, Measure.sum_apply_of_countable]
  have hterm : ∀ n : ℕ,
      (equivFiniteWeight μ n • sfiniteSeq μ n) Set.univ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
    rw [smul_apply, smul_eq_mul, equivFiniteWeight, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    have hlt : 1 + sfiniteSeq μ n Set.univ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top (sfiniteSeq μ n) Set.univ⟩
    calc (1 + sfiniteSeq μ n Set.univ)⁻¹ * sfiniteSeq μ n Set.univ
        ≤ (1 + sfiniteSeq μ n Set.univ)⁻¹ * (1 + sfiniteSeq μ n Set.univ) := by
          gcongr; exact le_add_self
      _ = 1 := ENNReal.inv_mul_cancel (by simp) hlt
  have hgeo : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n = 2 := by
    have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      simpa only [one_div] using ENNReal.sub_half ENNReal.one_ne_top
    rw [ENNReal.tsum_geometric, h12, inv_inv]
  calc ∑' n : ℕ, (equivFiniteWeight μ n • sfiniteSeq μ n) Set.univ
      ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := tsum_le_tsum hterm
    _ = 2⁻¹ * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by simp_rw [pow_succ']; exact ENNReal.tsum_mul_left
    _ = 1 := by rw [hgeo]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma equivFiniteMeasure_apply_eq_zero_iff (μ : Measure X) [SigmaFinite μ] (s : Set X) :
    equivFiniteMeasure μ s = 0 ↔ μ s = 0 := by
  conv_rhs => rw [← sum_sfiniteSeq μ]
  rw [equivFiniteMeasure, Measure.sum_apply_eq_zero, Measure.sum_apply_eq_zero]
  refine forall_congr' fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (equivFiniteWeight_ne_zero μ n), Or.inr⟩

private lemma equivFiniteMeasure_absolutelyContinuous (μ : Measure X) [SigmaFinite μ] :
    equivFiniteMeasure μ ≪ μ := fun _ hs ↦ (equivFiniteMeasure_apply_eq_zero_iff μ _).mpr hs
private lemma absolutelyContinuous_equivFiniteMeasure (μ : Measure X) [SigmaFinite μ] :
    μ ≪ equivFiniteMeasure μ := fun _ hs ↦ (equivFiniteMeasure_apply_eq_zero_iff μ _).mp hs

private def erealUnitMap (z : EReal) : ℝ≥0∞ :=
  (ENNReal.orderIsoIicOneBirational (EReal.expOrderIso z)).1
private lemma strictMono_erealUnitMap : StrictMono erealUnitMap :=
  (Subtype.strictMono_coe _).comp
    (EReal.expOrderIso.trans ENNReal.orderIsoIicOneBirational).strictMono
private lemma measurable_erealUnitMap : Measurable erealUnitMap :=
  strictMono_erealUnitMap.monotone.measurable
private lemma erealUnitMap_le_one (z : EReal) : erealUnitMap z ≤ 1 :=
  (ENNReal.orderIsoIicOneBirational (EReal.expOrderIso z)).2

private def erealOrderIntegral (μ : Measure X) [SigmaFinite μ] (f : X →ₘ[μ] EReal) : ℝ :=
  (∫⁻ x, erealUnitMap (f x) ∂equivFiniteMeasure μ).toReal

private lemma lintegral_erealUnitMap_le_one (μ : Measure X) [SigmaFinite μ]
    (f : X →ₘ[μ] EReal) : ∫⁻ x, erealUnitMap (f x) ∂equivFiniteMeasure μ ≤ 1 := calc
  ∫⁻ x, erealUnitMap (f x) ∂equivFiniteMeasure μ
    ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂equivFiniteMeasure μ := lintegral_mono fun x ↦ erealUnitMap_le_one (f x)
  _ = equivFiniteMeasure μ Set.univ := by simp
  _ ≤ 1 := equivFiniteMeasure_univ_le_one μ

private lemma lintegral_erealUnitMap_ne_top (μ : Measure X) [SigmaFinite μ]
    (f : X →ₘ[μ] EReal) : ∫⁻ x, erealUnitMap (f x) ∂equivFiniteMeasure μ ≠ ∞ :=
  ((lintegral_erealUnitMap_le_one μ f).trans_lt ENNReal.one_lt_top).ne

private lemma erealOrderIntegral_le_one (μ : Measure X) [SigmaFinite μ]
    (f : X →ₘ[μ] EReal) : erealOrderIntegral μ f ≤ 1 := by
  rw [erealOrderIntegral, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (lintegral_erealUnitMap_le_one μ f)

private lemma erealOrderIntegral_mono (μ : Measure X) [SigmaFinite μ]
    {f g : X →ₘ[μ] EReal} (hfg : f ≤ g) : erealOrderIntegral μ f ≤ erealOrderIntegral μ g := by
  have hae : (fun x ↦ erealUnitMap (f x)) ≤ᵐ[equivFiniteMeasure μ] fun x ↦ erealUnitMap (g x) :=
    (equivFiniteMeasure_absolutelyContinuous μ).ae_le
      ((AEEqFun.coeFn_le.mpr hfg).mono fun _ hx ↦ strictMono_erealUnitMap.monotone hx)
  exact ENNReal.toReal_mono (lintegral_erealUnitMap_ne_top μ g) (lintegral_mono_ae hae)

/-- Every nonempty subset `S : Set (X →ₘ[μ] EReal)` over a $\sigma$-finite measure space admits a
sequence in `S` whose `countableSupAEEqFun` is the least upper bound of `S`. -/
private lemma exists_seq_mem_isLUB_countableSupAEEqFun {μ : Measure X} [SigmaFinite μ]
    {S : Set (X →ₘ[μ] EReal)} (hS : S.Nonempty) :
    ∃ w : ℕ → X →ₘ[μ] EReal, (∀ n, w n ∈ S) ∧ IsLUB S (countableSupAEEqFun w) := by
  let T : Set (X →ₘ[μ] EReal) :=
    {g | ∃ v : ℕ → X →ₘ[μ] EReal, (∀ n, v n ∈ S) ∧ g = countableSupAEEqFun v}
  obtain ⟨s₀, hs₀⟩ := hS
  have hmemT_of_memS : ∀ f ∈ S, f ∈ T := fun f hf ↦
    ⟨fun _ ↦ f, fun _ ↦ hf, le_antisymm (le_countableSupAEEqFun (fun _ : ℕ ↦ f) 0)
      (countableSupAEEqFun_le fun _ ↦ le_rfl)⟩
  have hTne : (erealOrderIntegral μ '' T).Nonempty := ⟨_, s₀, hmemT_of_memS s₀ hs₀, rfl⟩
  have hTbdd : BddAbove (erealOrderIntegral μ '' T) :=
    ⟨1, by rintro _ ⟨g, _, rfl⟩; exact erealOrderIntegral_le_one μ g⟩
  let M : ℝ := sSup (erealOrderIntegral μ '' T)
  have happrox : ∀ k : ℕ, ∃ v : ℕ → X →ₘ[μ] EReal,
      (∀ n, v n ∈ S) ∧ M - 1 / ((k : ℝ) + 1) < erealOrderIntegral μ (countableSupAEEqFun v) :=
    fun k ↦ by
      have hlt : M - 1 / ((k : ℝ) + 1) < M := sub_lt_self M (by positivity)
      obtain ⟨_, ⟨_, ⟨v, hvS, rfl⟩, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hTne hlt
      exact ⟨v, hvS, hgt⟩
  choose v hvS hv_gt using happrox
  let w : ℕ → X →ₘ[μ] EReal := fun m ↦ v (Nat.unpair m).1 (Nat.unpair m).2
  have hwS : ∀ m, w m ∈ S := fun m ↦ hvS _ _
  let u : X →ₘ[μ] EReal := countableSupAEEqFun w
  have hv_le_u : ∀ k, countableSupAEEqFun (v k) ≤ u := fun k ↦
    countableSupAEEqFun_le fun n ↦ by
      have heq : v k n = w (Nat.pair k n) := by simp [w]
      exact heq ▸ le_countableSupAEEqFun w (Nat.pair k n)
  have hu_eq_M : erealOrderIntegral μ u = M := by
    refine le_antisymm (le_csSup hTbdd ⟨u, ⟨w, hwS, rfl⟩, rfl⟩)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [(hv_gt k).trans_le (erealOrderIntegral_mono μ (hv_le_u k))]
  refine ⟨w, hwS, ⟨fun f hfS ↦ ?_, fun _ hb ↦ countableSupAEEqFun_le fun m ↦ hb (hwS m)⟩⟩
  let w' : ℕ → X →ₘ[μ] EReal := fun m ↦ match m with | 0 => f | m + 1 => w m
  have hw'S : ∀ m, w' m ∈ S := fun m ↦ by cases m with | zero => exact hfS | succ m => exact hwS m
  have huf_eq : u ⊔ f = countableSupAEEqFun w' := by
    refine le_antisymm
      (sup_le (countableSupAEEqFun_le fun m ↦ le_countableSupAEEqFun w' (m + 1))
        (le_countableSupAEEqFun w' 0))
      (countableSupAEEqFun_le fun m ↦ ?_)
    cases m with
    | zero => exact le_sup_right
    | succ m => exact (le_countableSupAEEqFun w m).trans le_sup_left
  have hint_le : erealOrderIntegral μ (u ⊔ f) ≤ erealOrderIntegral μ u :=
    hu_eq_M ▸ le_csSup hTbdd ⟨u ⊔ f, ⟨w', hw'S, huf_eq⟩, rfl⟩
  have hlin_le : ∫⁻ x, erealUnitMap ((u ⊔ f) x) ∂equivFiniteMeasure μ ≤
      ∫⁻ x, erealUnitMap (u x) ∂equivFiniteMeasure μ := by
    rw [← ENNReal.ofReal_toReal (lintegral_erealUnitMap_ne_top μ (u ⊔ f)),
      ← ENNReal.ofReal_toReal (lintegral_erealUnitMap_ne_top μ u)]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hae_le_ν : (fun x ↦ erealUnitMap (u x)) ≤ᵐ[equivFiniteMeasure μ]
      fun x ↦ erealUnitMap ((u ⊔ f) x) :=
    (equivFiniteMeasure_absolutelyContinuous μ).ae_le
      ((AEEqFun.coeFn_le.mpr le_sup_left).mono fun _ hx ↦ strictMono_erealUnitMap.monotone hx)
  have hae_eq_ν := ae_eq_of_ae_le_of_lintegral_le hae_le_ν (lintegral_erealUnitMap_ne_top μ u)
    (measurable_erealUnitMap.comp (measurable_coeFn_ereal (u ⊔ f))).aemeasurable hlin_le
  have hae_eq_μ : (fun x ↦ erealUnitMap (u x)) =ᵐ[μ] fun x ↦ erealUnitMap ((u ⊔ f) x) :=
    (absolutelyContinuous_equivFiniteMeasure μ).ae_eq hae_eq_ν
  rw [← AEEqFun.coeFn_le]
  filter_upwards [hae_eq_μ, AEEqFun.coeFn_sup u f] with x hφx hsupx
  have hux : u x = (u ⊔ f) x := strictMono_erealUnitMap.injective hφx
  rw [hsupx] at hux; exact le_sup_right.trans_eq hux.symm

/-- Essential supremum of an arbitrary subset `S : Set (X →ₘ[μ] EReal)` over a $\sigma$-finite
measure space. -/
def essSupAEEqFun {μ : Measure X} [SigmaFinite μ] (S : Set (X →ₘ[μ] EReal)) : X →ₘ[μ] EReal :=
  countableSupAEEqFun (exists_seq_mem_isLUB_countableSupAEEqFun
    (Set.insert_nonempty (AEEqFun.const X (⊥ : EReal)) S)).choose

/-- `essSupAEEqFun S` is the least upper bound of `S` in `X →ₘ[μ] EReal`. -/
theorem isLUB_essSupAEEqFun {μ : Measure X} [SigmaFinite μ] (S : Set (X →ₘ[μ] EReal)) :
    IsLUB S (essSupAEEqFun S) := by
  have hlub := (exists_seq_mem_isLUB_countableSupAEEqFun
    (Set.insert_nonempty (AEEqFun.const X (⊥ : EReal)) S)).choose_spec.2
  refine ⟨fun f hf ↦ hlub.1 (Set.mem_insert_of_mem _ hf), fun b hb ↦ hlub.2 ?_⟩
  rintro f (rfl | hf)
  · rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_const X (⊥ : EReal)] with _ hx
    rw [hx, Function.const_apply]; exact bot_le
  · exact hb hf

/-- Every element of `S` lies below `essSupAEEqFun S`. -/
theorem le_essSupAEEqFun {μ : Measure X} [SigmaFinite μ] {S : Set (X →ₘ[μ] EReal)}
    {f : X →ₘ[μ] EReal} (hf : f ∈ S) : f ≤ essSupAEEqFun S := (isLUB_essSupAEEqFun S).1 hf
/-- Any upper bound of `S` bounds `essSupAEEqFun S`. -/
theorem essSupAEEqFun_le {μ : Measure X} [SigmaFinite μ] {S : Set (X →ₘ[μ] EReal)}
    {w : X →ₘ[μ] EReal} (hw : ∀ f ∈ S, f ≤ w) : essSupAEEqFun S ≤ w :=
  (isLUB_essSupAEEqFun S).2 hw

private def negERealAEEqFun {μ : Measure X} (f : X →ₘ[μ] EReal) : X →ₘ[μ] EReal :=
  AEEqFun.comp Neg.neg EReal.negOrderIso.continuous f
private lemma coeFn_negERealAEEqFun {μ : Measure X} (f : X →ₘ[μ] EReal) :
    (negERealAEEqFun f : X → EReal) =ᵐ[μ] fun x ↦ -f x := AEEqFun.coeFn_comp _ _ _
private lemma negERealAEEqFun_involutive {μ : Measure X} (f : X →ₘ[μ] EReal) :
    negERealAEEqFun (negERealAEEqFun f) = f := by
  apply AEEqFun.ext
  filter_upwards [coeFn_negERealAEEqFun (negERealAEEqFun f), coeFn_negERealAEEqFun f] with _ h1 h2
  rw [h1, h2, neg_neg]
private lemma negERealAEEqFun_le_iff {μ : Measure X} {f g : X →ₘ[μ] EReal} :
    negERealAEEqFun f ≤ negERealAEEqFun g ↔ g ≤ f := by
  rw [← AEEqFun.coeFn_le, ← AEEqFun.coeFn_le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, coeFn_negERealAEEqFun f, coeFn_negERealAEEqFun g] with _ hx hf hg
    rwa [hf, hg, EReal.neg_le_neg_iff] at hx
  · filter_upwards [h, coeFn_negERealAEEqFun f, coeFn_negERealAEEqFun g] with _ hx hf hg
    rwa [hf, hg, EReal.neg_le_neg_iff]

/-- Essential infimum of an arbitrary subset `S : Set (X →ₘ[μ] EReal)` over a $\sigma$-finite
measure space. -/
def essInfAEEqFun {μ : Measure X} [SigmaFinite μ] (S : Set (X →ₘ[μ] EReal)) : X →ₘ[μ] EReal :=
  negERealAEEqFun (essSupAEEqFun (negERealAEEqFun '' S))

/-- `essInfAEEqFun S` is the greatest lower bound of `S` in `X →ₘ[μ] EReal`. -/
theorem isGLB_essInfAEEqFun {μ : Measure X} [SigmaFinite μ] (S : Set (X →ₘ[μ] EReal)) :
    IsGLB S (essInfAEEqFun S) := by
  refine ⟨fun f hf ↦ ?_, fun b hb ↦ ?_⟩
  · rw [essInfAEEqFun, ← negERealAEEqFun_involutive f, negERealAEEqFun_le_iff]
    exact le_essSupAEEqFun ⟨f, hf, rfl⟩
  · rw [essInfAEEqFun, ← negERealAEEqFun_involutive b, negERealAEEqFun_le_iff]
    refine essSupAEEqFun_le ?_; rintro _ ⟨f, hf, rfl⟩; exact negERealAEEqFun_le_iff.mpr (hb hf)

/-- `essInfAEEqFun S` is a lower bound of every element of `S`. -/
theorem essInfAEEqFun_le {μ : Measure X} [SigmaFinite μ] {S : Set (X →ₘ[μ] EReal)}
    {f : X →ₘ[μ] EReal} (hf : f ∈ S) : essInfAEEqFun S ≤ f := (isGLB_essInfAEEqFun S).1 hf
/-- Any lower bound of `S` lies below `essInfAEEqFun S`. -/
theorem le_essInfAEEqFun {μ : Measure X} [SigmaFinite μ] {S : Set (X →ₘ[μ] EReal)}
    {w : X →ₘ[μ] EReal} (hw : ∀ f ∈ S, w ≤ f) : w ≤ essInfAEEqFun S := (isGLB_essInfAEEqFun S).2 hw

/-- Complete lattice structure on `X →ₘ[μ] EReal` over any $\sigma$-finite measure space `(X, μ)`,
extending the canonical pointwise `Lattice (X →ₘ[μ] EReal)` without typeclass diamonds. -/
scoped instance instCompleteLatticeAEEqFunEReal {μ : Measure X} [SigmaFinite μ] :
    CompleteLattice (X →ₘ[μ] EReal) where
  __ := (inferInstance : Lattice (X →ₘ[μ] EReal))
  sSup := essSupAEEqFun
  isLUB_sSup := isLUB_essSupAEEqFun
  sInf := essInfAEEqFun
  isGLB_sInf := isGLB_essInfAEEqFun
  top := AEEqFun.const X (⊤ : EReal)
  le_top _ := AEEqFun.coeFn_le.mp <|
    (AEEqFun.coeFn_const X (⊤ : EReal)).mono fun _ hx ↦ hx ▸ le_top
  bot := AEEqFun.const X (⊥ : EReal)
  bot_le _ := AEEqFun.coeFn_le.mp <|
    (AEEqFun.coeFn_const X (⊥ : EReal)).mono fun _ hx ↦ hx ▸ bot_le

/-- Over `[SigmaFinite μ]`, the complete-lattice countable `iSup` in `X →ₘ[μ] EReal` coincides with
`countableSupAEEqFun`. -/
theorem iSup_countable_eq_countableSupAEEqFun {μ : Measure X} [SigmaFinite μ]
    {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) :
    (⨆ i : ι, u i) = countableSupAEEqFun u :=
  (isLUB_iSup (f := u)).unique (isLUB_countableSupAEEqFun u)
/-- Over `[SigmaFinite μ]`, a countable supremum in `X →ₘ[μ] EReal` is represented `μ`-almost
everywhere by the pointwise countable supremum `fun x ↦ ⨆ i, u i x`. -/
theorem coeFn_iSup_countable {μ : Measure X} [SigmaFinite μ]
    {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) :
    ((⨆ i : ι, u i : X →ₘ[μ] EReal) : X → EReal) =ᵐ[μ] fun x ↦ ⨆ i, u i x := by
  rw [iSup_countable_eq_countableSupAEEqFun]; exact coeFn_countableSupAEEqFun u
/-- Over `[SigmaFinite μ]`, the complete-lattice countable `iInf` in `X →ₘ[μ] EReal` coincides with
`countableInfAEEqFun`. -/
theorem iInf_countable_eq_countableInfAEEqFun {μ : Measure X} [SigmaFinite μ]
    {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) :
    (⨅ i : ι, u i) = countableInfAEEqFun u :=
  (isGLB_iInf (f := u)).unique (isGLB_countableInfAEEqFun u)
/-- Over `[SigmaFinite μ]`, a countable infimum in `X →ₘ[μ] EReal` is represented `μ`-almost
everywhere by the pointwise countable infimum `fun x ↦ ⨅ i, u i x`. -/
theorem coeFn_iInf_countable {μ : Measure X} [SigmaFinite μ]
    {ι : Type*} [Countable ι] (u : ι → X →ₘ[μ] EReal) :
    ((⨅ i : ι, u i : X →ₘ[μ] EReal) : X → EReal) =ᵐ[μ] fun x ↦ ⨅ i, u i x := by
  rw [iInf_countable_eq_countableInfAEEqFun]; exact coeFn_countableInfAEEqFun u

/-- **Upward-directed sequential attainment in `X →ₘ[μ] EReal`**: for any nonempty upward-directed
subset `S : Set (X →ₘ[μ] EReal)` over a $\sigma$-finite measure space, there exists a monotone
sequence `u : ℕ → X →ₘ[μ] EReal` valued in `S` such that `sSup S = ⨆ n, u n` and `sSup S` agrees
`μ`-almost everywhere with `fun x ↦ ⨆ n, u n x`. -/
theorem exists_monotone_seq_mem_ae_eq_sSup {μ : Measure X} [SigmaFinite μ]
    {S : Set (X →ₘ[μ] EReal)} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    ∃ u : ℕ → X →ₘ[μ] EReal,
      (∀ n, u n ∈ S) ∧ Monotone u ∧ sSup S = (⨆ n, u n) ∧
        ((sSup S : X →ₘ[μ] EReal) : X → EReal) =ᵐ[μ] fun x ↦ ⨆ n, u n x := by
  obtain ⟨w, hwS, hwLUB⟩ := exists_seq_mem_isLUB_countableSupAEEqFun hne
  have hstep : ∀ (a : S) (n : ℕ), ∃ b : S, a.1 ≤ b.1 ∧ w (n + 1) ≤ b.1 := fun a n ↦ by
    obtain ⟨c, hcS, hac, hwc⟩ := hdir a.1 a.2 (w (n + 1)) (hwS (n + 1))
    exact ⟨⟨c, hcS⟩, hac, hwc⟩
  choose nxt hnxt_le_left hnxt_le_right using hstep
  let seq : ℕ → S := Nat.rec ⟨w 0, hwS 0⟩ fun n prev ↦ nxt prev n
  let u : ℕ → X →ₘ[μ] EReal := fun n ↦ (seq n).1
  have huS : ∀ n, u n ∈ S := fun n ↦ (seq n).2
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun n ↦ hnxt_le_left (seq n) n
  have hw_le_u : ∀ n, w n ≤ u n := fun n ↦ by
    cases n with | zero => exact le_rfl | succ k => exact hnxt_le_right (seq k) k
  have hsSup_eq : sSup S = ⨆ n, u n := by
    refine le_antisymm ?_ (iSup_le fun n ↦ le_sSup (huS n))
    rw [(isLUB_sSup S).unique hwLUB, iSup_countable_eq_countableSupAEEqFun]
    exact countableSupAEEqFun_le fun n ↦ (hw_le_u n).trans (le_countableSupAEEqFun u n)
  exact ⟨u, huS, hu_mono, hsSup_eq, hsSup_eq ▸ coeFn_iSup_countable u⟩

end ExtendedL0CompleteLattice

/-! ### Canonical Extension $\tilde{U}$ of Positive Operators and KB-Space Zero-Locus Domination -/

section OperatorExtensionAndKBDomination
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  {X₁ : Type*} [MeasurableSpace X₁] {X₂ : Type*} [MeasurableSpace X₂]

/-- Canonical supremum extension $\tilde{U} f = \sup \{ U g : g \in E,\; g \le f \}$ of a
continuous linear operator `U : E →L[ℝ] F` between Köthe function spaces to extended measurable
classes `f : X₁ →ₘ[μ₁] EReal` into `X₂ →ₘ[μ₂] EReal` (`[SigmaFinite μ₂]`). -/
@[expose] def extPosOp (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SigmaFinite μ₂]
    [KoetheFunctionSpace μ₁ E] [KoetheFunctionSpace μ₂ F]
    (U : E →L[ℝ] F) (f : X₁ →ₘ[μ₁] EReal) : X₂ →ₘ[μ₂] EReal :=
  sSup ((fun g : E ↦ toERealAEEqFun μ₂ (U g)) '' {g : E | toERealAEEqFun μ₁ g ≤ f})
/-- Defining identity for `extPosOp`. -/
theorem extPosOp_def (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SigmaFinite μ₂]
    [KoetheFunctionSpace μ₁ E] [KoetheFunctionSpace μ₂ F]
    (U : E →L[ℝ] F) (f : X₁ →ₘ[μ₁] EReal) : extPosOp μ₁ μ₂ U f =
      sSup ((fun g : E ↦ toERealAEEqFun μ₂ (U g)) '' {g : E | toERealAEEqFun μ₁ g ≤ f}) := rfl
/-- Every `g : E` dominated by `f` satisfies `toERealAEEqFun μ₂ (U g) ≤ extPosOp μ₁ μ₂ U f`. -/
theorem le_extPosOp {μ₁ : Measure X₁} {μ₂ : Measure X₂} [SigmaFinite μ₂]
    [KoetheFunctionSpace μ₁ E] [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} {g : E} {f : X₁ →ₘ[μ₁] EReal} (hg : toERealAEEqFun μ₁ g ≤ f) :
    toERealAEEqFun μ₂ (U g) ≤ extPosOp μ₁ μ₂ U f := le_sSup ⟨g, hg, rfl⟩
/-- Least-upper-bound elimination rule for `extPosOp`. -/
theorem extPosOp_le {μ₁ : Measure X₁} {μ₂ : Measure X₂} [SigmaFinite μ₂]
    [KoetheFunctionSpace μ₁ E] [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} {f : X₁ →ₘ[μ₁] EReal} {w : X₂ →ₘ[μ₂] EReal}
    (hw : ∀ g : E, toERealAEEqFun μ₁ g ≤ f → toERealAEEqFun μ₂ (U g) ≤ w) :
    extPosOp μ₁ μ₂ U f ≤ w := sSup_le <| by rintro _ ⟨g, hg, rfl⟩; exact hw g hg
/-- `extPosOp` is monotone in its extended-$L^0$ argument. -/
theorem extPosOp_mono {μ₁ : Measure X₁} {μ₂ : Measure X₂} [SigmaFinite μ₂]
    [KoetheFunctionSpace μ₁ E] [KoetheFunctionSpace μ₂ F]
    (U : E →L[ℝ] F) {f₁ f₂ : X₁ →ₘ[μ₁] EReal} (hf : f₁ ≤ f₂) :
    extPosOp μ₁ μ₂ U f₁ ≤ extPosOp μ₁ μ₂ U f₂ :=
  sSup_le_sSup (Set.image_mono fun _ hg ↦ hg.trans hf)
/-- When `U : E →L[ℝ] F` is positive, `extPosOp μ₁ μ₂ U` agrees with `U` on every element `h : E`
embedded in `X₁ →ₘ[μ₁] EReal`. -/
theorem extPosOp_toERealAEEqFun (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SigmaFinite μ₂]
    [KoetheFunctionSpace μ₁ E] [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ g : E, 0 ≤ g → 0 ≤ U g) (h : E) :
    extPosOp μ₁ μ₂ U (toERealAEEqFun μ₁ h) = toERealAEEqFun μ₂ (U h) := by
  refine le_antisymm (extPosOp_le fun g hg ↦ ?_) (le_extPosOp le_rfl)
  rw [toERealAEEqFun_le_toERealAEEqFun] at hg ⊢
  have hsub : 0 ≤ U (h - g) := hU (h - g) (sub_nonneg.mpr hg)
  rwa [map_sub, sub_nonneg] at hsub
/-- When `U : E →L[ℝ] F` is positive, `extPosOp μ₁ μ₂ U 0 = 0`. -/
theorem extPosOp_zero (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SigmaFinite μ₂]
    [KoetheFunctionSpace μ₁ E] [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ g : E, 0 ≤ g → 0 ≤ U g) : extPosOp μ₁ μ₂ U 0 = 0 := by
  simpa only [toERealAEEqFun_zero, map_zero] using extPosOp_toERealAEEqFun μ₁ μ₂ hU (0 : E)

/-- **Monotone sequential realization of `extPosOp`**: if `U : E →L[ℝ] F` is positive and `f`
admits at least one minorant `g₀ : E` (`toERealAEEqFun μ₁ g₀ ≤ f`), there exists an increasing
sequence `k : ℕ → E` above `g₀` with `toERealAEEqFun μ₁ (k n) ≤ f` such that `extPosOp μ₁ μ₂ U f`
agrees `μ₂`-almost everywhere with `fun x ↦ ⨆ n, (toAEEqFun (U (k n)) x : EReal)`. -/
theorem exists_monotone_seq_le_ae_eq_extPosOp (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [SigmaFinite μ₂] [KoetheFunctionSpace μ₁ E] [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ g : E, 0 ≤ g → 0 ≤ U g)
    {g₀ : E} {f : X₁ →ₘ[μ₁] EReal} (hg₀ : toERealAEEqFun μ₁ g₀ ≤ f) :
    ∃ k : ℕ → E, Monotone k ∧ (∀ n, g₀ ≤ k n) ∧ (∀ n, toERealAEEqFun μ₁ (k n) ≤ f) ∧
      ((extPosOp μ₁ μ₂ U f : X₂ →ₘ[μ₂] EReal) : X₂ → EReal) =ᵐ[μ₂]
        fun x ↦ ⨆ n, (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (k n)) x : EReal) := by
  have hU_mono : Monotone U := fun a b hab ↦
    sub_nonneg.mp (by simpa only [map_sub] using hU (b - a) (sub_nonneg.mpr hab))
  let A : Set E := {g : E | toERealAEEqFun μ₁ g ≤ f}
  have hA_sup : ∀ {a b : E}, a ∈ A → b ∈ A → a ⊔ b ∈ A := fun ha hb ↦ by
    change toERealAEEqFun μ₁ (_ ⊔ _) ≤ f; rw [toERealAEEqFun_sup]; exact sup_le ha hb
  let S : Set (X₂ →ₘ[μ₂] EReal) := (fun g : E ↦ toERealAEEqFun μ₂ (U g)) '' A
  have hSne : S.Nonempty := ⟨toERealAEEqFun μ₂ (U g₀), g₀, hg₀, rfl⟩
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨toERealAEEqFun μ₂ (U (a ⊔ b)), ⟨a ⊔ b, hA_sup ha hb, rfl⟩,
      toERealAEEqFun_le_toERealAEEqFun.mpr (hU_mono le_sup_left),
      toERealAEEqFun_le_toERealAEEqFun.mpr (hU_mono le_sup_right)⟩
  obtain ⟨u, huS, _, hsSup_u, _⟩ := exists_monotone_seq_mem_ae_eq_sSup hSne hSdir
  choose gRaw hgRawA hgRaw_eq using huS
  let k : ℕ → E := Nat.rec (g₀ ⊔ gRaw 0) fun n prev ↦ prev ⊔ gRaw (n + 1)
  have hk_mono : Monotone k := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hg₀_le_k : ∀ n, g₀ ≤ k n := fun n ↦ le_sup_left.trans (hk_mono (Nat.zero_le n))
  have hk_memA : ∀ n, k n ∈ A := fun n ↦ by
    induction n with
    | zero => exact hA_sup hg₀ (hgRawA 0)
    | succ m ih => exact hA_sup ih (hgRawA (m + 1))
  have hgRaw_le_k : ∀ n, gRaw n ≤ k n := fun n ↦ by
    cases n with | zero => exact le_sup_right | succ _ => exact le_sup_right
  have hext_eq : extPosOp μ₁ μ₂ U f = ⨆ n, toERealAEEqFun μ₂ (U (k n)) := by
    refine le_antisymm ?_ (iSup_le fun n ↦ le_extPosOp (hk_memA n))
    rw [extPosOp_def, hsSup_u]
    refine iSup_le fun n ↦ ?_
    calc u n = toERealAEEqFun μ₂ (U (gRaw n)) := (hgRaw_eq n).symm
      _ ≤ toERealAEEqFun μ₂ (U (k n)) :=
        toERealAEEqFun_le_toERealAEEqFun.mpr (hU_mono (hgRaw_le_k n))
      _ ≤ ⨆ m, toERealAEEqFun μ₂ (U (k m)) := le_iSup (fun m ↦ toERealAEEqFun μ₂ (U (k m))) n
  refine ⟨k, hk_mono, hg₀_le_k, hk_memA, ?_⟩
  rw [hext_eq]
  filter_upwards [coeFn_iSup_countable (fun n ↦ toERealAEEqFun μ₂ (U (k n))),
    ae_all_iff.mpr fun n ↦ coeFn_toERealAEEqFun μ₂ (U (k n))] with _ hx hkx
  rw [hx]; exact iSup_congr fun n ↦ hkx n

/-- Indicator truncation `KoetheFunctionSpace.indicator hA` preserves nonnegativity. -/
theorem koetheIndicator_nonneg {μ₁ : Measure X₁} [KoetheFunctionSpace μ₁ E]
    {A : Set X₁} (hA : MeasurableSet A) {g : E} (hg : 0 ≤ g) :
    0 ≤ KoetheFunctionSpace.indicator (μ := μ₁) hA g := by
  rw [← KoetheFunctionSpace.ae_nonneg_iff_nonneg (μ := μ₁)] at hg ⊢
  filter_upwards [hg, KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA g] with ω hgω hindω
  rw [hindω]; exact Set.indicator_nonneg (fun _ _ ↦ hgω) ω
/-- For `0 ≤ g`, indicator truncation `KoetheFunctionSpace.indicator hA g` lies below `g`. -/
theorem koetheIndicator_le_of_nonneg {μ₁ : Measure X₁} [KoetheFunctionSpace μ₁ E]
    {A : Set X₁} (hA : MeasurableSet A) {g : E} (hg : 0 ≤ g) :
    KoetheFunctionSpace.indicator (μ := μ₁) hA g ≤ g := by
  rw [← KoetheFunctionSpace.ae_le_iff_le (μ := μ₁)]
  filter_upwards [(KoetheFunctionSpace.ae_nonneg_iff_nonneg (μ := μ₁)).mpr hg,
    KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA g] with ω hgω hindω
  rw [hindω]; exact Set.indicator_le_self' (fun _ _ ↦ hgω) ω

/-- **KB-space truncation convergence**: in a function KB-space `E`, if `0 ≤ f`, `0 ≤ g`, and `g`
vanishes `μ₁`-almost everywhere on `{f = 0}`, then `g ⊓ ((n : ℝ) • f) → g` in norm in `E`. -/
theorem tendsto_inf_nsmul_of_ae_imp_eq_zero_of_isKBSpace (μ₁ : Measure X₁)
    [KoetheFunctionSpace μ₁ E] [IsKBSpace E] {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hdom : ∀ᵐ ω ∂μ₁, KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω = 0 →
      KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω = 0) :
    Tendsto (fun n : ℕ ↦ g ⊓ ((n : ℝ) • f)) atTop (𝓝 g) := by
  let h : ℕ → E := fun n ↦ g ⊓ ((n : ℝ) • f)
  have hh_nonneg : ∀ n, 0 ≤ h n := fun n ↦ le_inf hg (smul_nonneg (Nat.cast_nonneg n) hf)
  have hh_mono : Monotone h := fun m n hmn ↦ inf_le_inf_left g <| sub_nonneg.mp <| by
    simpa only [sub_smul] using smul_nonneg (sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hmn)) hf
  have hh_bdd : Bornology.IsBounded (Set.range h) := isBounded_iff_forall_norm_le.mpr
    ⟨‖g‖, by rintro _ ⟨n, rfl⟩; exact norm_le_norm_of_nonneg_of_le (hh_nonneg n) inf_le_left⟩
  obtain ⟨u, hu⟩ := tendsto_of_monotone_norm_bdd_of_isKBSpace hh_mono hh_bdd
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    KoetheFunctionSpace.exists_subseq_ae_tendsto_of_tendsto (μ := μ₁) hu
  have hh_ae_n : ∀ n : ℕ, (KoetheFunctionSpace.toAEEqFun (μ := μ₁) (h n) : X₁ → ℝ) =ᵐ[μ₁]
      fun ω ↦ min (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω)
        ((n : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω) := fun n ↦ by
    change (KoetheFunctionSpace.toAEEqFun (μ := μ₁) (g ⊓ ((n : ℝ) • f)) : X₁ → ℝ) =ᵐ[μ₁] _
    rw [KoetheFunctionSpace.toAEEqFun_inf, map_smul]
    filter_upwards [AEEqFun.coeFn_inf (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g)
      ((n : ℝ) • KoetheFunctionSpace.toAEEqFun (μ := μ₁) f),
      AEEqFun.coeFn_smul (n : ℝ) (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f)] with _ hinfω hsmω
    rw [hinfω, hsmω, Pi.smul_apply, smul_eq_mul]
  have hh_ae_lim : ∀ᵐ ω ∂μ₁,
      Tendsto (fun n : ℕ ↦ KoetheFunctionSpace.toAEEqFun (μ := μ₁) (h n) ω)
        atTop (𝓝 (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω)) := by
    filter_upwards [hdom, (KoetheFunctionSpace.ae_nonneg_iff_nonneg (μ := μ₁)).mpr hf,
      ae_all_iff.mpr hh_ae_n] with ω hdomω hfω hhω
    refine tendsto_const_nhds.congr' ?_
    by_cases hf0 : KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω = 0
    · have hg0 := hdomω hf0
      refine Eventually.of_forall fun n ↦ ?_
      dsimp only; rw [hhω n, hf0, hg0, mul_zero, min_self]
    · have hfpos : 0 < KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω :=
        lt_of_le_of_ne hfω (Ne.symm hf0)
      obtain ⟨N, hN⟩ := exists_nat_ge
        (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω /
          KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [hhω n, min_eq_left ((div_le_iff₀ hfpos).mp (hN.trans (Nat.cast_le.mpr hn)))]
  have hu_eq_g : u = g := KoetheFunctionSpace.ext_ae (μ := μ₁) <| by
    filter_upwards [hφ_ae, hh_ae_lim] with _ hφω hlimω
    exact tendsto_nhds_unique hφω (hlimω.comp hφ_mono.tendsto_atTop)
  rwa [hu_eq_g] at hu

/-- **KB-space zero-locus domination lemma**: let `E` be a function KB-space over `(X₁, μ₁)`, `F`
be a Köthe function space over `(X₂, μ₂)`, and `U : E →L[ℝ] F` be a positive continuous linear
operator. For `0 ≤ f` and `0 ≤ g` in `E`, if `g = 0` `μ₁`-almost everywhere on `{f = 0}`, then
`U g = 0` `μ₂`-almost everywhere on `{U f = 0}`. -/
theorem ae_eq_zero_of_apply_eq_zero_of_isKBSpace (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [KoetheFunctionSpace μ₁ E] [IsKBSpace E] [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x) {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hdom : ∀ᵐ ω ∂μ₁, KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω = 0 →
      KoetheFunctionSpace.toAEEqFun (μ := μ₁) g ω = 0) :
    ∀ᵐ ω ∂μ₂, KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω = 0 →
      KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω = 0 := by
  let h : ℕ → E := fun n ↦ g ⊓ ((n : ℝ) • f)
  have hUh_lim : Tendsto (fun n ↦ U (h n)) atTop (𝓝 (U g)) :=
    (U.continuous.tendsto g).comp
      (tendsto_inf_nsmul_of_ae_imp_eq_zero_of_isKBSpace μ₁ hf hg hdom)
  obtain ⟨ψ, _, hψ_ae⟩ :=
    KoetheFunctionSpace.exists_subseq_ae_tendsto_of_tendsto (μ := μ₂) hUh_lim
  have hUh_nonneg : ∀ n : ℕ,
      (0 : X₂ → ℝ) ≤ᵐ[μ₂] KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (h n)) := fun n ↦
    (KoetheFunctionSpace.ae_nonneg_iff_nonneg (μ := μ₂)).mpr
      (hU (h n) (le_inf hg (smul_nonneg (Nat.cast_nonneg n) hf)))
  have hUh_le : ∀ n : ℕ, ∀ᵐ ω ∂μ₂, KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (h n)) ω ≤
      (n : ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω := fun n ↦ by
    have hle_F : U (h n) ≤ (n : ℝ) • U f := by
      have hsub : 0 ≤ U (((n : ℝ) • f) - h n) := hU _ (sub_nonneg.mpr inf_le_right)
      rwa [map_sub, map_smul, sub_nonneg] at hsub
    have hae := (KoetheFunctionSpace.ae_le_iff_le (μ := μ₂)).mpr hle_F
    rw [map_smul] at hae
    filter_upwards [hae,
      AEEqFun.coeFn_smul (n : ℝ) (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f))] with _ hleω hsmω
    rwa [hsmω, Pi.smul_apply, smul_eq_mul] at hleω
  filter_upwards [hψ_ae, ae_all_iff.mpr hUh_nonneg, ae_all_iff.mpr hUh_le] with ω hlimω hnnω hleω
    hUf0
  have hseq0 : (fun k : ℕ ↦ KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (h (ψ k))) ω) =
      fun _ ↦ 0 := funext fun k ↦ le_antisymm (by simpa [hUf0] using hleω (ψ k)) (hnnω (ψ k))
  rw [hseq0] at hlimω; exact tendsto_nhds_unique hlimω tendsto_const_nhds

/-- **Indicator zero-locus vanishing in a function KB-space**: if `A` contains `{f = 0}` `μ₁`-almost
everywhere (`ω ∉ A → toAEEqFun f ω ≠ 0`), then for `0 ≤ g`, `U (indicator hA.compl g) = 0`
`μ₂`-almost everywhere on `{U f = 0}`. -/
theorem ae_apply_indicator_compl_eq_zero_of_isKBSpace (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [KoetheFunctionSpace μ₁ E] [IsKBSpace E] [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    {A : Set X₁} (hA : MeasurableSet A) {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hA_zero : ∀ᵐ ω ∂μ₁, ω ∉ A → KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω ≠ 0) :
    ∀ᵐ ω ∂μ₂, KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω = 0 →
      KoetheFunctionSpace.toAEEqFun (μ := μ₂)
        (U (KoetheFunctionSpace.indicator (μ := μ₁) hA.compl g)) ω = 0 := by
  refine ae_eq_zero_of_apply_eq_zero_of_isKBSpace μ₁ μ₂ hU hf
    (koetheIndicator_nonneg (μ₁ := μ₁) hA.compl hg) ?_
  filter_upwards [hA_zero,
    KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ₁) hA.compl g] with ω hAω hindω hf0
  rw [hindω]; by_cases hω : ω ∈ A <;> [simp [hω]; exact (hAω hω hf0).elim]

/-- **Indicator localization on `{U f = 0}`**: if `A` contains `{f = 0}` `μ₁`-almost everywhere,
then on `{U f = 0}` the image `U g` agrees `μ₂`-almost everywhere with `U (indicator hA g)`. -/
theorem ae_apply_eq_apply_indicator_of_isKBSpace (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [KoetheFunctionSpace μ₁ E] [IsKBSpace E] [KoetheFunctionSpace μ₂ F]
    {U : E →L[ℝ] F} (hU : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    {A : Set X₁} (hA : MeasurableSet A) {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hA_zero : ∀ᵐ ω ∂μ₁, ω ∉ A → KoetheFunctionSpace.toAEEqFun (μ := μ₁) f ω ≠ 0) :
    ∀ᵐ ω ∂μ₂, KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f) ω = 0 →
      KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) ω =
        KoetheFunctionSpace.toAEEqFun (μ := μ₂)
          (U (KoetheFunctionSpace.indicator (μ := μ₁) hA g)) ω := by
  have hsplit : g = KoetheFunctionSpace.indicator (μ := μ₁) hA g +
      KoetheFunctionSpace.indicator (μ := μ₁) hA.compl g := by
    simpa only [Set.union_compl_self, KoetheFunctionSpace.indicator_univ,
      ContinuousLinearMap.id_apply] using
      KoetheFunctionSpace.indicator_union_of_disjoint (μ := μ₁) hA hA.compl disjoint_compl_right g
  let g₁ : F := U (KoetheFunctionSpace.indicator (μ := μ₁) hA g)
  let g₂ : F := U (KoetheFunctionSpace.indicator (μ := μ₁) hA.compl g)
  have hUg : KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g) =
      KoetheFunctionSpace.toAEEqFun (μ := μ₂) g₁ + KoetheFunctionSpace.toAEEqFun (μ := μ₂) g₂ := by
    have hUadd : U g = g₁ + g₂ := by conv_lhs => rw [hsplit]; exact U.map_add _ _
    rw [hUadd, map_add (KoetheFunctionSpace.toAEEqFun (μ := μ₂))]
  filter_upwards [ae_apply_indicator_compl_eq_zero_of_isKBSpace μ₁ μ₂ hU hA hf hg hA_zero,
    hUg ▸ AEEqFun.coeFn_add (KoetheFunctionSpace.toAEEqFun (μ := μ₂) g₁)
      (KoetheFunctionSpace.toAEEqFun (μ := μ₂) g₂)] with _ hcompl0 haddω hUf0
  rw [haddω, Pi.add_apply, hcompl0 hUf0, add_zero]
end OperatorExtensionAndKBDomination
end Papers.arxiv_2206_12249
end
