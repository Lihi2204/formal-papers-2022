module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02045.Defs
public import PaperLib.Combinatorics.DenseGraphLimits.InducedDensity
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Pullback
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Unbiased
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Flag Algebra Framework and the `(C₄, C₅)` Threshold

This module formalizes Section 5 (prior to ) of Natalie Behague, Natasha
Morrison, and Jonathan A. Noel, *Common Pairs of Graphs* (`arXiv:2208.02045`), establishing the
elementary non-commonality threshold for `(C₄, C₅)` and the 3-vertex-rooted 5-vertex flag algebra
used to certify `(p₁, p₂)`-commonality. All results are proved under standard Lean axioms.

## Main declarations

- `twoBlockGraphon`, `not_isCommonPair_cycleGraph_four_five`: the two-block `{0, 1}` graphon on
  `[0, 1]` and non-`(p, 1 - p)`-commonality of `(C₄, C₅)` for `p > 0.518` (`th:CFourCFiveNot`).
- `sum_indHomDensity_fin_five_eq_one`, `autCard`, `indClassDensity`, `IsoClass`,
  `isoClassIndDensity`, `sum_isoClassIndDensity_eq_one`: 5-vertex induced densities, automorphism
  counts, isomorphism classes, and orbit-stabilizer partition of unity (`obs:sumToOne`,
  `eq:sumToOne`).
- `homDensity_eq_sum_injHomDensity`, `homDensity_eq_sum_isoClass_injHomDensity`: expansion of
  `t(H, W)` for `H` on at most `5` vertices via `t_inj(H, J)` (`lem:tinj`).
- `baseFlagGraph`, `flagGraph`, `indDensity3Base`, `indDensity3Flag`, `indDensity3Prod`,
  `flag_psd_nonneg`: 3-vertex types `F_i`, 4-vertex flags `F_{i,a}`, conditional densities
  `t_{ind,3}`, and PSD nonnegativity (`lem:PSD`).
- `gluedGraph`, `flagCoeff`, `integral_indDensity3Prod_eq_sum_flagCoeff`,
  `isCommonPair_of_flagCertificates`: glued 5-vertex graphs, double counting (`eq:doubleCount`),
  and the flag algebra certificate lemma (`lem:flagLem`).

## Source correspondence

- `common1.tex:829, 1108-1123` ->
  `twoBlockGraphon`, `cFourCFive_poly_pos`, `not_isCommonPair_cycleGraph_four_five`.
- `common1.tex:1127-1147` ->
  `sum_indHomDensity_fin_five_eq_one`, `autCard`, `indClassDensity`, `IsoClass`,
  `sum_isoClassIndDensity_eq_one`.
- `common1.tex:1149-1167` ->
  `injHomDensity_eq_mul_factorial_div`, `homDensity_eq_sum_injHomDensity`,
  `homDensity_eq_sum_isoClass_injHomDensity`.
- `common1.tex:163-755, 1169-1198` ->
  `baseFlagGraph`, `flagGraph`, `indDensity3Base`, `indDensity3Flag`, `indDensity3Prod`,
  `flag_psd_nonneg`.
- `common1.tex:1200-1232` ->
  `gluedGraph`, `flagCoeff`, `integral_indDensity3Prod_eq_sum_flagCoeff`,
  `isCommonPair_of_flagCertificates`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_02045

open Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open TauCeti.DenseGraphLimits

open scoped unitInterval

section CFourCFiveNot

private noncomputable def halfPartition (x : I) : Fin 2 :=
  if (x : ℝ) ≤ 1 / 2 then 0 else 1

private lemma measurable_halfPartition : Measurable halfPartition :=
  Measurable.ite (measurableSet_le continuous_subtype_val.measurable measurable_const)
    measurable_const measurable_const

private lemma halfPartition_ae_eq_cellFin :
    halfPartition =ᵐ[(volume : Measure I)] TauCeti.unitInterval.cellFin 2 := by
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hnull : (volume : Measure I) {mid} = 0 := MeasureTheory.measure_singleton mid
  have hae : ({mid} : Set I)ᶜ ∈ ae (volume : Measure I) := compl_mem_ae_iff.mpr hnull
  filter_upwards [hae] with x hx
  have hxne : (x : ℝ) ≠ 1 / 2 := fun h ↦ hx (mem_singleton_iff.mpr (Subtype.ext h))
  by_cases hle : (x : ℝ) ≤ 1 / 2
  · have hlt : (x : ℝ) < 1 / 2 := lt_of_le_of_ne hle hxne
    have hidx : TauCeti.unitInterval.cellIdx 2 x = 0 :=
      (TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by norm_num : 0 + 1 < 2) x).2
        ⟨by simpa using x.2.1, by simpa using hlt⟩
    have hc : TauCeti.unitInterval.cellFin 2 x = 0 :=
      Fin.ext (by simp [TauCeti.unitInterval.coe_cellFin, hidx])
    have hle2 : (x : ℝ) ≤ 2⁻¹ := by simpa using hle
    simp [halfPartition, hle2, hc]
  · have hle' : ((2 - 1 : ℕ) : ℝ) / 2 ≤ (x : ℝ) := by linarith [lt_of_not_ge hle]
    have hidx : TauCeti.unitInterval.cellIdx 2 x = 1 :=
      (TauCeti.unitInterval.cellIdx_eq_sub_one_iff (by norm_num : 0 < 2) x).2
        (by simpa using hle')
    have hc : TauCeti.unitInterval.cellFin 2 x = 1 :=
      Fin.ext (by simp [TauCeti.unitInterval.coe_cellFin, hidx])
    have hnot2 : ¬ (x : ℝ) ≤ 2⁻¹ := by simpa using hle
    simp [halfPartition, hnot2, hc]

private lemma measurePreserving_halfPartition :
    MeasurePreserving halfPartition volume
      (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2)) := by
  refine ⟨measurable_halfPartition, ?_⟩
  rw [Measure.map_congr halfPartition_ae_eq_cellFin]
  exact (TauCeti.unitInterval.measurePreserving_cellFin (m := 2)).map_eq

private def fin2TwoBlockMatrix (i j : Fin 2) : Set.Icc (0 : ℝ) 1 :=
  if i = j then ⟨1, by norm_num, by norm_num⟩ else ⟨0, by norm_num, by norm_num⟩

private lemma fin2TwoBlockMatrix_symm (i j : Fin 2) :
    fin2TwoBlockMatrix i j = fin2TwoBlockMatrix j i := by
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def fin2TwoBlockGraphon :
    Graphon (Fin 2) (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2)) :=
  Graphon.ofMatrix (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2))
    fin2TwoBlockMatrix fin2TwoBlockMatrix_symm

private lemma fin2TwoBlockGraphon_apply (i j : Fin 2) :
    fin2TwoBlockGraphon i j = if i = j then (1 : ℝ) else 0 := by
  rw [fin2TwoBlockGraphon, Graphon.ofMatrix_apply, fin2TwoBlockMatrix]
  split_ifs <;> rfl

/-- The two-block `{0, 1}` graphon `W₁` on `([0, 1], volume)` taking value `1` when both
coordinates lie in `[0, 1/2]` or both lie in `(1/2, 1]`, and `0` otherwise. -/
noncomputable def twoBlockGraphon : Graphon I (volume : Measure I) :=
  fin2TwoBlockGraphon.comap halfPartition measurable_halfPartition volume

@[simp]
theorem twoBlockGraphon_apply (x y : I) :
    twoBlockGraphon x y =
      if ((x : ℝ) ≤ 1 / 2 ↔ (y : ℝ) ≤ 1 / 2) then (1 : ℝ) else 0 := by
  rw [twoBlockGraphon, Graphon.comap_apply, fin2TwoBlockGraphon_apply]
  simp only [halfPartition, one_div]
  by_cases hx : (x : ℝ) ≤ 2⁻¹ <;> by_cases hy : (y : ℝ) ≤ 2⁻¹ <;> simp [hx, hy]

/-- Definitional characterization of `twoBlockGraphon`. -/
theorem twoBlockGraphon_def :
    ⇑twoBlockGraphon =
      fun x y : I ↦ if ((x : ℝ) ≤ 1 / 2 ↔ (y : ℝ) ≤ 1 / 2) then (1 : ℝ) else 0 :=
  funext₂ twoBlockGraphon_apply

private lemma fin2Uniform_pi_singleton {n : ℕ} (x : Fin n → Fin 2) :
    (Measure.pi fun _ : Fin n ↦
      (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2))).real {x} = (1 / 2 : ℝ) ^ n := by
  have hs : ({x} : Set (Fin n → Fin 2)) = Set.univ.pi fun i ↦ ({x i} : Set (Fin 2)) := by
    ext y; simp [funext_iff]
  have hsingle (j : Fin 2) :
      (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2)) {j} = (1 / 2 : ENNReal) := by
    simp [uniformOn_univ]
  rw [measureReal_def, hs, Measure.pi_pi]
  simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow]
  norm_num

/-- For the two-block graphon `twoBlockGraphon`, `t(C₄, W₁) = 1 / 8`. -/
theorem homDensity_cycleGraph_four_twoBlockGraphon :
    homDensity (SimpleGraph.cycleGraph 4) twoBlockGraphon = 1 / 8 := by
  rw [twoBlockGraphon, homDensity_comap (SimpleGraph.cycleGraph 4) fin2TwoBlockGraphon
    measurePreserving_halfPartition, homDensity_def, integral_fintype Integrable.of_finite]
  simp_rw [fin2Uniform_pi_singleton, smul_eq_mul, ← Finset.mul_sum]
  have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  have hprod : ∀ x : Fin 4 → Fin 2,
      (∏ e ∈ (SimpleGraph.cycleGraph 4).edgeFinset, edgeFactor fin2TwoBlockGraphon x e) =
        if x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 then (1 : ℝ) else 0 := by
    intro x
    have hset : (SimpleGraph.cycleGraph 4).edgeFinset =
        {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by decide
    rw [hset, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp_rw [edgeFactor_mk, fin2TwoBlockGraphon_apply]
    rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1 <;>
      rcases h2 (x 2) with h2' | h2' <;> rcases h2 (x 3) with h3 | h3 <;>
      simp [h0, h1, h2', h3]
  have heq : (Finset.univ.filter fun x : Fin 4 → Fin 2 ↦
      x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3) =
      ({(fun _ ↦ 0), (fun _ ↦ 1)} : Finset (Fin 4 → Fin 2)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, funext_iff]
    constructor
    · rintro ⟨h01, h12, h23⟩
      rcases h2 (x 0) with h0 | h0
      · left; intro i; fin_cases i <;> simp_all
      · right; intro i; fin_cases i <;> simp_all
    · rintro (h | h) <;> simp [h]
  simp_rw [hprod]
  have hsum : (∑ x : Fin 4 → Fin 2,
      if x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 then (1 : ℝ) else 0) = 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, heq,
      Finset.card_pair (by intro h; have := congrFun h 0; contradiction)]
    norm_num
  rw [hsum]
  norm_num

/-- For the complement of `twoBlockGraphon`, `t(C₅, 1 - W₁) = 0`. -/
theorem homDensity_cycleGraph_five_twoBlockGraphon_compl :
    homDensity (SimpleGraph.cycleGraph 5) twoBlockGraphon.compl = 0 := by
  rw [twoBlockGraphon, Graphon.compl_comap, homDensity_comap (SimpleGraph.cycleGraph 5)
    fin2TwoBlockGraphon.compl measurePreserving_halfPartition, homDensity_def]
  have hzero : ∀ x : Fin 5 → Fin 2,
      (∏ e ∈ (SimpleGraph.cycleGraph 5).edgeFinset, edgeFactor fin2TwoBlockGraphon.compl x e) =
        0 := by
    intro x
    by_contra hne
    have hall : ∀ i : Fin 5, (x i).val ≠ (x (i + 1)).val := fun i heq ↦ by
      have hmem : s(i, i + 1) ∈ (SimpleGraph.cycleGraph 5).edgeFinset :=
        mem_edgeFinset.mpr (TauCeti.cycleGraph_adj_add_one (by decide) i)
      have hfac : edgeFactor fin2TwoBlockGraphon.compl x s(i, i + 1) = 0 := by
        simp [edgeFactor_mk, Graphon.compl_apply, fin2TwoBlockGraphon_apply, Fin.ext heq]
      exact hne (Finset.prod_eq_zero hmem hfac)
    have h01 := hall 0; have h12 := hall 1; have h23 := hall 2
    have h34 := hall 3; have h40 := hall 4
    change (x 0).val ≠ (x 1).val at h01; change (x 1).val ≠ (x 2).val at h12
    change (x 2).val ≠ (x 3).val at h23; change (x 3).val ≠ (x 4).val at h34
    change (x 4).val ≠ (x 0).val at h40
    have hlt : ∀ k : Fin 5, (x k).val < 2 := fun k ↦ (x k).isLt
    have := hlt 0; have := hlt 1; have := hlt 2; have := hlt 3; have := hlt 4
    omega
  simp_rw [hzero, integral_zero]

/-- Elementary polynomial inequality `40 p⁴ + 32 (1 - p) p³ - 5 > 0` for `p > 0.518`. -/
theorem cFourCFive_poly_pos {p : ℝ} (hp : 0.518 < p) :
    0 < 40 * p ^ 4 + 32 * (1 - p) * p ^ 3 - 5 := by
  have hid : 40 * p ^ 4 + 32 * (1 - p) * p ^ 3 - 5 = 8 * p ^ 4 + 32 * p ^ 3 - 5 := by ring
  have hp3 : (0.518 : ℝ) ^ 3 < p ^ 3 := by gcongr
  have hp4 : (0.518 : ℝ) ^ 4 < p ^ 4 := by gcongr
  linarith

/-- For every `p > 0.518`, `(C₄, C₅)` is not `(p, 1 - p)`-common. -/
theorem not_isCommonPair_cycleGraph_four_five {p : ℝ} (hp : 0.518 < p) :
    ¬ IsCommonPair (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5) p (1 - p) := by
  intro h
  have hp0 : 0 < p := h.pos_left
  have hle := h.le_compl twoBlockGraphon
  have hc4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide
  have hc5 : (SimpleGraph.cycleGraph 5).edgeFinset.card = 5 := by decide
  rw [hc4, hc5, homDensity_cycleGraph_four_twoBlockGraphon,
    homDensity_cycleGraph_five_twoBlockGraphon_compl] at hle
  norm_num at hle
  have hden : 0 < 160 * p ^ 3 := by positivity
  have hmul : (p / 4 + (1 - p) / 5) * (160 * p ^ 3) ≤
      ((1 / 8 : ℝ) / (4 * p ^ 3)) * (160 * p ^ 3) :=
    mul_le_mul_of_nonneg_right hle hden.le
  have h1 : (p / 4 + (1 - p) / 5) * (160 * p ^ 3) =
      40 * p ^ 4 + 32 * (1 - p) * p ^ 3 := by ring
  have h2 : ((1 / 8 : ℝ) / (4 * p ^ 3)) * (160 * p ^ 3) = 5 := by
    field_simp [hp0.ne']; norm_num
  rw [h1, h2] at hmul
  linarith [cFourCFive_poly_pos hp]

end CFourCFiveNot

section InducedAndOrbitStabilizer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Sum of induced densities over all `1024` labelled graphs on `Fin 5` equals `1`. -/
theorem sum_indHomDensity_fin_five_eq_one (W : Graphon Ω μ) :
    ∑ J : SimpleGraph (Fin 5), indHomDensity J W = 1 :=
  sum_indHomDensity_eq_one W

/-- Number of automorphisms `|Aut(J)|` of a simple graph `J`. -/
noncomputable def autCard {V : Type*} (J : SimpleGraph V) : ℕ :=
  Nat.card (J ≃g J)

/-- Definitional formula for `autCard`. -/
theorem autCard_def {V : Type*} (J : SimpleGraph V) :
    autCard J = Nat.card (J ≃g J) := by rfl

/-- `autCard J` is strictly positive for any graph on a finite vertex type. -/
theorem autCard_pos {V : Type*} [Finite V] (J : SimpleGraph V) : 0 < autCard J := by
  have : Finite (J ≃g J) := Finite.of_injective (fun φ : J ≃g J ↦ φ.toEquiv)
    fun φ ψ h ↦ by ext x; exact congrArg (fun e : V ≃ V ↦ e x) h
  rw [autCard_def]; exact Nat.card_pos

/-- Graph isomorphism invariance of `autCard`. -/
theorem autCard_congr {V₁ V₂ : Type*} {J₁ : SimpleGraph V₁} {J₂ : SimpleGraph V₂}
    (φ : J₁ ≃g J₂) : autCard J₁ = autCard J₂ := by
  rw [autCard_def, autCard_def]
  refine Nat.card_congr ⟨fun ψ ↦ (φ.symm.trans ψ).trans φ,
    fun χ ↦ (φ.trans χ).trans φ.symm, fun ψ ↦ by ext; simp, fun χ ↦ by ext; simp⟩

/-- Complement isomorphism induced by a graph isomorphism. -/
def isoCompl {V₁ V₂ : Type*} {J₁ : SimpleGraph V₁} {J₂ : SimpleGraph V₂}
    (φ : J₁ ≃g J₂) : J₁ᶜ ≃g J₂ᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b; simp [SimpleGraph.compl_adj, φ.injective.eq_iff, φ.map_adj_iff]

/-- Complementation preserves the number of automorphisms. -/
theorem autCard_compl {V : Type*} (J : SimpleGraph V) : autCard Jᶜ = autCard J := by
  rw [autCard_def, autCard_def]
  refine Nat.card_congr
    { toFun := fun χ ↦
        { toEquiv := χ.toEquiv
          map_rel_iff' := fun {a b} ↦ by
            by_cases hab : a = b
            · subst hab; simp
            · have h : Jᶜ.Adj (χ a) (χ b) ↔ Jᶜ.Adj a b := χ.map_adj_iff
              simp only [SimpleGraph.compl_adj, ne_eq, χ.injective.eq_iff, hab,
                not_false_eq_true, true_and] at h
              exact not_iff_not.mp h }
      invFun := isoCompl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }

/-- Induced isomorphism-class density `d(J, W) = (120 / |Aut(J)|) * t_ind(J, W)`. -/
noncomputable def indClassDensity (J : SimpleGraph (Fin 5)) (W : Graphon Ω μ) : ℝ :=
  (120 : ℝ) / (autCard J : ℝ) * indHomDensity J W

/-- Definitional formula for `indClassDensity`. -/
theorem indClassDensity_def (J : SimpleGraph (Fin 5)) (W : Graphon Ω μ) :
    indClassDensity J W = (120 : ℝ) / (autCard J : ℝ) * indHomDensity J W := by rfl

/-- `indClassDensity J W` is nonnegative. -/
theorem indClassDensity_nonneg (J : SimpleGraph (Fin 5)) (W : Graphon Ω μ) :
    0 ≤ indClassDensity J W := by
  rw [indClassDensity_def]
  exact mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (indHomDensity_nonneg J W)

/-- `indClassDensity` depends only on the isomorphism class of `J`. -/
theorem indClassDensity_congr {J₁ J₂ : SimpleGraph (Fin 5)} (φ : J₁ ≃g J₂)
    (W : Graphon Ω μ) : indClassDensity J₁ W = indClassDensity J₂ W := by
  rw [indClassDensity_def, indClassDensity_def, autCard_congr φ, indHomDensity_eq_of_iso φ W]

/-- Complement equivariance of `indClassDensity`: `d(Jᶜ, Wᶜ) = d(J, W)` when `Wc = 1 - W`. -/
theorem indClassDensity_compl_of_eq_one_sub (J : SimpleGraph (Fin 5)) {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) : indClassDensity Jᶜ Wc = indClassDensity J W := by
  rw [indClassDensity_def, indClassDensity_def, autCard_compl,
    indHomDensity_compl_of_eq_one_sub J hWc]

/-- Complement equivariance of `indClassDensity` (swapped form): `d(J, Wᶜ) = d(Jᶜ, W)`. -/
theorem indClassDensity_of_eq_one_sub_eq_compl (J : SimpleGraph (Fin 5)) {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) : indClassDensity J Wc = indClassDensity Jᶜ W := by
  rw [indClassDensity_def, indClassDensity_def, autCard_compl,
    indHomDensity_of_eq_one_sub_eq_compl J hWc]

/-- Graph isomorphism relation as a `Setoid` on `SimpleGraph (Fin n)`. -/
@[expose] def graphIsoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv :=
    { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

/-- Isomorphism classes of labelled simple graphs on `Fin n`. -/
@[expose] def IsoClass (n : ℕ) : Type :=
  Quotient (graphIsoSetoid n)

noncomputable instance instFintypeIsoClass (n : ℕ) : Fintype (IsoClass n) := by
  classical
  exact Quotient.fintype (graphIsoSetoid n)

/-- Graph complementation as an involution on `IsoClass n`. -/
def IsoClass.compl {n : ℕ} : IsoClass n ≃ IsoClass n where
  toFun := Quotient.lift (fun J ↦ Quotient.mk (graphIsoSetoid n) Jᶜ) fun _ _ ⟨φ⟩ ↦
    Quotient.sound ⟨isoCompl φ⟩
  invFun := Quotient.lift (fun J ↦ Quotient.mk (graphIsoSetoid n) Jᶜ) fun _ _ ⟨φ⟩ ↦
    Quotient.sound ⟨isoCompl φ⟩
  left_inv c := by
    induction c using Quotient.inductionOn with | _ J =>
      change Quotient.mk (graphIsoSetoid n) Jᶜᶜ = Quotient.mk (graphIsoSetoid n) J
      rw [compl_compl]
  right_inv c := by
    induction c using Quotient.inductionOn with | _ J =>
      change Quotient.mk (graphIsoSetoid n) Jᶜᶜ = Quotient.mk (graphIsoSetoid n) J
      rw [compl_compl]

@[simp]
theorem IsoClass.compl_mk {n : ℕ} (J : SimpleGraph (Fin n)) :
    IsoClass.compl (Quotient.mk (graphIsoSetoid n) J) =
      Quotient.mk (graphIsoSetoid n) Jᶜ := by rfl

@[simp]
theorem IsoClass.compl_compl {n : ℕ} (c : IsoClass n) : c.compl.compl = c :=
  IsoClass.compl.left_inv c

private lemma card_isoClass_fiber_mul_autCard {n : ℕ} (J : SimpleGraph (Fin n)) :
    Nat.card {H : SimpleGraph (Fin n) | Nonempty (J ≃g H)} * autCard J = n.factorial := by
  classical
  let _ : MulAction (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) :=
    { smul := fun g G ↦ G.comap (g⁻¹ : Equiv.Perm (Fin n))
      one_smul := fun G ↦ by
        ext u v
        change (G.comap ((1 : Equiv.Perm (Fin n))⁻¹ : Equiv.Perm (Fin n))).Adj u v ↔
          G.Adj u v
        simp
      mul_smul := fun g k G ↦ by
        ext u v
        change (G.comap ((g * k)⁻¹ : Equiv.Perm (Fin n))).Adj u v ↔
          ((G.comap (k⁻¹ : Equiv.Perm (Fin n))).comap (g⁻¹ : Equiv.Perm (Fin n))).Adj u v
        simp [mul_inv_rev, SimpleGraph.comap_adj] }
  have horb : MulAction.orbit (Equiv.Perm (Fin n)) J =
      {H : SimpleGraph (Fin n) | Nonempty (J ≃g H)} := by
    ext H
    simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨{ toEquiv := g, map_rel_iff' := fun {u v} ↦ ?_ }⟩
      change (J.comap (g⁻¹ : Equiv.Perm (Fin n))).Adj (g u) (g v) ↔ J.Adj u v; simp
    · rintro ⟨φ⟩
      refine ⟨φ.toEquiv, ?_⟩
      ext u v
      change (J.comap (φ.toEquiv⁻¹ : Equiv.Perm (Fin n))).Adj u v ↔ H.Adj u v
      rw [SimpleGraph.comap_adj]; exact φ.symm.map_adj_iff
  have hstab : (J ≃g J) ≃ ↥(MulAction.stabilizer (Equiv.Perm (Fin n)) J) :=
    { toFun := fun ψ ↦ ⟨ψ.toEquiv, by
        ext u v
        change (J.comap (ψ.toEquiv⁻¹ : Equiv.Perm (Fin n))).Adj u v ↔ J.Adj u v
        rw [SimpleGraph.comap_adj]; exact ψ.symm.map_adj_iff⟩
      invFun := fun ⟨g, hg⟩ ↦
        { toEquiv := g
          map_rel_iff' := fun {u v} ↦ by
            have heq := congrArg (fun G : SimpleGraph (Fin n) ↦ G.Adj (g u) (g v)) hg
            change (J.comap (g⁻¹ : Equiv.Perm (Fin n))).Adj (g u) (g v) = J.Adj (g u) (g v)
              at heq
            simpa [SimpleGraph.comap_adj] using (iff_of_eq heq).symm }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext; rfl }
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm (Fin n)) J
  rw [Fintype.card_perm, Fintype.card_fin] at hmul
  rw [autCard_def, Nat.card_congr hstab, ← horb]
  simpa [Nat.card_eq_fintype_card] using hmul

/-- Orbit-stabilizer counting identity for 5-vertex graphs: number of labelled graphs on
`Fin 5` isomorphic to `J` times `|Aut(J)|` equals `120`. -/
theorem card_iso_fin_five_mul_autCard (J : SimpleGraph (Fin 5)) :
    Nat.card {H : SimpleGraph (Fin 5) | Nonempty (J ≃g H)} * autCard J = 120 :=
  (card_isoClass_fiber_mul_autCard J).trans (by decide)

/-- Induced density `d(c, W)` on isomorphism classes `c : IsoClass 5`. -/
noncomputable def isoClassIndDensity (c : IsoClass 5) (W : Graphon Ω μ) : ℝ :=
  Quotient.lift (s := graphIsoSetoid 5) (fun J ↦ indClassDensity J W)
    (fun _ _ ⟨φ⟩ ↦ indClassDensity_congr φ W) c

@[simp]
theorem isoClassIndDensity_mk (J : SimpleGraph (Fin 5)) (W : Graphon Ω μ) :
    isoClassIndDensity (Quotient.mk (graphIsoSetoid 5) J) W = indClassDensity J W := by rfl

/-- `isoClassIndDensity c W` is nonnegative. -/
theorem isoClassIndDensity_nonneg (c : IsoClass 5) (W : Graphon Ω μ) :
    0 ≤ isoClassIndDensity c W := by
  induction c using Quotient.inductionOn with | _ J =>
    rw [isoClassIndDensity_mk]; exact indClassDensity_nonneg J W

/-- Complement equivariance on `IsoClass 5`: `d(c, Wᶜ) = d(cᶜ, W)`. -/
theorem isoClassIndDensity_compl (c : IsoClass 5) {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) :
    isoClassIndDensity c Wc = isoClassIndDensity c.compl W := by
  induction c using Quotient.inductionOn with | _ J =>
    rw [IsoClass.compl_mk, isoClassIndDensity_mk, isoClassIndDensity_mk]
    exact indClassDensity_of_eq_one_sub_eq_compl J hWc

/-- Grouping a sum over `SimpleGraph (Fin 5)` of an isomorphism-invariant function `f` weighted
by `indHomDensity` into a sum over `IsoClass 5` weighted by `isoClassIndDensity`. -/
theorem sum_simpleGraph_eq_sum_isoClass (W : Graphon Ω μ)
    (f : SimpleGraph (Fin 5) → ℝ)
    (hf : ∀ {J₁ J₂ : SimpleGraph (Fin 5)}, Nonempty (J₁ ≃g J₂) → f J₁ = f J₂) :
    (∑ J : SimpleGraph (Fin 5), f J * indHomDensity J W) =
      ∑ c : IsoClass 5,
        Quotient.lift (s := graphIsoSetoid 5) f (fun _ _ h ↦ hf h) c *
          isoClassIndDensity c W := by
  classical
  let q : SimpleGraph (Fin 5) → IsoClass 5 := Quotient.mk (graphIsoSetoid 5)
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (SimpleGraph (Fin 5))) q
    (fun J ↦ f J * indHomDensity J W)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  induction c using Quotient.inductionOn with | _ J =>
    have hfilt : (Finset.univ.filter fun H : SimpleGraph (Fin 5) ↦ q H = q J) =
        Finset.univ.filter fun H : SimpleGraph (Fin 5) ↦ Nonempty (J ≃g H) := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (Quotient.mk (graphIsoSetoid 5) H : Quotient (graphIsoSetoid 5)) =
          Quotient.mk (graphIsoSetoid 5) J ↔ Nonempty (J ≃g H)
      rw [Quotient.eq]
      exact ⟨fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩⟩
    have hconst : ∀ H ∈ Finset.univ.filter (fun H : SimpleGraph (Fin 5) ↦ q H = q J),
        f H * indHomDensity H W = f J * indHomDensity J W := by
      intro H hH; rw [hfilt] at hH
      rcases (Finset.mem_filter.mp hH).2 with ⟨φ⟩
      rw [hf ⟨φ.symm⟩, indHomDensity_eq_of_iso φ W]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfilt]
    have hcard : ((Finset.univ.filter fun H : SimpleGraph (Fin 5) ↦ Nonempty (J ≃g H)).card : ℝ) *
        (autCard J : ℝ) = 120 := by
      have hnat := card_iso_fin_five_mul_autCard J
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
      exact_mod_cast hnat
    have haut : (autCard J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (autCard_pos J).ne'
    have hdiv : ((Finset.univ.filter fun H : SimpleGraph (Fin 5) ↦
        Nonempty (J ≃g H)).card : ℝ) = (120 : ℝ) / (autCard J : ℝ) :=
      eq_div_of_mul_eq haut hcard
    change _ = f J * indClassDensity J W
    rw [hdiv, indClassDensity_def]; ring

/-- Partition of unity over isomorphism classes of 5-vertex graphs (`eq:sumToOne`):
`∑ c : IsoClass 5, d(c, W) = 1`. -/
theorem sum_isoClassIndDensity_eq_one (W : Graphon Ω μ) :
    ∑ c : IsoClass 5, isoClassIndDensity c W = 1 := by
  have h := sum_simpleGraph_eq_sum_isoClass W (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
  have hq (c : IsoClass 5) :
      Quotient.lift (s := graphIsoSetoid 5) (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ rfl) c = 1 := by
    induction c using Quotient.inductionOn; rfl
  simp_rw [hq, one_mul] at h
  rw [← h, sum_indHomDensity_fin_five_eq_one]

end InducedAndOrbitStabilizer

section InjectiveHomDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Formula `t_inj(H, J) = hom_inj(H, J) * (v(J) - v(H))! / v(J)!` when `v(H) ≤ v(J)`. -/
theorem injHomDensity_eq_mul_factorial_div {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (J : SimpleGraph W) (hVW : Fintype.card V ≤ Fintype.card W) :
    injHomDensity H J =
      (Nat.card {φ : H →g J // Function.Injective φ} : ℝ) *
        ((Fintype.card W - Fintype.card V).factorial : ℝ) /
          ((Fintype.card W).factorial : ℝ) := by
  rw [injHomDensity_def]
  have hfac := Nat.factorial_mul_descFactorial hVW
  have hpos1 : (0 : ℝ) < ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hVW
  have hpos2 : (0 : ℝ) < ((Fintype.card W).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card W)
  have hfacR : ((Fintype.card W - Fintype.card V).factorial : ℝ) *
      ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) =
      ((Fintype.card W).factorial : ℝ) := by exact_mod_cast hfac
  field_simp [hpos1.ne', hpos2.ne']
  rw [mul_assoc, mul_comm _ (((Fintype.card W - Fintype.card V).factorial : ℝ)), hfacR]

/-- `injHomDensity` is invariant under isomorphism of the target graph `J`. -/
theorem injHomDensity_congr_right {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (H : SimpleGraph V) {J₁ : SimpleGraph W₁} {J₂ : SimpleGraph W₂} (ψ : J₁ ≃g J₂) :
    injHomDensity H J₁ = injHomDensity H J₂ := by
  rw [injHomDensity_def, injHomDensity_def, Fintype.card_congr ψ.toEquiv]
  congr 1
  refine congrArg Nat.cast (Nat.card_congr ?_)
  exact
    { toFun := fun ⟨φ, hφ⟩ ↦ ⟨ψ.toHom.comp φ, ψ.injective.comp hφ⟩
      invFun := fun ⟨φ, hφ⟩ ↦ ⟨ψ.symm.toHom.comp φ, ψ.symm.injective.comp hφ⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; simp
      right_inv := fun ⟨_, _⟩ ↦ by ext; simp }

/-- `injHomDensity` on `IsoClass 5`. -/
noncomputable def isoClassInjHomDensity {V : Type*} [Fintype V] (H : SimpleGraph V)
    (c : IsoClass 5) : ℝ :=
  Quotient.lift (s := graphIsoSetoid 5) (fun J ↦ injHomDensity H J)
    (fun _ _ ⟨ψ⟩ ↦ injHomDensity_congr_right H ψ) c

@[simp]
theorem isoClassInjHomDensity_mk {V : Type*} [Fintype V] (H : SimpleGraph V)
    (J : SimpleGraph (Fin 5)) :
    isoClassInjHomDensity H (Quotient.mk (graphIsoSetoid 5) J) = injHomDensity H J := by rfl

/-- `homDensity` expansion over all labelled 5-vertex graphs (`lem:tinj`, labelled form). -/
theorem homDensity_eq_sum_injHomDensity {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hV : Fintype.card V ≤ 5) (W : Graphon Ω μ) :
    homDensity H W = ∑ J : SimpleGraph (Fin 5), injHomDensity H J * indHomDensity J W := by
  classical
  rw [← integral_injHomDensity_sampleGraph W H hV, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, sampleGraph_singleton_eq_indHomDensity,
    ENNReal.toReal_ofReal (indHomDensity_nonneg J W), mul_comm]

/-- `homDensity` expansion over 5-vertex isomorphism classes (`lem:tinj`). -/
theorem homDensity_eq_sum_isoClass_injHomDensity {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hV : Fintype.card V ≤ 5) (W : Graphon Ω μ) :
    homDensity H W =
      ∑ c : IsoClass 5, isoClassInjHomDensity H c * isoClassIndDensity c W := by
  rw [homDensity_eq_sum_injHomDensity H hV W]
  exact sum_simpleGraph_eq_sum_isoClass W (fun J ↦ injHomDensity H J)
    (fun ⟨ψ⟩ ↦ injHomDensity_congr_right H ψ)

end InjectiveHomDensity

section FlagsAndPSD

/-- Computable Boolean adjacency predicate for the 3-vertex type `F_i` (`i : Fin 4`):
`i = 0`: `0` edges; `i = 1`: `{0-1}`; `i = 2`: `{0-1, 0-2}`; `i = 3`: `K₃`. -/
def baseFlagAdj (i : Fin 4) (u v : Fin 3) : Bool :=
  if u = v then false
  else match i with
  | 0 => false
  | 1 => (u = 0 && v = 1) || (u = 1 && v = 0)
  | 2 => u = 0 || v = 0
  | 3 => true

private lemma baseFlagAdj_symm (i : Fin 4) (u v : Fin 3) :
    baseFlagAdj i u v = baseFlagAdj i v u := by
  fin_cases i <;> fin_cases u <;> fin_cases v <;> rfl

private lemma baseFlagAdj_irrefl (i : Fin 4) (u : Fin 3) : baseFlagAdj i u u = false := by
  simp [baseFlagAdj]

/-- The 3-vertex base graph `F_i` (`i : Fin 4`, corresponding to `F_{i+1}` in the paper). -/
def baseFlagGraph (i : Fin 4) : SimpleGraph (Fin 3) where
  Adj u v := baseFlagAdj i u v = true
  symm := ⟨fun u v h ↦ by simpa [baseFlagAdj_symm i u v] using h⟩
  loopless := ⟨fun u h ↦ by simp [baseFlagAdj_irrefl] at h⟩

@[simp]
theorem baseFlagGraph_adj (i : Fin 4) (u v : Fin 3) :
    (baseFlagGraph i).Adj u v ↔ baseFlagAdj i u v = true := Iff.rfl

instance instDecidableRelBaseFlagGraphAdj (i : Fin 4) :
    DecidableRel (baseFlagGraph i).Adj := fun u v ↦
  inferInstanceAs (Decidable (baseFlagAdj i u v = true))

/-- Computable adjacency of the unrooted vertex `3` to root `u : Fin 3` in flag `F_{i,a}`. -/
def flagLeafAdj (a : Fin 8) (u : Fin 3) : Bool :=
  match a, u with
  | 1, 0 | 2, 1 | 3, 2 => true
  | 4, 0 | 4, 1 => true
  | 5, 0 | 5, 2 => true
  | 6, 1 | 6, 2 => true
  | 7, _ => true
  | _, _ => false

/-- Computable Boolean adjacency predicate for the 4-vertex flag `F_{i,a}`. -/
def flagAdj (i : Fin 4) (a : Fin 8) (u v : Fin 4) : Bool :=
  if hu : u.val < 3 then
    if hv : v.val < 3 then baseFlagAdj i ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else flagLeafAdj a ⟨u.val, hu⟩
  else
    if hv : v.val < 3 then flagLeafAdj a ⟨v.val, hv⟩ else false

private lemma flagAdj_symm (i : Fin 4) (a : Fin 8) (u v : Fin 4) :
    flagAdj i a u v = flagAdj i a v u := by
  dsimp only [flagAdj]
  by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3 <;> simp [hu, hv, baseFlagAdj_symm]

private lemma flagAdj_irrefl (i : Fin 4) (a : Fin 8) (u : Fin 4) : flagAdj i a u u = false := by
  dsimp only [flagAdj]
  by_cases hu : u.val < 3 <;> simp [hu, baseFlagAdj_irrefl]

/-- The 4-vertex rooted flag `F_{i,a}` with square roots `0, 1, 2` and round vertex `3`. -/
def flagGraph (i : Fin 4) (a : Fin 8) : SimpleGraph (Fin 4) where
  Adj u v := flagAdj i a u v = true
  symm := ⟨fun u v h ↦ by simpa [flagAdj_symm i a u v] using h⟩
  loopless := ⟨fun u h ↦ by simp [flagAdj_irrefl] at h⟩

@[simp]
theorem flagGraph_adj (i : Fin 4) (a : Fin 8) (u v : Fin 4) :
    (flagGraph i a).Adj u v ↔ flagAdj i a u v = true := Iff.rfl

instance instDecidableRelFlagGraphAdj (i : Fin 4) (a : Fin 8) :
    DecidableRel (flagGraph i a).Adj := fun u v ↦
  inferInstanceAs (Decidable (flagAdj i a u v = true))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def snocFn {n : ℕ} (x : Fin n → Ω) (y : Ω) : Fin (n + 1) → Ω :=
  Fin.snoc (α := fun _ ↦ Ω) x y

omit [MeasurableSpace Ω] in
@[simp]
private lemma snocFn_castSucc {n : ℕ} (x : Fin n → Ω) (y : Ω) (u : Fin n) :
    snocFn x y u.castSucc = x u :=
  Fin.snoc_castSucc (α := fun _ ↦ Ω) y x u

omit [MeasurableSpace Ω] in
@[simp]
private lemma snocFn_last {n : ℕ} (x : Fin n → Ω) (y : Ω) :
    snocFn x y (Fin.last n) = y :=
  Fin.snoc_last (α := fun _ ↦ Ω) y x

private lemma measurable_snocFn {n : ℕ} :
    Measurable (fun p : Ω × (Fin n → Ω) ↦ snocFn p.2 p.1) := by
  refine Measurable.of_eval fun k ↦ ?_
  induction k using Fin.lastCases with
  | last => simp only [snocFn_last]; exact measurable_fst
  | cast u => simp only [snocFn_castSucc]; exact (measurable_pi_apply u).comp measurable_snd

private lemma measurable_snocFn_swap {n : ℕ} :
    Measurable (fun p : (Fin n → Ω) × Ω ↦ snocFn p.1 p.2) :=
  measurable_snocFn.comp measurable_swap

private lemma integrable_of_measurable_unit {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hm : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (h1 : ∀ z, f z ≤ 1) : Integrable f ν :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact h1 z)

private lemma integral_sum_univ {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) ν) :
    (∑ i : ι, ∫ x : α, f i x ∂ν) = ∫ x : α, ∑ i : ι, f i x ∂ν := by
  classical
  have h : ∀ s : Finset ι,
      (∑ i ∈ s, ∫ x : α, f i x ∂ν) = ∫ x : α, ∑ i ∈ s, f i x ∂ν := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hs : Integrable (fun x : α ↦ ∑ i ∈ s, f i x) ν := by
        clear ih ha
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b s hb ihs => simp only [Finset.sum_insert hb]; exact (hf b).add ihs
      simp only [Finset.sum_insert ha, ih]
      exact (integral_add (hf a) hs).symm
  exact h Finset.univ

/-- The base conditional induced density `t_{ind,3}(F_i, W)(x₀, x₁, x₂)`. -/
noncomputable def indDensity3Base (i : Fin 4) (W : Graphon Ω μ) (x : Fin 3 → Ω) : ℝ :=
  indHomIntegrand (baseFlagGraph i) W x

/-- Definitional formula for `indDensity3Base`. -/
theorem indDensity3Base_def (i : Fin 4) (W : Graphon Ω μ) (x : Fin 3 → Ω) :
    indDensity3Base i W x = indHomIntegrand (baseFlagGraph i) W x := by rfl

/-- `indDensity3Base i W` is measurable. -/
theorem measurable_indDensity3Base (i : Fin 4) (W : Graphon Ω μ) :
    Measurable (indDensity3Base i W) :=
  measurable_indHomIntegrand (baseFlagGraph i) W

/-- `indDensity3Base i W x` is nonnegative. -/
theorem indDensity3Base_nonneg (i : Fin 4) (W : Graphon Ω μ) (x : Fin 3 → Ω) :
    0 ≤ indDensity3Base i W x :=
  indHomIntegrand_nonneg (baseFlagGraph i) W x

/-- `indDensity3Base i W x ≤ 1`. -/
theorem indDensity3Base_le_one (i : Fin 4) (W : Graphon Ω μ) (x : Fin 3 → Ω) :
    indDensity3Base i W x ≤ 1 :=
  indHomIntegrand_le_one (baseFlagGraph i) W x

private noncomputable def leafFactor (a : Fin 8) (W : Graphon Ω μ) (x : Fin 3 → Ω) (y : Ω) :
    ℝ :=
  ∏ u : Fin 3, if flagLeafAdj a u then W (x u) y else 1 - W (x u) y

private lemma leafFactor_eq (a : Fin 8) (W : Graphon Ω μ) (x : Fin 3 → Ω) (y : Ω) :
    leafFactor a W x y =
      ∏ u : Fin 3, if flagLeafAdj a u then W (x u) y else 1 - W (x u) y := rfl

private lemma measurable_leafFactor (a : Fin 8) (W : Graphon Ω μ) :
    Measurable (fun p : (Fin 3 → Ω) × Ω ↦ leafFactor a W p.1 p.2) := by
  refine Finset.measurable_prod Finset.univ fun u _ ↦ ?_
  have hw1 : Measurable (fun p : (Fin 3 → Ω) × Ω ↦ (p.1 u, p.2)) :=
    ((measurable_pi_apply u).comp measurable_fst).prodMk measurable_snd
  have hw : Measurable (fun p : (Fin 3 → Ω) × Ω ↦ W (p.1 u) p.2) := W.measurable.comp hw1
  by_cases h : flagLeafAdj a u = true
  · simp only [h, ↓reduceIte]; exact hw
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact measurable_const.sub hw

private lemma leafFactor_nonneg (a : Fin 8) (W : Graphon Ω μ) (x : Fin 3 → Ω) (y : Ω) :
    0 ≤ leafFactor a W x y :=
  Finset.prod_nonneg fun u _ ↦ by
    split_ifs <;> linarith [W.nonneg (x u) y, W.le_one (x u) y]

private lemma leafFactor_le_one (a : Fin 8) (W : Graphon Ω μ) (x : Fin 3 → Ω) (y : Ω) :
    leafFactor a W x y ≤ 1 :=
  Finset.prod_le_one₀ (fun u _ ↦ by split_ifs <;> linarith [W.nonneg (x u) y, W.le_one (x u) y])
    (fun u _ ↦ by split_ifs <;> linarith [W.nonneg (x u) y, W.le_one (x u) y])

private lemma prod_edgeFinset_top_fin_three (f : Sym2 (Fin 3) → ℝ) :
    (∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, f e) =
      f s(0, 1) * f s(0, 2) * f s(1, 2) := by
  have hs : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
  rw [hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma prod_edgeFinset_top_fin_four (f : Sym2 (Fin 4) → ℝ) :
    (∏ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset, f e) =
      (f s(0, 1) * f s(0, 2) * f s(1, 2)) * (f s(0, 3) * f s(1, 3) * f s(2, 3)) := by
  have hs : (⊤ : SimpleGraph (Fin 4)).edgeFinset =
      {s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(2, 3)} := by decide
  rw [hs]; repeat first | rw [Finset.prod_insert (by decide)] | rw [Finset.prod_singleton]
  ring

private lemma indHomIntegrand_flagGraph_snoc (i : Fin 4) (a : Fin 8) (W : Graphon Ω μ)
    (x : Fin 3 → Ω) (y : Ω) :
    indHomIntegrand (flagGraph i a) W (snocFn x y) =
      indDensity3Base i W x * leafFactor a W x y := by
  rw [indDensity3Base_def, indHomIntegrand_eq_prod_edgeFinset_top,
    indHomIntegrand_eq_prod_edgeFinset_top, prod_edgeFinset_top_fin_three,
    prod_edgeFinset_top_fin_four]
  congr 1
  · have hcast (u v : Fin 3) :
        (if s(u.castSucc, v.castSucc) ∈ (flagGraph i a).edgeFinset then
            edgeFactor W (snocFn x y) s(u.castSucc, v.castSucc)
          else 1 - edgeFactor W (snocFn x y) s(u.castSucc, v.castSucc)) =
        (if s(u, v) ∈ (baseFlagGraph i).edgeFinset then edgeFactor W x s(u, v)
          else 1 - edgeFactor W x s(u, v)) := by
      simp only [mem_edgeFinset, mem_edgeSet, edgeFactor_mk, snocFn_castSucc,
        flagGraph_adj, baseFlagGraph_adj, flagAdj, u.isLt, v.isLt, ↓reduceDIte, Fin.val_castSucc,
        Fin.eta]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hcast 0 1) (hcast 0 2)) (hcast 1 2)
  · rw [leafFactor_eq, Fin.prod_univ_three]
    have hleaf (u : Fin 3) :
        (if s(u.castSucc, (3 : Fin 4)) ∈ (flagGraph i a).edgeFinset then
            edgeFactor W (snocFn x y) s(u.castSucc, (3 : Fin 4))
          else 1 - edgeFactor W (snocFn x y) s(u.castSucc, (3 : Fin 4))) =
        (if flagLeafAdj a u then W (x u) y else 1 - W (x u) y) := by
      simp only [mem_edgeFinset, mem_edgeSet, edgeFactor_mk, snocFn_castSucc,
        show (3 : Fin 4) = Fin.last 3 from rfl, snocFn_last, flagGraph_adj, flagAdj,
        u.isLt, ↓reduceDIte, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, Fin.eta]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hleaf 0) (hleaf 1)) (hleaf 2)

/-- The conditional flag density `t_{ind,3}(F_{i,a}, W)(x₀, x₁, x₂)`. -/
noncomputable def indDensity3Flag (i : Fin 4) (a : Fin 8) (W : Graphon Ω μ)
    (x : Fin 3 → Ω) : ℝ :=
  ∫ y : Ω, indHomIntegrand (flagGraph i a) W (snocFn x y) ∂μ

/-- Definitional formula for `indDensity3Flag`. -/
theorem indDensity3Flag_def (i : Fin 4) (a : Fin 8) (W : Graphon Ω μ) (x : Fin 3 → Ω) :
    indDensity3Flag i a W x =
      ∫ y : Ω, indHomIntegrand (flagGraph i a) W (Fin.snoc (α := fun _ ↦ Ω) x y) ∂μ := by
  rfl

private lemma indDensity3Flag_eq_base_mul_leaf (i : Fin 4) (a : Fin 8) (W : Graphon Ω μ)
    (x : Fin 3 → Ω) :
    indDensity3Flag i a W x = indDensity3Base i W x * ∫ y : Ω, leafFactor a W x y ∂μ := by
  rw [indDensity3Flag]; simp_rw [indHomIntegrand_flagGraph_snoc, integral_const_mul]

private lemma measurable_integral_leafFactor (a : Fin 8) (W : Graphon Ω μ) :
    Measurable fun x : Fin 3 → Ω ↦ ∫ y : Ω, leafFactor a W x y ∂μ :=
  (measurable_leafFactor a W).stronglyMeasurable.integral_prod_right'.measurable

/-- `indDensity3Flag i a W` is measurable. -/
theorem measurable_indDensity3Flag (i : Fin 4) (a : Fin 8) (W : Graphon Ω μ) :
    Measurable (indDensity3Flag i a W) := by
  simp_rw [funext (indDensity3Flag_eq_base_mul_leaf i a W)]
  exact (measurable_indDensity3Base i W).mul (measurable_integral_leafFactor a W)

private lemma integral_finSnoc {n : ℕ} (f : (Fin (n + 1) → Ω) → ℝ) :
    (∫ z : Fin (n + 1) → Ω, f z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) =
      ∫ p : Ω × (Fin n → Ω), f (snocFn p.2 p.1)
        ∂(μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) (Fin.last n)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
    convert measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)
  rw [← hmp.symm.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have hs := congrFun
    (MeasurableEquiv.piFinSuccAbove_symm_apply (fun _ : Fin (n + 1) ↦ Ω) (Fin.last n)) p
  change f (e.symm p) = f (snocFn p.2 p.1)
  rw [hs, Fin.insertNthEquiv_last, Fin.snocEquiv_apply]; rfl

/-- Integrating `indDensity3Flag i a W` over `[0, 1]³` recovers `t_{ind}(F_{i,a}, W)`. -/
theorem integral_indDensity3Flag_eq_indHomDensity (i : Fin 4) (a : Fin 8)
    (W : Graphon Ω μ) :
    (∫ x : Fin 3 → Ω, indDensity3Flag i a W x ∂(Measure.pi fun _ : Fin 3 ↦ μ)) =
      indHomDensity (flagGraph i a) W := by
  rw [indHomDensity_def]
  conv_rhs => rw [integral_finSnoc]
  have hint : Integrable (fun p : Ω × (Fin 3 → Ω) ↦
      indHomIntegrand (flagGraph i a) W (snocFn p.2 p.1))
      (μ.prod (Measure.pi fun _ : Fin 3 ↦ μ)) :=
    integrable_of_measurable_unit ((measurable_indHomIntegrand (flagGraph i a) W).comp
      measurable_snocFn) (fun _ ↦ indHomIntegrand_nonneg _ _ _)
      fun _ ↦ indHomIntegrand_le_one _ _ _
  rw [integral_prod_symm _ hint]; rfl

/-- Product of two rooted flag densities `t_{ind,3}(F_{i,a} · F_{i,b}, W)(x₀, x₁, x₂)`. -/
noncomputable def indDensity3Prod (i : Fin 4) (a b : Fin 8) (W : Graphon Ω μ)
    (x : Fin 3 → Ω) : ℝ :=
  if indDensity3Base i W x ≠ 0 then
    indDensity3Flag i a W x * indDensity3Flag i b W x / indDensity3Base i W x
  else 0

/-- Definitional formula for `indDensity3Prod`. -/
theorem indDensity3Prod_def (i : Fin 4) (a b : Fin 8) (W : Graphon Ω μ) (x : Fin 3 → Ω) :
    indDensity3Prod i a b W x =
      if indDensity3Base i W x ≠ 0 then
        indDensity3Flag i a W x * indDensity3Flag i b W x / indDensity3Base i W x
      else 0 := by rfl

private lemma indDensity3Prod_eq_base_mul_leaves (i : Fin 4) (a b : Fin 8) (W : Graphon Ω μ)
    (x : Fin 3 → Ω) :
    indDensity3Prod i a b W x =
      indDensity3Base i W x * (∫ y₃ : Ω, leafFactor a W x y₃ ∂μ) *
        (∫ y₄ : Ω, leafFactor b W x y₄ ∂μ) := by
  rw [indDensity3Prod_def, indDensity3Flag_eq_base_mul_leaf, indDensity3Flag_eq_base_mul_leaf]
  by_cases hb : indDensity3Base i W x = 0
  · simp [hb]
  · simp only [hb, ne_eq, not_false_eq_true, ↓reduceIte]; field_simp [hb]

/-- `indDensity3Prod i a b W` is measurable. -/
theorem measurable_indDensity3Prod (i : Fin 4) (a b : Fin 8) (W : Graphon Ω μ) :
    Measurable (indDensity3Prod i a b W) := by
  simp_rw [funext (indDensity3Prod_eq_base_mul_leaves i a b W)]
  exact ((measurable_indDensity3Base i W).mul (measurable_integral_leafFactor a W)).mul
    (measurable_integral_leafFactor b W)

/-- `indDensity3Prod i a b W x` is nonnegative. -/
theorem indDensity3Prod_nonneg (i : Fin 4) (a b : Fin 8) (W : Graphon Ω μ) (x : Fin 3 → Ω) :
    0 ≤ indDensity3Prod i a b W x := by
  rw [indDensity3Prod_eq_base_mul_leaves]
  exact mul_nonneg (mul_nonneg (indDensity3Base_nonneg i W x)
    (integral_nonneg fun y ↦ leafFactor_nonneg a W x y))
    (integral_nonneg fun y ↦ leafFactor_nonneg b W x y)

/-- `indDensity3Prod i a b W x ≤ 1`. -/
theorem indDensity3Prod_le_one (i : Fin 4) (a b : Fin 8) (W : Graphon Ω μ) (x : Fin 3 → Ω) :
    indDensity3Prod i a b W x ≤ 1 := by
  rw [indDensity3Prod_eq_base_mul_leaves]
  have hle (c : Fin 8) : (∫ y : Ω, leafFactor c W x y ∂μ) ≤ 1 := by
    simpa using MeasureTheory.integral_mono_of_nonneg (μ := μ)
      (ae_of_all _ fun y ↦ leafFactor_nonneg c W x y)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun y ↦ leafFactor_le_one c W x y)
  have h1 : indDensity3Base i W x * (∫ y : Ω, leafFactor a W x y ∂μ) ≤ 1 :=
    (mul_le_of_le_one_right (indDensity3Base_nonneg i W x) (hle a)).trans
      (indDensity3Base_le_one i W x)
  exact (mul_le_of_le_one_right (mul_nonneg (indDensity3Base_nonneg i W x)
    (integral_nonneg fun y ↦ leafFactor_nonneg a W x y)) (hle b)).trans h1

/-- `indDensity3Prod i a b W` is integrable on `Fin 3 → Ω`. -/
theorem integrable_indDensity3Prod (i : Fin 4) (a b : Fin 8) (W : Graphon Ω μ) :
    Integrable (indDensity3Prod i a b W) (Measure.pi fun _ : Fin 3 ↦ μ) :=
  integrable_of_measurable_unit (measurable_indDensity3Prod i a b W)
    (indDensity3Prod_nonneg i a b W) (indDensity3Prod_le_one i a b W)

/-- Pointwise nonnegativity of the quadratic form induced by a PSD matrix on flag densities. -/
theorem flag_psd_pointwise_nonneg (M : Matrix (Fin 8) (Fin 8) ℝ) (hM : M.PosSemidef)
    (i : Fin 4) (W : Graphon Ω μ) (x : Fin 3 → Ω) :
    0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, M a b * indDensity3Prod i a b W x := by
  by_cases hb : indDensity3Base i W x = 0
  · simp [indDensity3Prod_def, hb]
  · have hpos : 0 < indDensity3Base i W x :=
      lt_of_le_of_ne (indDensity3Base_nonneg i W x) (Ne.symm hb)
    let z : Fin 8 → ℝ := fun a ↦ indDensity3Flag i a W x
    have hq : 0 ≤ star z ⬝ᵥ M.mulVec z := hM.dotProduct_mulVec_nonneg z
    have hrewrite :
        (∑ a : Fin 8, ∑ b : Fin 8, M a b * indDensity3Prod i a b W x) =
          (star z ⬝ᵥ M.mulVec z) / indDensity3Base i W x := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Finset.sum_div, z,
        indDensity3Prod_def, hb, ne_eq, not_false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
    rw [hrewrite]; exact div_nonneg hq hpos.le

/-- Flag algebra PSD lemma (`lem:PSD`): for PSD matrices `M₀, ..., M₃`, the integrated quadratic
form over all four 3-vertex types is nonnegative. -/
theorem flag_psd_nonneg (M : Fin 4 → Matrix (Fin 8) (Fin 8) ℝ)
    (hM : ∀ i, (M i).PosSemidef) (W : Graphon Ω μ) :
    0 ≤ ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
      ∫ x : Fin 3 → Ω, M i a b * indDensity3Prod i a b W x ∂(Measure.pi fun _ : Fin 3 ↦ μ) := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hint (a b : Fin 8) : Integrable (fun x : Fin 3 → Ω ↦ M i a b * indDensity3Prod i a b W x)
      (Measure.pi fun _ : Fin 3 ↦ μ) :=
    (integrable_indDensity3Prod i a b W).const_mul (M i a b)
  have hinner (a : Fin 8) :
      (∑ b : Fin 8, ∫ x : Fin 3 → Ω, M i a b * indDensity3Prod i a b W x
          ∂(Measure.pi fun _ : Fin 3 ↦ μ)) =
        ∫ x : Fin 3 → Ω, ∑ b : Fin 8, M i a b * indDensity3Prod i a b W x
          ∂(Measure.pi fun _ : Fin 3 ↦ μ) :=
    integral_sum_univ (fun b x ↦ M i a b * indDensity3Prod i a b W x) (fun b ↦ hint a b)
  have hinnerInt (a : Fin 8) :
      Integrable (fun x : Fin 3 → Ω ↦ ∑ b : Fin 8, M i a b * indDensity3Prod i a b W x)
        (Measure.pi fun _ : Fin 3 ↦ μ) := by
    have h8 : ∀ s : Finset (Fin 8),
        Integrable (fun x : Fin 3 → Ω ↦ ∑ b ∈ s, M i a b * indDensity3Prod i a b W x)
          (Measure.pi fun _ : Fin 3 ↦ μ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s hb ih => simp only [Finset.sum_insert hb]; exact (hint a b).add ih
    exact h8 Finset.univ
  simp_rw [hinner]
  rw [integral_sum_univ (fun a x ↦ ∑ b : Fin 8, M i a b * indDensity3Prod i a b W x) hinnerInt]
  exact integral_nonneg fun x ↦ flag_psd_pointwise_nonneg (M i) (hM i) i W x

end FlagsAndPSD

section DoubleCountingAndFlagLem

/-- Computable Boolean adjacency predicate for the 5-vertex glued graph obtained by identifying
roots `0, 1, 2` of `F_{i,a}` and `F_{i,b}` with unrooted vertices at `3` and `4` (`e45`
controls edge `3-4`). -/
def gluedAdj (i : Fin 4) (a b : Fin 8) (e45 : Bool) (u v : Fin 5) : Bool :=
  if hu : u.val < 3 then
    if hv : v.val < 3 then baseFlagAdj i ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else if v.val = 3 then flagLeafAdj a ⟨u.val, hu⟩
    else flagLeafAdj b ⟨u.val, hu⟩
  else if u.val = 3 then
    if hv : v.val < 3 then flagLeafAdj a ⟨v.val, hv⟩
    else if v.val = 4 then e45 else false
  else
    if hv : v.val < 3 then flagLeafAdj b ⟨v.val, hv⟩
    else if v.val = 3 then e45 else false

private lemma gluedAdj_symm (i : Fin 4) (a b : Fin 8) (e45 : Bool) (u v : Fin 5) :
    gluedAdj i a b e45 u v = gluedAdj i a b e45 v u := by
  dsimp only [gluedAdj]
  by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3
  · simp [hu, hv, baseFlagAdj_symm]
  · have h34 : v.val = 3 ∨ v.val = 4 := by omega
    rcases h34 with h | h <;> simp [hu, h]
  · have h34 : u.val = 3 ∨ u.val = 4 := by omega
    rcases h34 with h | h <;> simp [hv, h]
  · have hu34 : u.val = 3 ∨ u.val = 4 := by omega
    have hv34 : v.val = 3 ∨ v.val = 4 := by omega
    rcases hu34 with hu' | hu' <;> rcases hv34 with hv' | hv' <;> simp [hu', hv']

private lemma gluedAdj_irrefl (i : Fin 4) (a b : Fin 8) (e45 : Bool) (u : Fin 5) :
    gluedAdj i a b e45 u u = false := by
  dsimp only [gluedAdj]
  by_cases hu : u.val < 3
  · simp [hu, baseFlagAdj_irrefl]
  · have h34 : u.val = 3 ∨ u.val = 4 := by omega
    rcases h34 with h | h <;> simp [h]

/-- The 5-vertex glued graph `J_p` (`e45 = false`) or `J_q` (`e45 = true`). -/
def gluedGraph (i : Fin 4) (a b : Fin 8) (e45 : Bool) : SimpleGraph (Fin 5) where
  Adj u v := gluedAdj i a b e45 u v = true
  symm := ⟨fun u v h ↦ by simpa [gluedAdj_symm i a b e45 u v] using h⟩
  loopless := ⟨fun u h ↦ by simp [gluedAdj_irrefl] at h⟩

@[simp]
theorem gluedGraph_adj (i : Fin 4) (a b : Fin 8) (e45 : Bool) (u v : Fin 5) :
    (gluedGraph i a b e45).Adj u v ↔ gluedAdj i a b e45 u v = true := Iff.rfl

instance instDecidableRelGluedGraphAdj (i : Fin 4) (a b : Fin 8) (e45 : Bool) :
    DecidableRel (gluedGraph i a b e45).Adj := fun u v ↦
  inferInstanceAs (Decidable (gluedAdj i a b e45 u v = true))

/-- `gluedGraph i a b false` (`J_p`) and `gluedGraph i a b true` (`J_q`) are non-isomorphic. -/
theorem gluedGraph_not_iso (i : Fin 4) (a b : Fin 8) :
    IsEmpty (gluedGraph i a b false ≃g gluedGraph i a b true) := by
  refine ⟨fun φ ↦ ?_⟩
  have hcard : (gluedGraph i a b false).edgeFinset.card =
      (gluedGraph i a b true).edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    exact Fintype.card_congr φ.mapEdgeSet
  have hmemF : s((3 : Fin 5), 4) ∉ (gluedGraph i a b false).edgeFinset := by
    simp [mem_edgeFinset, mem_edgeSet, gluedGraph_adj, gluedAdj]
  have hins : insert s((3 : Fin 5), 4) (gluedGraph i a b false).edgeFinset =
      (gluedGraph i a b true).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_insert, Sym2.eq_iff, mem_edgeFinset, mem_edgeSet, gluedGraph_adj]
      fin_cases u <;> fin_cases v <;> simp [gluedAdj]
  rw [← hins, Finset.card_insert_of_notMem hmemF] at hcard; omega

private lemma prod_edgeFinset_top_fin_five (f : Sym2 (Fin 5) → ℝ) :
    (∏ e ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset, f e) =
      (f s(0, 1) * f s(0, 2) * f s(1, 2)) *
        (f s(0, 3) * f s(1, 3) * f s(2, 3)) *
        (f s(0, 4) * f s(1, 4) * f s(2, 4)) * f s(3, 4) := by
  have hs : (⊤ : SimpleGraph (Fin 5)).edgeFinset =
      {s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(2, 3),
        s(0, 4), s(1, 4), s(2, 4), s(3, 4)} := by decide
  rw [hs]; repeat first | rw [Finset.prod_insert (by decide)] | rw [Finset.prod_singleton]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma indHomIntegrand_gluedGraph_snoc (i : Fin 4) (a b : Fin 8) (e45 : Bool)
    (W : Graphon Ω μ) (x : Fin 3 → Ω) (y₃ y₄ : Ω) :
    indHomIntegrand (gluedGraph i a b e45) W (snocFn (snocFn x y₃) y₄) =
      indDensity3Base i W x * leafFactor a W x y₃ * leafFactor b W x y₄ *
        (if e45 then W y₃ y₄ else 1 - W y₃ y₄) := by
  let z : Fin 5 → Ω := snocFn (snocFn x y₃) y₄
  have hz_cast (u : Fin 3) : z u.castSucc.castSucc = x u := by
    simp [z, snocFn_castSucc]
  have hz3 : z 3 = y₃ := by
    change snocFn (snocFn x y₃) y₄ (Fin.last 3).castSucc = y₃
    rw [snocFn_castSucc, snocFn_last]
  have hz4 : z 4 = y₄ := by
    change snocFn (snocFn x y₃) y₄ (Fin.last 4) = y₄
    rw [snocFn_last]
  rw [indDensity3Base_def, indHomIntegrand_eq_prod_edgeFinset_top,
    indHomIntegrand_eq_prod_edgeFinset_top, prod_edgeFinset_top_fin_three,
    prod_edgeFinset_top_fin_five]
  have hbase (u v : Fin 3) :
      (if s(u.castSucc.castSucc, v.castSucc.castSucc) ∈ (gluedGraph i a b e45).edgeFinset then
          edgeFactor W z s(u.castSucc.castSucc, v.castSucc.castSucc)
        else 1 - edgeFactor W z s(u.castSucc.castSucc, v.castSucc.castSucc)) =
      (if s(u, v) ∈ (baseFlagGraph i).edgeFinset then edgeFactor W x s(u, v)
        else 1 - edgeFactor W x s(u, v)) := by
    simp only [mem_edgeFinset, mem_edgeSet, edgeFactor_mk, hz_cast, gluedGraph_adj,
      baseFlagGraph_adj, gluedAdj, Fin.val_castSucc, u.isLt, v.isLt, ↓reduceDIte, Fin.eta]
  have hleaf3 (u : Fin 3) :
      (if s(u.castSucc.castSucc, (3 : Fin 5)) ∈ (gluedGraph i a b e45).edgeFinset then
          edgeFactor W z s(u.castSucc.castSucc, (3 : Fin 5))
        else 1 - edgeFactor W z s(u.castSucc.castSucc, (3 : Fin 5))) =
      (if flagLeafAdj a u then W (x u) y₃ else 1 - W (x u) y₃) := by
    simp only [mem_edgeFinset, mem_edgeSet, edgeFactor_mk, hz_cast, hz3, gluedGraph_adj,
      gluedAdj, Fin.val_castSucc, u.isLt, ↓reduceDIte, show (3 : Fin 5).val = 3 from rfl,
      lt_self_iff_false, ↓reduceIte, Fin.eta]
  have hleaf4 (u : Fin 3) :
      (if s(u.castSucc.castSucc, (4 : Fin 5)) ∈ (gluedGraph i a b e45).edgeFinset then
          edgeFactor W z s(u.castSucc.castSucc, (4 : Fin 5))
        else 1 - edgeFactor W z s(u.castSucc.castSucc, (4 : Fin 5))) =
      (if flagLeafAdj b u then W (x u) y₄ else 1 - W (x u) y₄) := by
    simp only [mem_edgeFinset, mem_edgeSet, edgeFactor_mk, hz_cast, hz4, gluedGraph_adj,
      gluedAdj, Fin.val_castSucc, u.isLt, ↓reduceDIte, show (4 : Fin 5).val = 4 from rfl,
      show ¬ ((4 : ℕ) < 3) from by decide, show (4 : ℕ) ≠ 3 from by decide, ↓reduceIte, Fin.eta]
  have h34 :
      (if s((3 : Fin 5), (4 : Fin 5)) ∈ (gluedGraph i a b e45).edgeFinset then
          edgeFactor W z s((3 : Fin 5), (4 : Fin 5))
        else 1 - edgeFactor W z s((3 : Fin 5), (4 : Fin 5))) =
      (if e45 then W y₃ y₄ else 1 - W y₃ y₄) := by
    simp only [mem_edgeFinset, mem_edgeSet, edgeFactor_mk, hz3, hz4, gluedGraph_adj, gluedAdj]
    cases e45 <;> simp
  have hB := congrArg₂ (· * ·) (congrArg₂ (· * ·) (hbase 0 1) (hbase 0 2)) (hbase 1 2)
  have hL3 := congrArg₂ (· * ·) (congrArg₂ (· * ·) (hleaf3 0) (hleaf3 1)) (hleaf3 2)
  have hL4 := congrArg₂ (· * ·) (congrArg₂ (· * ·) (hleaf4 0) (hleaf4 1)) (hleaf4 2)
  have hc0 : (0 : Fin 3).castSucc.castSucc = (0 : Fin 5) := rfl
  have hc1 : (1 : Fin 3).castSucc.castSucc = (1 : Fin 5) := rfl
  have hc2 : (2 : Fin 3).castSucc.castSucc = (2 : Fin 5) := rfl
  dsimp only [z] at hB hL3 hL4 h34
  rw [hc0, hc1, hc2] at hB hL3 hL4
  rw [hB, hL3, hL4, h34]
  simp only [leafFactor_eq, Fin.prod_univ_three]

private lemma integrable_snoc_indHomIntegrand_five (G : SimpleGraph (Fin 5)) (W : Graphon Ω μ) :
    Integrable (fun q : Ω × Ω × (Fin 3 → Ω) ↦
        indHomIntegrand G W (snocFn (snocFn q.2.2 q.2.1) q.1))
      (μ.prod (μ.prod (Measure.pi fun _ : Fin 3 ↦ μ))) :=
  integrable_of_measurable_unit ((measurable_indHomIntegrand G W).comp
    (measurable_snocFn.comp (measurable_fst.prodMk (measurable_snocFn.comp measurable_snd))))
    (fun _ ↦ indHomIntegrand_nonneg _ _ _) fun _ ↦ indHomIntegrand_le_one _ _ _

private lemma indHomDensity_five_eq_iterated (G : SimpleGraph (Fin 5)) (W : Graphon Ω μ) :
    indHomDensity G W =
      ∫ x : Fin 3 → Ω, ∫ y₃ : Ω, ∫ y₄ : Ω,
        indHomIntegrand G W (snocFn (snocFn x y₃) y₄)
          ∂μ ∂μ ∂(Measure.pi fun _ : Fin 3 ↦ μ) := by
  rw [indHomDensity_def, integral_finSnoc]
  have hf5 : Integrable (fun r : Ω × (Fin 4 → Ω) ↦ indHomIntegrand G W (snocFn r.2 r.1))
      (μ.prod (Measure.pi fun _ : Fin 4 ↦ μ)) :=
    integrable_of_measurable_unit ((measurable_indHomIntegrand G W).comp measurable_snocFn)
      (fun _ ↦ indHomIntegrand_nonneg _ _ _) fun _ ↦ indHomIntegrand_le_one _ _ _
  rw [integral_prod_symm _ hf5]
  conv_lhs => arg 2; ext z₄; rfl
  rw [integral_finSnoc]
  have hint34 : Integrable (fun p : Ω × (Fin 3 → Ω) ↦
      ∫ y₄ : Ω, indHomIntegrand G W (snocFn (snocFn p.2 p.1) y₄) ∂μ)
      (μ.prod (Measure.pi fun _ : Fin 3 ↦ μ)) :=
    (integrable_snoc_indHomIntegrand_five G W).integral_prod_right
  exact integral_prod_symm _ hint34

/-- Integrating `indDensity3Prod i a b W` over `Fin 3 → Ω` equals the sum of the induced
densities of the two 5-vertex glued graphs `J_p` (`e45 = false`) and `J_q` (`e45 = true`). -/
theorem integral_indDensity3Prod_eq_add (i : Fin 4) (a b : Fin 8) (W : Graphon Ω μ) :
    (∫ x : Fin 3 → Ω, indDensity3Prod i a b W x ∂(Measure.pi fun _ : Fin 3 ↦ μ)) =
      indHomDensity (gluedGraph i a b false) W +
        indHomDensity (gluedGraph i a b true) W := by
  have hmAll (G : SimpleGraph (Fin 5)) :
      Measurable (fun q : ((Fin 3 → Ω) × Ω) × Ω ↦
        indHomIntegrand G W (snocFn (snocFn q.1.1 q.1.2) q.2)) :=
    (measurable_indHomIntegrand G W).comp (measurable_snocFn_swap.comp
      ((measurable_snocFn_swap.comp measurable_fst).prodMk measurable_snd))
  have hmY34 (G : SimpleGraph (Fin 5)) (x : Fin 3 → Ω) :
      Measurable (fun p : Ω × Ω ↦ indHomIntegrand G W (snocFn (snocFn x p.1) p.2)) :=
    (hmAll G).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hintY4 (G : SimpleGraph (Fin 5)) (x : Fin 3 → Ω) (y₃ : Ω) :
      Integrable (fun y₄ : Ω ↦ indHomIntegrand G W (snocFn (snocFn x y₃) y₄)) μ :=
    integrable_of_measurable_unit ((hmY34 G x).comp (measurable_const.prodMk measurable_id))
      (fun _ ↦ indHomIntegrand_nonneg _ _ _) fun _ ↦ indHomIntegrand_le_one _ _ _
  have hintY3 (G : SimpleGraph (Fin 5)) (x : Fin 3 → Ω) :
      Integrable (fun y₃ : Ω ↦ ∫ y₄ : Ω,
        indHomIntegrand G W (snocFn (snocFn x y₃) y₄) ∂μ) μ :=
    integrable_of_measurable_unit
      ((hmY34 G x).stronglyMeasurable.integral_prod_right'.measurable)
      (fun _ ↦ integral_nonneg fun _ ↦ indHomIntegrand_nonneg G W _)
      (fun y₃ ↦ by
        have hmono := MeasureTheory.integral_mono_of_nonneg (μ := μ)
          (ae_of_all μ fun y₄ ↦ indHomIntegrand_nonneg G W (snocFn (snocFn x y₃) y₄))
          (integrable_const (1 : ℝ))
          (ae_of_all μ fun y₄ ↦ indHomIntegrand_le_one G W (snocFn (snocFn x y₃) y₄))
        simpa using hmono)
  have hintX (G : SimpleGraph (Fin 5)) :
      Integrable (fun x : Fin 3 → Ω ↦ ∫ y₃ : Ω, ∫ y₄ : Ω,
        indHomIntegrand G W (snocFn (snocFn x y₃) y₄) ∂μ ∂μ)
        (Measure.pi fun _ : Fin 3 ↦ μ) :=
    integrable_of_measurable_unit
      (((hmAll G).stronglyMeasurable.integral_prod_right').integral_prod_right'.measurable)
      (fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ indHomIntegrand_nonneg G W _)
      (fun x ↦ by
        have h1 (y₃ : Ω) :
            ∫ y₄ : Ω, indHomIntegrand G W (snocFn (snocFn x y₃) y₄) ∂μ ≤ 1 := by
          have hmono := MeasureTheory.integral_mono_of_nonneg (μ := μ)
            (ae_of_all μ fun y₄ ↦ indHomIntegrand_nonneg G W (snocFn (snocFn x y₃) y₄))
            (integrable_const (1 : ℝ))
            (ae_of_all μ fun y₄ ↦ indHomIntegrand_le_one G W (snocFn (snocFn x y₃) y₄))
          simpa using hmono
        have hmono2 := MeasureTheory.integral_mono_of_nonneg (μ := μ)
          (ae_of_all μ fun y₃ ↦
            integral_nonneg fun y₄ ↦ indHomIntegrand_nonneg G W (snocFn (snocFn x y₃) y₄))
          (integrable_const (1 : ℝ)) (ae_of_all μ h1)
        simpa using hmono2)
  have hpt (x : Fin 3 → Ω) :
      (∫ y₃ : Ω, ∫ y₄ : Ω,
          indHomIntegrand (gluedGraph i a b false) W (snocFn (snocFn x y₃) y₄) ∂μ ∂μ) +
        (∫ y₃ : Ω, ∫ y₄ : Ω,
          indHomIntegrand (gluedGraph i a b true) W (snocFn (snocFn x y₃) y₄) ∂μ ∂μ) =
        indDensity3Prod i a b W x := by
    rw [← integral_add (hintY3 (gluedGraph i a b false) x) (hintY3 (gluedGraph i a b true) x)]
    have hinner (y₃ : Ω) :
        (∫ y₄ : Ω, indHomIntegrand (gluedGraph i a b false) W (snocFn (snocFn x y₃) y₄) ∂μ) +
          (∫ y₄ : Ω, indHomIntegrand (gluedGraph i a b true) W (snocFn (snocFn x y₃) y₄) ∂μ) =
          indDensity3Base i W x * leafFactor a W x y₃ * ∫ y₄ : Ω, leafFactor b W x y₄ ∂μ := by
      rw [← integral_add (hintY4 (gluedGraph i a b false) x y₃)
        (hintY4 (gluedGraph i a b true) x y₃)]
      have heq (y₄ : Ω) :
          indHomIntegrand (gluedGraph i a b false) W (snocFn (snocFn x y₃) y₄) +
            indHomIntegrand (gluedGraph i a b true) W (snocFn (snocFn x y₃) y₄) =
            indDensity3Base i W x * leafFactor a W x y₃ * leafFactor b W x y₄ := by
        rw [indHomIntegrand_gluedGraph_snoc, indHomIntegrand_gluedGraph_snoc]
        simp only [Bool.false_eq_true, ↓reduceIte]; ring
      simp_rw [heq, integral_const_mul]
    simp_rw [hinner, integral_mul_const, integral_const_mul]
    rw [indDensity3Prod_eq_base_mul_leaves, mul_assoc]
  rw [indHomDensity_five_eq_iterated, indHomDensity_five_eq_iterated,
    ← integral_add (hintX (gluedGraph i a b false)) (hintX (gluedGraph i a b true))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hpt x).symm)

/-- Double-counting coefficient `c(F_{i,a}, F_{i,b}, J)` equal to `aut(J) / 120` when `J` is
isomorphic to `gluedGraph i a b false` or `gluedGraph i a b true`, and `0` otherwise. -/
noncomputable def flagCoeff (i : Fin 4) (a b : Fin 8) (J : SimpleGraph (Fin 5)) : ℝ := by
  classical
  exact if Nonempty (gluedGraph i a b false ≃g J) ∨ Nonempty (gluedGraph i a b true ≃g J)
    then (autCard J : ℝ) / 120 else 0

/-- Definitional formula for `flagCoeff`. -/
theorem flagCoeff_def (i : Fin 4) (a b : Fin 8) (J : SimpleGraph (Fin 5))
    [Decidable (Nonempty (gluedGraph i a b false ≃g J) ∨
      Nonempty (gluedGraph i a b true ≃g J))] :
    flagCoeff i a b J =
      if Nonempty (gluedGraph i a b false ≃g J) ∨ Nonempty (gluedGraph i a b true ≃g J)
      then (autCard J : ℝ) / 120 else 0 := by
  dsimp only [flagCoeff]
  split_ifs <;> rfl

/-- Since `gluedGraph i a b false` and `gluedGraph i a b true` are non-isomorphic, `flagCoeff`
splits additively over the two glued graphs. -/
theorem flagCoeff_eq_add (i : Fin 4) (a b : Fin 8) (J : SimpleGraph (Fin 5))
    [Decidable (Nonempty (gluedGraph i a b false ≃g J))]
    [Decidable (Nonempty (gluedGraph i a b true ≃g J))] :
    flagCoeff i a b J =
      (if Nonempty (gluedGraph i a b false ≃g J) then (autCard J : ℝ) / 120 else 0) +
        (if Nonempty (gluedGraph i a b true ≃g J) then (autCard J : ℝ) / 120 else 0) := by
  classical
  rw [flagCoeff_def]
  by_cases hF : Nonempty (gluedGraph i a b false ≃g J)
  · have hT : ¬ Nonempty (gluedGraph i a b true ≃g J) := fun ⟨φT⟩ ↦
      (gluedGraph_not_iso i a b).false (hF.some.trans φT.symm)
    simp [hF, hT]
  · by_cases hT : Nonempty (gluedGraph i a b true ≃g J) <;> simp [hF, hT]

/-- `flagCoeff i a b` is invariant under graph isomorphism. -/
theorem flagCoeff_congr (i : Fin 4) (a b : Fin 8) {J₁ J₂ : SimpleGraph (Fin 5)}
    (φ : J₁ ≃g J₂) : flagCoeff i a b J₁ = flagCoeff i a b J₂ := by
  classical
  have hF : Nonempty (gluedGraph i a b false ≃g J₁) ↔
      Nonempty (gluedGraph i a b false ≃g J₂) :=
    ⟨fun ⟨ψ⟩ ↦ ⟨ψ.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans φ.symm⟩⟩
  have hT : Nonempty (gluedGraph i a b true ≃g J₁) ↔
      Nonempty (gluedGraph i a b true ≃g J₂) :=
    ⟨fun ⟨ψ⟩ ↦ ⟨ψ.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans φ.symm⟩⟩
  rw [flagCoeff_eq_add, flagCoeff_eq_add, autCard_congr φ]
  simp only [hF, hT]

/-- Double-counting coefficient lifted to `IsoClass 5`. -/
noncomputable def isoClassFlagCoeff (i : Fin 4) (a b : Fin 8) (c : IsoClass 5) : ℝ :=
  Quotient.lift (s := graphIsoSetoid 5) (fun J ↦ flagCoeff i a b J)
    (fun _ _ ⟨φ⟩ ↦ flagCoeff_congr i a b φ) c

@[simp]
theorem isoClassFlagCoeff_mk (i : Fin 4) (a b : Fin 8) (J : SimpleGraph (Fin 5)) :
    isoClassFlagCoeff i a b (Quotient.mk (graphIsoSetoid 5) J) = flagCoeff i a b J := by rfl

/-- Double-counting identity (`eq:doubleCount`): integrating `t_{ind,3}(F_{i,a} · F_{i,b}, W)`
over `[0, 1]³` equals `∑ c : IsoClass 5, c(F_{i,a}, F_{i,b}, c) * d(c, W)`. -/
theorem integral_indDensity3Prod_eq_sum_flagCoeff (i : Fin 4) (a b : Fin 8)
    (W : Graphon Ω μ) :
    (∫ x : Fin 3 → Ω, indDensity3Prod i a b W x ∂(Measure.pi fun _ : Fin 3 ↦ μ)) =
      ∑ c : IsoClass 5, isoClassFlagCoeff i a b c * isoClassIndDensity c W := by
  classical
  rw [integral_indDensity3Prod_eq_add]
  have hterm (G : SimpleGraph (Fin 5)) :
      (∑ c : IsoClass 5,
          (if Nonempty (G ≃g Quotient.out c) then (autCard (Quotient.out c) : ℝ) / 120 else 0) *
            isoClassIndDensity c W) =
        indHomDensity G W := by
    let c₀ : IsoClass 5 := Quotient.mk (graphIsoSetoid 5) G
    have huniq : ∀ c : IsoClass 5, c ≠ c₀ →
        (if Nonempty (G ≃g Quotient.out c) then (autCard (Quotient.out c) : ℝ) / 120 else 0) *
          isoClassIndDensity c W = 0 := by
      intro c hc
      have hne : ¬ Nonempty (G ≃g Quotient.out c) := fun ⟨φ⟩ ↦ by
        apply hc
        have hmk : Quotient.mk (graphIsoSetoid 5) (Quotient.out c) = c := Quotient.out_eq c
        have hq : (Quotient.mk (graphIsoSetoid 5) (Quotient.out c) : IsoClass 5) = c₀ :=
          (Quotient.sound (s := graphIsoSetoid 5) ⟨φ⟩).symm
        exact hmk.symm.trans hq
      simp [hne]
    rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ huniq c hc) (by simp)]
    rcases Quotient.exact (Quotient.out_eq c₀) with ⟨φ⟩
    have heq : Nonempty (G ≃g Quotient.out c₀) := ⟨φ.symm⟩
    have hclass : isoClassIndDensity c₀ W = indClassDensity (Quotient.out c₀) W := by
      conv_lhs => rw [← Quotient.out_eq c₀]
      rfl
    have hind : indHomDensity (Quotient.out c₀) W = indHomDensity G W :=
      (indHomDensity_eq_of_iso φ W).symm
    have haut : (autCard (Quotient.out c₀) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (autCard_pos _).ne'
    simp only [heq, ↓reduceIte, hclass, indClassDensity_def, hind]
    field_simp [haut]
  have hsplit : ∀ c : IsoClass 5,
      isoClassFlagCoeff i a b c =
        (if Nonempty (gluedGraph i a b false ≃g Quotient.out c)
          then (autCard (Quotient.out c) : ℝ) / 120 else 0) +
          (if Nonempty (gluedGraph i a b true ≃g Quotient.out c)
            then (autCard (Quotient.out c) : ℝ) / 120 else 0) := by
    intro c
    have hq : c = Quotient.mk (graphIsoSetoid 5) (Quotient.out c) := (Quotient.out_eq c).symm
    conv_lhs => rw [hq, isoClassFlagCoeff_mk, flagCoeff_eq_add]
  simp_rw [hsplit, add_mul, Finset.sum_add_distrib, hterm]

/-- **Flag algebra certificate lemma (`lem:flagLem`).** Let `H₁, H₂` be nonempty-edge graphs on at
most `5` vertices and `p₁, p₂ ∈ (0, 1)` with `p₁ + p₂ = 1`. If there exist `8 × 8` positive
semidefinite matrices `M₀, ..., M₃` satisfying the flag-certificate inequality for every 5-vertex
graph `J`, then `(H₁, H₂)` is `(p₁, p₂)`-common. -/
theorem isCommonPair_of_flagCertificates {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hV₁ : Fintype.card V₁ ≤ 5) (hV₂ : Fintype.card V₂ ≤ 5)
    (hH₁ : H₁ ≠ ⊥) (hH₂ : H₂ ≠ ⊥)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp12 : p₁ + p₂ = 1)
    (M : Fin 4 → Matrix (Fin 8) (Fin 8) ℝ) (hM : ∀ i, (M i).PosSemidef)
    (hcert : ∀ J : SimpleGraph (Fin 5),
      p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
        injHomDensity H₁ J / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
        injHomDensity H₂ Jᶜ / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1)) -
        ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * flagCoeff i a b J) :
    IsCommonPair H₁ H₂ p₁ p₂ := by
  rw [isCommonPair_iff_compl]
  refine ⟨hp₁, hp₂, hp12, hH₁, hH₂, fun W ↦ ?_⟩
  let d₁ : ℝ := (H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)
  let d₂ : ℝ := (H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1)
  have ht1 : homDensity H₁ W / d₁ =
      ∑ c : IsoClass 5, (isoClassInjHomDensity H₁ c / d₁) * isoClassIndDensity c W := by
    rw [homDensity_eq_sum_isoClass_injHomDensity H₁ hV₁ W, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have ht2 : homDensity H₂ W.compl / d₂ =
      ∑ c : IsoClass 5,
        (isoClassInjHomDensity H₂ c.compl / d₂) * isoClassIndDensity c W := by
    rw [homDensity_eq_sum_isoClass_injHomDensity H₂ hV₂ W.compl, Finset.sum_div]
    have hcomp :
        (∑ c : IsoClass 5, isoClassInjHomDensity H₂ c * isoClassIndDensity c W.compl / d₂) =
          ∑ c : IsoClass 5,
            isoClassInjHomDensity H₂ c.compl * isoClassIndDensity c.compl W.compl / d₂ :=
      (Equiv.sum_comp IsoClass.compl _).symm
    rw [hcomp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [isoClassIndDensity_compl c.compl (fun x y ↦ W.compl_apply x y), IsoClass.compl_compl]
    ring
  have hpsd_eq :
      (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
          ∫ x : Fin 3 → I, M i a b * indDensity3Prod i a b W x
            ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I))) =
        ∑ c : IsoClass 5,
          (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * isoClassFlagCoeff i a b c) *
            isoClassIndDensity c W := by
    have h0 (i : Fin 4) (a b : Fin 8) :
        (∫ x : Fin 3 → I, M i a b * indDensity3Prod i a b W x
            ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I))) =
          ∑ c : IsoClass 5, M i a b * (isoClassFlagCoeff i a b c * isoClassIndDensity c W) := by
      rw [integral_const_mul, integral_indDensity3Prod_eq_sum_flagCoeff, Finset.mul_sum]
    simp_rw [h0]
    conv_lhs =>
      arg 2; ext i; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Finset.sum_mul, mul_assoc]
  have hpsd : 0 ≤ ∑ c : IsoClass 5,
      (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * isoClassFlagCoeff i a b c) *
        isoClassIndDensity c W :=
    hpsd_eq ▸ flag_psd_nonneg M hM W
  have hcomb :
      homDensity H₁ W / d₁ + homDensity H₂ W.compl / d₂ -
          ∑ c : IsoClass 5,
            (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * isoClassFlagCoeff i a b c) *
              isoClassIndDensity c W =
        ∑ c : IsoClass 5,
          (isoClassInjHomDensity H₁ c / d₁ + isoClassInjHomDensity H₂ c.compl / d₂ -
            ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * isoClassFlagCoeff i a b c) *
              isoClassIndDensity c W := by
    rw [ht1, ht2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hterm_ge : ∀ c : IsoClass 5,
      (p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ)) *
          isoClassIndDensity c W ≤
        (isoClassInjHomDensity H₁ c / d₁ + isoClassInjHomDensity H₂ c.compl / d₂ -
          ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * isoClassFlagCoeff i a b c) *
            isoClassIndDensity c W := by
    intro c
    refine mul_le_mul_of_nonneg_right ?_ (isoClassIndDensity_nonneg c W)
    have hq : c = Quotient.mk (graphIsoSetoid 5) (Quotient.out c) := (Quotient.out_eq c).symm
    have hJ := hcert (Quotient.out c)
    rw [← isoClassInjHomDensity_mk H₁ (Quotient.out c),
      ← isoClassInjHomDensity_mk H₂ (Quotient.out c)ᶜ, ← IsoClass.compl_mk] at hJ
    have hfc : ∀ i a b, flagCoeff i a b (Quotient.out c) = isoClassFlagCoeff i a b c :=
      fun i a b ↦ by conv_rhs => rw [hq, isoClassFlagCoeff_mk]
    simp_rw [hfc] at hJ
    rwa [← hq] at hJ
  have hsum_ge :
      p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
        homDensity H₁ W / d₁ + homDensity H₂ W.compl / d₂ -
          ∑ c : IsoClass 5,
            (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * isoClassFlagCoeff i a b c) *
              isoClassIndDensity c W := by
    rw [hcomb]
    calc
      p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ)
        = (p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ)) *
            ∑ c : IsoClass 5, isoClassIndDensity c W := by
          rw [sum_isoClassIndDensity_eq_one, mul_one]
      _ = ∑ c : IsoClass 5,
            (p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ)) *
              isoClassIndDensity c W := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun c _ ↦ hterm_ge c
  exact le_trans hsum_ge (sub_le_self _ hpsd)

end DoubleCountingAndFlagLem

end Papers.arxiv_2208_02045
