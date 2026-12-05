module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04336.Construction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Baire.Lemmas
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Everywhere-Unbounded Copula Density with Uncountable Singular Set

This module formalizes the pathological univariate density $f^*$ and its associated $d$-copula
$C_{f^*}$ from Lalancette and Zimmerman (`arXiv:2204.04336`, Section 3.2).

Starting from an arbitrary enumeration $(q_n)_{n \ge 0}$ of $\mathbb{Q}_1 := \mathbb{Q} \cap (0, 1)$
and positive weights $(w_n)_{n \ge 0}$ summing to $1$ (such as the Basel weights
$w_n^{(1)} = 6 / (\pi^2 (n + 1)^2)$ or dyadic weights $w_n^{(2)} = 2^{-(n + 1)}$), we form the
extended-real mixture $h^*(u) = \sum_{n=0}^{\infty} w_n f_{q_n}(u)$ of the symmetric square-root
singularities $f_q = (f_q^+ + f_q^-) / 2$ diverging at $1 - q$. By Tonelli's theorem, $h^*$ has
Lebesgue integral $1$ on $[0, 1]$, so its singular locus $A = \{x \in [0, 1] : h^*(x) = \infty\}$
has Lebesgue measure zero; nevertheless, a Baire category argument proves that $A$ is uncountable.
Zeroing $h^*$ on $A$ produces an everywhere-finite density $f^* = h^* \mathbf{1}_{A^c} \in
\mathcal{F}_{[0, 1]}$ that is unbounded above on every open neighborhood meeting $[0, 1]$, and
consequently the induced $d$-copula $C_{f^*} \in \mathcal{C}$ ($d \ge 2$) has an everywhere-finite
density $c_{f^*}$ that is unbounded above on every nonempty open subset of $[0, 1]^d$.

## Main declarations

* `Papers.arxiv_2204_04336.RatUnit`, `Papers.arxiv_2204_04336.ratUnitEnum`: the subtype
  $\mathbb{Q}_1 = \mathbb{Q} \cap (0, 1)$ and an explicit enumeration $\mathbb{N} \simeq
  \mathbb{Q}_1$.
* `Papers.arxiv_2204_04336.IsPosUnitWeights`, `Papers.arxiv_2204_04336.baselWeights`,
  `Papers.arxiv_2204_04336.dyadicWeights`: positive summable weight sequences summing to $1$,
  with proofs for the Basel and dyadic examples.
* `Papers.arxiv_2204_04336.fPlus`, `Papers.arxiv_2204_04336.fMinus`,
  `Papers.arxiv_2204_04336.fRat`, `Papers.arxiv_2204_04336.isUnitDensity_fRat`: component
  densities $f_q^+$, $f_q^-$, and $f_q = (f_q^+ + f_q^-) / 2$ diverging at $1 - q$.
* `Papers.arxiv_2204_04336.hStar`, `Papers.arxiv_2204_04336.lintegral_hStar_Icc`,
  `Papers.arxiv_2204_04336.singularSet`, `Papers.arxiv_2204_04336.volume_singularSet_eq_zero`,
  `Papers.arxiv_2204_04336.not_countable_singularSet`: extended-real series $h^*$, unit
  Lebesgue integral, nullity and uncountability of the singular set $A$.
* `Papers.arxiv_2204_04336.fStar`, `Papers.arxiv_2204_04336.isUnitDensity_fStar`,
  `Papers.arxiv_2204_04336.not_bddAbove_fStar_image`,
  `Papers.arxiv_2204_04336.pathologicalCopula`,
  `Papers.arxiv_2204_04336.not_bddAbove_copulaDensity_fStar`: everywhere-finite,
  nowhere-bounded density $f^*$ and copula $C_{f^*}$.

## Source correspondence

Corresponds to `copula_density.tex`, Section 3.2:
*  ($\mathbb{Q}_1$ and weights): `Papers.arxiv_2204_04336.RatUnit`,
  `Papers.arxiv_2204_04336.ratUnitEnum`, `Papers.arxiv_2204_04336.IsPosUnitWeights`,
  `Papers.arxiv_2204_04336.baselWeights`, `Papers.arxiv_2204_04336.dyadicWeights`.
* , : `Papers.arxiv_2204_04336.fPlus`,
  `Papers.arxiv_2204_04336.fMinus`, `Papers.arxiv_2204_04336.fRat`,
  `Papers.arxiv_2204_04336.isUnitDensity_fPlus`, `Papers.arxiv_2204_04336.isUnitDensity_fMinus`,
  `Papers.arxiv_2204_04336.isUnitDensity_fRat`.
* Series $h^*$ and Proposition on uncountability of $A$: `Papers.arxiv_2204_04336.hStar`,
  `Papers.arxiv_2204_04336.lintegral_hStar_Icc`, `Papers.arxiv_2204_04336.singularSet`,
  `Papers.arxiv_2204_04336.volume_singularSet_eq_zero`,
  `Papers.arxiv_2204_04336.not_countable_singularSet`.
* Everywhere-finite generator $f^* = h^* \mathbf{1}_{A^c}$ and copula $C_{f^*}$:
  `Papers.arxiv_2204_04336.fStar`, `Papers.arxiv_2204_04336.isUnitDensity_fStar`,
  `Papers.arxiv_2204_04336.not_bddAbove_fStar_image`,
  `Papers.arxiv_2204_04336.pathologicalCopula`,
  `Papers.arxiv_2204_04336.not_bddAbove_copulaDensity_fStar`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2204_04336

/-! ### 1. Enumeration of `ℚ ∩ (0, 1)` and Positive Unit-Sum Weights -/

/-- The subset `ℚ ∩ (0, 1)` of rational numbers strictly between `0` and `1`. -/
abbrev RatUnit : Type := {r : ℚ // 0 < r ∧ r < 1}

private lemma infinite_ratUnit : Infinite RatUnit := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨1 / ((n : ℚ) + 2), by positivity, by
      rw [div_lt_one (by positivity)]; linarith⟩ : RatUnit)) ?_
  intro m n hmn
  have h1 : (1 : ℚ) / ((m : ℚ) + 2) = 1 / ((n : ℚ) + 2) := congrArg Subtype.val hmn
  rw [one_div, one_div, inv_inj] at h1
  exact Nat.cast_injective (add_right_cancel h1)

/-- A canonical bijection `ℕ ≃ RatUnit` enumerating `ℚ ∩ (0, 1)`. -/
def ratUnitEnum : ℕ ≃ RatUnit :=
  let : Infinite RatUnit := infinite_ratUnit
  (Denumerable.ofEncodableOfInfinite RatUnit).eqv.symm

private lemma exists_ratUnit_one_sub_mem_Ioo (e : ℕ ≃ RatUnit) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ n : ℕ, 1 - ((e n : ℚ) : ℝ) ∈ Set.Ioo a b := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : 1 - b < 1 - a)
  have hq_pos : (0 : ℚ) < q := by
    exact_mod_cast (by linarith : (0 : ℝ) < (q : ℝ))
  have hq_lt_one : q < (1 : ℚ) := by
    exact_mod_cast (by linarith : (q : ℝ) < 1)
  let r : RatUnit := ⟨q, hq_pos, hq_lt_one⟩
  refine ⟨e.symm r, ?_⟩
  have her : ((e (e.symm r) : ℚ) : ℝ) = (q : ℝ) := by simp [r]
  rw [her]
  exact ⟨by linarith, by linarith⟩

/-- Predicate asserting that `w : ℕ → ℝ` consists of strictly positive weights summing to `1`. -/
def IsPosUnitWeights (w : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < w n) ∧ HasSum w 1

/-- Unfolded equivalence for `IsPosUnitWeights w`. -/
@[simp, grind =]
theorem isPosUnitWeights_iff {w : ℕ → ℝ} :
    IsPosUnitWeights w ↔ (∀ n : ℕ, 0 < w n) ∧ HasSum w 1 :=
  Iff.rfl

namespace IsPosUnitWeights

/-- Every weight `w n` is strictly positive. -/
theorem pos {w : ℕ → ℝ} (hw : IsPosUnitWeights w) (n : ℕ) : 0 < w n :=
  hw.1 n

/-- Every weight `w n` is nonnegative. -/
theorem nonneg {w : ℕ → ℝ} (hw : IsPosUnitWeights w) (n : ℕ) : 0 ≤ w n :=
  (hw.pos n).le

/-- The series `w` has sum `1`. -/
theorem hasSum {w : ℕ → ℝ} (hw : IsPosUnitWeights w) : HasSum w 1 :=
  hw.2

/-- The infinite sum `∑' n, w n` equals `1`. -/
theorem tsum_eq_one {w : ℕ → ℝ} (hw : IsPosUnitWeights w) : ∑' n : ℕ, w n = 1 :=
  hw.2.tsum_eq

/-- Every individual weight satisfies `w n ≤ 1`. -/
theorem le_one {w : ℕ → ℝ} (hw : IsPosUnitWeights w) (n : ℕ) : w n ≤ 1 := by
  calc
    w n ≤ ∑' k : ℕ, w k :=
      hw.hasSum.summable.le_tsum n fun k _ ↦ hw.nonneg k
    _ = 1 := hw.tsum_eq_one

/-- Every individual weight satisfies `w n < 1`. -/
theorem lt_one {w : ℕ → ℝ} (hw : IsPosUnitWeights w) (n : ℕ) : w n < 1 := by
  have hsum : ∑ k ∈ ({n, n + 1} : Finset ℕ), w k ≤ ∑' k : ℕ, w k :=
    hw.hasSum.summable.sum_le_tsum {n, n + 1} fun k _ ↦ hw.nonneg k
  rw [Finset.sum_pair (by omega), hw.tsum_eq_one] at hsum
  linarith [hw.pos (n + 1)]

end IsPosUnitWeights

/-- The Basel weight sequence `w n = 6 / (π ^ 2 * (n + 1) ^ 2)`. -/
def baselWeights (n : ℕ) : ℝ :=
  6 / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)

/-- Definitional unfolding of `baselWeights`. -/
theorem baselWeights_def (n : ℕ) :
    baselWeights n = 6 / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `baselWeights`. -/
@[simp, grind =]
theorem baselWeights_apply (n : ℕ) :
    baselWeights n = 6 / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) :=
  (rfl)

/-- `baselWeights` is a positive unit-sum weight sequence. -/
theorem isPosUnitWeights_baselWeights : IsPosUnitWeights baselWeights := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hpi : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
    have hn : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (mul_pos hpi hn)
  · have hshift : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      have h0 := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
        (by simpa using hasSum_zeta_two)
      simpa using h0
    have hmul := hshift.mul_left (6 / Real.pi ^ 2)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (fun n : ℕ ↦ (6 / Real.pi ^ 2) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2)) = baselWeights := by
      ext n
      rw [baselWeights_apply]
      field_simp
    rw [heq] at hmul
    convert hmul using 1
    field_simp

/-- The dyadic weight sequence `w n = (1 / 2) ^ (n + 1)`. -/
def dyadicWeights (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

/-- Definitional unfolding of `dyadicWeights`. -/
theorem dyadicWeights_def (n : ℕ) : dyadicWeights n = (1 / 2 : ℝ) ^ (n + 1) :=
  (rfl)

/-- Pointwise evaluation of `dyadicWeights`. -/
@[simp, grind =]
theorem dyadicWeights_apply (n : ℕ) : dyadicWeights n = (1 / 2 : ℝ) ^ (n + 1) :=
  (rfl)

/-- `dyadicWeights` is a positive unit-sum weight sequence. -/
theorem isPosUnitWeights_dyadicWeights : IsPosUnitWeights dyadicWeights := by
  refine ⟨fun n ↦ pow_pos (by norm_num) _, ?_⟩
  have hmul := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n)) = dyadicWeights := by
    ext n
    rw [dyadicWeights_apply, pow_succ']
  rw [heq] at hmul
  convert hmul using 1
  norm_num

/-! ### 2. Component Densities `f_q^+`, `f_q^-`, and `f_q = (f_q^+ + f_q^-) / 2` -/

/-- The right-singular component density `f_q^+(u)` diverging at `u = 1 - q`. -/
def fPlus (q : ℝ) (u : ℝ) : ℝ :=
  if u = 1 - q then 1 / 2 else 1 / (2 * Real.sqrt (Int.fract (u + q)))

/-- Definitional unfolding of `fPlus`. -/
theorem fPlus_def (q : ℝ) (u : ℝ) :
    fPlus q u = if u = 1 - q then 1 / 2 else 1 / (2 * Real.sqrt (Int.fract (u + q))) :=
  (rfl)

/-- Pointwise evaluation of `fPlus`. -/
@[simp, grind =]
theorem fPlus_apply (q : ℝ) (u : ℝ) :
    fPlus q u = if u = 1 - q then 1 / 2 else 1 / (2 * Real.sqrt (Int.fract (u + q))) :=
  (rfl)

/-- The left-singular component density `f_q^-(u)` diverging at `u = 1 - q`. -/
def fMinus (q : ℝ) (u : ℝ) : ℝ :=
  if u = 1 - q then 1 / 2 else 1 / (2 * Real.sqrt (Int.fract (-(u + q))))

/-- Definitional unfolding of `fMinus`. -/
theorem fMinus_def (q : ℝ) (u : ℝ) :
    fMinus q u = if u = 1 - q then 1 / 2 else 1 / (2 * Real.sqrt (Int.fract (-(u + q)))) :=
  (rfl)

/-- Pointwise evaluation of `fMinus`. -/
@[simp, grind =]
theorem fMinus_apply (q : ℝ) (u : ℝ) :
    fMinus q u = if u = 1 - q then 1 / 2 else 1 / (2 * Real.sqrt (Int.fract (-(u + q)))) :=
  (rfl)

/-- The symmetrized rational-singularity density `f_q = (f_q^+ + f_q^-) / 2`. -/
def fRat (q : ℝ) (u : ℝ) : ℝ :=
  (fPlus q u + fMinus q u) / 2

/-- Definitional unfolding of `fRat`. -/
theorem fRat_def (q : ℝ) (u : ℝ) :
    fRat q u = (fPlus q u + fMinus q u) / 2 :=
  (rfl)

/-- Pointwise evaluation of `fRat`. -/
@[simp, grind =]
theorem fRat_apply (q : ℝ) (u : ℝ) :
    fRat q u = (fPlus q u + fMinus q u) / 2 :=
  (rfl)

/-- `fPlus q` is Borel measurable for every `q : ℝ`. -/
theorem measurable_fPlus (q : ℝ) : Measurable (fPlus q) := by
  have hmeas : Measurable fun u : ℝ ↦ 1 / (2 * Real.sqrt (Int.fract (u + q))) :=
    measurable_const.div
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (Measurable.fract (measurable_id.add measurable_const))))
  exact Measurable.ite (measurableSet_singleton (1 - q)) measurable_const hmeas

/-- `fMinus q` is Borel measurable for every `q : ℝ`. -/
theorem measurable_fMinus (q : ℝ) : Measurable (fMinus q) := by
  have hmeas : Measurable fun u : ℝ ↦ 1 / (2 * Real.sqrt (Int.fract (-(u + q)))) :=
    measurable_const.div
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (Measurable.fract ((measurable_id.add measurable_const).neg))))
  exact Measurable.ite (measurableSet_singleton (1 - q)) measurable_const hmeas

/-- `fRat q` is Borel measurable for every `q : ℝ`. -/
theorem measurable_fRat (q : ℝ) : Measurable (fRat q) :=
  ((measurable_fPlus q).add (measurable_fMinus q)).div_const 2

/-- `fPlus q u` is nonnegative everywhere. -/
theorem fPlus_nonneg (q u : ℝ) : 0 ≤ fPlus q u := by
  rw [fPlus_apply]
  split_ifs <;> positivity

/-- `fMinus q u` is nonnegative everywhere. -/
theorem fMinus_nonneg (q u : ℝ) : 0 ≤ fMinus q u := by
  rw [fMinus_apply]
  split_ifs <;> positivity

/-- `fRat q u` is nonnegative everywhere. -/
theorem fRat_nonneg (q u : ℝ) : 0 ≤ fRat q u := by
  rw [fRat_apply]
  linarith [fPlus_nonneg q u, fMinus_nonneg q u]

private lemma integral_inv_two_sqrt_sub {a b c : ℝ} (hca : c ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, 1 / (2 * Real.sqrt (x - c))) = Real.sqrt (b - c) - Real.sqrt (a - c) := by
  refine @TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    (fun x ↦ Real.sqrt (x - c)) (fun x ↦ 1 / (2 * Real.sqrt (x - c))) a b hab ?_ ?_ ?_
  · exact Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const)
  · intro x hx
    have hne : x - c ≠ 0 := by linarith [hx.1]
    have hd := (Real.hasDerivAt_sqrt hne).comp x ((hasDerivAt_id x).sub_const c)
    exact hd.congr_deriv (by simp [div_eq_mul_inv])
  · intro x _
    positivity

private lemma integrableOn_Ioc_inv_two_sqrt_sub {a b c : ℝ} (hca : c ≤ a) (hab : a < b) :
    IntegrableOn (fun x : ℝ ↦ 1 / (2 * Real.sqrt (x - c))) (Set.Ioc a b) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
  by_contra hnot
  have hint := integral_inv_two_sqrt_sub hca hab.le
  rw [intervalIntegral.integral_undef hnot] at hint
  have hlt : Real.sqrt (a - c) < Real.sqrt (b - c) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  linarith

/-- `fPlus q` is a unit density on `[0, 1]` whenever `q ∈ (0, 1)`. -/
theorem isUnitDensity_fPlus {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : IsUnitDensity (fPlus q) := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_fPlus q, fun x _ ↦ fPlus_nonneg q x, ?_⟩
  have hcongr1 : ∀ᵐ u ∂volume, u ∈ Set.Ioc (0 : ℝ) (1 - q) →
      fPlus q u = 1 / (2 * Real.sqrt (u - (-q))) := by
    filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1 - q)] with u hu hmem
    have hu_oo : u ∈ Set.Ioo (0 : ℝ) (1 - q) := hu.mpr hmem
    rw [fPlus_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith [hu_oo.2])),
      Int.fract_eq_self.mpr ⟨by linarith [hu_oo.1], by linarith [hu_oo.2]⟩]
    ring_nf
  have hcongr2 : ∀ᵐ u ∂volume, u ∈ Set.Ioc (1 - q) 1 →
      fPlus q u = 1 / (2 * Real.sqrt (u - (1 - q))) := by
    filter_upwards [Ioo_ae_eq_Ioc (a := 1 - q) (b := (1 : ℝ))] with u hu hmem
    have hu_oo : u ∈ Set.Ioo (1 - q) 1 := hu.mpr hmem
    have heq : u + q = (u - (1 - q)) + (1 : ℤ) := by push_cast; ring
    rw [fPlus_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith [hu_oo.1])),
      heq, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by linarith [hu_oo.1], by linarith [hu_oo.2]⟩]
  have hint1 : IntegrableOn (fPlus q) (Set.Ioc (0 : ℝ) (1 - q)) :=
    (integrableOn_Ioc_inv_two_sqrt_sub (by linarith) (by linarith)).congr_fun_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (hcongr1.mono fun u hu hmem ↦ (hu hmem).symm))
  have hint2 : IntegrableOn (fPlus q) (Set.Ioc (1 - q) 1) :=
    (integrableOn_Ioc_inv_two_sqrt_sub le_rfl (by linarith)).congr_fun_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (hcongr2.mono fun u hu hmem ↦ (hu hmem).symm))
  have hunion : Set.Ioc (0 : ℝ) (1 - q) ∪ Set.Ioc (1 - q) 1 = Set.Ioc (0 : ℝ) 1 :=
    Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← hunion,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
    setIntegral_congr_ae measurableSet_Ioc hcongr1,
    setIntegral_congr_ae measurableSet_Ioc hcongr2,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1 - q),
    ← intervalIntegral.integral_of_le (by linarith : 1 - q ≤ 1),
    integral_inv_two_sqrt_sub (by linarith) (by linarith),
    integral_inv_two_sqrt_sub le_rfl (by linarith)]
  have h1 : (1 : ℝ) - q - -q = 1 := by ring
  have h2 : (0 : ℝ) - -q = q := by ring
  have h3 : (1 : ℝ) - (1 - q) = q := by ring
  rw [h1, h2, h3, sub_self, Real.sqrt_one, Real.sqrt_zero]
  ring

private lemma fMinus_eq_fPlus_one_sub (q u : ℝ) :
    fMinus q u = fPlus (1 - q) (1 - u) := by
  have heq : -(u + q) = ((1 - u) + (1 - q)) + (-2 : ℤ) := by push_cast; ring
  rw [fMinus_apply, fPlus_apply, heq, Int.fract_add_intCast]
  by_cases hu : u = 1 - q
  · have hu' : 1 - u = 1 - (1 - q) := by linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), ite_eq_left_iff.mpr (fun h ↦ absurd hu' h)]
  · have hu' : 1 - u ≠ 1 - (1 - q) := fun h ↦ hu (by linarith)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), ite_eq_right_iff.mpr (fun h ↦ absurd h hu')]

/-- `fMinus q` is a unit density on `[0, 1]` whenever `q ∈ (0, 1)`. -/
theorem isUnitDensity_fMinus {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : IsUnitDensity (fMinus q) := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_fMinus q, fun x _ ↦ fMinus_nonneg q x, ?_⟩
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume := by
    have heq : (fun u : ℝ ↦ 1 - u) = (fun x : ℝ ↦ x + 1) ∘ Neg.neg := by
      ext u; simp [sub_eq_neg_add]
    rw [heq]
    exact (measurePreserving_add_right volume 1).comp (Measure.measurePreserving_neg volume)
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ 1 - u) :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have hfun : fMinus q = fun u ↦ fPlus (1 - q) (1 - u) := funext (fMinus_eq_fPlus_one_sub q)
  rw [hfun]
  have hstep := hmp.setIntegral_preimage_emb hemb (fPlus (1 - q)) (Set.Icc (0 : ℝ) 1)
  rw [hpre] at hstep
  rw [hstep, (isUnitDensity_fPlus (by linarith) (by linarith)).integral_eq_one]

/-- `fRat q` is a unit density on `[0, 1]` whenever `q ∈ (0, 1)`. -/
theorem isUnitDensity_fRat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : IsUnitDensity (fRat q) := by
  have hp := isUnitDensity_fPlus hq0 hq1
  have hm := isUnitDensity_fMinus hq0 hq1
  rw [isUnitDensity_iff]
  refine ⟨measurable_fRat q, fun x _ ↦ fRat_nonneg q x, ?_⟩
  have hfun : fRat q = fun u ↦ (fPlus q u + fMinus q u) / 2 := funext (fRat_apply q)
  rw [hfun, integral_div, integral_add hp.integrableOn hm.integrableOn,
    hp.integral_eq_one, hm.integral_eq_one]
  norm_num

private lemma lt_fRat_of_mem_Ioo {q δ x : ℝ} (hδ1 : δ ≤ 1)
    (hx : x ∈ Set.Ioo (1 - q) (1 - q + δ)) :
    1 / (4 * Real.sqrt δ) < fRat q x := by
  rcases hx with ⟨hx1, hx2⟩
  have hne : x ≠ 1 - q := by linarith
  have heq : x + q = (x + q - 1) + (1 : ℤ) := by push_cast; ring
  have h01 : 0 ≤ x + q - 1 ∧ x + q - 1 < 1 := ⟨by linarith, by linarith⟩
  have hfr : Int.fract (x + q) = x + q - 1 := by
    rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr h01]
    push_cast
    ring
  have hsqrt_pos : 0 < Real.sqrt (Int.fract (x + q)) := by
    rw [hfr]
    exact Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt : Real.sqrt (Int.fract (x + q)) < Real.sqrt δ := by
    rw [hfr]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hplus : 1 / (2 * Real.sqrt δ) < fPlus q x := by
    rw [fPlus_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  rw [fRat_apply]
  have hminus := fMinus_nonneg q x
  have hdiv : 1 / (4 * Real.sqrt δ) = (1 / (2 * Real.sqrt δ)) / 2 := by ring
  linarith

/-! ### 3. Extended-Real Series `h^*` and Uncountable Singular Set `A` -/

/-- The extended-real mixture density `h^*(u) = ∑' n, ENNReal.ofReal (w n * fRat (e n) u)`. -/
def hStar (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) u)

/-- Definitional unfolding of `hStar`. -/
theorem hStar_def (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (u : ℝ) :
    hStar e w u = ∑' n : ℕ, ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) u) :=
  (rfl)

/-- Pointwise evaluation of `hStar`. -/
@[simp, grind =]
theorem hStar_apply (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (u : ℝ) :
    hStar e w u = ∑' n : ℕ, ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) u) :=
  (rfl)

/-- `hStar e w` is Borel measurable for every enumeration `e` and weight sequence `w`. -/
theorem measurable_hStar (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) : Measurable (hStar e w) :=
  Measurable.tsum fun _ ↦
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fRat _))

/-- Tonelli integral identity: for positive unit-sum weights `w`,
`∫⁻ x in [0, 1], hStar e w x = 1`. -/
theorem lintegral_hStar_Icc (e : ℕ ≃ RatUnit) {w : ℕ → ℝ} (hw : IsPosUnitWeights w) :
    (∫⁻ x in Set.Icc (0 : ℝ) 1, hStar e w x) = 1 := by
  have hfun : hStar e w = fun u ↦ ∑' n : ℕ, ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) u) :=
    funext (hStar_apply e w)
  have haemeas : ∀ n : ℕ,
      AEMeasurable (fun u : ℝ ↦ ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) u))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_fRat _))).aemeasurable
  rw [hfun,
    lintegral_tsum (f := fun n (u : ℝ) ↦ ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) u))
      haemeas]
  have hterm : ∀ n : ℕ,
      (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) x)) =
        ENNReal.ofReal (w n) := by
    intro n
    have hq0 : (0 : ℝ) < ((e n : ℚ) : ℝ) := by exact_mod_cast (e n).2.1
    have hq1 : ((e n : ℚ) : ℝ) < 1 := by exact_mod_cast (e n).2.2
    have hdens := isUnitDensity_fRat hq0 hq1
    have hint : IntegrableOn (fun x ↦ w n * fRat ((e n : ℚ) : ℝ) x) (Set.Icc (0 : ℝ) 1) :=
      hdens.integrableOn.const_mul (w n)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun x ↦ w n * fRat ((e n : ℚ) : ℝ) x :=
      Eventually.of_forall fun x ↦ mul_nonneg (hw.nonneg n) (fRat_nonneg _ x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_const_mul, hdens.integral_eq_one, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw.nonneg hw.hasSum.summable, hw.tsum_eq_one,
    ENNReal.ofReal_one]

/-- The singular set `A = {x ∈ [0, 1] | hStar e w x = ⊤}` where `hStar` diverges. -/
def singularSet (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | hStar e w x = ⊤}

/-- Definitional unfolding of `singularSet`. -/
theorem singularSet_def (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) :
    singularSet e w = {x ∈ Set.Icc (0 : ℝ) 1 | hStar e w x = ⊤} :=
  (rfl)

/-- Membership characterization for `singularSet e w`. -/
@[simp, grind =]
theorem mem_singularSet {e : ℕ ≃ RatUnit} {w : ℕ → ℝ} {x : ℝ} :
    x ∈ singularSet e w ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ hStar e w x = ⊤ :=
  Iff.rfl

/-- `singularSet e w` is Borel measurable. -/
theorem measurableSet_singularSet (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) :
    MeasurableSet (singularSet e w) :=
  measurableSet_Icc.inter ((measurable_hStar e w) (measurableSet_singleton ⊤))

/-- The singular set `singularSet e w` has Lebesgue measure zero. -/
theorem volume_singularSet_eq_zero (e : ℕ ≃ RatUnit) {w : ℕ → ℝ} (hw : IsPosUnitWeights w) :
    volume (singularSet e w) = 0 := by
  have hbound : ⊤ * volume (singularSet e w) ≤ 1 := by
    have h1 := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (measurable_hStar e w).aemeasurable ⊤
    have hset : {x : ℝ | ⊤ ≤ hStar e w x} ∩ Set.Icc (0 : ℝ) 1 = singularSet e w := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, top_le_iff, mem_singularSet]
      exact and_comm
    rw [Measure.restrict_apply' measurableSet_Icc, hset, lintegral_hStar_Icc e hw] at h1
    exact h1
  by_contra hne
  rw [ENNReal.top_mul hne] at hbound
  exact absurd hbound (by simp)

private def approxOpenInterval (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (n k : ℕ) : Set ℝ :=
  Set.Ioo (1 - ((e n : ℚ) : ℝ))
    (min (1 - ((e n : ℚ) : ℝ) + (w n) ^ (2 * (k + 1)) / 4) 1)

private def approxOpenUnion (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  ⋃ n : ℕ, approxOpenInterval e w n k

private def approxBaireSet (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) : Set ℝ :=
  ⋂ k : ℕ, approxOpenUnion e w k

private lemma approxBaireSet_subset_Ioo (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) :
    approxBaireSet e w ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  have hx0 : x ∈ approxOpenUnion e w 0 := Set.mem_iInter.mp hx 0
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx0
  have hq1 : ((e n : ℚ) : ℝ) < 1 := by exact_mod_cast (e n).2.2
  exact ⟨by linarith [hn.1], lt_of_lt_of_le hn.2 (min_le_right _ _)⟩

private lemma approxBaireSet_subset_singularSet (e : ℕ ≃ RatUnit) {w : ℕ → ℝ}
    (hw : IsPosUnitWeights w) : approxBaireSet e w ⊆ singularSet e w := by
  intro x hx
  have hx_oo := approxBaireSet_subset_Ioo e w hx
  refine ⟨⟨hx_oo.1.le, hx_oo.2.le⟩, ?_⟩
  let S : Set ℕ := {n : ℕ | ∃ k : ℕ, x ∈ approxOpenInterval e w n k}
  have hS_inf : S.Infinite := by
    by_contra hfin
    have hfin' : S.Finite := Set.not_infinite.mp hfin
    have : Finite S := hfin'.to_subtype
    have hex : ∀ k : ℕ, ∃ s : S, x ∈ approxOpenInterval e w s.1 k := by
      intro k
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx k)
      exact ⟨⟨n, k, hn⟩, hn⟩
    choose f hf using hex
    obtain ⟨s₀, hfib⟩ := Finite.exists_infinite_fiber f
    have hfreq : ∃ᶠ k : ℕ in atTop, f k = s₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hfib)
    obtain ⟨k₀, hk₀⟩ := s₀.2
    have hpos : 0 < x - (1 - ((e s₀.1 : ℚ) : ℝ)) := by linarith [hk₀.1]
    have htend_pow : Tendsto (fun k : ℕ ↦ (w s₀.1) ^ (2 * (k + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (w s₀.1) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (hw.nonneg s₀.1) (hw.lt_one s₀.1)
      have hmono : StrictMono (fun k : ℕ ↦ 2 * (k + 1)) := by
        intro a b hab
        change 2 * (a + 1) < 2 * (b + 1)
        omega
      exact h1.comp hmono.tendsto_atTop
    have htend : Tendsto (fun k : ℕ ↦ (w s₀.1) ^ (2 * (k + 1)) / 4) atTop (𝓝 0) := by
      simpa using htend_pow.div_const 4
    have hev : ∀ᶠ k : ℕ in atTop, (w s₀.1) ^ (2 * (k + 1)) / 4 <
        x - (1 - ((e s₀.1 : ℚ) : ℝ)) :=
      (tendsto_order.mp htend).2 _ hpos
    obtain ⟨k₁, hk₁_mem, hk₁_lt⟩ := (hfreq.and_eventually hev).exists
    have hmem1 : x ∈ approxOpenInterval e w s₀.1 k₁ := by
      have hfk : f k₁ = s₀ := hk₁_mem
      rw [← hfk]
      exact hf k₁
    have hlt2 : x < 1 - ((e s₀.1 : ℚ) : ℝ) + (w s₀.1) ^ (2 * (k₁ + 1)) / 4 :=
      lt_of_lt_of_le hmem1.2 (min_le_left _ _)
    linarith
  have hterm_ge : ∀ n ∈ S, (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) x) := by
    intro n ⟨k, hnk⟩
    have hpow : (w n) ^ (2 * (k + 1)) ≤ (w n) ^ 2 :=
      pow_le_pow_of_le_one (hw.nonneg n) (hw.le_one n) (by omega)
    have hx_sub : x ∈ Set.Ioo (1 - ((e n : ℚ) : ℝ))
        (1 - ((e n : ℚ) : ℝ) + (w n) ^ 2 / 4) :=
      ⟨hnk.1, lt_of_lt_of_le (lt_of_lt_of_le hnk.2 (min_le_left _ _)) (by linarith)⟩
    have hδ1 : (w n) ^ 2 / 4 ≤ 1 := by
      nlinarith [hw.nonneg n, hw.le_one n]
    have hfr := lt_fRat_of_mem_Ioo hδ1 hx_sub
    have hsqrt : Real.sqrt ((w n) ^ 2 / 4) = w n / 2 := by
      have heq : (w n) ^ 2 / 4 = (w n / 2) ^ 2 := by ring
      rw [heq, Real.sqrt_sq (by linarith [hw.nonneg n])]
    rw [hsqrt] at hfr
    have hprod : 1 / 2 < w n * fRat ((e n : ℚ) : ℝ) x := by
      have hmul := mul_lt_mul_of_pos_left hfr (hw.pos n)
      have hne : w n ≠ 0 := (hw.pos n).ne'
      have hsimp : w n * (1 / (4 * (w n / 2))) = 1 / 2 := by
        field_simp
        norm_num
      linarith
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [hhalf]
    exact ENNReal.ofReal_le_ofReal hprod.le
  rw [hStar_apply]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (r : ℝ))
  obtain ⟨F, hF_sub, hF_card⟩ := hS_inf.exists_subset_card_eq N
  have hsum_le : ∑ n ∈ F, (1 / 2 : ℝ≥0∞) ≤
      ∑' n : ℕ, ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) x) :=
    le_trans (Finset.sum_le_sum fun n hn ↦ hterm_ge n (hF_sub hn)) (sum_le_tsum F)
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hcard_eq : (∑ _ ∈ F, (1 / 2 : ℝ≥0∞)) = ENNReal.ofReal ((N : ℝ) / 2) := by
    rw [Finset.sum_const, hF_card, nsmul_eq_mul, hhalf, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  rw [hcard_eq] at hsum_le
  have hr_le : (r : ℝ≥0∞) ≤ ENNReal.ofReal ((N : ℝ) / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast]
    exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr
      (by exact_mod_cast (by linarith : (r : ℝ) * 2 ≤ N))
  exact hr_le.trans hsum_le

private lemma not_countable_approxBaireSet (e : ℕ ≃ RatUnit) {w : ℕ → ℝ}
    (hw : IsPosUnitWeights w) : ¬ (approxBaireSet e w).Countable := by
  let X := Set.Ioo (0 : ℝ) 1
  have : BaireSpace X := isOpen_Ioo.baireSpace
  have : Nonempty X := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let U : ℕ → Set X := fun k ↦ {y : X | (y : ℝ) ∈ approxOpenUnion e w k}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦
    (isOpen_iUnion fun _ ↦ isOpen_Ioo).preimage continuous_subtype_val
  have hU_dense : ∀ k : ℕ, Dense (U k) := by
    intro k
    rw [Metric.dense_iff]
    intro y r hr
    let a := max (0 : ℝ) ((y : ℝ) - r)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hab : a < (y : ℝ) := max_lt y.2.1 (by linarith)
    obtain ⟨n, hn⟩ := exists_ratUnit_one_sub_mem_Ioo e ha0 y.2.2.le hab
    let q' := 1 - ((e n : ℚ) : ℝ)
    let c := min (y : ℝ) (min (q' + (w n) ^ (2 * (k + 1)) / 4) 1)
    have hq'_lt_c : q' < c := by
      refine lt_min hn.2 (lt_min ?_ ?_)
      · have hpos : 0 < (w n) ^ (2 * (k + 1)) / 4 := by positivity [hw.pos n]
        linarith
      · have hq0 : (0 : ℝ) < ((e n : ℚ) : ℝ) := by exact_mod_cast (e n).2.1
        dsimp only [q']
        linarith
    let z_val := (q' + c) / 2
    have hz_in_I : z_val ∈ approxOpenInterval e w n k := by
      refine ⟨by dsimp only [z_val]; linarith, ?_⟩
      have hc_le : c ≤ min (q' + (w n) ^ (2 * (k + 1)) / 4) 1 := min_le_right _ _
      dsimp only [z_val, q'] at *
      linarith
    have hz_oo : z_val ∈ Set.Ioo (0 : ℝ) 1 := by
      have hq1 : ((e n : ℚ) : ℝ) < 1 := by exact_mod_cast (e n).2.2
      exact ⟨by linarith [hz_in_I.1], lt_of_lt_of_le hz_in_I.2 (min_le_right _ _)⟩
    let z : X := ⟨z_val, hz_oo⟩
    refine ⟨z, ?_, Set.mem_iUnion.mpr ⟨n, hz_in_I⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have ha_le : (y : ℝ) - r ≤ a := le_max_right _ _
    have hc_le_y : c ≤ (y : ℝ) := min_le_left _ _
    have hzv : (z : ℝ) = (q' + c) / 2 := rfl
    rw [hzv]
    constructor <;> linarith [hn.1]
  have hV_dense : Dense (⋂ k : ℕ, U k) := dense_iInter_of_isOpen_nat hU_open hU_dense
  have hV_gdelta : IsGδ (⋂ k : ℕ, U k) := IsGδ.iInter_of_isOpen hU_open
  have hV_not_meagre : ¬ IsMeagre (⋂ k : ℕ, U k) :=
    not_isMeagre_of_isGδ_of_dense hV_gdelta hV_dense
  intro hcnt
  have hV_cnt : (⋂ k : ℕ, U k).Countable := by
    have hpre : (⋂ k : ℕ, U k) = Subtype.val ⁻¹' approxBaireSet e w := by
      ext y; simp [U, approxBaireSet]
    rw [hpre]
    exact hcnt.preimage Subtype.val_injective
  have hsing_nd : ∀ y : X, IsNowhereDense ({y} : Set X) := by
    intro y
    rw [IsNowhereDense, isClosed_singleton.closure_eq]
    by_contra hne
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hopen_im : IsOpen (Subtype.val '' interior ({y} : Set X)) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen_im z.1 ⟨z, hz, rfl⟩
    have hmem_ball : z.1 + r / 2 ∈ Subtype.val '' interior ({y} : Set X) := by
      refine hr_ball ?_
      rw [Metric.mem_ball, Real.dist_eq, show z.1 + r / 2 - z.1 = r / 2 by ring,
        abs_of_pos (by linarith)]
      linarith
    rcases hmem_ball with ⟨w, hw_int, hw_eq⟩
    have hwy : w = y := Set.mem_singleton_iff.mp (interior_subset hw_int)
    have hzy : z = y := Set.mem_singleton_iff.mp (interior_subset hz)
    subst hwy hzy
    linarith
  have hV_meagre : IsMeagre (⋂ k : ℕ, U k) := by
    have hunion : (⋂ k : ℕ, U k) = ⋃ y ∈ (⋂ k : ℕ, U k), ({y} : Set X) :=
      (Set.biUnion_of_singleton _).symm
    rw [hunion]
    exact isMeagre_biUnion hV_cnt fun y _ ↦ (hsing_nd y).isMeagre
  exact hV_not_meagre hV_meagre

/-- **Uncountability of the singular set**: for every enumeration `e : ℕ ≃ RatUnit` and every
positive unit-sum weight sequence `w`, `singularSet e w` is uncountable. -/
theorem not_countable_singularSet (e : ℕ ≃ RatUnit) {w : ℕ → ℝ} (hw : IsPosUnitWeights w) :
    ¬ (singularSet e w).Countable :=
  fun hcnt ↦ not_countable_approxBaireSet e hw
    (hcnt.mono (approxBaireSet_subset_singularSet e hw))

/-- Uncountability of the singular set for the Basel weight sequence. -/
theorem not_countable_singularSet_baselWeights (e : ℕ ≃ RatUnit) :
    ¬ (singularSet e baselWeights).Countable :=
  not_countable_singularSet e isPosUnitWeights_baselWeights

/-- Uncountability of the singular set for the dyadic weight sequence. -/
theorem not_countable_singularSet_dyadicWeights (e : ℕ ≃ RatUnit) :
    ¬ (singularSet e dyadicWeights).Countable :=
  not_countable_singularSet e isPosUnitWeights_dyadicWeights

/-! ### 4. Everywhere-Finite, Nowhere-Bounded Density `f^*` and Copula `C_{f^*}` -/

/-- The everywhere-finite density `f^* = h^* \mathbf{1}_{A^c}` obtained by zeroing `hStar` on
`singularSet e w`. -/
def fStar (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (u : ℝ) : ℝ := by
  classical
  exact if u ∈ singularSet e w then 0 else (hStar e w u).toReal

/-- Definitional unfolding of `fStar`. -/
theorem fStar_def (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (u : ℝ) :
    fStar e w u = @ite _ (u ∈ singularSet e w) (Classical.propDecidable _) 0
      (hStar e w u).toReal := by
  classical
  rfl

/-- Pointwise evaluation of `fStar`. -/
@[simp, grind =]
theorem fStar_apply (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (u : ℝ) :
    fStar e w u = @ite _ (u ∈ singularSet e w) (Classical.propDecidable _) 0
      (hStar e w u).toReal := by
  classical
  rfl

/-- `fStar e w` is Borel measurable. -/
theorem measurable_fStar (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) : Measurable (fStar e w) := by
  classical
  exact Measurable.ite (measurableSet_singularSet e w) measurable_const
    (measurable_hStar e w).ennreal_toReal

/-- `fStar e w u` is nonnegative everywhere. -/
theorem fStar_nonneg (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) (u : ℝ) : 0 ≤ fStar e w u := by
  classical
  rw [fStar_apply]
  split_ifs <;> positivity

/-- Away from `singularSet e w` on `[0, 1]`, `ENNReal.ofReal (fStar e w u)` agrees with
`hStar e w u`. -/
theorem ofReal_fStar_eq_hStar_of_notMem (e : ℕ ≃ RatUnit) (w : ℕ → ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hnot : u ∉ singularSet e w) :
    ENNReal.ofReal (fStar e w u) = hStar e w u := by
  classical
  have hne_top : hStar e w u ≠ ⊤ := fun htop ↦ hnot ⟨hu, htop⟩
  rw [fStar_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ENNReal.ofReal_toReal hne_top]

/-- `fStar e w` is a genuine univariate probability density in `ℱ_{[0, 1]}`. -/
theorem isUnitDensity_fStar (e : ℕ ≃ RatUnit) {w : ℕ → ℝ} (hw : IsPosUnitWeights w) :
    IsUnitDensity (fStar e w) := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_fStar e w, fun x _ ↦ fStar_nonneg e w x, ?_⟩
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (fStar e w x)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      hStar e w := by
    have hnull : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∉ singularSet e w := by
      rw [ae_iff]
      simp_rw [Classical.not_not]
      exact le_antisymm ((Measure.restrict_le_self (singularSet e w)).trans_eq
        (volume_singularSet_eq_zero e hw)) zero_le
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Icc] at hnull
    filter_upwards [hnull] with x hx hmem
    exact ofReal_fStar_eq_hStar_of_notMem e w hmem (hx hmem)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fStar e w :=
    Eventually.of_forall (fStar_nonneg e w)
  rw [integral_eq_lintegral_of_nonneg_ae hnn (measurable_fStar e w).aestronglyMeasurable,
    lintegral_congr_ae hae, lintegral_hStar_Icc e hw, ENNReal.toReal_one]

/-- **Nowhere boundedness of `fStar`**: for every open set `U ⊆ ℝ` meeting `[0, 1]`, the image
`fStar e w '' (U ∩ [0, 1])` is not bounded above. -/
theorem not_bddAbove_fStar_image (e : ℕ ≃ RatUnit) {w : ℕ → ℝ} (hw : IsPosUnitWeights w)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_ne : (U ∩ Set.Icc (0 : ℝ) 1).Nonempty) :
    ¬ BddAbove (fStar e w '' (U ∩ Set.Icc (0 : ℝ) 1)) := by
  classical
  rintro ⟨M, hM⟩
  obtain ⟨x₀, hx₀U, hx₀_icc⟩ := hU_ne
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  have hU_oo : (U ∩ Set.Ioo (0 : ℝ) 1).Nonempty := by
    let δ₀ := min (r₀ / 2) (1 / 4 : ℝ)
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
    have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right _ _
    have hδ₀_lt : δ₀ < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let y₀ := if x₀ ≤ 1 / 2 then x₀ + δ₀ else x₀ - δ₀
    refine ⟨y₀, hr₀_ball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      dsimp only [y₀]
      split_ifs with h
      · rw [show x₀ + δ₀ - x₀ = δ₀ by ring, abs_of_pos hδ₀_pos]; exact hδ₀_lt
      · rw [show x₀ - δ₀ - x₀ = -δ₀ by ring, abs_neg, abs_of_pos hδ₀_pos]; exact hδ₀_lt
    · dsimp only [y₀]
      split_ifs with h
      · exact ⟨by linarith [hx₀_icc.1], by linarith⟩
      · exact ⟨by linarith, by linarith [hx₀_icc.2]⟩
  obtain ⟨y, hyU, hy0, hy1⟩ := hU_oo
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hU_open y hyU
  let r := min r₁ (min y (1 - y))
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hy0 (by linarith))
  have hr_le_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_le_y : r ≤ y := (min_le_right r₁ (min y (1 - y))).trans (min_le_left y (1 - y))
  have hr_le_1y : r ≤ 1 - y := (min_le_right r₁ (min y (1 - y))).trans (min_le_right y (1 - y))
  have hsub_U : Set.Ioo (y - r) (y + r) ⊆ U ∩ Set.Ioo (0 : ℝ) 1 := by
    intro z hz
    refine ⟨hr₁_ball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨n, hn⟩ := exists_ratUnit_one_sub_mem_Ioo e (a := y - r) (b := y)
    (by linarith) hy1.le (by linarith)
  let q' := 1 - ((e n : ℚ) : ℝ)
  have hq'_gt : y - r < q' := hn.1
  have hq'_lt : q' < y := hn.2
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ := min (min (y + r - q') 1) ((w n / (4 * M')) ^ 2 / 2)
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min (by linarith) zero_lt_one) ?_
    have hw_pos := hw.pos n
    positivity
  have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_yr : δ ≤ y + r - q' := (min_le_left _ _).trans (min_le_left _ _)
  have hnonempty_diff : (Set.Ioo q' (q' + δ) \ singularSet e w).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hvol_le : volume (Set.Ioo q' (q' + δ)) ≤ volume (singularSet e w) :=
      measure_mono hemp
    rw [Real.volume_Ioo, show q' + δ - q' = δ by ring, volume_singularSet_eq_zero e hw] at hvol_le
    exact not_lt_of_ge hvol_le (ENNReal.ofReal_pos.mpr hδ_pos)
  obtain ⟨x, hx_oo, hx_not_sing⟩ := hnonempty_diff
  have hx_in_sub : x ∈ U ∩ Set.Icc (0 : ℝ) 1 := by
    have hx_yr : x ∈ Set.Ioo (y - r) (y + r) :=
      ⟨by linarith [hx_oo.1], by linarith [hx_oo.2]⟩
    have hx_uoo := hsub_U hx_yr
    exact ⟨hx_uoo.1, hx_uoo.2.1.le, hx_uoo.2.2.le⟩
  have hfr := lt_fRat_of_mem_Ioo hδ_le_1 hx_oo
  have hδ_lt_sq : δ < (w n / (4 * M')) ^ 2 := by
    have hle : δ ≤ (w n / (4 * M')) ^ 2 / 2 := min_le_right _ _
    have hpos_sq : 0 < (w n / (4 * M')) ^ 2 := by
      have hw_pos := hw.pos n
      positivity
    linarith
  have hnn : 0 ≤ w n / (4 * M') := by
    have hw_pos := hw.pos n
    positivity
  have hsqrt_lt : Real.sqrt δ < w n / (4 * M') := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt hδ_pos.le hδ_lt_sq
  have hM'_lt : M' < w n / (4 * Real.sqrt δ) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt (show (0 : ℝ) < 4 * M' by positivity)
    have hsimp : 4 * M' * (w n / (4 * M')) = w n := by
      field_simp
    linarith
  have hprod_gt : M < w n * fRat ((e n : ℚ) : ℝ) x := by
    have hmul := mul_lt_mul_of_pos_left hfr (hw.pos n)
    have hsimp : w n * (1 / (4 * Real.sqrt δ)) = w n / (4 * Real.sqrt δ) := by ring
    linarith [le_max_left M 1]
  have hne_top : hStar e w x ≠ ⊤ := fun htop ↦ hx_not_sing ⟨hx_in_sub.2, htop⟩
  have hle_hstar : ENNReal.ofReal (w n * fRat ((e n : ℚ) : ℝ) x) ≤ hStar e w x :=
    le_tsum (fun k : ℕ ↦ ENNReal.ofReal (w k * fRat ((e k : ℚ) : ℝ) x)) n
  have hle_fstar : w n * fRat ((e n : ℚ) : ℝ) x ≤ fStar e w x := by
    rw [fStar_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_not_sing)]
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_hstar
  have hmem_im : fStar e w x ∈ fStar e w '' (U ∩ Set.Icc (0 : ℝ) 1) := ⟨x, hx_in_sub, rfl⟩
  linarith [hM hmem_im]

/-- The pathological `d`-dimensional copula `C_{f^*}` (`d ≥ 2`) generated by `fStar e w`. -/
def pathologicalCopula (d : ℕ) (hd : 2 ≤ d) (e : ℕ ≃ RatUnit) (w : ℕ → ℝ)
    (hw : IsPosUnitWeights w) : MultivariateCopula d :=
  copulaOfDensity d hd (fStar e w) (isUnitDensity_fStar e hw)

/-- Definitional unfolding of `pathologicalCopula`. -/
theorem pathologicalCopula_def (d : ℕ) (hd : 2 ≤ d) (e : ℕ ≃ RatUnit) (w : ℕ → ℝ)
    (hw : IsPosUnitWeights w) :
    pathologicalCopula d hd e w hw =
      copulaOfDensity d hd (fStar e w) (isUnitDensity_fStar e hw) :=
  (rfl)

/-- Pointwise evaluation of `pathologicalCopula`. -/
@[simp, grind =]
theorem pathologicalCopula_apply (d : ℕ) (hd : 2 ≤ d) (e : ℕ ≃ RatUnit) (w : ℕ → ℝ)
    (hw : IsPosUnitWeights w) (u : Fin d → unitInterval) :
    pathologicalCopula d hd e w hw u =
      (copulaMeasure d (fStar e w)).real (Set.univ.pi fun j ↦ Set.Iic (u j : ℝ)) :=
  copulaOfDensity_apply d hd (fStar e w) (isUnitDensity_fStar e hw) u

/-- The probability measure of `pathologicalCopula d hd e w hw` is `copulaMeasure d (fStar e w)`. -/
theorem measure_pathologicalCopula {d : ℕ} [NeZero d] (hd : 2 ≤ d) (e : ℕ ≃ RatUnit)
    (w : ℕ → ℝ) (hw : IsPosUnitWeights w) :
    (pathologicalCopula d hd e w hw).measure = copulaMeasure d (fStar e w) :=
  measure_copulaOfDensity hd (isUnitDensity_fStar e hw)

/-- **Everywhere-unbounded copula density**: for every `d ≥ 2`, every enumeration
`e : ℕ ≃ RatUnit`, every positive unit-sum weight sequence `w`, and every nonempty open subset
`U ⊆ [0, 1]^d`, the cyclic copula density `copulaDensity (fStar e w)` is unbounded above on `U`. -/
theorem not_bddAbove_copulaDensity_fStar {d : ℕ} (hd : 2 ≤ d) (e : ℕ ≃ RatUnit)
    {w : ℕ → ℝ} (hw : IsPosUnitWeights w) {U : Set (Fin d → unitInterval)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ BddAbove (copulaDensity (fStar e w) '' U) := by
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open u₀ hu₀
  let δ₀ := min (r / 2) (1 / 4 : ℝ)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right _ _
  have hδ₀_lt : δ₀ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let v₀ : Fin d → unitInterval := fun j ↦
    if h : (u₀ j : ℝ) ≤ 1 / 2 then
      ⟨(u₀ j : ℝ) + δ₀, ⟨by linarith [unitInterval.nonneg (u₀ j)], by linarith⟩⟩
    else
      ⟨(u₀ j : ℝ) - δ₀, ⟨by linarith, by linarith [unitInterval.le_one (u₀ j)]⟩⟩
  have hv₀_oo : ∀ j : Fin d, (v₀ j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    dsimp only [v₀]
    split_ifs with h
    · exact ⟨by linarith [unitInterval.nonneg (u₀ j)], by linarith⟩
    · exact ⟨by linarith, by linarith [unitInterval.le_one (u₀ j)]⟩
  have hv₀_dist : ∀ j : Fin d, |(v₀ j : ℝ) - (u₀ j : ℝ)| = δ₀ := by
    intro j
    dsimp only [v₀]
    split_ifs with h
    · rw [show (u₀ j : ℝ) + δ₀ - (u₀ j : ℝ) = δ₀ by ring, abs_of_pos hδ₀_pos]
    · rw [show (u₀ j : ℝ) - δ₀ - (u₀ j : ℝ) = -δ₀ by ring, abs_neg, abs_of_pos hδ₀_pos]
  let i₀ : Fin d := ⟨0, by omega⟩
  let ε := min (min (r - δ₀) (v₀ i₀ : ℝ)) (1 - (v₀ i₀ : ℝ))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by linarith) (hv₀_oo i₀).1) (by linarith [(hv₀_oo i₀).2])
  let S : ℝ := ∑ j ∈ Finset.univ.erase i₀, (v₀ j : ℝ)
  let s₀ : ℝ := (v₀ i₀ : ℝ) + S
  let m : ℤ := ⌊s₀⌋
  have hm_le : (m : ℝ) ≤ s₀ := Int.floor_le s₀
  have hs₀_lt : s₀ < (m : ℝ) + 1 := Int.lt_floor_add_one s₀
  let α := max (s₀ - ε) (m : ℝ)
  let β := min (s₀ + ε) ((m : ℝ) + 1)
  have hαβ : α < β := by
    refine max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have hm_le_α : (m : ℝ) ≤ α := le_max_right _ _
  have hβ_le_m1 : β ≤ (m : ℝ) + 1 := min_le_right _ _
  let V : Set ℝ := Set.Ioo (α - (m : ℝ)) (β - (m : ℝ))
  have hV_sub : V ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hV_ne : (V ∩ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨((α - m) + (β - m)) / 2, ⟨by linarith, by linarith⟩,
      hV_sub ⟨by linarith, by linarith⟩⟩
  have hsub_im : fStar e w '' (V ∩ Set.Icc (0 : ℝ) 1) ⊆ copulaDensity (fStar e w) '' U := by
    rintro _ ⟨x, ⟨hxV, _⟩, rfl⟩
    let s := x + (m : ℝ)
    have hs_oo : s ∈ Set.Ioo α β :=
      ⟨by dsimp only [s]; linarith [hxV.1], by dsimp only [s]; linarith [hxV.2]⟩
    let t := s - S
    have ht_oo : t ∈ Set.Ioo ((v₀ i₀ : ℝ) - ε) ((v₀ i₀ : ℝ) + ε) := by
      have hα_ge : s₀ - ε ≤ α := le_max_left _ _
      have hβ_le : β ≤ s₀ + ε := min_le_left _ _
      dsimp only [t, s₀] at *
      exact ⟨by linarith [hs_oo.1], by linarith [hs_oo.2]⟩
    have ht_01 : t ∈ Set.Icc (0 : ℝ) 1 := by
      have hε_le1 : ε ≤ (v₀ i₀ : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
      have hε_le2 : ε ≤ 1 - (v₀ i₀ : ℝ) := min_le_right _ _
      exact ⟨by linarith [ht_oo.1], by linarith [ht_oo.2]⟩
    let t_unit : unitInterval := ⟨t, ht_01⟩
    let u_t : Fin d → unitInterval := Function.update v₀ i₀ t_unit
    have hu_t_mem : u_t ∈ U := by
      refine hr_ball ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
      intro j
      rw [Subtype.dist_eq, Real.dist_eq]
      by_cases hj : j = i₀
      · rw [hj]
        have hupd : (u_t i₀ : ℝ) = t := by simp [u_t, t_unit]
        rw [hupd]
        have habs_t : |t - (v₀ i₀ : ℝ)| < ε :=
          abs_lt.mpr ⟨by linarith [ht_oo.1], by linarith [ht_oo.2]⟩
        have hε_le_r : ε ≤ r - δ₀ := (min_le_left _ _).trans (min_le_left _ _)
        calc
          |t - (u₀ i₀ : ℝ)| ≤ |t - (v₀ i₀ : ℝ)| + |(v₀ i₀ : ℝ) - (u₀ i₀ : ℝ)| :=
            abs_sub_le _ _ _
          _ < ε + δ₀ := by linarith [hv₀_dist i₀]
          _ ≤ r := by linarith
      · have hupd : (u_t j : ℝ) = (v₀ j : ℝ) := by simp [u_t, hj]
        rw [hupd, hv₀_dist j]
        exact hδ₀_lt
    have hsum_eq : (∑ j : Fin d, (u_t j : ℝ)) = x + (m : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hself : (u_t i₀ : ℝ) = t := by simp [u_t, t_unit]
      have herase : (∑ j ∈ Finset.univ.erase i₀, (u_t j : ℝ)) = S := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [u_t, Finset.ne_of_mem_erase hj]
      rw [hself, herase]
      dsimp only [t, s]
      ring
    have hfract : Int.fract (∑ j : Fin d, (u_t j : ℝ)) = x := by
      rw [hsum_eq, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith [hxV.1], by linarith [hxV.2]⟩]
    refine ⟨u_t, hu_t_mem, ?_⟩
    rw [copulaDensity_apply, hfract]
  exact fun hbdd ↦ not_bddAbove_fStar_image e hw isOpen_Ioo hV_ne (hbdd.mono hsub_im)

/-- Everywhere-unbounded copula density for the Basel weight sequence. -/
theorem not_bddAbove_copulaDensity_fStar_baselWeights {d : ℕ} (hd : 2 ≤ d) (e : ℕ ≃ RatUnit)
    {U : Set (Fin d → unitInterval)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ BddAbove (copulaDensity (fStar e baselWeights) '' U) :=
  not_bddAbove_copulaDensity_fStar hd e isPosUnitWeights_baselWeights hU_open hU_ne

/-- Everywhere-unbounded copula density for the dyadic weight sequence. -/
theorem not_bddAbove_copulaDensity_fStar_dyadicWeights {d : ℕ} (hd : 2 ≤ d) (e : ℕ ≃ RatUnit)
    {U : Set (Fin d → unitInterval)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ BddAbove (copulaDensity (fStar e dyadicWeights) '' U) :=
  not_bddAbove_copulaDensity_fStar hd e isPosUnitWeights_dyadicWeights hU_open hU_ne

end Papers.arxiv_2204_04336
