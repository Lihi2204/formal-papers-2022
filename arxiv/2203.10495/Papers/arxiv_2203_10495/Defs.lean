module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rastegar, Alex Roitershtein, "On a
   characterization of exponential and double exponential distributions", arXiv:2203.10495,
   https://arxiv.org/abs/2203.10495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Core Definitions, Partial-Fraction Weights, and Forward Identities

This module sets up the canonical definitions and algebraic partial-fraction identities for
`arXiv:2203.10495` (*On a characterization of exponential and double exponential distributions*):

* **Exponential and Laplace (double exponential) distributions**: `isExponentialLaw` and
  `isLaplaceLaw` stated on `ProbabilityTheory.expMeasure` and `TauCeti.Probability.laplaceMeasure`,
  together with equivalence between `isLaplaceLaw` and the symmetric exponential tail-mixture
  characterization `P(X > x) = (P(Y > x) + P(-Y > x)) / 2`.
* **Partial-fraction coefficients and index simplex**: `expWeight` and `laplaceWeight` (equation
  `(2)`), the nonnegative integer composition simplex `indexSimplex` (`W_{n,m}`, equation `(4)`),
  the moment non-degeneracy hypothesis `NonDegenerateWeights` (equation `(3)`), and the
  authors' conjecture `DropNonDegenerateWeightsConjecture` for `n ≥ 3`.
* **Partial-fraction and forward characteristic-function identities**: polynomial Lagrange
  interpolation proving `∏ k, (1 - μ k * z)⁻¹ = ∑ k, expWeight μ k * (1 - μ k * z)⁻¹`, yielding
  the functional equation `∏ k, φ (μ k * t) = ∑ k, θ k * φ (μ k * t)` for both exponential and
  Laplace random variables and for weighted sums of i.i.d. copies.

## Main declarations

* `Papers.arxiv_2203_10495.isExponentialLaw`, `Papers.arxiv_2203_10495.isLaplaceLaw`,
  `Papers.arxiv_2203_10495.isLaplaceLaw_iff_tail`.
* `Papers.arxiv_2203_10495.expWeight`, `Papers.arxiv_2203_10495.laplaceWeight`,
  `Papers.arxiv_2203_10495.laplaceWeight_eq_expWeight_sq`.
* `Papers.arxiv_2203_10495.indexSimplex`, `Papers.arxiv_2203_10495.mem_indexSimplex_iff`,
  `Papers.arxiv_2203_10495.NonDegenerateWeights`,
  `Papers.arxiv_2203_10495.DropNonDegenerateWeightsConjecture`.
* `Papers.arxiv_2203_10495.sum_expWeight_mul_prod_one_sub_eq_one`,
  `Papers.arxiv_2203_10495.sum_expWeight_eq_one`,
  `Papers.arxiv_2203_10495.prod_inv_one_sub_mul_eq_sum_expWeight`,
  `Papers.arxiv_2203_10495.charFun_expMeasure_prod_eq_sum`,
  `Papers.arxiv_2203_10495.charFun_laplaceMeasure_prod_eq_sum`,
  `Papers.arxiv_2203_10495.charFun_weightedSum_eq_prod`.

## Source correspondence

* `main.tex`:
  * Section 1 (, lines 236–240): `isExponentialLaw`, `isLaplaceLaw`,
    `isLaplaceLaw_iff_tail`.
  * Section 1 (`\eqref{theta}`, lines 253 & 290): `expWeight`, `laplaceWeight`,
    `laplaceWeight_eq_expWeight_sq`.
  * Section 1 (`\eqref{core}`, `\eqref{wi}`, lines 258–263): `indexSimplex`,
    `mem_indexSimplex_iff`, `NonDegenerateWeights`.
  * Section 1 (lines 270–277, 294–297): `prod_inv_one_sub_mul_eq_sum_expWeight`,
    `charFun_expMeasure_prod_eq_sum`, `charFun_laplaceMeasure_prod_eq_sum`,
    `charFun_weightedSum_eq_prod`.
  * Section 1 (`\begin{conj*}`, lines 312–314): `DropNonDegenerateWeightsConjecture`.

## Formalization Notes

None in this module (the sign convention for `λ = 1 / |E(X)|` in Theorem 1.1 is documented in
`Papers/arxiv_2203_10495/ExponentialCharacterization.lean` and `README.md#formalization-notes`).
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Polynomial

namespace Papers.arxiv_2203_10495

/-- A real random variable `X` belongs to the exponential family `ℰ` if `X ~ expMeasure lam` for
some rate parameter `lam > 0`. -/
def isExponentialLaw {Ω : Type*} {_mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ HasLaw X (expMeasure lam) P

/-- Definitional characterization of `isExponentialLaw`. -/
theorem isExponentialLaw_iff {Ω : Type*} {_mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → ℝ) :
    isExponentialLaw P X ↔ ∃ lam : ℝ, 0 < lam ∧ HasLaw X (expMeasure lam) P :=
  Iff.rfl

/-- A real random variable `X` belongs to the Laplace (double exponential) family `ℒ` if
`X ~ TauCeti.Probability.laplaceMeasure 0 lam⁻¹` for some rate parameter `lam > 0`. -/
def isLaplaceLaw {Ω : Type*} {_mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ HasLaw X (TauCeti.Probability.laplaceMeasure 0 lam⁻¹) P

/-- Definitional characterization of `isLaplaceLaw`. -/
theorem isLaplaceLaw_iff {Ω : Type*} {_mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → ℝ) :
    isLaplaceLaw P X ↔
      ∃ lam : ℝ, 0 < lam ∧ HasLaw X (TauCeti.Probability.laplaceMeasure 0 lam⁻¹) P :=
  Iff.rfl

/-- Equivalence between `isLaplaceLaw` and the symmetric exponential tail-mixture identity
`P(X > x) = (P(Y > x) + P(-Y > x)) / 2` for all `x ∈ ℝ`, where `Y ~ expMeasure lam`. -/
theorem isLaplaceLaw_iff_tail {Ω : Type*} {_mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    isLaplaceLaw P X ↔
      ∃ lam : ℝ, 0 < lam ∧ ∀ x : ℝ,
        P.real {ω | x < X ω} =
          ((expMeasure lam).real (Set.Ioi x) + (expMeasure lam).real (Set.Iio (-x))) / 2 := by
  have hdisj1 : ∀ y : ℝ, Disjoint (Set.Iio y) (Set.Ici y) := fun _ ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h2 h1
  have hdisj2 : ∀ y : ℝ, Disjoint (Set.Iic y) (Set.Ioi y) := fun _ ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1 h2
  have huniv_real : ∀ (ν : Measure ℝ), IsProbabilityMeasure ν → ν.real Set.univ = 1 := by
    intro ν _
    simp [Measure.real_def]
  have htail_eq : ∀ (lam x : ℝ), 0 < lam →
      (TauCeti.Probability.laplaceMeasure 0 lam⁻¹).real (Set.Ioi x) =
        ((expMeasure lam).real (Set.Ioi x) + (expMeasure lam).real (Set.Iio (-x))) / 2 := by
    intro lam x hlam
    have hb : 0 < lam⁻¹ := inv_pos.mpr hlam
    have hexp_prob : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    have hlap_prob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 lam⁻¹) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
    have hIio : (expMeasure lam).real (Set.Iio (-x)) = cdf (expMeasure lam) (-x) := by
      have hsing : (expMeasure lam).real {-x} = 0 := by
        have h0 : (expMeasure lam) {-x} = 0 := by
          rw [TauCeti.Probability.expMeasure_eq_withDensity,
            withDensity_apply _ (measurableSet_singleton (-x))]
          exact setLIntegral_measure_zero _ _ (by simp)
        rw [Measure.real_def, h0, ENNReal.toReal_zero]
      have hdecomp : Set.Iic (-x) = Set.Iio (-x) ∪ {-x} := by
        ext y
        simp [le_iff_lt_or_eq]
      rw [cdf_eq_real, hdecomp, measureReal_union (by simp) (measurableSet_singleton (-x)),
        hsing, add_zero]
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hcompl_lap : (TauCeti.Probability.laplaceMeasure 0 lam⁻¹).real (Set.Ioi x) =
          1 - (TauCeti.Probability.laplaceMeasure 0 lam⁻¹).real (Set.Iic x) := by
        have hu : (TauCeti.Probability.laplaceMeasure 0 lam⁻¹).real (Set.Iic x) +
            (TauCeti.Probability.laplaceMeasure 0 lam⁻¹).real (Set.Ioi x) = 1 := by
          rw [← measureReal_union (hdisj2 x) measurableSet_Ioi, Set.Iic_union_Ioi,
            huniv_real _ hlap_prob]
        linarith
      rw [hcompl_lap, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb hx_neg.le,
        TauCeti.Probability.measureReal_Ioi_expMeasure hlam x, hIio, cdf_expMeasure_eq hlam (-x)]
      split_ifs with h1 h2
      · linarith
      · linarith
      · have hdiv : (x - 0) / lam⁻¹ = x * lam := by
          rw [sub_zero, div_inv_eq_mul]
        have hneg : -(lam * -x) = x * lam := by ring
        rw [hdiv, hneg]
        ring
      · linarith
    · rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb le_rfl,
        TauCeti.Probability.measureReal_Ioi_expMeasure hlam 0, hIio, cdf_expMeasure_eq hlam (-0)]
      simp
    · rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hx_pos.le,
        TauCeti.Probability.measureReal_Ioi_expMeasure hlam x, hIio, cdf_expMeasure_eq hlam (-x)]
      split_ifs with h1 h2
      · linarith
      · have hdiv : -(x - 0) / lam⁻¹ = -(lam * x) := by
          rw [sub_zero, div_inv_eq_mul]
          ring
        rw [hdiv]
        ring
      · linarith
      · linarith
  have hreal_Ioi : ∀ x : ℝ, P.real {ω | x < X ω} = (P.map X).real (Set.Ioi x) := by
    intro x
    have hset : {ω | x < X ω} = X ⁻¹' Set.Ioi x := rfl
    rw [hset, Measure.real_def, Measure.real_def, Measure.map_apply hX measurableSet_Ioi]
  constructor
  · rintro ⟨lam, hlam, hlaw⟩
    refine ⟨lam, hlam, fun x ↦ ?_⟩
    rw [hreal_Ioi x, hlaw.map_eq, htail_eq lam x hlam]
  · rintro ⟨lam, hlam, htail⟩
    have hb : 0 < lam⁻¹ := inv_pos.mpr hlam
    have hmap_prob : IsProbabilityMeasure (P.map X) :=
      ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hlap_prob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 lam⁻¹) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
    refine ⟨lam, hlam, ⟨hX.aemeasurable, ?_⟩⟩
    refine Measure.eq_of_cdf (P.map X) (TauCeti.Probability.laplaceMeasure 0 lam⁻¹)
      (StieltjesFunction.ext fun x ↦ ?_)
    rw [cdf_eq_real, cdf_eq_real]
    have h1 : (P.map X).real (Set.Iic x) + (P.map X).real (Set.Ioi x) = 1 := by
      rw [← measureReal_union (hdisj2 x) measurableSet_Ioi, Set.Iic_union_Ioi,
        huniv_real _ hmap_prob]
    have h2 : (TauCeti.Probability.laplaceMeasure 0 lam⁻¹).real (Set.Iic x) +
        (TauCeti.Probability.laplaceMeasure 0 lam⁻¹).real (Set.Ioi x) = 1 := by
      rw [← measureReal_union (hdisj2 x) measurableSet_Ioi, Set.Iic_union_Ioi,
        huniv_real _ hlap_prob]
    have hIoi_eq : (P.map X).real (Set.Ioi x) =
        (TauCeti.Probability.laplaceMeasure 0 lam⁻¹).real (Set.Ioi x) := by
      rw [← hreal_Ioi x, htail x, htail_eq lam x hlam]
    linarith

/-- Partial-fraction weights `θ_k = ∏_{j ≠ k} μ_k / (μ_k - μ_j)` for the exponential
characterization. -/
noncomputable def expWeight {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase k, μ k / (μ k - μ j)

/-- Definitional unfolding lemma for `expWeight`. -/
theorem expWeight_def {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    expWeight μ k = ∏ j ∈ Finset.univ.erase k, μ k / (μ k - μ j) := by
  unfold expWeight
  rfl

/-- Partial-fraction weights `θ_k = ∏_{j ≠ k} μ_k^2 / (μ_k^2 - μ_j^2)` for the Laplace
characterization. -/
noncomputable def laplaceWeight {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase k, (μ k) ^ 2 / ((μ k) ^ 2 - (μ j) ^ 2)

@[simp]
theorem laplaceWeight_eq_expWeight_sq {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    laplaceWeight μ k = expWeight (fun j ↦ (μ j) ^ 2) k := by
  unfold laplaceWeight expWeight
  rfl

/-- The simplex `W_{n,m} = {k ∈ ℕ^n : ∑_{j=1}^n k_j = m}` of weak compositions of `m` into `n`
parts. -/
def indexSimplex (n m : ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.piAntidiag m

/-- Definitional unfolding lemma for `indexSimplex`. -/
theorem indexSimplex_def (n m : ℕ) : indexSimplex n m = Finset.univ.piAntidiag m := by
  unfold indexSimplex
  rfl

@[simp]
theorem mem_indexSimplex_iff {n m : ℕ} {k : Fin n → ℕ} :
    k ∈ indexSimplex n m ↔ ∑ j : Fin n, k j = m := by
  simp [indexSimplex, Finset.mem_piAntidiag]

/-- Non-degeneracy hypothesis `(3)` on the coefficients `μ_1, …, μ_n`: for every integer `m ≥ 2`,
the complete homogeneous symmetric polynomial `∑_{k ∈ W_{n,m}} ∏_j μ_j^{k_j}` differs from the
power sum `∑_k μ_k^m`. -/
def NonDegenerateWeights {n : ℕ} (μ : Fin n → ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∑ k ∈ indexSimplex n m, ∏ j : Fin n, μ j ^ (k j) ≠ ∑ j : Fin n, μ j ^ m

/-- Definitional characterization of `NonDegenerateWeights`. -/
theorem nonDegenerateWeights_iff {n : ℕ} (μ : Fin n → ℝ) :
    NonDegenerateWeights μ ↔
      ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ indexSimplex n m, ∏ j : Fin n, μ j ^ (k j) ≠ ∑ j : Fin n, μ j ^ m :=
  Iff.rfl

/-- Conjecture stated in Section 1 of `arXiv:2203.10495`: for `n ≥ 3`, condition
`NonDegenerateWeights μ` is an artifact of the proof and is not necessary for the exponential
characterization. -/
def DropNonDegenerateWeightsConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (μ : Fin n → ℝ), Function.Injective μ → (∀ k, μ k ≠ 0) →
    ∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ), Measurable X → ContDiffAt ℝ (⊤ : ℕ∞) (charFun (P.map X)) 0 →
      (∀ t : ℝ, ∏ k : Fin n, charFun (P.map X) (μ k * t) =
        ∑ k : Fin n, expWeight μ k * charFun (P.map X) (μ k * t)) →
      X =ᵐ[P] 0 ∨ ∃ lam : ℝ, 0 < lam ∧
        HasLaw (fun ω ↦ X ω * Real.sign (∫ ω', X ω' ∂P)) (expMeasure lam) P

/-- Polynomial Lagrange interpolation identity underlying the partial-fraction decomposition:
for distinct nonzero `μ_0, …, μ_{n-1}` (`0 < n`) and any `z : ℂ`,
`∑ k, expWeight μ k * ∏_{j ≠ k} (1 - μ_j * z) = 1`. -/
theorem sum_expWeight_mul_prod_one_sub_eq_one {n : ℕ} [Nonempty (Fin n)] {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) (z : ℂ) :
    ∑ k : Fin n, (expWeight μ k : ℂ) *
        ∏ j ∈ Finset.univ.erase k, (1 - (μ j : ℂ) * z) = 1 := by
  let P : ℂ[X] := ∑ k : Fin n, Polynomial.C (expWeight μ k : ℂ) *
    ∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (μ j : ℂ) * Polynomial.X)
  have heval_P : ∀ w : ℂ, P.eval w =
      ∑ k : Fin n, (expWeight μ k : ℂ) *
        ∏ j ∈ Finset.univ.erase k, (1 - (μ j : ℂ) * w) := by
    intro w
    dsimp [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_prod]
    simp [Polynomial.coe_evalRingHom]
  have hdeg : (P - 1).natDegree < n := by
    have hPdeg : P.natDegree ≤ n - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hcard : (Finset.univ.erase k).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      calc
        ∑ j ∈ Finset.univ.erase k, (1 - Polynomial.C (μ j : ℂ) * Polynomial.X).natDegree
            ≤ ∑ _j ∈ Finset.univ.erase k, 1 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact (Polynomial.natDegree_sub_le _ _).trans
                (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        _ = n - 1 := by simp [hcard]
    have hsub : (P - 1).natDegree ≤ n - 1 :=
      (Polynomial.natDegree_sub_le P 1).trans (max_le hPdeg (by simp))
    have hn : 0 < n := by
      have hc := Fintype.card_pos (α := Fin n)
      rwa [Fintype.card_fin] at hc
    omega
  let roots : Finset ℂ := Finset.univ.image (fun m : Fin n ↦ ((μ m)⁻¹ : ℂ))
  have hroots_card : roots.card = n := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin n
    · intro a b hab
      have hreal : (μ a)⁻¹ = (μ b)⁻¹ := Complex.ofReal_injective (by simpa using hab)
      exact hinj (inv_injective hreal)
  have heval : ∀ r ∈ roots, (P - 1).eval r = 0 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩
    rw [Polynomial.eval_sub, Polynomial.eval_one, sub_eq_zero, heval_P]
    rw [Finset.sum_eq_single m]
    · have hprod : ((expWeight μ m : ℂ) *
          ∏ j ∈ Finset.univ.erase m, (1 - (μ j : ℂ) * ((μ m)⁻¹ : ℂ))) = 1 := by
        rw [expWeight, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
        have hne_mj : μ m ≠ μ j := fun h ↦ hjm (hinj h.symm)
        have hm0 : (μ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ m)
        have hdiffC : (μ m : ℂ) - (μ j : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne hne_mj)
        push_cast
        field_simp [hm0, hdiffC]
      exact hprod
    · intro k _ hkm
      have hmem : m ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ m⟩
      have hzero : (1 - (μ m : ℂ) * ((μ m)⁻¹ : ℂ)) = 0 := by
        have hm0 : (μ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ m)
        field_simp [hm0]
        ring
      rw [Finset.prod_eq_zero hmem hzero, mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  have hP1 : P - 1 = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - 1) roots
      (fun r hr ↦ heval r hr) (hroots_card.symm ▸ hdeg)
  have hPz := congrArg (fun Q : ℂ[X] ↦ Q.eval z) (sub_eq_zero.mp hP1)
  simpa [heval_P] using hPz

/-- The partial-fraction weights sum to `1` whenever `n ≥ 1` and `μ_0, …, μ_{n-1}` are distinct
and nonzero. -/
theorem sum_expWeight_eq_one {n : ℕ} [Nonempty (Fin n)] {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) :
    ∑ k : Fin n, expWeight μ k = 1 := by
  have h := sum_expWeight_mul_prod_one_sub_eq_one hinj hμ 0
  simp only [mul_zero, sub_zero, Finset.prod_const_one, mul_one] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Partial-fraction identity for `∏_{k=1}^n (1 - μ_k z)^{-1}`. -/
theorem prod_inv_one_sub_mul_eq_sum_expWeight {n : ℕ} [Nonempty (Fin n)] {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) {z : ℂ}
    (hz : ∀ k : Fin n, 1 - (μ k : ℂ) * z ≠ 0) :
    ∏ k : Fin n, (1 - (μ k : ℂ) * z)⁻¹ =
      ∑ k : Fin n, (expWeight μ k : ℂ) * (1 - (μ k : ℂ) * z)⁻¹ := by
  have hpoly := sum_expWeight_mul_prod_one_sub_eq_one hinj hμ z
  have hprod_ne : (∏ j : Fin n, (1 - (μ j : ℂ) * z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j
  have hterm : ∀ k : Fin n,
      ((expWeight μ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (1 - (μ j : ℂ) * z)) /
        (∏ j : Fin n, (1 - (μ j : ℂ) * z)) =
      (expWeight μ k : ℂ) * (1 - (μ k : ℂ) * z)⁻¹ := by
    intro k
    have hsplit : ∏ j : Fin n, (1 - (μ j : ℂ) * z) =
        (1 - (μ k : ℂ) * z) * ∏ j ∈ Finset.univ.erase k, (1 - (μ j : ℂ) * z) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    have herase_ne : (∏ j ∈ Finset.univ.erase k, (1 - (μ j : ℂ) * z)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hz j
    rw [hsplit, mul_div_mul_right _ _ herase_ne, div_eq_mul_inv]
  calc
    ∏ k : Fin n, (1 - (μ k : ℂ) * z)⁻¹
        = 1 / ∏ j : Fin n, (1 - (μ j : ℂ) * z) := by
          rw [one_div, Finset.prod_inv_distrib]
    _ = (∑ k : Fin n, (expWeight μ k : ℂ) *
          ∏ j ∈ Finset.univ.erase k, (1 - (μ j : ℂ) * z)) /
          (∏ j : Fin n, (1 - (μ j : ℂ) * z)) := by rw [hpoly]
    _ = ∑ k : Fin n,
          ((expWeight μ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (1 - (μ j : ℂ) * z)) /
            (∏ j : Fin n, (1 - (μ j : ℂ) * z)) := Finset.sum_div _ _ _
    _ = ∑ k : Fin n, (expWeight μ k : ℂ) * (1 - (μ k : ℂ) * z)⁻¹ :=
          Finset.sum_congr rfl fun k _ ↦ hterm k

/-- Forward exponential characterization identity: the characteristic function of `expMeasure lam`
satisfies `∏_k φ(μ_k t) = ∑_k θ_k φ(μ_k t)` for all `t ∈ ℝ`. -/
theorem charFun_expMeasure_prod_eq_sum {n : ℕ} [Nonempty (Fin n)] {lam : ℝ} (hlam : 0 < lam)
    {μ : Fin n → ℝ} (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) (t : ℝ) :
    ∏ k : Fin n, charFun (expMeasure lam) (μ k * t) =
      ∑ k : Fin n, (expWeight μ k : ℂ) * charFun (expMeasure lam) (μ k * t) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hden_ne : ∀ k : Fin n, (lam : ℂ) - Complex.I * ((μ k * t : ℝ) : ℂ) ≠ 0 := fun k ↦
    Complex.ne_zero_of_re_pos (by simpa using hlam)
  have hden2_ne : ∀ k : Fin n, 1 - (μ k : ℂ) * (Complex.I * t / lam) ≠ 0 := by
    intro k h0
    apply hden_ne k
    field_simp [hlamC] at h0
    push_cast
    linear_combination h0
  have hcf : ∀ k : Fin n,
      charFun (expMeasure lam) (μ k * t) =
        (1 - (μ k : ℂ) * (Complex.I * t / lam))⁻¹ := by
    intro k
    rw [TauCeti.Probability.charFun_expMeasure hlam]
    have hd1 := hden_ne k
    have hd2 := hden2_ne k
    push_cast
    field_simp [hlamC, hd1, hd2]
  simp_rw [hcf]
  exact prod_inv_one_sub_mul_eq_sum_expWeight hinj hμ hden2_ne

/-- Forward Laplace characterization identity: the characteristic function of
`TauCeti.Probability.laplaceMeasure 0 lam⁻¹` satisfies
`∏_k φ(μ_k t) = ∑_k θ_k φ(μ_k t)` with `θ_k = laplaceWeight μ k` for all `t ∈ ℝ`. -/
theorem charFun_laplaceMeasure_prod_eq_sum {n : ℕ} [Nonempty (Fin n)] {lam : ℝ} (hlam : 0 < lam)
    {μ : Fin n → ℝ} (hinj : Function.Injective μ) (hμ : ∀ k, 0 < μ k) (t : ℝ) :
    ∏ k : Fin n, charFun (TauCeti.Probability.laplaceMeasure 0 lam⁻¹) (μ k * t) =
      ∑ k : Fin n, (laplaceWeight μ k : ℂ) *
        charFun (TauCeti.Probability.laplaceMeasure 0 lam⁻¹) (μ k * t) := by
  have hb : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hsq_inj : Function.Injective (fun k : Fin n ↦ (μ k) ^ 2) := by
    intro a b hab
    have habs : |μ a| = |μ b| := (sq_eq_sq_iff_abs_eq_abs (a := μ a) (b := μ b)).mp hab
    rw [abs_of_pos (hμ a), abs_of_pos (hμ b)] at habs
    exact hinj habs
  have hsq_ne : ∀ k : Fin n, (μ k) ^ 2 ≠ 0 := fun k ↦ pow_ne_zero 2 (hμ k).ne'
  have hcf : ∀ k : Fin n,
      charFun (TauCeti.Probability.laplaceMeasure 0 lam⁻¹) (μ k * t) =
        (1 - (((μ k) ^ 2 : ℝ) : ℂ) * (-((t : ℂ) ^ 2 / (lam : ℂ) ^ 2)))⁻¹ := by
    intro k
    rw [TauCeti.Probability.charFun_laplaceMeasure hb]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_div]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hlam.ne']
    ring
  simp_rw [hcf, laplaceWeight_eq_expWeight_sq]
  refine prod_inv_one_sub_mul_eq_sum_expWeight hsq_inj hsq_ne fun k h0 ↦ ?_
  have hpos : (0 : ℝ) < 1 + (μ k * t / lam) ^ 2 := by positivity
  have hc : ((1 + (μ k * t / lam) ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast at h0 ⊢
    linear_combination h0
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hc)

/-- Characteristic function of a linear combination `S = ∑_{k=1}^n μ_k X_k` of independent copies
of `X₀`. -/
theorem charFun_weightedSum_eq_prod {n : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k : Fin n, IdentDistrib (X k) X₀ P P)
    (μ : Fin n → ℝ) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ k : Fin n, μ k * X k ω)) t =
      ∏ k : Fin n, charFun (P.map X₀) (μ k * t) := by
  have hindep_scaled : iIndepFun (fun k ω ↦ μ k * X k ω) P :=
    hindep.comp (fun k (x : ℝ) ↦ μ k * x) fun k ↦ measurable_const_mul (μ k)
  have hmeas_scaled : ∀ k : Fin n, AEMeasurable (fun ω ↦ μ k * X k ω) P :=
    fun k ↦ (hident k).aemeasurable_fst.const_mul (μ k)
  have hcf_sum := congrFun (hindep_scaled.charFun_map_fun_sum_eq_prod hmeas_scaled) t
  rw [hcf_sum, Finset.prod_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmap_k : P.map (fun ω ↦ μ k * X k ω) = (P.map X₀).map (fun x : ℝ ↦ μ k * x) := by
    let g : Ω → ℝ := (hident k).aemeasurable_fst.mk (X k)
    have hg : Measurable g := (hident k).aemeasurable_fst.measurable_mk
    have hXg : X k =ᵐ[P] g := (hident k).aemeasurable_fst.ae_eq_mk
    have hm1 : P.map (fun ω ↦ μ k * X k ω) = P.map (fun ω ↦ μ k * g ω) :=
      Measure.map_congr (hXg.mono fun ω h ↦ by simp [h])
    have hm2 : P.map g = P.map X₀ := (Measure.map_congr hXg.symm).trans (hident k).map_eq
    rw [hm1, ← hm2]
    exact (Measure.map_map (μ := P) (measurable_const_mul (μ k)) hg).symm
  rw [hmap_k, charFun_apply_real,
    integral_map (measurable_const_mul (μ k)).aemeasurable (by fun_prop), charFun_apply_real]
  congr 1
  ext x
  push_cast
  ring_nf

end Papers.arxiv_2203_10495
