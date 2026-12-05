module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2211_08334.MainTheorem
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Papers.arxiv_2211_08334.AmiceBounds
import Papers.arxiv_2211_08334.ChromaticProducts
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

/-!
# Open-Unit-Bidisc Evaluation and Two-Variable Kronecker Logarithm Matrix

This module sets up the analytic foundation for the two-variable Kronecker remark in Section 5 of
Florian Sprung's `arXiv:2211.08334` (`distributions.tex:199-201`):
- convergence on the open unit bidisc (`OnOpenBidisc`) and bivariate evaluation `twoVarEvalAt`;
- the two-variable Kronecker logarithm matrix `twoVarLogMatrixApprox` and `twoVarLogMatrix`,
  scalar extension invariance, and root-of-unity evaluation;
- the two-variable root-of-unity sum formula `sum_rootsOfUnity_twoVarLogMatrix_eq` and its
  run-length and $\mathbb{C}_p$ specializations.

## Main declarations

- `Papers.«arxiv-2211.08334».OnOpenBidisc` and `Papers.«arxiv-2211.08334».twoVarEvalAt`:
  convergence and evaluation on the open unit bidisc.
- `Papers.«arxiv-2211.08334».twoVarLogMatrixApprox` and
  `Papers.«arxiv-2211.08334».twoVarLogMatrix`: finite-stage and limiting Kronecker logarithm
  matrices.
- `Papers.«arxiv-2211.08334».evalAt_twoVarLogMatrix_of_pow_eq_one` and
  `Papers.«arxiv-2211.08334».sum_rootsOfUnity_twoVarLogMatrix_eq`: root-of-unity evaluation and
  two-variable chromatic Kronecker sum formula.

## Source correspondence

- Section 5 (`arXiv:2211.08334`, p. 4, `Remarque`): Kronecker product of two-variable
  supersingular logarithm matrices and evaluation at pairs of $p$-power roots of unity.
-/

public section

open Filter Polynomial Matrix
open scoped Topology

namespace Papers.arxiv_2211_08334

open scoped Kronecker _root_.Papers.arxiv_2211_08334

/-! ### Open-unit-bidisc convergence and bivariate evaluation -/

section OpenBidisc

/-- A bivariate series over $K$ lies on the open unit bidisc if it is restricted at all
$r_1, r_2 \in (0, 1)$. -/
def OnOpenBidisc {K : Type*} [NormedField K] (F : MvPowerSeries (Fin 2) K) : Prop :=
  ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < 1 → 0 < r₂ → r₂ < 1 → F.IsRestricted ![r₁, r₂]

/-- Unfolding lemma for `OnOpenBidisc`. -/
theorem onOpenBidisc_iff {K : Type*} [NormedField K] (F : MvPowerSeries (Fin 2) K) :
    OnOpenBidisc F ↔
      ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < 1 → 0 < r₂ → r₂ < 1 → F.IsRestricted ![r₁, r₂] := Iff.rfl

/-- An open-unit-bidisc series is restricted on every closed bidisc inside `(0, 1)^2`. -/
theorem OnOpenBidisc.isRestricted {K : Type*} [NormedField K] {F : MvPowerSeries (Fin 2) K}
    (hF : OnOpenBidisc F) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hr₂ : 0 < r₂)
    (hr₂' : r₂ < 1) : F.IsRestricted ![r₁, r₂] :=
  (onOpenBidisc_iff F).mp hF r₁ r₂ hr₁ hr₁' hr₂ hr₂'

/-- An open-unit-bidisc series is restricted at any pair of Amice radii `(r_{h₁}, r_{h₂})`. -/
theorem OnOpenBidisc.isRestricted_amice {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    {F : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F) (h₁ h₂ : ℕ) :
    F.IsRestricted ![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂] :=
  hF.isRestricted (TauCeti.amiceRadius_pos h₁) (TauCeti.amiceRadius_lt_one h₁)
    (TauCeti.amiceRadius_pos h₂) (TauCeti.amiceRadius_lt_one h₂)

section BidiscAlgebra

variable {K : Type*} [NormedField K] {F G : MvPowerSeries (Fin 2) K}

@[simp] theorem onOpenBidisc_zero : OnOpenBidisc (0 : MvPowerSeries (Fin 2) K) :=
  fun r₁ r₂ _ _ _ _ ↦ MvPowerSeries.isRestricted_zero ![r₁, r₂]

@[simp] theorem onOpenBidisc_one : OnOpenBidisc (1 : MvPowerSeries (Fin 2) K) :=
  fun r₁ r₂ _ _ _ _ ↦ MvPowerSeries.isRestricted_one ![r₁, r₂]

@[simp] theorem onOpenBidisc_C (a : K) :
    OnOpenBidisc (MvPowerSeries.C a : MvPowerSeries (Fin 2) K) :=
  fun r₁ r₂ _ _ _ _ ↦ MvPowerSeries.isRestricted_C ![r₁, r₂] a

/-- Sums of open-unit-bidisc power series converge on the open unit bidisc. -/
theorem OnOpenBidisc.add (hF : OnOpenBidisc F) (hG : OnOpenBidisc G) : OnOpenBidisc (F + G) :=
  fun r₁ r₂ h₁ h₁' h₂ h₂' ↦ (hF r₁ r₂ h₁ h₁' h₂ h₂').add (hG r₁ r₂ h₁ h₁' h₂ h₂')

/-- Negations of open-unit-bidisc power series converge on the open unit bidisc. -/
theorem OnOpenBidisc.neg (hF : OnOpenBidisc F) : OnOpenBidisc (-F) :=
  fun r₁ r₂ h₁ h₁' h₂ h₂' ↦ (hF r₁ r₂ h₁ h₁' h₂ h₂').neg

/-- Differences of open-unit-bidisc power series converge on the open unit bidisc. -/
theorem OnOpenBidisc.sub (hF : OnOpenBidisc F) (hG : OnOpenBidisc G) : OnOpenBidisc (F - G) :=
  fun r₁ r₂ h₁ h₁' h₂ h₂' ↦ (hF r₁ r₂ h₁ h₁' h₂ h₂').sub (hG r₁ r₂ h₁ h₁' h₂ h₂')

/-- Scalar multiples of open-unit-bidisc power series converge on the open unit bidisc. -/
theorem OnOpenBidisc.smul (a : K) (hF : OnOpenBidisc F) : OnOpenBidisc (a • F) :=
  fun r₁ r₂ h₁ h₁' h₂ h₂' ↦ (hF r₁ r₂ h₁ h₁' h₂ h₂').smul a

/-- Products of open-unit-bidisc power series converge on the open unit bidisc. -/
theorem OnOpenBidisc.mul [IsUltrametricDist K] (hF : OnOpenBidisc F) (hG : OnOpenBidisc G) :
    OnOpenBidisc (F * G) :=
  fun r₁ r₂ h₁ h₁' h₂ h₂' ↦ (hF r₁ r₂ h₁ h₁' h₂ h₂').mul (hG r₁ r₂ h₁ h₁' h₂ h₂')

/-- Isometric scalar extensions preserve convergence on the open unit bidisc. -/
theorem OnOpenBidisc.map {L : Type*} [NormedField L] [NormedAlgebra K L] (hF : OnOpenBidisc F) :
    OnOpenBidisc (F.map (algebraMap K L)) :=
  fun r₁ r₂ h₁ h₁' h₂ h₂' ↦ MvPowerSeries.isRestricted_map ![r₁, r₂] (algebraMap K L) (C := 1)
    (fun x ↦ by simp [norm_algebraMap']) (hF r₁ r₂ h₁ h₁' h₂ h₂')

/-- Embedding a univariate series on the open unit disc along coordinate $i \in \{0, 1\}$. -/
theorem onOpenBidisc_toMvPowerSeries {f : PowerSeries K} (hf : f.OnOpenDisc 1) (i : Fin 2) :
    OnOpenBidisc (f.toMvPowerSeries i) := by
  classical
  intro r₁ r₂ hr₁₁ hr₁₂ hr₂₁ hr₂₂
  have h1d := (PowerSeries.isRestricted_iff _ _).mp ((PowerSeries.onOpenDisc_iff.mp hf)
    (![r₁, r₂] i) (by fin_cases i <;> assumption) (by fin_cases i <;> assumption))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ Filter.eventually_cofinite.mpr ?_
  have hfin : {n : ℕ | ε ≤ ‖f.coeff n‖ * (![r₁, r₂] i) ^ n}.Finite := by
    simpa [Filter.eventually_cofinite, not_lt] using h1d.eventually (gt_mem_nhds hε)
  refine (hfin.image (Finsupp.single i)).subset fun d hd ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt, Set.mem_image] at hd ⊢
  have hpos : 0 ≤ ‖MvPowerSeries.coeff d (f.toMvPowerSeries i)‖ * d.prod (![r₁, r₂] · ^ ·) :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ ↦
      pow_nonneg (by fin_cases j <;> simp [hr₁₁.le, hr₂₁.le]) _)
  rw [abs_of_nonneg hpos, PowerSeries.coeff_toMvPowerSeries] at hd
  split_ifs at hd with hs
  · refine ⟨d i, ?_, hs.symm⟩
    have hp : d.prod (![r₁, r₂] · ^ ·) = (![r₁, r₂] i) ^ d i := by
      conv_lhs => rw [hs]; exact Finsupp.prod_single_index (pow_zero _)
    rwa [hp] at hd
  · simp only [norm_zero, zero_mul] at hd; exact absurd hd hε.not_ge

end BidiscAlgebra

/-- Bivariate evaluation $F(t_1, t_2) = \sum_{d \in \mathbb{N}^2} c_d \, t_1^{d_0} t_2^{d_1}$. -/
noncomputable def twoVarEvalAt {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [TopologicalSpace A] (F : MvPowerSeries (Fin 2) K) (t₁ t₂ : A) : A :=
  ∑' d : Fin 2 →₀ ℕ, F.coeff d • (t₁ ^ d 0 * t₂ ^ d 1)

/-- Unfolding lemma for `twoVarEvalAt`. -/
theorem twoVarEvalAt_def {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [TopologicalSpace A] (F : MvPowerSeries (Fin 2) K) (t₁ t₂ : A) :
    twoVarEvalAt F t₁ t₂ = ∑' d : Fin 2 →₀ ℕ, F.coeff d • (t₁ ^ d 0 * t₂ ^ d 1) := by rfl

section BidiscEval

private lemma weightedEvalTerm_fin2_eq {K A : Type*} [NormedField K] [NormedField A]
    [NormedAlgebra K A] (F : MvPowerSeries (Fin 2) K) (t₁ t₂ : A) (d : Fin 2 →₀ ℕ) :
    TauCeti.Huber.weightedEvalTerm (algebraMap K A) ![t₁, t₂] F d =
      F.coeff d • (t₁ ^ d 0 * t₂ ^ d 1) := by
  rw [TauCeti.Huber.weightedEvalTerm_def, Fin.prod_univ_two, Algebra.smul_def]; rfl

private lemma isRestricted_bidisc_internal {K A : Type*} [NormedField K] [NormedField A]
    {F : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F) {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1)
    (ht₂ : ‖t₂‖ < 1) : F.IsRestricted ![max ‖t₁‖ (1 / 2), max ‖t₂‖ (1 / 2)] :=
  (onOpenBidisc_iff F).mp hF _ _ (by positivity) (max_lt ht₁ (by norm_num))
    (by positivity) (max_lt ht₂ (by norm_num))

variable {K A : Type*} [NormedField K] [NormedField A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra K A]

/-- On `OnOpenBidisc F` with `‖t₁‖, ‖t₂‖ < 1`, `twoVarEvalAt F t₁ t₂` equals
`MvPowerSeries.restrictedEval₂` at `![max ‖t₁‖ (1/2), max ‖t₂‖ (1/2)]`. -/
theorem twoVarEvalAt_eq_restrictedEval₂ [IsUltrametricDist K] {F : MvPowerSeries (Fin 2) K}
    (hF : OnOpenBidisc F) {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt F t₁ t₂ =
      MvPowerSeries.restrictedEval₂ (c := ![max ‖t₁‖ (1 / 2), max ‖t₂‖ (1 / 2)])
        (algebraMap K A) ![t₁, t₂] (fun x ↦ (norm_algebraMap' A x).le)
        (fun i ↦ by fin_cases i <;> simp)
        ⟨F, MvPowerSeries.IsRestricted.mem_subring.mpr
          (hF.isRestricted (by positivity) (max_lt ht₁ (by norm_num))
            (by positivity) (max_lt ht₂ (by norm_num)))⟩ := by
  rw [twoVarEvalAt_def, MvPowerSeries.restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]
  exact tsum_congr fun d ↦ (weightedEvalTerm_fin2_eq F t₁ t₂ d).symm

/-- Summability of the bivariate evaluation series on the open unit bidisc. -/
theorem OnOpenBidisc.summable_twoVarEvalAt {F : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F)
    {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    Summable fun d : Fin 2 →₀ ℕ ↦ F.coeff d • (t₁ ^ d 0 * t₂ ^ d 1) :=
  ((isRestricted_bidisc_internal hF ht₁ ht₂).summable_weightedEvalTerm (algebraMap K A) ![t₁, t₂]
    (fun x ↦ (norm_algebraMap' A x).le) (fun i ↦ by fin_cases i <;> simp)).congr
    fun d ↦ weightedEvalTerm_fin2_eq F t₁ t₂ d

/-- `HasSum` witness for `twoVarEvalAt` on the open unit bidisc. -/
theorem OnOpenBidisc.hasSum_twoVarEvalAt {F : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F)
    {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    HasSum (fun d : Fin 2 →₀ ℕ ↦ F.coeff d • (t₁ ^ d 0 * t₂ ^ d 1)) (twoVarEvalAt F t₁ t₂) :=
  (hF.summable_twoVarEvalAt ht₁ ht₂).hasSum

omit [IsUltrametricDist A] [CompleteSpace A] in
@[simp] theorem twoVarEvalAt_zero (t₁ t₂ : A) :
    twoVarEvalAt (0 : MvPowerSeries (Fin 2) K) t₁ t₂ = 0 := by simp [twoVarEvalAt_def]

omit [IsUltrametricDist A] [CompleteSpace A] in
@[simp] theorem twoVarEvalAt_one (t₁ t₂ : A) :
    twoVarEvalAt (1 : MvPowerSeries (Fin 2) K) t₁ t₂ = 1 := by
  classical
  rw [twoVarEvalAt_def, tsum_eq_single 0 fun d hd ↦ by simp [MvPowerSeries.coeff_one, hd]]; simp

omit [IsUltrametricDist A] [CompleteSpace A] in
@[simp] theorem twoVarEvalAt_C (a : K) (t₁ t₂ : A) :
    twoVarEvalAt (MvPowerSeries.C a) t₁ t₂ = algebraMap K A a := by
  classical
  rw [twoVarEvalAt_def, tsum_eq_single 0 fun d hd ↦ by simp [MvPowerSeries.coeff_C, hd]]
  simp [Algebra.smul_def]

/-- Additivity of `twoVarEvalAt` on the open unit bidisc. -/
theorem twoVarEvalAt_add [IsUltrametricDist K] {F G : MvPowerSeries (Fin 2) K}
    (hF : OnOpenBidisc F) (hG : OnOpenBidisc G) {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt (F + G) t₁ t₂ = twoVarEvalAt F t₁ t₂ + twoVarEvalAt G t₁ t₂ := by
  rw [twoVarEvalAt_eq_restrictedEval₂ (hF.add hG) ht₁ ht₂,
    twoVarEvalAt_eq_restrictedEval₂ hF ht₁ ht₂, twoVarEvalAt_eq_restrictedEval₂ hG ht₁ ht₂,
    ← map_add]; rfl

/-- Negation compatibility of `twoVarEvalAt` on the open unit bidisc. -/
theorem twoVarEvalAt_neg [IsUltrametricDist K] {F : MvPowerSeries (Fin 2) K}
    (hF : OnOpenBidisc F) {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt (-F) t₁ t₂ = -twoVarEvalAt F t₁ t₂ := by
  rw [twoVarEvalAt_eq_restrictedEval₂ hF.neg ht₁ ht₂,
    twoVarEvalAt_eq_restrictedEval₂ hF ht₁ ht₂, ← map_neg]; rfl

/-- Subtraction compatibility of `twoVarEvalAt` on the open unit bidisc. -/
theorem twoVarEvalAt_sub [IsUltrametricDist K] {F G : MvPowerSeries (Fin 2) K}
    (hF : OnOpenBidisc F) (hG : OnOpenBidisc G) {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt (F - G) t₁ t₂ = twoVarEvalAt F t₁ t₂ - twoVarEvalAt G t₁ t₂ := by
  rw [twoVarEvalAt_eq_restrictedEval₂ (hF.sub hG) ht₁ ht₂,
    twoVarEvalAt_eq_restrictedEval₂ hF ht₁ ht₂, twoVarEvalAt_eq_restrictedEval₂ hG ht₁ ht₂,
    ← map_sub]; rfl

/-- Scalar linearity of `twoVarEvalAt` on the open unit bidisc. -/
theorem twoVarEvalAt_smul [IsUltrametricDist K] (a : K) {F : MvPowerSeries (Fin 2) K}
    (hF : OnOpenBidisc F) {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt (a • F) t₁ t₂ = a • twoVarEvalAt F t₁ t₂ := by
  rw [twoVarEvalAt_eq_restrictedEval₂ (hF.smul a) ht₁ ht₂,
    twoVarEvalAt_eq_restrictedEval₂ hF ht₁ ht₂]
  have hcoe : (⟨a • F, MvPowerSeries.IsRestricted.mem_subring.mpr
      (isRestricted_bidisc_internal (hF.smul a) ht₁ ht₂)⟩ :
        MvPowerSeries.IsRestricted.subring ![max ‖t₁‖ (1 / 2), max ‖t₂‖ (1 / 2)]) =
      algebraMap K _ a * ⟨F, MvPowerSeries.IsRestricted.mem_subring.mpr
        (isRestricted_bidisc_internal hF ht₁ ht₂)⟩ := by
    ext d
    simp [MvPowerSeries.coeff_C_mul]
  rw [hcoe, map_mul, MvPowerSeries.restrictedEval₂_algebraMap, Algebra.smul_def]

/-- Multiplicativity of `twoVarEvalAt` on the open unit bidisc. -/
theorem twoVarEvalAt_mul [IsUltrametricDist K] {F G : MvPowerSeries (Fin 2) K}
    (hF : OnOpenBidisc F) (hG : OnOpenBidisc G) {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt (F * G) t₁ t₂ = twoVarEvalAt F t₁ t₂ * twoVarEvalAt G t₁ t₂ := by
  rw [twoVarEvalAt_eq_restrictedEval₂ (hF.mul hG) ht₁ ht₂,
    twoVarEvalAt_eq_restrictedEval₂ hF ht₁ ht₂, twoVarEvalAt_eq_restrictedEval₂ hG ht₁ ht₂,
    ← map_mul]; rfl

omit [IsUltrametricDist A] [CompleteSpace A] in
/-- Scalar extension compatibility of `twoVarEvalAt`. -/
theorem twoVarEvalAt_map {L : Type*} [NormedField L] [NormedAlgebra K L] [NormedAlgebra L A]
    [IsScalarTower K L A] (F : MvPowerSeries (Fin 2) K) (t₁ t₂ : A) :
    twoVarEvalAt (F.map (algebraMap K L)) t₁ t₂ = twoVarEvalAt F t₁ t₂ := by
  simp only [twoVarEvalAt_def, MvPowerSeries.coeff_map, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply K L A]

private lemma twoVarEvalAt_toMvPowerSeries_aux {f : PowerSeries K} (hf : f.OnOpenDisc 1)
    {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) (i : Fin 2) :
    twoVarEvalAt (f.toMvPowerSeries i) t₁ t₂ = f.evalAt (![t₁, t₂] i) := by
  classical
  let term : (Fin 2 →₀ ℕ) → A := fun d ↦ (f.toMvPowerSeries i).coeff d • (t₁ ^ d 0 * t₂ ^ d 1)
  have hcomp : HasSum (term ∘ Finsupp.single i) (f.evalAt (![t₁, t₂] i)) :=
    (hf.hasSum_evalAt (by fin_cases i <;> assumption)).congr_fun fun n ↦ by
      fin_cases i <;> simp [term, PowerSeries.coeff_toMvPowerSeries]
  exact ((onOpenBidisc_toMvPowerSeries hf i).hasSum_twoVarEvalAt ht₁ ht₂).unique
    (((Finsupp.single_injective i).hasSum_iff fun d hd ↦ by
      simp [PowerSeries.coeff_toMvPowerSeries, show d ≠ Finsupp.single i (d i) from
        fun h ↦ hd ⟨d i, h.symm⟩]).mp hcomp)

/-- Evaluating a univariate series embedded along coordinate `0` at `(t₁, t₂)`. -/
theorem twoVarEvalAt_toMvPowerSeries_zero {f : PowerSeries K} (hf : f.OnOpenDisc 1)
    {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt (f.toMvPowerSeries 0) t₁ t₂ = f.evalAt t₁ :=
  twoVarEvalAt_toMvPowerSeries_aux hf ht₁ ht₂ 0

/-- Evaluating a univariate series embedded along coordinate `1` at `(t₁, t₂)`. -/
theorem twoVarEvalAt_toMvPowerSeries_one {g : PowerSeries K} (hg : g.OnOpenDisc 1)
    {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt (g.toMvPowerSeries 1) t₁ t₂ = g.evalAt t₂ :=
  twoVarEvalAt_toMvPowerSeries_aux hg ht₁ ht₂ 1

/-- Multiplicative evaluation of a pure tensor product $f(T_1) g(T_2)$. -/
theorem twoVarEvalAt_toMvPowerSeries_mul [IsUltrametricDist K] {f g : PowerSeries K}
    (hf : f.OnOpenDisc 1) (hg : g.OnOpenDisc 1) {t₁ t₂ : A} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    twoVarEvalAt (f.toMvPowerSeries 0 * g.toMvPowerSeries 1) t₁ t₂ =
      f.evalAt t₁ * g.evalAt t₂ := by
  rw [twoVarEvalAt_mul (onOpenBidisc_toMvPowerSeries hf 0) (onOpenBidisc_toMvPowerSeries hg 1)
    ht₁ ht₂, twoVarEvalAt_toMvPowerSeries_zero hf ht₁ ht₂,
    twoVarEvalAt_toMvPowerSeries_one hg ht₁ ht₂]

end BidiscEval

end OpenBidisc

/-! ### Two-variable Kronecker logarithm matrix -/

section KroneckerLogMatrix

variable {K : Type*} [NormedField K]

/-- Finite-stage two-variable Kronecker logarithm matrix
$\mathcal{Log}_{a_{p,1}}^{(n_1)}(1 + T_1) \otimes \mathcal{Log}_{a_{p,2}}^{(n_2)}(1 + T_2)$. -/
noncomputable def twoVarLogMatrixApprox (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p n₁ n₂ : ℕ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPowerSeries (Fin 2) K) :=
  ((logMatrixApproxOneAdd a_p₁ ε₁ α₁ β₁ p n₁).map
      fun P ↦ (P : PowerSeries K).toMvPowerSeries 0) ⊗ₖ
    ((logMatrixApproxOneAdd a_p₂ ε₂ α₂ β₂ p n₂).map
      fun P ↦ (P : PowerSeries K).toMvPowerSeries 1)

/-- Unfolding lemma for `twoVarLogMatrixApprox`. -/
theorem twoVarLogMatrixApprox_def (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p n₁ n₂ : ℕ) :
    twoVarLogMatrixApprox a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p n₁ n₂ =
      ((logMatrixApproxOneAdd a_p₁ ε₁ α₁ β₁ p n₁).map
          fun P ↦ (P : PowerSeries K).toMvPowerSeries 0) ⊗ₖ
        ((logMatrixApproxOneAdd a_p₂ ε₂ α₂ β₂ p n₂).map
          fun P ↦ (P : PowerSeries K).toMvPowerSeries 1) := by rfl

@[simp] theorem twoVarLogMatrixApprox_apply (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p n₁ n₂ : ℕ)
    (i₁ i₂ j₁ j₂ : Fin 2) :
    twoVarLogMatrixApprox a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p n₁ n₂ (i₁, i₂) (j₁, j₂) =
      ((logMatrixApproxOneAdd a_p₁ ε₁ α₁ β₁ p n₁ i₁ j₁ : PowerSeries K).toMvPowerSeries 0) *
        ((logMatrixApproxOneAdd a_p₂ ε₂ α₂ β₂ p n₂ i₂ j₂ : PowerSeries K).toMvPowerSeries 1) := by
  rfl

variable [IsUltrametricDist K]

/-- Two-variable Kronecker logarithm matrix
$\mathcal{Log}_{a_{p,1}}(1 + T_1) \otimes \mathcal{Log}_{a_{p,2}}(1 + T_2)$. -/
noncomputable def twoVarLogMatrix (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPowerSeries (Fin 2) K) :=
  ((logMatrix a_p₁ ε₁ α₁ β₁ p).map (PowerSeries.toMvPowerSeries 0)) ⊗ₖ
    ((logMatrix a_p₂ ε₂ α₂ β₂ p).map (PowerSeries.toMvPowerSeries 1))

/-- Unfolding lemma for `twoVarLogMatrix`. -/
theorem twoVarLogMatrix_def (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ) :
    twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p =
      ((logMatrix a_p₁ ε₁ α₁ β₁ p).map (PowerSeries.toMvPowerSeries 0)) ⊗ₖ
        ((logMatrix a_p₂ ε₂ α₂ β₂ p).map (PowerSeries.toMvPowerSeries 1)) := by rfl

@[simp] theorem twoVarLogMatrix_apply (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ)
    (i₁ i₂ j₁ j₂ : Fin 2) :
    twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p (i₁, i₂) (j₁, j₂) =
      (logMatrix a_p₁ ε₁ α₁ β₁ p i₁ j₁).toMvPowerSeries 0 *
        (logMatrix a_p₂ ε₂ α₂ β₂ p i₂ j₂).toMvPowerSeries 1 := by rfl

/-- Every entry of `twoVarLogMatrix` converges on the open unit bidisc. -/
theorem onOpenBidisc_twoVarLogMatrix (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ)
    (i j : Fin 2 × Fin 2) :
    OnOpenBidisc (twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p i j) := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩; rw [twoVarLogMatrix_apply]
  exact (onOpenBidisc_toMvPowerSeries (onOpenDisc_logMatrix a_p₁ ε₁ α₁ β₁ p i₁ j₁) 0).mul
    (onOpenBidisc_toMvPowerSeries (onOpenDisc_logMatrix a_p₂ ε₂ α₂ β₂ p i₂ j₂) 1)

section LogMatrixEval

/-- Evaluation of `twoVarLogMatrixApprox` at `(t₁ - 1, t₂ - 1)` inside the open unit bidisc. -/
theorem evalAt_twoVarLogMatrixApprox {A : Type*} [NormedField A] [IsUltrametricDist A]
    [CompleteSpace A] [NormedAlgebra K A] (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p n₁ n₂ : ℕ)
    {t₁ t₂ : A} (ht₁ : ‖t₁ - 1‖ < 1) (ht₂ : ‖t₂ - 1‖ < 1) :
    (twoVarLogMatrixApprox a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p n₁ n₂).map
        (fun F ↦ twoVarEvalAt F (t₁ - 1) (t₂ - 1)) =
      ((logMatrixApprox a_p₁ ε₁ α₁ β₁ p n₁).map (Polynomial.eval₂ (algebraMap K A) t₁)) ⊗ₖ
        ((logMatrixApprox a_p₂ ε₂ α₂ β₂ p n₂).map (Polynomial.eval₂ (algebraMap K A) t₂)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.map_apply, twoVarLogMatrixApprox_apply, twoVarEvalAt_toMvPowerSeries_mul (K := K)
    (PowerSeries.onOpenDisc_coe _) (PowerSeries.onOpenDisc_coe _) ht₁ ht₂]
  simp [logMatrixApproxOneAdd_apply, PowerSeries.evalAt_coe, Polynomial.aeval_def]

variable {p : ℕ} [hp : Fact p.Prime] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

/-- Scalar extension invariance of `twoVarLogMatrix` in the supersingular case. -/
theorem map_algebraMap_twoVarLogMatrix_supersingular {L : Type*} [NormedField L]
    [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    (i j : Fin 2 × Fin 2) :
    (twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p i j).map (algebraMap K L) =
      twoVarLogMatrix (algebraMap K L a_p₁) (algebraMap K L ε₁) (algebraMap K L α₁)
        (algebraMap K L β₁) (algebraMap K L a_p₂) (algebraMap K L ε₂) (algebraMap K L α₂)
        (algebraMap K L β₂) p i j := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
  simp only [twoVarLogMatrix_apply, map_mul, PowerSeries.map_toMvPowerSeries,
    map_algebraMap_logMatrix_supersingular h₁ hε₁ ha₁ i₁ j₁,
    map_algebraMap_logMatrix_supersingular h₂ hε₂ ha₂ i₂ j₂]

/-- **Root-of-unity evaluation of `twoVarLogMatrix` (supersingular case):** evaluating at
$(\zeta_1 - 1, \zeta_2 - 1)$ for $\zeta_i^{p^{n_i}} = 1$ yields the Kronecker product of finite
stages. -/
theorem evalAt_twoVarLogMatrix_of_pow_eq_one {A : Type*} [NormedField A] [IsUltrametricDist A]
    [CompleteSpace A] [NormedAlgebra K A] {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    {n₁ n₂ : ℕ} {ζ₁ ζ₂ : A} (hζ₁ : ζ₁ ^ (p ^ n₁) = 1) (hζ₂ : ζ₂ ^ (p ^ n₂) = 1) :
    (twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p).map
        (fun F ↦ twoVarEvalAt F (ζ₁ - 1) (ζ₂ - 1)) =
      ((logMatrixApprox a_p₁ ε₁ α₁ β₁ p n₁).map (Polynomial.eval₂ (algebraMap K A) ζ₁)) ⊗ₖ
        ((logMatrixApprox a_p₂ ε₂ α₂ β₂ p n₂).map (Polynomial.eval₂ (algebraMap K A) ζ₂)) := by
  have hnatA (m : ℕ) : ‖(m : A)‖ ≤ 1 := by
    rw [← map_natCast (algebraMap K A), norm_algebraMap']
    exact norm_natCast_le_one_of_padic (p := p) m
  have hpA : ‖(p : A)‖ ≤ (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap K A), norm_algebraMap',
      TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_p]
  have ht₁ := norm_sub_one_lt_one_of_pow_prime_pow_eq_one_aux hnatA hpA hζ₁
  have ht₂ := norm_sub_one_lt_one_of_pow_prime_pow_eq_one_aux hnatA hpA hζ₂
  have hev₁ := evalAt_logMatrix_of_pow_eq_one h₁ hε₁ ha₁ hζ₁
  have hev₂ := evalAt_logMatrix_of_pow_eq_one h₂ hε₂ ha₂ hζ₂
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.map_apply, twoVarLogMatrix_apply,
    twoVarEvalAt_toMvPowerSeries_mul (onOpenDisc_logMatrix _ _ _ _ p i₁ j₁)
      (onOpenDisc_logMatrix _ _ _ _ p i₂ j₂) ht₁ ht₂,
    Matrix.kronecker_apply, ← congrFun (congrFun hev₁ i₁) j₁, ← congrFun (congrFun hev₂ i₂) j₂]
  rfl

end LogMatrixEval

end KroneckerLogMatrix

/-! ### Two-variable Proposition `\label{Proposition}` and chromatic Kronecker formula -/

section PropositionTwoVar

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

private lemma hasPrimRoot_algClosed {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
    [IsAlgClosed L] (n : ℕ) : ∃ ζ₀ : L, IsPrimitiveRoot ζ₀ (p ^ n) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap ℚ_[p] L).injective
  have : NeZero ((p ^ n : ℕ) : L) := ⟨Nat.cast_ne_zero.mpr (pow_pos hp.out.pos n).ne'⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p ^ n)

/-- **Two-variable Proposition `\label{Proposition}` (supersingular case):** double
root-of-unity sum equals $p^{n_1 + n_2} (Y_{1,0}\cdots Y_{1,n_1-1} \otimes
Y_{2,0}\cdots Y_{2,n_2-1}) (R_{1,n_1} \otimes R_{2,n_2})$. -/
theorem sum_rootsOfUnity_twoVarLogMatrix_eq
    {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ)
    (hζ₀₁ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n₁))
    (hζ₀₂ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n₂)) :
    ∑ ζ₁ ∈ Polynomial.nthRootsFinset (p ^ n₁) (1 : K),
        ∑ ζ₂ ∈ Polynomial.nthRootsFinset (p ^ n₂) (1 : K),
          (ζ₁ ^ (-((PadicInt.toZModPow n₁ b₁).val : ℤ)) *
              ζ₂ ^ (-((PadicInt.toZModPow n₂ b₂).val : ℤ))) •
            ((twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p).map
              fun F ↦ twoVarEvalAt F (ζ₁ - 1) (ζ₂ - 1)) =
      (p : K) ^ (n₁ + n₂) •
        ((((padicDigitsList b₁ n₁).map (chromaticMatrix a_p₁ ε₁)).prod ⊗ₖ
            ((padicDigitsList b₂ n₂).map (chromaticMatrix a_p₂ ε₂)).prod) *
          (rootMatrix a_p₁ ε₁ α₁ β₁ p n₁ ⊗ₖ rootMatrix a_p₂ ε₂ α₂ β₂ p n₂)) := by
  let M₁ (ζ₁ : K) := (logMatrix a_p₁ ε₁ α₁ β₁ p).map fun F ↦ F.evalAt (ζ₁ - 1)
  let M₂ (ζ₂ : K) := (logMatrix a_p₂ ε₂ α₂ β₂ p).map fun F ↦ F.evalAt (ζ₂ - 1)
  have hterm : ∀ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : K), ∀ ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : K),
      (ζ₁ ^ (-((PadicInt.toZModPow n₁ b₁).val : ℤ)) *
          ζ₂ ^ (-((PadicInt.toZModPow n₂ b₂).val : ℤ))) •
        ((twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p).map
          fun F ↦ twoVarEvalAt F (ζ₁ - 1) (ζ₂ - 1)) =
        (ζ₁ ^ (-((PadicInt.toZModPow n₁ b₁).val : ℤ)) • M₁ ζ₁) ⊗ₖ
          (ζ₂ ^ (-((PadicInt.toZModPow n₂ b₂).val : ℤ)) • M₂ ζ₂) := fun ζ₁ hζ₁S ζ₂ hζ₂S ↦ by
    have hζ₁ := (mem_nthRootsFinset (pow_pos hp.out.pos n₁) 1).mp hζ₁S
    have hζ₂ := (mem_nthRootsFinset (pow_pos hp.out.pos n₂) 1).mp hζ₂S
    rw [evalAt_twoVarLogMatrix_of_pow_eq_one h₁ hε₁ ha₁ h₂ hε₂ ha₂ hζ₁ hζ₂,
      ← evalAt_logMatrix_of_pow_eq_one (A := K) h₁ hε₁ ha₁ hζ₁,
      ← evalAt_logMatrix_of_pow_eq_one (A := K) h₂ hε₂ ha₂ hζ₂,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  have hsum :
      ∑ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : K), ∑ ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : K),
          (ζ₁ ^ (-((PadicInt.toZModPow n₁ b₁).val : ℤ)) • M₁ ζ₁) ⊗ₖ
            (ζ₂ ^ (-((PadicInt.toZModPow n₂ b₂).val : ℤ)) • M₂ ζ₂) =
        (∑ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : K),
            ζ₁ ^ (-((PadicInt.toZModPow n₁ b₁).val : ℤ)) • M₁ ζ₁) ⊗ₖ
          (∑ ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : K),
            ζ₂ ^ (-((PadicInt.toZModPow n₂ b₂).val : ℤ)) • M₂ ζ₂) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.sum_apply, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun ζ₁ hζ₁ ↦ Finset.sum_congr rfl fun ζ₂ hζ₂ ↦ hterm ζ₁ hζ₁ ζ₂ hζ₂,
    hsum, sum_rootsOfUnity_logMatrix_eq h₁ hε₁ ha₁ b₁ n₁ hζ₀₁,
    sum_rootsOfUnity_logMatrix_eq h₂ hε₂ ha₂ b₂ n₂ hζ₀₂,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_add, ← Matrix.mul_kronecker_mul]

/-- Run-length form of `sum_rootsOfUnity_twoVarLogMatrix_eq`. -/
theorem sum_rootsOfUnity_twoVarLogMatrix_runLength_eq
    {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) (hζ₀₁ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n₁))
    (hζ₀₂ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n₂)) :
    ∑ ζ₁ ∈ Polynomial.nthRootsFinset (p ^ n₁) (1 : K),
        ∑ ζ₂ ∈ Polynomial.nthRootsFinset (p ^ n₂) (1 : K),
          (ζ₁ ^ (-((PadicInt.toZModPow n₁ b₁).val : ℤ)) *
              ζ₂ ^ (-((PadicInt.toZModPow n₂ b₂).val : ℤ))) •
            ((twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p).map
              fun F ↦ twoVarEvalAt F (ζ₁ - 1) (ζ₂ - 1)) =
      (p : K) ^ (n₁ + n₂) •
        ((runLengthMatrixProduct a_p₁ ε₁ (zeroRunLengths (padicDigitsList b₁ n₁)) ⊗ₖ
            runLengthMatrixProduct a_p₂ ε₂ (zeroRunLengths (padicDigitsList b₂ n₂))) *
          (rootMatrix a_p₁ ε₁ α₁ β₁ p n₁ ⊗ₖ rootMatrix a_p₂ ε₂ α₂ β₂ p n₂)) := by
  rw [sum_rootsOfUnity_twoVarLogMatrix_eq h₁ hε₁ ha₁ h₂ hε₂ ha₂ b₁ b₂ n₁ n₂ hζ₀₁ hζ₀₂,
    prod_chromaticMatrix_eq_runLengthMatrixProduct, prod_chromaticMatrix_eq_runLengthMatrixProduct]

omit K in
/-- Specialization of `sum_rootsOfUnity_twoVarLogMatrix_eq` to $\mathbb{C}_p$. -/
theorem sum_rootsOfUnity_twoVarLogMatrix_padicComplex_eq
    {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : ℂ_[p]}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    ∑ ζ₁ ∈ Polynomial.nthRootsFinset (p ^ n₁) (1 : ℂ_[p]),
        ∑ ζ₂ ∈ Polynomial.nthRootsFinset (p ^ n₂) (1 : ℂ_[p]),
          (ζ₁ ^ (-((PadicInt.toZModPow n₁ b₁).val : ℤ)) *
              ζ₂ ^ (-((PadicInt.toZModPow n₂ b₂).val : ℤ))) •
            ((twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p).map
              fun F ↦ twoVarEvalAt F (ζ₁ - 1) (ζ₂ - 1)) =
      (p : ℂ_[p]) ^ (n₁ + n₂) •
        ((runLengthMatrixProduct a_p₁ ε₁ (zeroRunLengths (padicDigitsList b₁ n₁)) ⊗ₖ
            runLengthMatrixProduct a_p₂ ε₂ (zeroRunLengths (padicDigitsList b₂ n₂))) *
          (rootMatrix a_p₁ ε₁ α₁ β₁ p n₁ ⊗ₖ rootMatrix a_p₂ ε₂ α₂ β₂ p n₂)) :=
  sum_rootsOfUnity_twoVarLogMatrix_runLength_eq h₁ hε₁ ha₁ h₂ hε₂ ha₂ b₁ b₂ n₁ n₂
    (hasPrimRoot_algClosed n₁) (hasPrimRoot_algClosed n₂)

end PropositionTwoVar

end Papers.arxiv_2211_08334

end
