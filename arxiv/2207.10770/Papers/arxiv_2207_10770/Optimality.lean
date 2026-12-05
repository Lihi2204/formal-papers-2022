module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Çalıkyılmaz, Sadi Turgut, "Quantum
   search in sets with prior knowledge", arXiv:2207.10770, https://arxiv.org/abs/2207.10770.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2207_10770.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section III: Lagrange-Multiplier Optimality Conditions and Transcendental Reduction

Formalizes Section III (`main.tex:219-255`) and the transcendental optimality equation of
Section 4.1 (`main.tex:262`) of Umut Çalıkyılmaz and Sadi Turgut, *"Quantum search in sets with
prior knowledge"* (`arXiv:2207.10770`).

## Main results

* `Papers.arxiv_2207_10770.hasStrictFDerivAt_constraintDefect` and
  `Papers.arxiv_2207_10770.hasStrictFDerivAt_modExpectedIters`: exact strict Fréchet
  differentials of the constraints `Γ^{(j)}` and objective `E`.
* `Papers.arxiv_2207_10770.localExtr_satisfiesOptimalityConditions`: main Section III theorem
  derived via Mathlib's `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt` and LICQ —
  every regular constrained local extremum of `E` admits a unique multiplier vector `λ*`
  satisfying the repaired Eqs. (19)–(21).
* `Papers.arxiv_2207_10770.repairedLagrangian_stationary_iff_optimalityConditions` and
  `Papers.arxiv_2207_10770.literalLagrangian_stationary_iff_neg_optimalityConditions`: exact
  partial-derivative characterizations of the repaired and literal Lagrangians.
* `Papers.arxiv_2207_10770.literalLagrangian_stationarity_refutes_opt1_sign` and
  `Papers.arxiv_2207_10770.stationary_point_refutes_literal_opt1_index`: compiling Case-1
  counterexamples witnessing the sign discrepancy between Eq. (16) and Eqs. (19)/(21), and the
  index typo `θ_i^{(j)*}` vs `θ_i^{(k)*}` in Eq. (19) (`main.tex:242`).
* `Papers.arxiv_2207_10770.opt_theta_sinc_eq`, `Papers.arxiv_2207_10770.strictAntiOn_sinc`,
  and `Papers.arxiv_2207_10770.existsUnique_angle_of_sinc`: transcendental `sin(2θ)/(2θ)`
  inversion underlying Section 4.1 (`main.tex:262`).
-/

public section

namespace Papers.arxiv_2207_10770

open Filter Finset Real Set
open scoped Topology

noncomputable section

/-! ### Configuration Space and Coordinate Projections -/

/-- Parameter space `(m, θ) ∈ ℝ^K × (ℝ^N)^K` for the `(K + 1)`-step modified method. -/
abbrev ModConfig (N K : ℕ) := (Fin K → ℝ) × (Fin K → Fin N → ℝ)

/-- Continuous linear projection onto `m j` in `ModConfig N K`. -/
def mProj {N K : ℕ} (j : Fin K) : StrongDual ℝ (ModConfig N K) :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → Fin N → ℝ))

/-- Continuous linear projection onto `θ k i` in `ModConfig N K`. -/
def θProj {N K : ℕ} (k : Fin K) (i : Fin N) : StrongDual ℝ (ModConfig N K) :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    ((ContinuousLinearMap.proj (R := ℝ) k).comp
      (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → Fin N → ℝ)))

/-- Evaluation of `mProj j`. -/
@[simp]
theorem mProj_apply {N K : ℕ} (j : Fin K) (x : ModConfig N K) :
    mProj j x = x.1 j := by
  rfl

/-- Evaluation of `θProj k i`. -/
@[simp]
theorem θProj_apply {N K : ℕ} (k : Fin K) (i : Fin N) (x : ModConfig N K) :
    θProj k i x = x.2 k i := by
  rfl

/-! ### Fréchet Derivatives of Constraints and Objective -/

/-- Explicit Fréchet differential of `constraintDefect · · j` at `(m, θ)`. -/
def constraintDefectFDeriv {N K : ℕ} (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (j : Fin K) :
    StrongDual ℝ (ModConfig N K) :=
  (∑ i : Fin N, (2 * θ j i) • θProj j i) - (8 * m j) • mProj j

/-- Strict Fréchet differentiability of `constraintDefect · · j` on `ModConfig N K`. -/
theorem hasStrictFDerivAt_constraintDefect {N K : ℕ} (x : ModConfig N K) (j : Fin K) :
    HasStrictFDerivAt (fun y : ModConfig N K ↦ constraintDefect y.1 y.2 j)
      (constraintDefectFDeriv x.1 x.2 j) x := by
  have hsum :
      HasStrictFDerivAt (fun y : ModConfig N K ↦ ∑ i : Fin N, y.2 j i ^ 2)
        (∑ i : Fin N, (2 * x.2 j i) • θProj j i) x := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasStrictFDerivAt (fun y : ModConfig N K ↦ y.2 j i ^ 2)
          ((2 * x.2 j i) • θProj j i) x := by
      intro i _
      have h := ((θProj (N := N) (K := K) j i).hasStrictFDerivAt (x := x)).pow 2
      simp only [θProj_apply] at h
      convert h using 1
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
      ring
    have h := HasStrictFDerivAt.sum hterm
    have heq : (∑ i : Fin N, fun y : ModConfig N K ↦ y.2 j i ^ 2) =
        fun y : ModConfig N K ↦ ∑ i : Fin N, y.2 j i ^ 2 := by
      funext y
      simp only [Finset.sum_apply]
    rwa [heq] at h
  have hm :
      HasStrictFDerivAt (fun y : ModConfig N K ↦ 4 * y.1 j ^ 2)
        ((8 * x.1 j) • mProj j) x := by
    have h := ((mProj (N := N) (K := K) j).hasStrictFDerivAt (x := x)).pow 2
    have h4 := h.const_mul 4
    simp only [mProj_apply] at h4
    convert h4 using 1
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  simp only [constraintDefect_eq, constraintDefectFDeriv]
  exact hsum.sub hm

private lemma hasStrictFDerivAt_modFailPrefixProb {N K : ℕ} (x : ModConfig N K)
    (i : Fin N) (j : Fin (K + 1)) :
    HasStrictFDerivAt (fun y : ModConfig N K ↦ modFailPrefixProb y.2 i j)
      (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ)),
        (-(2 * Real.cos (x.2 k i) * Real.sin (x.2 k i)) *
          modFailPrefixProbWithout x.2 i k j) • θProj k i) x := by
  simp only [modFailPrefixProb_eq_prod]
  set S : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ))
  have hfac : ∀ k ∈ S,
      HasStrictFDerivAt (fun y : ModConfig N K ↦ Real.cos (y.2 k i) ^ 2)
        ((-(2 * Real.cos (x.2 k i) * Real.sin (x.2 k i))) • θProj k i) x := by
    intro k _
    have hcos := ((θProj (N := N) (K := K) k i).hasStrictFDerivAt (x := x)).cos
    have hsq := hcos.pow 2
    simp only [θProj_apply] at hsq
    convert hsq using 1
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hprod := HasStrictFDerivAt.finsetProd (u := S) hfac
  convert hprod using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have herase :
      S.erase k = Finset.univ.filter (fun r : Fin K ↦ (r : ℕ) < (j : ℕ) ∧ r ≠ k) := by
    ext r
    simp [S, and_comm]
  rw [modFailPrefixProbWithout_eq_prod, ← herase]
  ring

/-- Explicit Fréchet differential of `modExpectedIters p · mLast ·` at `(m, θ)`. -/
def modExpectedItersFDeriv {N K : ℕ} (p : Fin N → ℝ) (m : Fin K → ℝ) (mLast : ℝ)
    (θ : Fin K → Fin N → ℝ) : StrongDual ℝ (ModConfig N K) :=
  (∑ j : Fin K, (∑ i : Fin N, p i * modFailPrefixProb θ i j.castSucc) • mProj j) -
    ∑ ℓ : Fin K, ∑ i : Fin N,
      (2 * p i * Real.cos (θ ℓ i) * Real.sin (θ ℓ i) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
          modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j) • θProj ℓ i

private lemma hasStrictFDerivAt_modExpectedItersAt {N K : ℕ} (x : ModConfig N K) (mLast : ℝ)
    (i : Fin N) :
    HasStrictFDerivAt (fun y : ModConfig N K ↦ modExpectedItersAt y.1 mLast y.2 i)
      ((∑ j : Fin K, modFailPrefixProb x.2 i j.castSucc • mProj j) -
        ∑ ℓ : Fin K,
          (2 * Real.cos (x.2 ℓ i) * Real.sin (x.2 ℓ i) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
              modStepCount x.1 mLast j * modFailPrefixProbWithout x.2 i ℓ j) • θProj ℓ i) x := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (K + 1))),
      HasStrictFDerivAt
        (fun y : ModConfig N K ↦ modStepCount y.1 mLast j * modFailPrefixProb y.2 i j)
        (modStepCount x.1 mLast j •
            (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ)),
              (-(2 * Real.cos (x.2 k i) * Real.sin (x.2 k i)) *
                modFailPrefixProbWithout x.2 i k j) • θProj k i) +
          modFailPrefixProb x.2 i j •
            Fin.lastCases (0 : StrongDual ℝ (ModConfig N K)) (fun k ↦ mProj k) j) x := by
    intro j _
    have hstep :
        HasStrictFDerivAt (fun y : ModConfig N K ↦ modStepCount y.1 mLast j)
          (Fin.lastCases (0 : StrongDual ℝ (ModConfig N K)) (fun k ↦ mProj k) j) x := by
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp only [modStepCount_last, Fin.lastCases_last]
        exact hasStrictFDerivAt_const mLast x
      · simp only [modStepCount_castSucc, Fin.lastCases_castSucc]
        exact (mProj (N := N) (K := K) k).hasStrictFDerivAt
    exact hstep.mul (hasStrictFDerivAt_modFailPrefixProb x i j)
  simp only [modExpectedItersAt_eq_sum]
  have hsum := HasStrictFDerivAt.sum hterm
  have heq :
      (∑ j : Fin (K + 1),
          fun y : ModConfig N K ↦ modStepCount y.1 mLast j * modFailPrefixProb y.2 i j) =
        fun y : ModConfig N K ↦
          ∑ j : Fin (K + 1), modStepCount y.1 mLast j * modFailPrefixProb y.2 i j := by
    funext y
    simp only [Finset.sum_apply]
  rw [heq] at hsum
  convert hsum using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, mProj_apply, θProj_apply]
  have hm_part :
      ∑ j : Fin (K + 1),
          modFailPrefixProb x.2 i j *
            (Fin.lastCases (motive := fun _ ↦ StrongDual ℝ (ModConfig N K))
              0 (fun k ↦ mProj k) j) v =
        ∑ k : Fin K, modFailPrefixProb x.2 i k.castSucc * v.1 k := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_apply, mul_zero, add_zero,
      mProj_apply]
  have hθ_part :
      ∑ j : Fin (K + 1),
          modStepCount x.1 mLast j *
            ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ)),
              (-(2 * Real.cos (x.2 k i) * Real.sin (x.2 k i)) *
                modFailPrefixProbWithout x.2 i k j) * v.2 k i =
        -∑ ℓ : Fin K,
          (2 * Real.cos (x.2 ℓ i) * Real.sin (x.2 ℓ i) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
              modStepCount x.1 mLast j * modFailPrefixProbWithout x.2 i ℓ j) * v.2 ℓ i := by
    trans ∑ j : Fin (K + 1), ∑ k : Fin K,
        if (k : ℕ) < (j : ℕ) then
          -(2 * Real.cos (x.2 k i) * Real.sin (x.2 k i) *
            (modStepCount x.1 mLast j * modFailPrefixProbWithout x.2 i k j) * v.2 k i)
        else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_add_distrib, hm_part, hθ_part]
  ring

/-- Strict Fréchet differentiability of `modExpectedIters p · mLast ·` on `ModConfig N K`. -/
theorem hasStrictFDerivAt_modExpectedIters {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (x : ModConfig N K) :
    HasStrictFDerivAt (fun y : ModConfig N K ↦ modExpectedIters p y.1 mLast y.2)
      (modExpectedItersFDeriv p x.1 mLast x.2) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasStrictFDerivAt (fun y : ModConfig N K ↦ p i * modExpectedItersAt y.1 mLast y.2 i)
        (p i • ((∑ j : Fin K, modFailPrefixProb x.2 i j.castSucc • mProj j) -
          ∑ ℓ : Fin K,
            (2 * Real.cos (x.2 ℓ i) * Real.sin (x.2 ℓ i) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
                modStepCount x.1 mLast j * modFailPrefixProbWithout x.2 i ℓ j) • θProj ℓ i))
        x := fun i _ ↦ (hasStrictFDerivAt_modExpectedItersAt x mLast i).const_mul (p i)
  simp only [modExpectedIters_eq_sum]
  have hsum := HasStrictFDerivAt.sum hterm
  have heq :
      (∑ i : Fin N, fun y : ModConfig N K ↦ p i * modExpectedItersAt y.1 mLast y.2 i) =
        fun y : ModConfig N K ↦ ∑ i : Fin N, p i * modExpectedItersAt y.1 mLast y.2 i := by
    funext y
    simp only [Finset.sum_apply]
  rw [heq] at hsum
  convert hsum using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [modExpectedItersFDeriv, sub_apply, sum_apply, smul_apply, smul_eq_mul, mProj_apply,
    θProj_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-! ### Main Section III Theorem: Constrained Local Extrema Satisfy Optimality Conditions -/

private def basisM {N K : ℕ} (j : Fin K) : ModConfig N K :=
  (Pi.single j 1, 0)

private def basisθ {N K : ℕ} (ℓ : Fin K) (i : Fin N) : ModConfig N K :=
  (0, Pi.single ℓ (Pi.single i 1))

private lemma constraintDefectFDeriv_basisM {N K : ℕ} (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (k j : Fin K) :
    constraintDefectFDeriv m θ k (basisM j) = if k = j then -(8 * m j) else 0 := by
  simp only [constraintDefectFDeriv, basisM, sub_apply, sum_apply, smul_apply, θProj_apply,
    mProj_apply, Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_sub]
  by_cases hkj : k = j
  · subst hkj
    simp [Pi.single_eq_same]
  · simp [hkj]

private lemma constraintDefectFDeriv_basisθ {N K : ℕ} (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (k ℓ : Fin K) (i : Fin N) :
    constraintDefectFDeriv m θ k (basisθ ℓ i) = if k = ℓ then 2 * θ ℓ i else 0 := by
  simp only [constraintDefectFDeriv, basisθ, sub_apply, sum_apply, smul_apply, θProj_apply,
    mProj_apply, Pi.zero_apply, smul_eq_mul, mul_zero, sub_zero]
  by_cases hkℓ : k = ℓ
  · subst hkℓ
    simp [Pi.single_eq_same, Pi.single_apply]
  · simp [hkℓ]

private lemma modExpectedItersFDeriv_basisM {N K : ℕ} (p : Fin N → ℝ) (m : Fin K → ℝ)
    (mLast : ℝ) (θ : Fin K → Fin N → ℝ) (j : Fin K) :
    modExpectedItersFDeriv p m mLast θ (basisM j) =
      ∑ i : Fin N, p i * modFailPrefixProb θ i j.castSucc := by
  simp [modExpectedItersFDeriv, basisM, Pi.single_apply]

private lemma modExpectedItersFDeriv_basisθ {N K : ℕ} (p : Fin N → ℝ) (m : Fin K → ℝ)
    (mLast : ℝ) (θ : Fin K → Fin N → ℝ) (ℓ : Fin K) (i : Fin N) :
    modExpectedItersFDeriv p m mLast θ (basisθ ℓ i) =
      -(2 * p i * Real.cos (θ ℓ i) * Real.sin (θ ℓ i) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
          modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j) := by
  simp only [modExpectedItersFDeriv, basisθ, sub_apply, sum_apply, smul_apply, mProj_apply,
    θProj_apply, Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_sub]
  rw [Finset.sum_eq_single ℓ]
  · rw [Pi.single_eq_same, Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro r _ hri
      simp [Pi.single_eq_of_ne hri]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro k _ hkℓ
    simp [Pi.single_eq_of_ne hkℓ]
  · intro hℓ
    exact absurd (Finset.mem_univ ℓ) hℓ

/-- **Main Section III Optimality Theorem** (`main.tex:219-252`):
at any local extremum `(m*, θ*)` of `modExpectedIters p · mLast ·` on the constraint manifold
`{x | IsFeasibleConfig x.1 x.2}` satisfying the regularity condition (LICQ)
`∀ j, m* j ≠ 0 ∨ ∃ i, θ* j i ≠ 0`, there exists a unique Lagrange multiplier vector
`λ* : Fin K → ℝ` satisfying all three repaired optimality conditions
(repaired Eq. (19), Eq. (20), and Eq. (21)). -/
theorem localExtr_satisfiesOptimalityConditions {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    {m : Fin K → ℝ} {θ : Fin K → Fin N → ℝ}
    (hfeas : IsFeasibleConfig m θ)
    (hreg : ∀ j : Fin K, m j ≠ 0 ∨ ∃ i : Fin N, θ j i ≠ 0)
    (hextr : IsLocalExtrOn (fun y : ModConfig N K ↦ modExpectedIters p y.1 mLast y.2)
      {y | IsFeasibleConfig y.1 y.2} (m, θ)) :
    ∃! lam : Fin K → ℝ, SatisfiesOptimalityConditions p mLast m θ lam := by
  have hset :
      {y : ModConfig N K | IsFeasibleConfig y.1 y.2} =
        {y : ModConfig N K | ∀ j : Fin K,
          constraintDefect y.1 y.2 j = constraintDefect m θ j} := by
    ext y
    simp only [Set.mem_ofPred_eq, isFeasibleConfig_iff_defect_zero]
    exact forall_congr' fun j ↦ by rw [(isFeasibleConfig_iff_defect_zero m θ).mp hfeas j]
  rw [hset] at hextr
  obtain ⟨Λ, Λ₀, hne, hlin⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt
    (fun j ↦ hasStrictFDerivAt_constraintDefect (m, θ) j)
    (hasStrictFDerivAt_modExpectedIters p mLast (m, θ))
  have hm_eq : ∀ j : Fin K,
      Λ j * (-(8 * m j)) + Λ₀ * (∑ i : Fin N, p i * modFailPrefixProb θ i j.castSucc) = 0 := by
    intro j
    have h := congrArg (fun f : StrongDual ℝ (ModConfig N K) ↦ f (basisM j)) hlin
    simp only [add_apply, sum_apply, smul_apply, zero_apply, smul_eq_mul,
      constraintDefectFDeriv_basisM, modExpectedItersFDeriv_basisM, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  have hθ_eq : ∀ (ℓ : Fin K) (i : Fin N),
      Λ ℓ * (2 * θ ℓ i) +
        Λ₀ * (-(2 * p i * Real.cos (θ ℓ i) * Real.sin (θ ℓ i) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
            modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j)) = 0 := by
    intro ℓ i
    have h := congrArg (fun f : StrongDual ℝ (ModConfig N K) ↦ f (basisθ ℓ i)) hlin
    simp only [add_apply, sum_apply, smul_apply, zero_apply, smul_eq_mul,
      constraintDefectFDeriv_basisθ, modExpectedItersFDeriv_basisθ, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro h0
    have hΛ_zero : Λ = 0 := by
      funext j
      rcases hreg j with hmj | ⟨i, hθji⟩
      · have h := hm_eq j
        rw [h0, zero_mul, add_zero] at h
        have h8 : -(8 * m j) ≠ 0 := by
          intro hz
          exact hmj (by linarith)
        exact (mul_eq_zero.mp h).resolve_right h8
      · have h := hθ_eq j i
        rw [h0, zero_mul, add_zero] at h
        have h2 : 2 * θ j i ≠ 0 := by
          intro hz
          exact hθji (by linarith)
        exact (mul_eq_zero.mp h).resolve_right h2
    exact hne (Prod.ext hΛ_zero h0)
  refine ⟨fun j ↦ Λ j / Λ₀, ?_, ?_⟩
  · refine ⟨?_, (isFeasibleConfig_iff m θ).mp hfeas, ?_⟩
    · intro j
      have h := hm_eq j
      have h' : Λ₀ * (∑ i : Fin N, p i * modFailPrefixProb θ i j.castSucc) =
          Λ₀ * (8 * (Λ j / Λ₀) * m j) := by
        field_simp [hΛ₀_ne]
        linarith
      exact mul_left_cancel₀ hΛ₀_ne h'
    · intro ℓ i
      have h := hθ_eq ℓ i
      have h' : (2 * Λ₀) * (p i * Real.cos (θ ℓ i) * Real.sin (θ ℓ i) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
              modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j) =
          (2 * Λ₀) * ((Λ ℓ / Λ₀) * θ ℓ i) := by
        field_simp [hΛ₀_ne]
        linarith
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hΛ₀_ne) h'
  · intro lam' hlam'
    funext j
    rcases hreg j with hmj | ⟨i, hθji⟩
    · have h1 := hlam'.opt_m j
      have h2 := hm_eq j
      rw [h1] at h2
      have h3 : (8 * m j * Λ₀) * lam' j = (8 * m j * Λ₀) * (Λ j / Λ₀) := by
        have h4 : (8 * m j * Λ₀) * (Λ j / Λ₀) = 8 * m j * Λ j := by
          field_simp [hΛ₀_ne]
        rw [h4]
        linarith [h2]
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hmj) hΛ₀_ne) h3
    · have h1 := hlam'.opt_theta j i
      have h2 := hθ_eq j i
      have h2' : Λ j * (2 * θ j i) + Λ₀ * (-(2 * (lam' j * θ j i))) = 0 := by
        have hrew :
            2 * p i * Real.cos (θ j i) * Real.sin (θ j i) *
                ∑ k ∈ Finset.univ.filter (fun k : Fin (K + 1) ↦ (j : ℕ) < (k : ℕ)),
                  modStepCount m mLast k * modFailPrefixProbWithout θ i j k =
              2 * (p i * Real.cos (θ j i) * Real.sin (θ j i) *
                ∑ k ∈ Finset.univ.filter (fun k : Fin (K + 1) ↦ (j : ℕ) < (k : ℕ)),
                  modStepCount m mLast k * modFailPrefixProbWithout θ i j k) := by ring
        rw [hrew, h1] at h2
        exact h2
      have h3 : (2 * θ j i * Λ₀) * lam' j = (2 * θ j i * Λ₀) * (Λ j / Λ₀) := by
        have h4 : (2 * θ j i * Λ₀) * (Λ j / Λ₀) = 2 * θ j i * Λ j := by
          field_simp [hΛ₀_ne]
        rw [h4]
        linarith [h2']
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hθji) hΛ₀_ne) h3

/-! ### Partial Derivatives of Repaired and Literal Lagrangians (Eqs. (16)–(21)) -/

private lemma hasDerivAt_modExpectedIters_m {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ modExpectedIters p (Function.update m j t) mLast θ)
      (∑ i : Fin N, p i * modFailPrefixProb θ i j.castSucc) (m j) := by
  let γ : ℝ → ModConfig N K := fun t ↦ (m, θ) + (t - m j) • basisM j
  have hγ_eq : ∀ t : ℝ, γ t = (Function.update m j t, θ) := by
    intro t
    refine Prod.ext ?_ ?_
    · funext k
      simp only [γ, basisM, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Function.update]
      by_cases hkj : k = j
      · subst hkj
        simp [Pi.single_eq_same]
      · simp [hkj]
    · simp [γ, basisM]
  have hγ_at : γ (m j) = (m, θ) := by simp [γ]
  have hγ_deriv : HasDerivAt γ (basisM j) (m j) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - m j) 1 (m j) := (hasDerivAt_id (m j)).sub_const (m j)
    have h2 := h1.smul_const (basisM (N := N) (K := K) j)
    simpa [γ, one_smul] using h2.const_add (m, θ)
  have hf := (hasStrictFDerivAt_modExpectedIters p mLast (m, θ)).hasFDerivAt
  rw [← hγ_at] at hf
  have hcomp := hf.comp_hasDerivAt (m j) hγ_deriv
  have hfun : (fun y : ModConfig N K ↦ modExpectedIters p y.1 mLast y.2) ∘ γ =
      fun t : ℝ ↦ modExpectedIters p (Function.update m j t) mLast θ := by
    funext t
    simp [hγ_eq t]
  rw [hfun, hγ_at, modExpectedItersFDeriv_basisM] at hcomp
  exact hcomp

private lemma hasDerivAt_modExpectedIters_theta {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (ℓ : Fin K) (i : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦ modExpectedIters p m mLast (Function.update θ ℓ (Function.update (θ ℓ) i t)))
      (-(2 * p i * Real.cos (θ ℓ i) * Real.sin (θ ℓ i) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
          modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j)) (θ ℓ i) := by
  let γ : ℝ → ModConfig N K := fun t ↦ (m, θ) + (t - θ ℓ i) • basisθ ℓ i
  have hγ_eq : ∀ t : ℝ, γ t = (m, Function.update θ ℓ (Function.update (θ ℓ) i t)) := by
    intro t
    refine Prod.ext ?_ ?_
    · simp [γ, basisθ]
    · funext k r
      simp only [γ, basisθ, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Function.update]
      by_cases hkℓ : k = ℓ
      · subst hkℓ
        simp only [↓reduceDIte, Pi.single_eq_same]
        by_cases hri : r = i
        · subst hri
          simp [Pi.single_eq_same]
        · simp [hri]
      · simp [hkℓ]
  have hγ_at : γ (θ ℓ i) = (m, θ) := by simp [γ]
  have hγ_deriv : HasDerivAt γ (basisθ ℓ i) (θ ℓ i) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - θ ℓ i) 1 (θ ℓ i) :=
      (hasDerivAt_id (θ ℓ i)).sub_const (θ ℓ i)
    have h2 := h1.smul_const (basisθ (N := N) (K := K) ℓ i)
    simpa [γ, one_smul] using h2.const_add (m, θ)
  have hf := (hasStrictFDerivAt_modExpectedIters p mLast (m, θ)).hasFDerivAt
  rw [← hγ_at] at hf
  have hcomp := hf.comp_hasDerivAt (θ ℓ i) hγ_deriv
  have hfun : (fun y : ModConfig N K ↦ modExpectedIters p y.1 mLast y.2) ∘ γ =
      fun t : ℝ ↦
        modExpectedIters p m mLast (Function.update θ ℓ (Function.update (θ ℓ) i t)) := by
    funext t
    simp [hγ_eq t]
  rw [hfun, hγ_at, modExpectedItersFDeriv_basisθ] at hcomp
  exact hcomp

private lemma hasDerivAt_sum_lam_constraint_m {N K : ℕ} (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ ∑ k : Fin K, lam k * constraintDefect (Function.update m j t) θ k)
      (-(8 * lam j * m j)) (m j) := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun t : ℝ ↦ lam k * constraintDefect (Function.update m j t) θ k)
        (if k = j then -(8 * lam j * m j) else 0) (m j) := by
    intro k _
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, constraintDefect_eq, Function.update_self]
      have h1 : HasDerivAt (fun t : ℝ ↦ (∑ i : Fin N, θ k i ^ 2) - 4 * t ^ 2)
          (-(8 * m k)) (m k) := by
        have hsq := hasDerivAt_pow 2 (m k)
        have h4 := hsq.const_mul 4
        have hsub := (hasDerivAt_const (m k) (∑ i : Fin N, θ k i ^ 2)).fun_sub h4
        convert hsub using 1
        norm_num
        ring
      convert h1.const_mul (lam k) using 1
      ring
    · simp only [hkj, ↓reduceIte, constraintDefect_eq, Function.update_of_ne hkj]
      exact hasDerivAt_const (m j) _
  simpa using HasDerivAt.fun_sum hterm

private lemma hasDerivAt_sum_lam_constraint_theta {N K : ℕ} (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (ℓ : Fin K) (i : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦
        ∑ k : Fin K,
          lam k * constraintDefect m (Function.update θ ℓ (Function.update (θ ℓ) i t)) k)
      (2 * lam ℓ * θ ℓ i) (θ ℓ i) := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt
        (fun t : ℝ ↦
          lam k * constraintDefect m (Function.update θ ℓ (Function.update (θ ℓ) i t)) k)
        (if k = ℓ then 2 * lam ℓ * θ ℓ i else 0) (θ ℓ i) := by
    intro k _
    by_cases hkℓ : k = ℓ
    · subst hkℓ
      simp only [↓reduceIte, constraintDefect_eq, Function.update_self]
      have hinner : ∀ r ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun t : ℝ ↦ Function.update (θ k) i t r ^ 2)
            (if r = i then 2 * θ k i else 0) (θ k i) := by
        intro r _
        by_cases hri : r = i
        · subst hri
          simp only [↓reduceIte, Function.update_self]
          have h := hasDerivAt_pow 2 (θ k r)
          convert h using 1
          norm_num
        · simp only [hri, ↓reduceIte, Function.update_of_ne hri]
          exact hasDerivAt_const (θ k i) _
      have hsum : HasDerivAt
          (fun t : ℝ ↦ ∑ r : Fin N, Function.update (θ k) i t r ^ 2) (2 * θ k i) (θ k i) := by
        simpa using HasDerivAt.fun_sum hinner
      have hsub := hsum.sub_const (4 * m k ^ 2)
      convert hsub.const_mul (lam k) using 1
      ring
    · simp only [hkℓ, ↓reduceIte, constraintDefect_eq, Function.update_of_ne hkℓ]
      exact hasDerivAt_const (θ ℓ i) _
  simpa using HasDerivAt.fun_sum hterm

private lemma hasDerivAt_sum_lam_constraint_lam {N K : ℕ} (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ ∑ k : Fin K, Function.update lam j t k * constraintDefect m θ k)
      (constraintDefect m θ j) (lam j) := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun t : ℝ ↦ Function.update lam j t k * constraintDefect m θ k)
        (if k = j then constraintDefect m θ j else 0) (lam j) := by
    intro k _
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, Function.update_self]
      simpa using (hasDerivAt_id (lam k)).mul_const (constraintDefect m θ k)
    · simp only [hkj, ↓reduceIte, Function.update_of_ne hkj]
      exact hasDerivAt_const (lam j) _
  simpa using HasDerivAt.fun_sum hterm

/-- Partial derivative of `repairedLagrangian` with respect to `m j`. -/
theorem hasDerivAt_repairedLagrangian_m {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ repairedLagrangian p mLast (Function.update m j t) θ lam)
      ((∑ i : Fin N, p i * modFailPrefixProb θ i j.castSucc) - 8 * lam j * m j) (m j) := by
  simpa only [repairedLagrangian_eq, sub_eq_add_neg] using
    (hasDerivAt_modExpectedIters_m p mLast m θ j).fun_add
      (hasDerivAt_sum_lam_constraint_m m θ lam j)

/-- Partial derivative of `repairedLagrangian` with respect to `θ ℓ i`. -/
theorem hasDerivAt_repairedLagrangian_theta {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (ℓ : Fin K) (i : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦
        repairedLagrangian p mLast m (Function.update θ ℓ (Function.update (θ ℓ) i t)) lam)
      (2 * lam ℓ * θ ℓ i -
        2 * p i * Real.cos (θ ℓ i) * Real.sin (θ ℓ i) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
            modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j) (θ ℓ i) := by
  simp only [repairedLagrangian_eq]
  have h := (hasDerivAt_modExpectedIters_theta p mLast m θ ℓ i).fun_add
    (hasDerivAt_sum_lam_constraint_theta m θ lam ℓ i)
  convert h using 1
  ring

/-- Partial derivative of `repairedLagrangian` with respect to `lam j`. -/
theorem hasDerivAt_repairedLagrangian_lam {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ repairedLagrangian p mLast m θ (Function.update lam j t))
      (constraintDefect m θ j) (lam j) := by
  simpa only [repairedLagrangian_eq, zero_add] using
    (hasDerivAt_const (lam j) (modExpectedIters p m mLast θ)).fun_add
      (hasDerivAt_sum_lam_constraint_lam m θ lam j)

/-- Partial derivative of `literalLagrangian` (Eq. (16), `main.tex:224`) with respect to `m j`.
Notice the `+ 8 λ^{(j)} m^{(j)}` sign (opposite to Eq. (19)). -/
theorem hasDerivAt_literalLagrangian_m {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ literalLagrangian p mLast (Function.update m j t) θ lam)
      ((∑ i : Fin N, p i * modFailPrefixProb θ i j.castSucc) + 8 * lam j * m j) (m j) := by
  simpa only [literalLagrangian_eq, sub_neg_eq_add] using
    (hasDerivAt_modExpectedIters_m p mLast m θ j).fun_sub
      (hasDerivAt_sum_lam_constraint_m m θ lam j)

/-- Partial derivative of `literalLagrangian` (Eq. (16), `main.tex:224`) with respect to `θ ℓ i`.
Notice the `- 2 λ^{(ℓ)} θ_i^{(ℓ)}` sign (opposite to Eq. (21)). -/
theorem hasDerivAt_literalLagrangian_theta {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (ℓ : Fin K) (i : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦
        literalLagrangian p mLast m (Function.update θ ℓ (Function.update (θ ℓ) i t)) lam)
      (-(2 * p i * Real.cos (θ ℓ i) * Real.sin (θ ℓ i) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
            modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j) -
        2 * lam ℓ * θ ℓ i) (θ ℓ i) := by
  simpa only [literalLagrangian_eq] using
    (hasDerivAt_modExpectedIters_theta p mLast m θ ℓ i).fun_sub
      (hasDerivAt_sum_lam_constraint_theta m θ lam ℓ i)

/-- Partial derivative of `literalLagrangian` with respect to `lam j`. -/
theorem hasDerivAt_literalLagrangian_lam {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ literalLagrangian p mLast m θ (Function.update lam j t))
      (-constraintDefect m θ j) (lam j) := by
  simpa only [literalLagrangian_eq, zero_sub] using
    (hasDerivAt_const (lam j) (modExpectedIters p m mLast θ)).fun_sub
      (hasDerivAt_sum_lam_constraint_lam m θ lam j)

/-- Equivalence between vanishing of all partial derivatives of `repairedLagrangian` and the
three repaired optimality conditions (repaired Eq. (19), Eq. (20), Eq. (21)). -/
theorem repairedLagrangian_stationary_iff_optimalityConditions {N K : ℕ} (p : Fin N → ℝ)
    (mLast : ℝ) (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) :
    ((∀ j : Fin K,
        deriv (fun t : ℝ ↦ repairedLagrangian p mLast (Function.update m j t) θ lam) (m j) = 0) ∧
      (∀ j : Fin K,
        deriv (fun t : ℝ ↦ repairedLagrangian p mLast m θ (Function.update lam j t))
          (lam j) = 0) ∧
      (∀ (ℓ : Fin K) (i : Fin N),
        deriv (fun t : ℝ ↦
          repairedLagrangian p mLast m (Function.update θ ℓ (Function.update (θ ℓ) i t)) lam)
          (θ ℓ i) = 0)) ↔
      SatisfiesOptimalityConditions p mLast m θ lam := by
  constructor
  · rintro ⟨hm, hlam, hθ⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h := hm j
      rw [(hasDerivAt_repairedLagrangian_m p mLast m θ lam j).deriv] at h
      linarith
    · intro j
      have h := hlam j
      rw [(hasDerivAt_repairedLagrangian_lam p mLast m θ lam j).deriv, constraintDefect_eq] at h
      linarith
    · intro ℓ i
      have h := hθ ℓ i
      rw [(hasDerivAt_repairedLagrangian_theta p mLast m θ lam ℓ i).deriv] at h
      linarith
  · intro hopt
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [(hasDerivAt_repairedLagrangian_m p mLast m θ lam j).deriv, hopt.opt_m j, sub_self]
    · intro j
      rw [(hasDerivAt_repairedLagrangian_lam p mLast m θ lam j).deriv, constraintDefect_eq,
        hopt.opt_constraint j, sub_self]
    · intro ℓ i
      rw [(hasDerivAt_repairedLagrangian_theta p mLast m θ lam ℓ i).deriv]
      have h := hopt.opt_theta ℓ i
      linarith

/-- Equivalence between vanishing of all partial derivatives of `literalLagrangian` (Eq. (16))
and `SatisfiesOptimalityConditions` with negated multipliers `-lam`. -/
theorem literalLagrangian_stationary_iff_neg_optimalityConditions {N K : ℕ} (p : Fin N → ℝ)
    (mLast : ℝ) (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) :
    ((∀ j : Fin K,
        deriv (fun t : ℝ ↦ literalLagrangian p mLast (Function.update m j t) θ lam) (m j) = 0) ∧
      (∀ j : Fin K,
        deriv (fun t : ℝ ↦ literalLagrangian p mLast m θ (Function.update lam j t))
          (lam j) = 0) ∧
      (∀ (ℓ : Fin K) (i : Fin N),
        deriv (fun t : ℝ ↦
          literalLagrangian p mLast m (Function.update θ ℓ (Function.update (θ ℓ) i t)) lam)
          (θ ℓ i) = 0)) ↔
      SatisfiesOptimalityConditions p mLast m θ (-lam) := by
  constructor
  · rintro ⟨hm, hlam, hθ⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h := hm j
      rw [(hasDerivAt_literalLagrangian_m p mLast m θ lam j).deriv] at h
      simp only [Pi.neg_apply]
      linarith
    · intro j
      have h := hlam j
      rw [(hasDerivAt_literalLagrangian_lam p mLast m θ lam j).deriv, constraintDefect_eq] at h
      linarith
    · intro ℓ i
      have h := hθ ℓ i
      rw [(hasDerivAt_literalLagrangian_theta p mLast m θ lam ℓ i).deriv] at h
      simp only [Pi.neg_apply]
      linarith
  · intro hopt
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [(hasDerivAt_literalLagrangian_m p mLast m θ lam j).deriv]
      have h := hopt.opt_m j
      simp only [Pi.neg_apply] at h
      linarith
    · intro j
      rw [(hasDerivAt_literalLagrangian_lam p mLast m θ lam j).deriv, constraintDefect_eq,
        hopt.opt_constraint j, sub_self, neg_zero]
    · intro ℓ i
      rw [(hasDerivAt_literalLagrangian_theta p mLast m θ lam ℓ i).deriv]
      have h := hopt.opt_theta ℓ i
      simp only [Pi.neg_apply] at h
      linarith

/-! ### Case-1 Discrepancy Counterexamples for Section III -/

/-- **Case-1 Discrepancy 1 (sign mismatch between Eq. (16) and Eq. (19))**:
for every `K ≥ 1` and every probability distribution `p` (`∑_i p_i = 1`), any stationary point of
the literal Lagrangian `L_lit = E - ∑ λ^{(j)} Γ^{(j)}` (`main.tex:224`) satisfies
`8 λ^{(1)*} m^{(1)*} = -1`, contradicting Eq. (19) (`main.tex:242`, which asserts `= 1` at the
first step). -/
theorem literalLagrangian_stationarity_refutes_opt1_sign {N K : ℕ} (hK : 0 < K)
    {p : Fin N → ℝ} (hp_sum : ∑ i : Fin N, p i = 1) (mLast : ℝ)
    {m : Fin K → ℝ} {θ : Fin K → Fin N → ℝ} {lam : Fin K → ℝ}
    (hstat : deriv (fun t : ℝ ↦
      literalLagrangian p mLast (Function.update m ⟨0, hK⟩ t) θ lam) (m ⟨0, hK⟩) = 0) :
    8 * lam ⟨0, hK⟩ * m ⟨0, hK⟩ = -1 ∧
      ¬ SatisfiesOptimalityConditions p mLast m θ lam ∧
      ¬ SatisfiesLiteralOpt1 p m θ lam := by
  have hderiv := (hasDerivAt_literalLagrangian_m p mLast m θ lam ⟨0, hK⟩).deriv
  rw [hderiv] at hstat
  have hpref0 : ∀ i : Fin N, modFailPrefixProb θ i (⟨0, hK⟩ : Fin K).castSucc = 1 := by
    intro i
    change modFailPrefixProb θ i 0 = 1
    exact modFailPrefixProb_zero θ i
  have hsum1 : ∑ i : Fin N, p i * modFailPrefixProb θ i (⟨0, hK⟩ : Fin K).castSucc = 1 := by
    simpa [hpref0] using hp_sum
  rw [hsum1] at hstat
  have hneg : 8 * lam ⟨0, hK⟩ * m ⟨0, hK⟩ = -1 := by linarith
  refine ⟨hneg, ?_, ?_⟩
  · intro hopt
    have h1 := hopt.opt_m ⟨0, hK⟩
    rw [hsum1, hneg] at h1
    norm_num at h1
  · intro hlit
    have h1 := (satisfiesLiteralOpt1_iff p m θ lam).mp hlit ⟨0, hK⟩
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, hp_sum] at h1
    linarith

/-- Optimal single-step uniform angle `β* = π/2 - (1/2) arcsin(2/π) ∈ (π/4, π/2)`. -/
def uniformOptAngle : ℝ :=
  Real.pi / 2 - Real.arcsin (2 / Real.pi) / 2

/-- Formula for `uniformOptAngle`. -/
theorem uniformOptAngle_eq :
    uniformOptAngle = Real.pi / 2 - Real.arcsin (2 / Real.pi) / 2 := by
  rfl

/-- Bounds `π / 4 < uniformOptAngle < π / 2` and `1 < uniformOptAngle`. -/
theorem uniformOptAngle_bounds :
    Real.pi / 4 < uniformOptAngle ∧ uniformOptAngle < Real.pi / 2 ∧ 1 < uniformOptAngle := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h2pi_pos : 0 < 2 / Real.pi := by positivity
  have h2pi_lt : 2 / Real.pi < Real.sqrt 3 / 2 := by
    have h1 : 2 / Real.pi < 2 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (2 / 3 : ℝ) < Real.sqrt 3 / 2 := by
      have hsq : (4 / 3 : ℝ) ^ 2 < 3 := by norm_num
      have hlt : (4 / 3 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        exact Real.sqrt_lt_sqrt (by positivity) hsq
      linarith
    linarith
  have hsin_pi3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have harcsin_pos : 0 < Real.arcsin (2 / Real.pi) := Real.arcsin_pos.mpr h2pi_pos
  have harcsin_lt_pi3 : Real.arcsin (2 / Real.pi) < Real.pi / 3 := by
    have hle1 : 2 / Real.pi ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hlt' : Real.arcsin (2 / Real.pi) < Real.arcsin (Real.sqrt 3 / 2) :=
      Real.arcsin_lt_arcsin (by linarith) h2pi_lt (by rw [← hsin_pi3]; exact Real.sin_le_one _)
    rw [← hsin_pi3, Real.arcsin_sin (by linarith) (by linarith)] at hlt'
    exact hlt'
  have hpi3 : Real.pi / 3 < uniformOptAngle := by
    rw [uniformOptAngle]
    linarith
  refine ⟨by rw [uniformOptAngle]; linarith, by rw [uniformOptAngle]; linarith, by linarith⟩

/-- `sin(2 * uniformOptAngle) = 2 / π`. -/
theorem sin_two_mul_uniformOptAngle :
    Real.sin (2 * uniformOptAngle) = 2 / Real.pi := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h2pi_pos : 0 < 2 / Real.pi := by positivity
  have harg : 2 * uniformOptAngle = Real.pi - Real.arcsin (2 / Real.pi) := by
    rw [uniformOptAngle]
    ring
  rw [harg, Real.sin_pi_sub,
    Real.sin_arcsin (by linarith) ((div_le_one (by positivity)).mpr (by linarith))]

/-- `cos uniformOptAngle * sin uniformOptAngle = 1 / π`. -/
theorem cos_mul_sin_uniformOptAngle :
    Real.cos uniformOptAngle * Real.sin uniformOptAngle = 1 / Real.pi := by
  have h := sin_two_mul_uniformOptAngle
  rw [Real.sin_two_mul] at h
  have hdiv : 2 / Real.pi = 2 * (1 / Real.pi) := by ring
  rw [mul_comm]
  linarith

/-- Normalized 2-step uniform optimal factor `g₁ = β* / 2 + (π / 4) cos² β*`. -/
def uniformTwoStepFactor : ℝ :=
  uniformOptAngle / 2 + (Real.pi / 4) * Real.cos uniformOptAngle ^ 2

/-- Formula for `uniformTwoStepFactor`. -/
theorem uniformTwoStepFactor_eq :
    uniformTwoStepFactor = uniformOptAngle / 2 + (Real.pi / 4) * Real.cos uniformOptAngle ^ 2 := by
  rfl

/-- Strict bounds `1 / 2 < uniformTwoStepFactor < π / 4`. -/
theorem uniformTwoStepFactor_bounds :
    1 / 2 < uniformTwoStepFactor ∧ uniformTwoStepFactor < Real.pi / 4 := by
  have ⟨hβ_pi4, hβ_pi2, hβ_1⟩ := uniformOptAngle_bounds
  have hlo : 1 / 2 < uniformTwoStepFactor := by
    rw [uniformTwoStepFactor]
    have hnonneg : 0 ≤ (Real.pi / 4) * Real.cos uniformOptAngle ^ 2 := by positivity
    linarith
  have hhi : uniformTwoStepFactor < Real.pi / 4 := by
    let h : ℝ → ℝ := fun t ↦ t / 2 + (Real.pi / 4) * Real.cos t ^ 2
    have hcont : ContinuousOn h (Set.Icc uniformOptAngle (Real.pi / 2)) := by
      fun_prop
    have hderiv : ∀ t ∈ Set.Ioo uniformOptAngle (Real.pi / 2), 0 < deriv h t := by
      intro t ht
      have hd : HasDerivAt h (1 / 2 - (Real.pi / 4) * Real.sin (2 * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
          simpa using (hasDerivAt_id t).div_const 2
        have h2 : HasDerivAt (fun s : ℝ ↦ (Real.pi / 4) * Real.cos s ^ 2)
            (-((Real.pi / 4) * (2 * Real.cos t * Real.sin t))) t := by
          have hc := ((Real.hasDerivAt_cos t).pow 2).const_mul (Real.pi / 4)
          convert hc using 1
          ring
        convert h1.fun_add h2 using 1
        rw [Real.sin_two_mul]
        ring
      rw [hd.deriv]
      have hsin_lt : Real.sin (2 * t) < 2 / Real.pi := by
        rw [← sin_two_mul_uniformOptAngle]
        have h1 : Real.pi - 2 * t < Real.pi - 2 * uniformOptAngle := by linarith [ht.1]
        rw [← Real.sin_pi_sub (2 * t), ← Real.sin_pi_sub (2 * uniformOptAngle)]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.2]) (by linarith) h1
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hmul : (Real.pi / 4) * Real.sin (2 * t) < (Real.pi / 4) * (2 / Real.pi) :=
        mul_lt_mul_of_pos_left hsin_lt (by positivity)
      have hsimp : (Real.pi / 4) * (2 / Real.pi) = 1 / 2 := by
        field_simp [hpi_pos.ne']
        ring
      linarith
    have hstrict : StrictMonoOn h (Set.Icc uniformOptAngle (Real.pi / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont (by simpa [interior_Icc] using hderiv)
    have hlt := hstrict ⟨le_rfl, hβ_pi2.le⟩ ⟨hβ_pi2.le, le_rfl⟩ hβ_pi2
    simp only [h, Real.cos_pi_div_two, zero_pow two_ne_zero, mul_zero, add_zero] at hlt
    rw [uniformTwoStepFactor]
    linarith
  exact ⟨hlo, hhi⟩

/-- **Concrete witness for Case-1 Discrepancy 1**: for `N = 2, K = 1` with uniform `p = (1/2, 1/2)`
and `mLast = groverFinalIters 2`, there exists a genuine feasible stationary point of the literal
Lagrangian `L_lit` (`main.tex:224`) with positive `m`, `θ ∈ (0, π/2)` where all partial
derivatives of `L_lit` vanish, yet `8 λ^{(1)*} m^{(1)*} = -1 ≠ 1` refutes Eq. (19). -/
theorem literalLagrangian_sign_counterexample_concrete :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let m : Fin 1 → ℝ := fun _ ↦ uniformOptAngle / Real.sqrt 2
    let θ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ uniformOptAngle
    let lam : Fin 1 → ℝ := fun _ ↦ -(Real.sqrt 2 / (8 * uniformOptAngle))
    IsFeasibleConfig m θ ∧
      (∀ j, 0 < m j) ∧
      (∀ j i, 0 < θ j i ∧ θ j i < Real.pi / 2) ∧
      (∀ j, deriv (fun t ↦
        literalLagrangian p (groverFinalIters 2) (Function.update m j t) θ lam) (m j) = 0) ∧
      (∀ j, deriv (fun t ↦
        literalLagrangian p (groverFinalIters 2) m θ (Function.update lam j t)) (lam j) = 0) ∧
      (∀ ℓ i, deriv (fun t ↦
        literalLagrangian p (groverFinalIters 2) m
          (Function.update θ ℓ (Function.update (θ ℓ) i t)) lam) (θ ℓ i) = 0) ∧
      ¬ SatisfiesOptimalityConditions p (groverFinalIters 2) m θ lam ∧
      ¬ SatisfiesLiteralOpt1 p m θ lam := by
  dsimp only
  set p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set m : Fin 1 → ℝ := fun _ ↦ uniformOptAngle / Real.sqrt 2
  set θ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ uniformOptAngle
  set lam : Fin 1 → ℝ := fun _ ↦ -(Real.sqrt 2 / (8 * uniformOptAngle))
  have ⟨hβ_pi4, hβ_pi2, hβ_1⟩ := uniformOptAngle_bounds
  have hβ_pos : 0 < uniformOptAngle := by linarith
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hopt_neg : SatisfiesOptimalityConditions p (groverFinalIters 2) m θ (-lam) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      fin_cases j
      change ∑ i : Fin 2, p i * modFailPrefixProb θ i (0 : Fin 1).castSucc = 8 * (-lam) 0 * m 0
      have h0 : ∀ i : Fin 2, modFailPrefixProb θ i (0 : Fin 1).castSucc = 1 := fun i ↦
        modFailPrefixProb_zero θ i
      simp only [p, m, lam, Pi.neg_apply, neg_neg, Fin.sum_univ_two, h0, mul_one]
      field_simp [hβ_pos.ne', hsqrt2.ne']
      ring
    · intro j
      fin_cases j
      simp only [θ, m, Fin.sum_univ_two, div_pow, hsq2]
      ring
    · intro ℓ i
      fin_cases ℓ
      change p i * Real.cos (θ 0 i) * Real.sin (θ 0 i) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (0 : ℕ) < (j : ℕ)),
            modStepCount m (groverFinalIters 2) j * modFailPrefixProbWithout θ i 0 j =
        (-lam) 0 * θ 0 i
      have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ (0 : ℕ) < (j : ℕ)) = {1} := by decide
      have hwithout : modFailPrefixProbWithout θ i 0 (1 : Fin 2) = 1 := by
        have h0 : Finset.univ.filter (fun k : Fin 1 ↦ (k : ℕ) < 1 ∧ k ≠ 0) = ∅ := by decide
        rw [modFailPrefixProbWithout_eq_prod]
        change ∏ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ (k : ℕ) < 1 ∧ k ≠ 0),
          Real.cos (θ k i) ^ 2 = 1
        rw [h0, Finset.prod_empty]
      have hm1 : modStepCount m (groverFinalIters 2) (1 : Fin 2) = groverFinalIters 2 :=
        modStepCount_last m (groverFinalIters 2)
      rw [hfilt, Finset.sum_singleton, hm1, hwithout, mul_one, groverFinalIters_eq]
      simp only [p, θ, lam, Pi.neg_apply, neg_neg, Nat.cast_ofNat]
      rw [mul_assoc (1 / 2 : ℝ), cos_mul_sin_uniformOptAngle]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hβ_pos.ne']
      ring
  have hstat :=
    (literalLagrangian_stationary_iff_neg_optimalityConditions p (groverFinalIters 2) m θ lam).mpr
      hopt_neg
  have hp_sum : ∑ i : Fin 2, p i = 1 := by
    simp [p]
  have href := literalLagrangian_stationarity_refutes_opt1_sign (K := 1) Nat.zero_lt_one hp_sum
    (groverFinalIters 2) (hstat.1 0)
  refine ⟨(isFeasibleConfig_iff m θ).mpr hopt_neg.opt_constraint,
    fun _ ↦ div_pos hβ_pos hsqrt2,
    fun _ _ ↦ ⟨hβ_pos, hβ_pi2⟩,
    hstat.1, hstat.2.1, hstat.2.2, href.2.1, href.2.2⟩

/-- **Case-1 Discrepancy 2 (index typo `θ_i^{(j)*}` vs `θ_i^{(k)*}` in Eq. (19), `main.tex:242`)**:
for `N = 2, K = 2` (`n = 3`) with uniform `p = (1/2, 1/2)` and `mLast = groverFinalIters 2`, there
exists an explicit non-degenerate stationary point of `repairedLagrangian` with positive `m, θ, λ`
satisfying all three repaired optimality conditions (`SatisfiesOptimalityConditions`), yet strictly
refuting the literal Eq. (19) (`SatisfiesLiteralOpt1`). -/
theorem stationary_point_refutes_literal_opt1_index :
    ∃ (p : Fin 2 → ℝ) (m : Fin 2 → ℝ) (θ : Fin 2 → Fin 2 → ℝ) (lam : Fin 2 → ℝ),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ j, 0 < m j) ∧ (∀ j, 0 < lam j) ∧
      (∀ j i, 0 < θ j i ∧ θ j i < Real.pi / 2) ∧
      SatisfiesOptimalityConditions p (groverFinalIters 2) m θ lam ∧
      ¬ SatisfiesLiteralOpt1 p m θ lam := by
  have ⟨hβ_pi4, hβ_pi2, hβ_1⟩ := uniformOptAngle_bounds
  have ⟨hg_lo, hg_hi⟩ := uniformTwoStepFactor_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg_pos : 0 < uniformTwoStepFactor := by linarith
  set y : ℝ := 1 / (2 * uniformTwoStepFactor)
  have hy_gt : 2 / Real.pi < y := by
    rw [div_lt_div_iff₀ hpi (by positivity)]
    linarith
  have hy_lt : y < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hy_pos : 0 < y := by positivity
  set α : ℝ := Real.pi / 2 - Real.arcsin y / 2
  set β : ℝ := uniformOptAngle
  have harcsin_lt : Real.arcsin (2 / Real.pi) < Real.arcsin y :=
    Real.arcsin_lt_arcsin (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hpi]) hy_gt hy_lt.le
  have harcsin_lt_pi2 : Real.arcsin y < Real.pi / 2 := by
    have hlt := Real.arcsin_lt_arcsin (by linarith) hy_lt le_rfl
    rwa [Real.arcsin_one] at hlt
  have hα_pos : 0 < α := by
    dsimp [α]
    linarith
  have hα_lt_β : α < β := by
    dsimp [α, β]
    rw [uniformOptAngle_eq]
    linarith
  have hβ_pos : 0 < β := by linarith
  have hsin_2α : Real.sin (2 * α) = y := by
    have harg : 2 * α = Real.pi - Real.arcsin y := by ring
    rw [harg, Real.sin_pi_sub, Real.sin_arcsin (by linarith) hy_lt.le]
  have hcos_sin_α : Real.cos α * Real.sin α = 1 / (4 * uniformTwoStepFactor) := by
    have h := hsin_2α
    rw [Real.sin_two_mul] at h
    have hdiv : Real.cos α * Real.sin α = y / 2 := by linarith
    rw [hdiv]
    dsimp [y]
    field_simp [hg_pos.ne']
    ring
  have hcos_β_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ_pi2⟩
  have hcos_lt : Real.cos β < Real.cos α :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hα_pos.le (by linarith) hα_lt_β
  have hcos_sq_lt : Real.cos β ^ 2 < Real.cos α ^ 2 := by nlinarith
  have hcos_α_pos : 0 < Real.cos α := by linarith
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θ : Fin 2 → Fin 2 → ℝ := fun j _ ↦ if j = 0 then α else β
  let m : Fin 2 → ℝ := fun j ↦ if j = 0 then α / Real.sqrt 2 else β / Real.sqrt 2
  let lam : Fin 2 → ℝ := fun j ↦
    if j = 0 then Real.sqrt 2 / (8 * α) else Real.sqrt 2 * Real.cos α ^ 2 / (8 * β)
  refine ⟨p, m, θ, lam, fun _ ↦ by norm_num, by simp [p], ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · simpa [m] using div_pos hα_pos hsqrt2
    · simpa [m] using div_pos hβ_pos hsqrt2
  · intro j
    fin_cases j
    · simpa [lam] using div_pos hsqrt2 (by positivity)
    · simpa [lam] using div_pos (mul_pos hsqrt2 (sq_pos_of_pos hcos_α_pos)) (by positivity)
  · intro j i
    fin_cases j
    · simpa [θ] using (⟨hα_pos, by linarith⟩ : 0 < α ∧ α < Real.pi / 2)
    · simpa [θ] using (⟨hβ_pos, hβ_pi2⟩ : 0 < β ∧ β < Real.pi / 2)
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · change ∑ i : Fin 2, p i * modFailPrefixProb θ i (0 : Fin 2).castSucc = 8 * lam 0 * m 0
        have h0 : ∀ i : Fin 2, modFailPrefixProb θ i (0 : Fin 2).castSucc = 1 := fun i ↦
          modFailPrefixProb_zero θ i
        simp only [p, m, lam, Fin.sum_univ_two, h0, mul_one, ↓reduceIte]
        field_simp [hα_pos.ne', hsqrt2.ne']
        ring
      · change ∑ i : Fin 2, p i * modFailPrefixProb θ i (1 : Fin 2).castSucc = 8 * lam 1 * m 1
        have hfilt1 : Finset.univ.filter (fun k : Fin 2 ↦ (k : ℕ) < (1 : ℕ)) = {0} := by decide
        have hpref1 : ∀ i : Fin 2, modFailPrefixProb θ i (1 : Fin 2).castSucc = Real.cos α ^ 2 := by
          intro i
          rw [modFailPrefixProb_eq_prod]
          change ∏ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ (k : ℕ) < (1 : ℕ)),
            Real.cos (θ k i) ^ 2 = _
          rw [hfilt1, Finset.prod_singleton]
          simp [θ]
        simp only [p, m, lam, Fin.sum_univ_two, hpref1, one_ne_zero, ↓reduceIte]
        field_simp [hβ_pos.ne', hsqrt2.ne']
        ring
    · intro j
      fin_cases j
      · change ∑ i : Fin 2, θ 0 i ^ 2 = 4 * m 0 ^ 2
        simp only [θ, m, Fin.sum_univ_two, ↓reduceIte, div_pow, hsq2]
        ring
      · change ∑ i : Fin 2, θ 1 i ^ 2 = 4 * m 1 ^ 2
        simp only [θ, m, Fin.sum_univ_two, one_ne_zero, ↓reduceIte, div_pow, hsq2]
        ring
    · intro ℓ i
      fin_cases ℓ
      · have hfilt0 : Finset.univ.filter (fun j : Fin 3 ↦ (0 : ℕ) < (j : ℕ)) = {1, 2} := by
          decide
        have hw1 : modFailPrefixProbWithout θ i 0 (1 : Fin 3) = 1 := by
          have h0 : Finset.univ.filter (fun k : Fin 2 ↦ (k : ℕ) < 1 ∧ k ≠ 0) = ∅ := by decide
          rw [modFailPrefixProbWithout_eq_prod]
          change ∏ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ (k : ℕ) < 1 ∧ k ≠ 0),
            Real.cos (θ k i) ^ 2 = 1
          rw [h0, Finset.prod_empty]
        have hw2 : modFailPrefixProbWithout θ i 0 (2 : Fin 3) = Real.cos β ^ 2 := by
          have h1 : Finset.univ.filter (fun k : Fin 2 ↦ (k : ℕ) < 2 ∧ k ≠ 0) = {1} := by decide
          rw [modFailPrefixProbWithout_eq_prod]
          change ∏ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ (k : ℕ) < 2 ∧ k ≠ 0),
            Real.cos (θ k i) ^ 2 = Real.cos β ^ 2
          rw [h1, Finset.prod_singleton]
          simp [θ]
        have hm1 : modStepCount m (groverFinalIters 2) (1 : Fin 3) = β / Real.sqrt 2 := by
          change modStepCount m (groverFinalIters 2) (1 : Fin 2).castSucc = β / Real.sqrt 2
          rw [modStepCount_castSucc]
          simp [m]
        have hm2 : modStepCount m (groverFinalIters 2) (2 : Fin 3) = groverFinalIters 2 :=
          modStepCount_last m (groverFinalIters 2)
        change p i * Real.cos (θ 0 i) * Real.sin (θ 0 i) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : ℕ) < (j : ℕ)),
              modStepCount m (groverFinalIters 2) j * modFailPrefixProbWithout θ i 0 j =
          lam 0 * θ 0 i
        rw [hfilt0, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hm1, hm2, hw1, hw2, mul_one,
          groverFinalIters_eq]
        simp only [p, θ, lam, ↓reduceIte, Nat.cast_ofNat]
        have hsum_eq :
            β / Real.sqrt 2 + Real.pi / 4 * Real.sqrt 2 * Real.cos β ^ 2 =
              uniformTwoStepFactor * Real.sqrt 2 := by
          rw [uniformTwoStepFactor]
          field_simp [hsqrt2.ne']
          rw [hsq2]
          ring
        rw [hsum_eq, mul_assoc (1 / 2 : ℝ), hcos_sin_α]
        field_simp [hg_pos.ne', hα_pos.ne']
        ring
      · have hfilt1 : Finset.univ.filter (fun j : Fin 3 ↦ (1 : ℕ) < (j : ℕ)) = {2} := by decide
        have hw2 : modFailPrefixProbWithout θ i 1 (2 : Fin 3) = Real.cos α ^ 2 := by
          have h1 : Finset.univ.filter (fun k : Fin 2 ↦ (k : ℕ) < 2 ∧ k ≠ 1) = {0} := by decide
          rw [modFailPrefixProbWithout_eq_prod]
          change ∏ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ (k : ℕ) < 2 ∧ k ≠ 1),
            Real.cos (θ k i) ^ 2 = Real.cos α ^ 2
          rw [h1, Finset.prod_singleton]
          simp [θ]
        have hm2 : modStepCount m (groverFinalIters 2) (2 : Fin 3) = groverFinalIters 2 :=
          modStepCount_last m (groverFinalIters 2)
        change p i * Real.cos (θ 1 i) * Real.sin (θ 1 i) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (1 : ℕ) < (j : ℕ)),
              modStepCount m (groverFinalIters 2) j * modFailPrefixProbWithout θ i 1 j =
          lam 1 * θ 1 i
        rw [hfilt1, Finset.sum_singleton, hm2, hw2, groverFinalIters_eq]
        simp only [p, θ, lam, one_ne_zero, ↓reduceIte, Nat.cast_ofNat]
        rw [mul_assoc (1 / 2 : ℝ), cos_mul_sin_uniformOptAngle]
        field_simp [hpi.ne', hβ_pos.ne']
        ring
  · intro hlit
    have h1 := (satisfiesLiteralOpt1_iff p m θ lam).mp hlit 1
    simp only [p, θ, m, lam, Fin.val_one, Finset.range_one, Finset.prod_singleton,
      Fin.sum_univ_two, one_ne_zero, ↓reduceIte] at h1
    have heq : Real.cos β ^ 2 = Real.cos α ^ 2 := by
      have hrhs :
          8 * (Real.sqrt 2 * Real.cos α ^ 2 / (8 * β)) * (β / Real.sqrt 2) =
            Real.cos α ^ 2 := by
        field_simp [hβ_pos.ne', hsqrt2.ne']
      linarith
    linarith

/-! ### Section 4.1: Transcendental Reduction of Eq. (21) -/

/-- Factoring the prefix failure probability out of Eq. (21):
`∑_{j > ℓ} m_j ∏_{k < j, k ≠ ℓ} cos² θ_i^{(k)} = (∏_{k < ℓ} cos² θ_i^{(k)}) · R_i^{(ℓ)}`. -/
theorem sum_modFailPrefixProbWithout_eq_mul_remainingCost {N K : ℕ} (m : Fin K → ℝ)
    (mLast : ℝ) (θ : Fin K → Fin N → ℝ) (i : Fin N) (ℓ : Fin K) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
        modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j) =
      modFailPrefixProb θ i ℓ.castSucc * remainingCost m mLast θ i ℓ := by
  rw [remainingCost_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hℓj : (ℓ : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
  have hprod :
      modFailPrefixProbWithout θ i ℓ j =
        modFailPrefixProb θ i ℓ.castSucc *
          ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ (ℓ : ℕ) < (k : ℕ) ∧ (k : ℕ) < (j : ℕ)),
            Real.cos (θ k i) ^ 2 := by
    rw [modFailPrefixProbWithout_eq_prod, modFailPrefixProb_eq_prod]
    have hdisj : Disjoint
        (Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (ℓ.castSucc : ℕ)))
        (Finset.univ.filter (fun k : Fin K ↦ (ℓ : ℕ) < (k : ℕ) ∧ (k : ℕ) < (j : ℕ))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hk1 hk2
      omega
    have hunion :
        Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ) ∧ k ≠ ℓ) =
          Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (ℓ.castSucc : ℕ)) ∪
            Finset.univ.filter (fun k : Fin K ↦ (ℓ : ℕ) < (k : ℕ) ∧ (k : ℕ) < (j : ℕ)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.val_castSucc,
        ne_eq, Fin.ext_iff]
      omega
    rw [hunion, Finset.prod_union hdisj]
  rw [hprod]
  ring

/-- Transcendental `sinc(2θ)` form of Eq. (21) (`main.tex:250,262`):
`sin(2 θ_i^{(ℓ)*}) / (2 θ_i^{(ℓ)*}) = λ^{(ℓ)*} / (p_i Q_i^{(ℓ)*} R_i^{(ℓ)*})`. -/
theorem opt_theta_sinc_eq {N K : ℕ} {p : Fin N → ℝ} {mLast : ℝ}
    {m : Fin K → ℝ} {θ : Fin K → Fin N → ℝ} {lam : Fin K → ℝ}
    (hopt : SatisfiesOptimalityConditions p mLast m θ lam)
    {ℓ : Fin K} {i : Fin N} (hθ : θ ℓ i ≠ 0)
    (hden : p i * modFailPrefixProb θ i ℓ.castSucc * remainingCost m mLast θ i ℓ ≠ 0) :
    Real.sin (2 * θ ℓ i) / (2 * θ ℓ i) =
      lam ℓ / (p i * modFailPrefixProb θ i ℓ.castSucc * remainingCost m mLast θ i ℓ) := by
  have h := hopt.opt_theta ℓ i
  rw [sum_modFailPrefixProbWithout_eq_mul_remainingCost] at h
  rw [Real.sin_two_mul, div_eq_div_iff (mul_ne_zero two_ne_zero hθ) hden]
  linarith

/-- Strict antitonicity of `u ↦ sin u / u` on `(0, π]`, justifying unique inversion of the
transcendental optimality equation in Section 4.1 (`main.tex:262`). -/
theorem strictAntiOn_sinc :
    StrictAntiOn (fun u : ℝ ↦ Real.sin u / u) (Set.Ioc 0 Real.pi) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.sin u / u) (Set.Ioc 0 Real.pi) := by
    refine ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id fun u hu ↦ ?_
    exact ne_of_gt hu.1
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi) hcont ?_
  rw [interior_Ioc]
  intro u hu
  have hu0 : u ≠ 0 := ne_of_gt hu.1
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.sin t / t)
      ((Real.cos u * u - Real.sin u) / u ^ 2) u := by
    have h := (Real.hasDerivAt_sin u).fun_div (hasDerivAt_id u) hu0
    simp only [id_eq, mul_one] at h
    exact h
  rw [hderiv.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hu0)
  let g : ℝ → ℝ := fun t ↦ Real.cos t * t - Real.sin t
  have hg_cont : ContinuousOn g (Set.Icc 0 u) := by fun_prop
  have hg_anti : StrictAntiOn g (Set.Icc 0 u) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 u) hg_cont ?_
    rw [interior_Icc]
    intro t ht
    have hgd : HasDerivAt g (-(t * Real.sin t)) t := by
      have h1 := (Real.hasDerivAt_cos t).fun_mul (hasDerivAt_id t)
      have h2 := h1.fun_sub (Real.hasDerivAt_sin t)
      simp only [id_eq] at h2
      convert h2 using 1
      ring
    rw [hgd.deriv]
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_trans ht.2 hu.2)
    have hprod_pos : 0 < t * Real.sin t := mul_pos ht.1 hsin_pos
    linarith
  have hlt := hg_anti ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩ hu.1
  simpa [g] using hlt

/-- For every target ratio `y ∈ (0, 1)`, there exists a unique angle `θ ∈ (0, π / 2)` solving
`sin(2θ) / (2θ) = y` (`main.tex:262`). -/
theorem existsUnique_angle_of_sinc {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃! θ : ℝ, θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ Real.sin (2 * θ) / (2 * θ) = y := by
  let f : ℝ → ℝ := fun u ↦ if u = 0 then 1 else Real.sin u / u
  have hf_eq : ∀ u ≠ 0, f u = Real.sin u / u := fun u hu ↦ by simp [f, hu]
  have hf_tendsto : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0))
    simpa [div_eq_inv_mul, Real.sin_zero, Real.cos_zero] using h
  have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [ContinuousWithinAt, show f 0 = 1 by simp [f]]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.mp hf_tendsto ε hε
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1] with t ht _
      by_cases ht0 : t = 0
      · subst ht0
        simpa [f] using hε
      · simpa [f, ht0] using ht ht0
    · have hcont_u : ContinuousAt (fun t : ℝ ↦ Real.sin t / t) u :=
        Real.continuous_sin.continuousAt.div continuousAt_id hu0
      have hev : f =ᶠ[𝓝 u] (fun t : ℝ ↦ Real.sin t / t) := by
        filter_upwards [eventually_ne_nhds hu0] with t ht
        simp [f, ht]
      exact (hcont_u.congr hev.symm).continuousWithinAt
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hf0 : f 0 = 1 := by simp [f]
  have hfpi : f Real.pi = 0 := by simp [f, hpi_pos.ne', Real.sin_pi]
  have hmem_ivt : y ∈ Set.Ioo (f Real.pi) (f 0) := by
    rw [hf0, hfpi]
    exact ⟨hy0, hy1⟩
  obtain ⟨u, hu_mem, hfu⟩ := intermediate_value_Ioo' hpi_pos.le hf_cont hmem_ivt
  have hu0 : u ≠ 0 := ne_of_gt hu_mem.1
  rw [hf_eq u hu0] at hfu
  refine ⟨u / 2, ⟨⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩, ?_⟩, ?_⟩
  · have h2 : 2 * (u / 2) = u := by ring
    rwa [h2]
  · rintro θ ⟨hθ_mem, hθ_eq⟩
    have h2θ_mem : 2 * θ ∈ Set.Ioc 0 Real.pi := ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
    have hu_ioc : u ∈ Set.Ioc 0 Real.pi := ⟨hu_mem.1, hu_mem.2.le⟩
    have h2eq : 2 * θ = u := strictAntiOn_sinc.injOn h2θ_mem hu_ioc (hθ_eq.trans hfu.symm)
    linarith

end

end Papers.arxiv_2207_10770
