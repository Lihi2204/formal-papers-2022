module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Simon Lacoste-Julien,
   Nicolas Loizou, "Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants
   and Convergence to Exact Solution", arXiv:2205.04583, https://arxiv.org/abs/2205.04583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04583.LowerBoundSPS

import Mathlib.Analysis.Convex.Jensen

/-!
# Decreasing Stochastic Polyak Stepsize (DecSPS): Convergence and Unbounded Iterate Bounds

This module formalizes the Decreasing Stochastic Polyak Stepsize (`DecSPS`) algorithm, its
stepsize sandwich bounds and monotonicity, expected `O(1 / K)` and `O(1 / √K)` convex convergence
rates under bounded iterates, and almost-sure global iterate boundedness and `O(1 / √K)`
convergence without bounded-domain assumptions in the strongly convex smooth regime, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2205_04583.decSPCPrev`, `Papers.arxiv_2205_04583.decSPSStepVal`,
  `Papers.arxiv_2205_04583.decSPSState`, `Papers.arxiv_2205_04583.decSPSIter`,
  `Papers.arxiv_2205_04583.decSPSStepsize`: recursive state, iterate sequence, and adaptive
  decreasing stepsize for `DecSPS`, together with `dependsOnlyBefore` measurability lemmas.
* `Papers.arxiv_2205_04583.decSPSStepsize_bounds`,
  `Papers.arxiv_2205_04583.decSPSStepsize_antitone`,
  `Papers.arxiv_2205_04583.decSPSStepsize_pos`,
  `Papers.arxiv_2205_04583.decSPSStepsize_sq_mul_norm_sq_le`: uniform lower/upper sandwich bounds,
  antitonicity (`γ_{k+1} ≤ γ_k`), positivity, and quadratic gradient bound for `DecSPS`.
* `Papers.arxiv_2205_04583.decSmoothTilde`,
  `Papers.arxiv_2205_04583.decSPS_expected_max_convex_rate`,
  `Papers.arxiv_2205_04583.decSPS_bounded_domain_convex_rate`,
  `Papers.arxiv_2205_04583.sum_inv_sqrt_succ_le`,
  `Papers.arxiv_2205_04583.decSPS_sqrt_convex_rate`: general and `c_k = √(k + 1)` convex
  convergence rates for `DecSPS`.
* `Papers.arxiv_2205_04583.rec_contraction_bound`,
  `Papers.arxiv_2205_04583.minStrongConvex`,
  `Papers.arxiv_2205_04583.decSPSMaxRadiusSq`,
  `Papers.arxiv_2205_04583.decSPS_stronglyConvex_iterate_bound_of_mem`,
  `Papers.arxiv_2205_04583.decSPS_stronglyConvex_iterate_bound`,
  `Papers.arxiv_2205_04583.decSPS_unbounded_stronglyConvex_rate`: sublinear-rate recurrence
  contraction lemma, pathwise and almost-sure global iterate radius bound `D_max^2`, and
  unconstrained `O(1 / √K)` convergence rate under componentwise strong convexity.
* `Papers.arxiv_2205_04583.exists_counterexample_lemma_easy_bounds_direction`,
  `Papers.arxiv_2205_04583.exists_noninterpolated_fin2_decSPS_witness`: counterexample to the
  misprinted monotonicity direction in the stepsize bounds lemma and concrete non-interpolated 2D
  strongly convex witness.

## Source correspondence

* Section 5.1, Section 5.2, and Appendix D in
  `neurips_2022.tex` (`arXiv:2205.04583v1`).

## Formalization Notes

* In  (`neurips_2022.tex`, Section 5.1,
  `arXiv:2205.04583v1`), the displayed lemma statement prints `\gamma_{k-1} \le \gamma_k` instead
  of `\gamma_k \le \gamma_{k-1}`, whereas the remark immediately following it and the proof in
  Appendix D.1 establish that `\gamma_k` is non-increasing (`\gamma_k \le c_{k-1}\gamma_{k-1}/c_k
  \le \gamma_{k-1}`). `Papers.arxiv_2205_04583.decSPSStepsize_antitone` formalizes the true
  non-increasing property `γ_{k+1} ≤ γ_k`, and
  `Papers.arxiv_2205_04583.exists_counterexample_lemma_easy_bounds_direction` gives an explicit
  counterexample to `γ_0 ≤ γ_1`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2205_04583

/-! ### DecSPS stepsize and state recursion -/

section DecSPSDefs

/-- Previous scaling coefficient `c_{k-1}` with convention `c_{-1} = c_0`. -/
def decSPCPrev (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then c 0 else c (k - 1)

/-- Defining formula for `Papers.arxiv_2205_04583.decSPCPrev`. -/
theorem decSPCPrev_def (c : ℕ → ℝ) (k : ℕ) :
    decSPCPrev c k = if k = 0 then c 0 else c (k - 1) := rfl

@[simp, grind =]
theorem decSPCPrev_zero (c : ℕ → ℝ) : decSPCPrev c 0 = c 0 := rfl

@[simp, grind =]
theorem decSPCPrev_succ (c : ℕ → ℝ) (k : ℕ) : decSPCPrev c (k + 1) = c k := rfl

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}

/-- Single-step `DecSPS` stepsize value given current scaling `c_k`, previous product
`c_{k-1} * γ_{k-1}`, mini-batch `S`, and point `x`, returning `prev_prod / c_k` when
`batchGrad g S x = 0`. -/
noncomputable def decSPSStepVal (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c_k prev_prod : ℝ) (S : Finset (Fin n)) (x : H) : ℝ := by
  classical
  exact if batchGrad g S x = 0 then prev_prod / c_k
    else min ((batchObj f S x - lStar S) / ‖batchGrad g S x‖ ^ 2) prev_prod / c_k

/-- Defining formula for `Papers.arxiv_2205_04583.decSPSStepVal`. -/
theorem decSPSStepVal_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c_k prev_prod : ℝ) (S : Finset (Fin n)) (x : H)
    [Decidable (batchGrad g S x = 0)] :
    decSPSStepVal f g lStar c_k prev_prod S x =
      if batchGrad g S x = 0 then prev_prod / c_k
      else min ((batchObj f S x - lStar S) / ‖batchGrad g S x‖ ^ 2) prev_prod / c_k := by
  unfold decSPSStepVal
  congr

@[simp, grind =]
theorem decSPSStepVal_zero_grad (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c_k prev_prod : ℝ) (S : Finset (Fin n)) {x : H}
    (hg : batchGrad g S x = 0) :
    decSPSStepVal f g lStar c_k prev_prod S x = prev_prod / c_k := by
  classical simp [decSPSStepVal_def, hg]

theorem decSPSStepVal_of_ne_zero (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c_k prev_prod : ℝ) (S : Finset (Fin n)) {x : H}
    (hg : batchGrad g S x ≠ 0) :
    decSPSStepVal f g lStar c_k prev_prod S x =
      min ((batchObj f S x - lStar S) / ‖batchGrad g S x‖ ^ 2) prev_prod / c_k := by
  classical simp [decSPSStepVal_def, hg]

/-- Joint `(x^k, γ_{k-1})` state recursion for `DecSPS` starting from `(x₀, γ_b)`. -/
noncomputable def decSPSState (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) : ℕ → H × ℝ
  | 0 => (x₀, γ_b)
  | k + 1 =>
    let st := decSPSState f g lStar c γ_b x₀ ω k
    let γ_k := decSPSStepVal f g lStar (c k) (decSPCPrev c k * st.2) (ω k) st.1
    (st.1 - γ_k • batchGrad g (ω k) st.1, γ_k)

/-- Defining recursion for `Papers.arxiv_2205_04583.decSPSState`. -/
theorem decSPSState_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    decSPSState f g lStar c γ_b x₀ ω k =
      Nat.rec (x₀, γ_b)
        (fun j st ↦
          let γ_j := decSPSStepVal f g lStar (c j) (decSPCPrev c j * st.2) (ω j) st.1
          (st.1 - γ_j • batchGrad g (ω j) st.1, γ_j))
        k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (let st := decSPSState f g lStar c γ_b x₀ ω k
      let γ_k := decSPSStepVal f g lStar (c k) (decSPCPrev c k * st.2) (ω k) st.1
      (st.1 - γ_k • batchGrad g (ω k) st.1, γ_k)) = _
    rw [ih]

/-- Iterate sequence `x^k` generated by SGD with `DecSPS`. -/
noncomputable def decSPSIter (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) : H :=
  (decSPSState f g lStar c γ_b x₀ ω k).1

/-- Defining formula for `Papers.arxiv_2205_04583.decSPSIter`. -/
theorem decSPSIter_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    decSPSIter f g lStar c γ_b x₀ ω k = (decSPSState f g lStar c γ_b x₀ ω k).1 := rfl

/-- Adaptive stepsize `γ_k` generated by `DecSPS` at iteration `k`. -/
noncomputable def decSPSStepsize (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) : ℝ :=
  decSPSStepVal f g lStar (c k)
    (decSPCPrev c k * (decSPSState f g lStar c γ_b x₀ ω k).2)
    (ω k) (decSPSIter f g lStar c γ_b x₀ ω k)

/-- Defining formula for `Papers.arxiv_2205_04583.decSPSStepsize`. -/
theorem decSPSStepsize_def (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    decSPSStepsize f g lStar c γ_b x₀ ω k =
      decSPSStepVal f g lStar (c k)
        (decSPCPrev c k * (decSPSState f g lStar c γ_b x₀ ω k).2)
        (ω k) (decSPSIter f g lStar c γ_b x₀ ω k) := rfl

@[simp, grind =]
theorem decSPSState_zero (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) :
    decSPSState f g lStar c γ_b x₀ ω 0 = (x₀, γ_b) := rfl

@[simp, grind =]
theorem decSPSState_succ (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    decSPSState f g lStar c γ_b x₀ ω (k + 1) =
      (decSPSIter f g lStar c γ_b x₀ ω k -
          decSPSStepsize f g lStar c γ_b x₀ ω k •
            batchGrad g (ω k) (decSPSIter f g lStar c γ_b x₀ ω k),
        decSPSStepsize f g lStar c γ_b x₀ ω k) := rfl

@[simp, grind =]
theorem decSPSIter_zero (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) :
    decSPSIter f g lStar c γ_b x₀ ω 0 = x₀ := rfl

@[simp, grind =]
theorem decSPSIter_succ (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    decSPSIter f g lStar c γ_b x₀ ω (k + 1) =
      decSPSIter f g lStar c γ_b x₀ ω k -
        decSPSStepsize f g lStar c γ_b x₀ ω k •
          batchGrad g (ω k) (decSPSIter f g lStar c γ_b x₀ ω k) := rfl

theorem decSPSState_snd_succ (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    (decSPSState f g lStar c γ_b x₀ ω (k + 1)).2 = decSPSStepsize f g lStar c γ_b x₀ ω k := rfl

@[simp, grind =]
theorem decSPSStepsize_zero (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n)) :
    decSPSStepsize f g lStar c γ_b x₀ ω 0 =
      decSPSStepVal f g lStar (c 0) (c 0 * γ_b) (ω 0) x₀ := rfl

@[simp, grind =]
theorem decSPSStepsize_succ (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    decSPSStepsize f g lStar c γ_b x₀ ω (k + 1) =
      decSPSStepVal f g lStar (c (k + 1)) (c k * decSPSStepsize f g lStar c γ_b x₀ ω k)
        (ω (k + 1)) (decSPSIter f g lStar c γ_b x₀ ω (k + 1)) := rfl

/-- The `k`-th `DecSPS` state depends only on mini-batches strictly before time `k`. -/
theorem dependsOnlyBefore_decSPSState (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H) (k : ℕ) :
    dependsOnlyBefore k (fun ω ↦ decSPSState f g lStar c γ_b x₀ ω k) := by
  induction k with
  | zero => exact dependsOnlyBefore_const (x₀, γ_b)
  | succ k ih =>
    let step : H × ℝ → Finset (Fin n) → H × ℝ := fun st S ↦
      let γ_k := decSPSStepVal f g lStar (c k) (decSPCPrev c k * st.2) S st.1
      (st.1 - γ_k • batchGrad g S st.1, γ_k)
    exact dependsOnlyBefore_step ih step

/-- The `k`-th `DecSPS` iterate depends only on mini-batches strictly before time `k`. -/
theorem dependsOnlyBefore_decSPSIter (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H) (k : ℕ) :
    dependsOnlyBefore k (fun ω ↦ decSPSIter f g lStar c γ_b x₀ ω k) :=
  (dependsOnlyBefore_decSPSState f g lStar c γ_b x₀ k).comp Prod.fst

/-- The `k`-th `DecSPS` stepsize depends only on mini-batches at times `0, ..., k`. -/
theorem dependsOnlyBefore_decSPSStepsize (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ : H) (k : ℕ) :
    dependsOnlyBefore (k + 1) (fun ω ↦ decSPSStepsize f g lStar c γ_b x₀ ω k) :=
  (dependsOnlyBefore_decSPSState f g lStar c γ_b x₀ (k + 1)).comp Prod.snd

end DecSPSDefs

/-! ### DecSPS stepsize bounds, monotonicity, and quadratic gradient inequality -/

section StepsizeBounds

private lemma decSPSStepVal_nonneg {H : Type*} [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H} {lStar : Finset (Fin n) → ℝ}
    {c_k prev_prod : ℝ} (hc : 0 < c_k) (hprev : 0 ≤ prev_prod)
    {S : Finset (Fin n)} {x : H} (hl : lStar S ≤ batchObj f S x) :
    0 ≤ decSPSStepVal f g lStar c_k prev_prod S x := by
  classical
  rw [decSPSStepVal_def]
  split_ifs
  · exact div_nonneg hprev hc.le
  · exact div_nonneg (le_min (div_nonneg (sub_nonneg.2 hl) (sq_nonneg _)) hprev) hc.le

private lemma decSPSStepsize_nonneg_of_le {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n B : ℕ} {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} {γ_b : ℝ} (hγb : 0 ≤ γ_b)
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ)
    (hc_pos : ∀ j ≤ k, 0 < c j) (hω : ∀ j ≤ k, ω j ∈ batchFinset n B) :
    0 ≤ decSPSStepsize f g lStar c γ_b x₀ ω k := by
  induction k with
  | zero =>
    rw [decSPSStepsize_zero]
    exact decSPSStepVal_nonneg (hc_pos 0 le_rfl) (mul_nonneg (hc_pos 0 le_rfl).le hγb)
      (hlStar (ω 0) (hω 0 le_rfl) x₀)
  | succ k ih =>
    rw [decSPSStepsize_succ]
    have hprev : 0 ≤ c k * decSPSStepsize f g lStar c γ_b x₀ ω k :=
      mul_nonneg (hc_pos k (Nat.le_succ k)).le
        (ih (fun j hj ↦ hc_pos j (Nat.le_succ_of_le hj))
          (fun j hj ↦ hω j (Nat.le_succ_of_le hj)))
    exact decSPSStepVal_nonneg (hc_pos (k + 1) le_rfl) hprev
      (hlStar (ω (k + 1)) (hω (k + 1) le_rfl) (decSPSIter f g lStar c γ_b x₀ ω (k + 1)))

private lemma decSPSStepVal_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (lStar : Finset (Fin n) → ℝ) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    {c_k c₀ γ_b prev_prod : ℝ} (hc_k : 0 < c_k)
    (hprev_low : min (1 / (2 * maxSmooth hn L)) (c₀ * γ_b) ≤ prev_prod)
    (hprev_upp : prev_prod ≤ c₀ * γ_b)
    {S : Finset (Fin n)} (hS : S ∈ batchFinset n B) (x : H) :
    min (1 / (2 * c_k * maxSmooth hn L)) (c₀ * γ_b / c_k) ≤
        decSPSStepVal f g lStar c_k prev_prod S x ∧
      decSPSStepVal f g lStar c_k prev_prod S x ≤ c₀ * γ_b / c_k := by
  have hS_ne : S.Nonempty := nonempty_of_mem_batchFinset hB1 hS
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hfS_smooth : TauCeti.HasLipschitzGrad (maxSmooth hn L) (batchObj f S) (batchGrad g S) :=
    hasLipschitzGrad_batchObj f g hS_ne fun i _ ↦ (hsmooth i).mono (le_maxSmooth hn L i)
  have hdiv_min : ∀ {u : ℝ},
      min (1 / (2 * maxSmooth hn L)) (c₀ * γ_b) ≤ u →
      min (1 / (2 * c_k * maxSmooth hn L)) (c₀ * γ_b / c_k) ≤ u / c_k := by
    intro u hu
    rcases min_le_iff.1 hu with hA | hB
    · refine min_le_of_left_le ?_
      rw [show 1 / (2 * c_k * maxSmooth hn L) = (1 / (2 * maxSmooth hn L)) / c_k by ring]
      exact div_le_div_of_nonneg_right hA hc_k.le
    · exact min_le_of_right_le (div_le_div_of_nonneg_right hB hc_k.le)
  classical
  rw [decSPSStepVal_def]
  split_ifs with hgx
  · exact ⟨hdiv_min hprev_low, div_le_div_of_nonneg_right hprev_upp hc_k.le⟩
  · have hself : ‖batchGrad g S x‖ ^ 2 ≤ 2 * maxSmooth hn L * (batchObj f S x - lStar S) :=
      TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLmax
        (hfS_smooth.apply_le_add_inner_add_div_norm_sq x) (hlStar S hS)
    have hgn : 0 < ‖batchGrad g S x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hgx)
    have hq : 1 / (2 * maxSmooth hn L) ≤ (batchObj f S x - lStar S) / ‖batchGrad g S x‖ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hgn]
      nlinarith
    exact ⟨hdiv_min (le_min ((min_le_left _ _).trans hq) hprev_low),
      div_le_div_of_nonneg_right ((min_le_right _ _).trans hprev_upp) hc_k.le⟩

private lemma decSPSStepsize_bounds_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (γ_b : ℝ) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ)
    (hc_pos : ∀ j ≤ k, 0 < c j) (hω : ∀ j ≤ k, ω j ∈ batchFinset n B) :
    min (1 / (2 * c k * maxSmooth hn L)) (c 0 * γ_b / c k) ≤
        decSPSStepsize f g lStar c γ_b x₀ ω k ∧
      decSPSStepsize f g lStar c γ_b x₀ ω k ≤ c 0 * γ_b / c k := by
  induction k with
  | zero =>
    rw [decSPSStepsize_zero]
    exact decSPSStepVal_bounds hn hB1 lStar hL hsmooth hlStar (hc_pos 0 le_rfl)
      (min_le_right _ _) le_rfl (hω 0 le_rfl) x₀
  | succ k ih =>
    obtain ⟨ih_low, ih_upp⟩ := ih
      (fun j hj ↦ hc_pos j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hω j (Nat.le_succ_of_le hj))
    have hck_pos : 0 < c k := hc_pos k (Nat.le_succ k)
    have hprev_upp : c k * decSPSStepsize f g lStar c γ_b x₀ ω k ≤ c 0 * γ_b :=
      (mul_le_mul_of_nonneg_left ih_upp hck_pos.le).trans_eq
        (mul_div_cancel₀ _ hck_pos.ne')
    have hprev_low : min (1 / (2 * maxSmooth hn L)) (c 0 * γ_b) ≤
        c k * decSPSStepsize f g lStar c γ_b x₀ ω k := by
      rcases min_le_iff.1 ih_low with hA | hB
      · refine min_le_of_left_le ?_
        have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
        have hck_ne : c k ≠ 0 := hck_pos.ne'
        exact (mul_le_mul_of_nonneg_left hA hck_pos.le).trans_eq' (by field_simp)
      · exact min_le_of_right_le
          ((mul_le_mul_of_nonneg_left hB hck_pos.le).trans_eq'
            (mul_div_cancel₀ (c 0 * γ_b) hck_pos.ne'))
    rw [decSPSStepsize_succ]
    exact decSPSStepVal_bounds hn hB1 lStar hL hsmooth hlStar (hc_pos (k + 1) le_rfl)
      hprev_low hprev_upp (hω (k + 1) le_rfl) (decSPSIter f g lStar c γ_b x₀ ω (k + 1))

/-- Uniform lower and upper sandwich bounds for `DecSPS` stepsizes:
`min (1 / (2 * c k * L_max)) (c 0 * γ_b / c k) ≤ γ_k ≤ c 0 * γ_b / c k`. -/
theorem decSPSStepsize_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) {γ_b : ℝ}
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {ω : ℕ → Finset (Fin n)} (hω : ∀ j, ω j ∈ batchFinset n B) (k : ℕ) :
    min (1 / (2 * c k * maxSmooth hn L)) (c 0 * γ_b / c k) ≤
        decSPSStepsize f g lStar c γ_b x₀ ω k ∧
      decSPSStepsize f g lStar c γ_b x₀ ω k ≤ c 0 * γ_b / c k :=
  decSPSStepsize_bounds_of_le hn hB1 lStar γ_b hL hsmooth hlStar x₀ ω k
    (fun j _ ↦ hc_pos j) (fun j _ ↦ hω j)

private lemma decSPSStepsize_antitone_of_le {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n B : ℕ} {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} {γ_b : ℝ} (hγb : 0 ≤ γ_b)
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ)
    (hc_pos : ∀ j ≤ k + 1, 0 < c j) (hc_le : c k ≤ c (k + 1))
    (hω : ∀ j ≤ k, ω j ∈ batchFinset n B) :
    decSPSStepsize f g lStar c γ_b x₀ ω (k + 1) ≤
      decSPSStepsize f g lStar c γ_b x₀ ω k := by
  rw [decSPSStepsize_succ]
  have h1 : decSPSStepVal f g lStar (c (k + 1)) (c k * decSPSStepsize f g lStar c γ_b x₀ ω k)
        (ω (k + 1)) (decSPSIter f g lStar c γ_b x₀ ω (k + 1)) ≤
      (c k * decSPSStepsize f g lStar c γ_b x₀ ω k) / c (k + 1) := by
    classical
    rw [decSPSStepVal_def]
    split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (min_le_right _ _) (hc_pos (k + 1) le_rfl).le
  have hγ_nonneg : 0 ≤ decSPSStepsize f g lStar c γ_b x₀ ω k :=
    decSPSStepsize_nonneg_of_le lStar hγb hlStar x₀ ω k
      (fun j hj ↦ hc_pos j (Nat.le_succ_of_le hj)) hω
  have h2 : (c k * decSPSStepsize f g lStar c γ_b x₀ ω k) / c (k + 1) ≤
      decSPSStepsize f g lStar c γ_b x₀ ω k := by
    rw [div_le_iff₀ (hc_pos (k + 1) le_rfl), mul_comm (decSPSStepsize f g lStar c γ_b x₀ ω k)]
    exact mul_le_mul_of_nonneg_right hc_le hγ_nonneg
  exact h1.trans h2

/-- Monotonicity (non-increasing property) `γ_{k+1} ≤ γ_k` of `DecSPS` stepsizes whenever `c` is
non-decreasing and positive. -/
theorem decSPSStepsize_antitone {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n B : ℕ} {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_mono : Monotone c) {γ_b : ℝ} (hγb : 0 ≤ γ_b)
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {ω : ℕ → Finset (Fin n)} (hω : ∀ j, ω j ∈ batchFinset n B) (k : ℕ) :
    decSPSStepsize f g lStar c γ_b x₀ ω (k + 1) ≤
      decSPSStepsize f g lStar c γ_b x₀ ω k :=
  decSPSStepsize_antitone_of_le lStar hγb hlStar x₀ ω k
    (fun j _ ↦ hc_pos j) (hc_mono (Nat.le_succ k)) (fun j _ ↦ hω j)

private lemma decSPSStepsize_pos_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} {γ_b : ℝ} (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ)
    (hc_pos : ∀ j ≤ k, 0 < c j) (hω : ∀ j ≤ k, ω j ∈ batchFinset n B) :
    0 < decSPSStepsize f g lStar c γ_b x₀ ω k := by
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hc0 : 0 < c 0 := hc_pos 0 (Nat.zero_le k)
  have hck : 0 < c k := hc_pos k le_rfl
  exact (lt_min (by positivity) (by positivity)).trans_le
    (decSPSStepsize_bounds_of_le hn hB1 lStar γ_b hL hsmooth hlStar x₀ ω k hc_pos hω).1

/-- Strict positivity `0 < γ_k` of `DecSPS` stepsizes when `0 < γ_b`, `0 < c_k`, and `0 < L_i`. -/
theorem decSPSStepsize_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) {γ_b : ℝ} (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {ω : ℕ → Finset (Fin n)} (hω : ∀ j, ω j ∈ batchFinset n B) (k : ℕ) :
    0 < decSPSStepsize f g lStar c γ_b x₀ ω k :=
  decSPSStepsize_pos_of_le hn hB1 lStar hγb hL hsmooth hlStar x₀ ω k
    (fun j _ ↦ hc_pos j) (fun j _ ↦ hω j)

private lemma decSPSStepVal_sq_mul_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [Module ℝ H] {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) {c_k prev_prod : ℝ} (hc : 0 < c_k) (hprev : 0 ≤ prev_prod)
    {S : Finset (Fin n)} {x : H} (hl : lStar S ≤ batchObj f S x) :
    decSPSStepVal f g lStar c_k prev_prod S x ^ 2 * ‖batchGrad g S x‖ ^ 2 ≤
      (decSPSStepVal f g lStar c_k prev_prod S x / c_k) * (batchObj f S x - lStar S) := by
  set γ := decSPSStepVal f g lStar c_k prev_prod S x
  have hγ_nonneg : 0 ≤ γ := decSPSStepVal_nonneg hc hprev hl
  rcases eq_or_ne (batchGrad g S x) 0 with hgx | hgx
  · rw [hgx, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (div_nonneg hγ_nonneg hc.le) (sub_nonneg.2 hl)
  · have hγ_le : γ ≤ ((batchObj f S x - lStar S) / ‖batchGrad g S x‖ ^ 2) / c_k := by
      rw [show γ = decSPSStepVal f g lStar c_k prev_prod S x from rfl,
        decSPSStepVal_of_ne_zero f g lStar c_k prev_prod S hgx]
      exact div_le_div_of_nonneg_right (min_le_left _ _) hc.le
    have hgn : ‖batchGrad g S x‖ ≠ 0 := norm_ne_zero_iff.2 hgx
    have hc_ne : c_k ≠ 0 := hc.ne'
    have hmul1 : γ * ‖batchGrad g S x‖ ^ 2 ≤ (batchObj f S x - lStar S) / c_k :=
      (mul_le_mul_of_nonneg_right hγ_le (sq_nonneg _)).trans_eq (by field_simp)
    exact (mul_le_mul_of_nonneg_left hmul1 hγ_nonneg).trans_eq' (by ring) |>.trans_eq (by ring)

private lemma decSPSStepsize_sq_mul_norm_sq_le_of_le {H : Type*} [NormedAddCommGroup H]
    [Module ℝ H] {n B : ℕ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (lStar : Finset (Fin n) → ℝ) {c : ℕ → ℝ} {γ_b : ℝ} (hγb : 0 ≤ γ_b)
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ)
    (hc_pos : ∀ j ≤ k, 0 < c j) (hω : ∀ j ≤ k, ω j ∈ batchFinset n B) :
    decSPSStepsize f g lStar c γ_b x₀ ω k ^ 2 *
        ‖batchGrad g (ω k) (decSPSIter f g lStar c γ_b x₀ ω k)‖ ^ 2 ≤
      (decSPSStepsize f g lStar c γ_b x₀ ω k / c k) *
        (batchObj f (ω k) (decSPSIter f g lStar c γ_b x₀ ω k) - lStar (ω k)) := by
  rcases k with _ | k
  · exact decSPSStepVal_sq_mul_norm_sq_le f g lStar (hc_pos 0 le_rfl)
      (mul_nonneg (hc_pos 0 le_rfl).le hγb) (hlStar (ω 0) (hω 0 le_rfl) x₀)
  · have hprev : 0 ≤ c k * decSPSStepsize f g lStar c γ_b x₀ ω k :=
      mul_nonneg (hc_pos k (Nat.le_succ k)).le
        (decSPSStepsize_nonneg_of_le lStar hγb hlStar x₀ ω k
          (fun j hj ↦ hc_pos j (Nat.le_succ_of_le hj))
          (fun j hj ↦ hω j (Nat.le_succ_of_le hj)))
    exact decSPSStepVal_sq_mul_norm_sq_le f g lStar (hc_pos (k + 1) le_rfl) hprev
      (hlStar (ω (k + 1)) (hω (k + 1) le_rfl) (decSPSIter f g lStar c γ_b x₀ ω (k + 1)))

/-- Fundamental quadratic gradient bound for `DecSPS`:
`γ_k^2 * ‖∇f_{S_k}(x^k)‖^2 ≤ (γ_k / c_k) * (f_{S_k}(x^k) - ℓ_{S_k}^*)`. -/
theorem decSPSStepsize_sq_mul_norm_sq_le {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n B : ℕ} {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) {γ_b : ℝ} (hγb : 0 ≤ γ_b)
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {ω : ℕ → Finset (Fin n)} (hω : ∀ j, ω j ∈ batchFinset n B) (k : ℕ) :
    decSPSStepsize f g lStar c γ_b x₀ ω k ^ 2 *
        ‖batchGrad g (ω k) (decSPSIter f g lStar c γ_b x₀ ω k)‖ ^ 2 ≤
      (decSPSStepsize f g lStar c γ_b x₀ ω k / c k) *
        (batchObj f (ω k) (decSPSIter f g lStar c γ_b x₀ ω k) - lStar (ω k)) :=
  decSPSStepsize_sq_mul_norm_sq_le_of_le lStar hγb hlStar x₀ ω k
    (fun j _ ↦ hc_pos j) (fun j _ ↦ hω j)

end StepsizeBounds

/-! ### Convergence of DecSPS under bounded iterates -/

section BoundedDomainConvergence

/-- Effective smoothness constant `L_tilde = max (max_i L_i) (1 / (2 * c_0 * γ_b))` appearing in
`DecSPS` convergence rates. -/
noncomputable def decSmoothTilde {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) (c₀ γ_b : ℝ) : ℝ :=
  max (maxSmooth hn L) (1 / (2 * c₀ * γ_b))

/-- Defining formula for `Papers.arxiv_2205_04583.decSmoothTilde`. -/
theorem decSmoothTilde_def {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) (c₀ γ_b : ℝ) :
    decSmoothTilde hn L c₀ γ_b = max (maxSmooth hn L) (1 / (2 * c₀ * γ_b)) := rfl

/-- Positivity of `decSmoothTilde hn L c₀ γ_b` whenever component smoothness constants are
positive. -/
theorem decSmoothTilde_pos {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (c₀ γ_b : ℝ) : 0 < decSmoothTilde hn L c₀ γ_b :=
  (maxSmooth_pos hn hL).trans_le (le_max_left _ _)

private lemma inv_decSPSStepsize_le_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} {γ_b : ℝ} (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ)
    (hc_pos : ∀ j ≤ k, 0 < c j) (hω : ∀ j ≤ k, ω j ∈ batchFinset n B) :
    (decSPSStepsize f g lStar c γ_b x₀ ω k)⁻¹ ≤
      2 * c k * decSmoothTilde hn L (c 0) γ_b := by
  have hLmax : 0 < maxSmooth hn L := maxSmooth_pos hn hL
  have hc0 : 0 < c 0 := hc_pos 0 (Nat.zero_le k)
  have hck : 0 < c k := hc_pos k le_rfl
  have hlow := (decSPSStepsize_bounds_of_le hn hB1 lStar γ_b hL hsmooth hlStar x₀ ω k
    hc_pos hω).1
  rcases min_le_iff.1 hlow with hA | hB
  · have hinv : (decSPSStepsize f g lStar c γ_b x₀ ω k)⁻¹ ≤ 2 * c k * maxSmooth hn L := by
      simpa using inv_anti₀ (by positivity) hA
    exact hinv.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · have hc0_ne : c 0 ≠ 0 := hc0.ne'
    have hγb_ne : γ_b ≠ 0 := hγb.ne'
    have hinv : (decSPSStepsize f g lStar c γ_b x₀ ω k)⁻¹ ≤
        2 * c k * (1 / (2 * c 0 * γ_b)) :=
      (inv_anti₀ (by positivity) hB).trans_eq (by field_simp)
    exact hinv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

private lemma sum_div_sub_div_le {e γ : ℕ → ℝ} (m : ℕ) (he : ∀ k ≤ m + 1, 0 ≤ e k)
    (hγ_pos : ∀ k ≤ m, 0 < γ k) (hγ_anti : ∀ k < m, γ (k + 1) ≤ γ k) :
    ∑ k ∈ Finset.range (m + 1), (e k / γ k - e (k + 1) / γ k) ≤
      ((Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero m)) e) / γ m := by
  have hind : ∀ j ≤ m,
      ∑ k ∈ Finset.range (j + 1), (e k / γ k - e (k + 1) / γ k) ≤
        (((Finset.range (j + 1)).sup'
          (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero j)) e) - e (j + 1)) / γ j := by
    intro j hj
    induction j with
    | zero => simp [sub_div]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      set M1 := (Finset.range (j + 1)).sup'
        (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero j)) e
      set M2 := (Finset.range (j + 2)).sup'
        (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero (j + 1))) e
      have hM12 : M1 ≤ M2 := Finset.sup'_le _ _ fun k hk ↦
        Finset.le_sup' e (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)))
      have he_le_M2 : e (j + 1) ≤ M2 :=
        Finset.le_sup' e (Finset.mem_range.2 (Nat.lt_succ_self (j + 1)))
      have hstep1 : (M1 - e (j + 1)) / γ j ≤ (M2 - e (j + 1)) / γ j :=
        div_le_div_of_nonneg_right (sub_le_sub_right hM12 _) (hγ_pos j (Nat.le_of_succ_le hj)).le
      have hstep2 : (M2 - e (j + 1)) / γ j ≤ (M2 - e (j + 1)) / γ (j + 1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (hγ_pos (j + 1) hj) (hγ_anti j hj))
          (sub_nonneg.2 he_le_M2)
      have halg : (M2 - e (j + 1)) / γ (j + 1) + (e (j + 1) / γ (j + 1) - e (j + 2) / γ (j + 1)) =
          (M2 - e (j + 2)) / γ (j + 1) := by ring
      exact (add_le_add ((ih (Nat.le_of_succ_le hj)).trans (hstep1.trans hstep2)) le_rfl).trans_eq
        halg
  exact (hind m le_rfl).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (he (m + 1) le_rfl)) (hγ_pos m le_rfl).le)

private lemma decSPS_pathwise_convex_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_mono : Monotone c) {γ_b : ℝ} (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ xStar : H) {ω : ℕ → Finset (Fin n)} (hω : ∀ j < K, ω j ∈ batchFinset n B) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (2 - 1 / c k) *
          (batchObj f (ω k) (decSPSIter f g lStar c γ_b x₀ ω k) - batchObj f (ω k) xStar) ≤
      2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b *
          ((Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne')
            fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2) / K +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (batchObj f (ω k) xStar - lStar (ω k)) / c k := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hstep : ∀ k < K,
      (2 - 1 / c k) *
          (batchObj f (ω k) (decSPSIter f g lStar c γ_b x₀ ω k) - batchObj f (ω k) xStar) ≤
        ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2 /
            decSPSStepsize f g lStar c γ_b x₀ ω k -
          ‖decSPSIter f g lStar c γ_b x₀ ω (k + 1) - xStar‖ ^ 2 /
            decSPSStepsize f g lStar c γ_b x₀ ω k +
          (batchObj f (ω k) xStar - lStar (ω k)) / c k := by
    intro k hk
    set x := decSPSIter f g lStar c γ_b x₀ ω k
    set S := ω k
    set γ := decSPSStepsize f g lStar c γ_b x₀ ω k
    have hS_ne : S.Nonempty := nonempty_of_mem_batchFinset hB1 (hω k hk)
    have hfS_conv : ConvexOn ℝ univ (batchObj f S) :=
      convexOn_univ_batchObj f S fun i _ ↦ hf i
    have hfS_smooth : TauCeti.HasLipschitzGrad (maxSmooth hn L) (batchObj f S) (batchGrad g S) :=
      hasLipschitzGrad_batchObj f g hS_ne fun i _ ↦ (hsmooth i).mono (le_maxSmooth hn L i)
    have hγ_pos : 0 < γ :=
      decSPSStepsize_pos_of_le hn hB1 lStar hγb hL hsmooth hlStar x₀ ω k
        (fun j _ ↦ hc_pos j) (fun j hj ↦ hω j (hj.trans_lt hk))
    have hexp : ‖decSPSIter f g lStar c γ_b x₀ ω (k + 1) - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * γ * ⟪batchGrad g S x, x - xStar⟫_ℝ +
          γ ^ 2 * ‖batchGrad g S x‖ ^ 2 := by
      rw [decSPSIter_succ]
      exact TauCeti.norm_sub_smul_sub_sq x xStar (batchGrad g S x) γ
    have hconv := hfS_conv.add_inner_le_of_hasFDerivAt (hfS_smooth.hasFDerivAt x) xStar
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hconv
    have h2γ : 2 * γ * (batchObj f S x - batchObj f S xStar) ≤
        2 * γ * ⟪batchGrad g S x, x - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two hγ_pos.le)
    have hγ_sq : γ ^ 2 * ‖batchGrad g S x‖ ^ 2 ≤ (γ / c k) * (batchObj f S x - lStar S) :=
      decSPSStepsize_sq_mul_norm_sq_le_of_le lStar hγb.le hlStar x₀ ω k
        (fun j _ ↦ hc_pos j) (fun j hj ↦ hω j (hj.trans_lt hk))
    have hle_mul : γ * ((2 - 1 / c k) * (batchObj f S x - batchObj f S xStar)) ≤
        ‖x - xStar‖ ^ 2 - ‖decSPSIter f g lStar c γ_b x₀ ω (k + 1) - xStar‖ ^ 2 +
          γ * ((batchObj f S xStar - lStar S) / c k) := by
      calc γ * ((2 - 1 / c k) * (batchObj f S x - batchObj f S xStar))
          = 2 * γ * (batchObj f S x - batchObj f S xStar) -
              (γ / c k) * (batchObj f S x - lStar S) +
              γ * ((batchObj f S xStar - lStar S) / c k) := by ring
        _ ≤ 2 * γ * ⟪batchGrad g S x, x - xStar⟫_ℝ - γ ^ 2 * ‖batchGrad g S x‖ ^ 2 +
              γ * ((batchObj f S xStar - lStar S) / c k) :=
            add_le_add (sub_le_sub h2γ hγ_sq) le_rfl
        _ = ‖x - xStar‖ ^ 2 - ‖decSPSIter f g lStar c γ_b x₀ ω (k + 1) - xStar‖ ^ 2 +
              γ * ((batchObj f S xStar - lStar S) / c k) := by rw [hexp]; ring
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    refine (div_le_div_of_nonneg_right hle_mul hγ_pos.le).trans_eq' ?_ |>.trans_eq ?_
    · field_simp
    · field_simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have htel := sum_div_sub_div_le (e := fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2)
    (γ := decSPSStepsize f g lStar c γ_b x₀ ω) m (fun _ _ ↦ sq_nonneg _)
    (fun k hk ↦ decSPSStepsize_pos_of_le hn hB1 lStar hγb hL hsmooth hlStar x₀ ω k
      (fun j _ ↦ hc_pos j) (fun j hj ↦ hω j (Nat.lt_succ_of_le (hj.trans hk))))
    (fun k hk ↦ decSPSStepsize_antitone_of_le lStar hγb.le hlStar x₀ ω k
      (fun j _ ↦ hc_pos j) (hc_mono (Nat.le_succ k))
      (fun j hj ↦ hω j (hj.trans_lt (Nat.lt_succ_of_lt hk))))
  have hsum : ∑ k ∈ Finset.range (m + 1),
        (2 - 1 / c k) *
          (batchObj f (ω k) (decSPSIter f g lStar c γ_b x₀ ω k) - batchObj f (ω k) xStar) ≤
      ((Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.2 hK.ne')
        fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2) /
          decSPSStepsize f g lStar c γ_b x₀ ω m +
        ∑ k ∈ Finset.range (m + 1), (batchObj f (ω k) xStar - lStar (ω k)) / c k := by
    have h1 := Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.1 hk)
    rw [Finset.sum_add_distrib] at h1
    exact h1.trans (add_le_add htel le_rfl)
  have hM_nonneg : 0 ≤ (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.2 hK.ne')
      fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2 :=
    (sq_nonneg _).trans
      (Finset.le_sup' (fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2)
        (Finset.mem_range.2 hK))
  have hinv_m := inv_decSPSStepsize_le_of_le hn hB1 lStar hγb hL hsmooth hlStar x₀ ω m
    (fun j _ ↦ hc_pos j) (fun j hj ↦ hω j (Nat.lt_succ_of_le hj))
  have hM_div : ((Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.2 hK.ne')
        fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2) /
          decSPSStepsize f g lStar c γ_b x₀ ω m ≤
      2 * c m * decSmoothTilde hn L (c 0) γ_b *
        ((Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.2 hK.ne')
          fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hinv_m hM_nonneg).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hM_div le_rfl))
    (inv_nonneg.2 hK_pos.le)).trans_eq ?_
  rw [mul_add, Nat.succ_sub_one]
  ring

private lemma ae_mem_batchFinset_at {n B : ℕ} (hBn : B ≤ n) (j : ℕ) :
    ∀ᵐ ω ∂(iidBatchMeasure n B), ω j ∈ batchFinset n B := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  let g : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦ if ω j ∈ batchFinset n B then 0 else 1
  have hg_dep : dependsOnlyBefore (j + 1) g := fun ω₁ ω₂ hω ↦ by
    dsimp only [g]; rw [hω j (Nat.lt_succ_self j)]
  have hg_eq_zero : ∫ ω, g ω ∂(iidBatchMeasure n B) = 0 := by
    have hstep := integral_iidBatchMeasure_step (k := j) hBn
      ((dependsOnlyBefore_const ()).mono (Nat.zero_le j))
      (fun (_ : Unit) S ↦ if S ∈ batchFinset n B then (0 : ℝ) else 1)
    have hterm : ∑ S ∈ batchFinset n B,
        (if S ∈ batchFinset n B then (0 : ℝ) else (1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun S hS ↦ ite_eq_left hS
    have hsum_zero : (Nat.choose n B : ℝ)⁻¹ *
        ∑ S ∈ batchFinset n B, (if S ∈ batchFinset n B then (0 : ℝ) else (1 : ℝ)) = 0 := by
      rw [hterm, mul_zero]
    change ∫ ω, g ω ∂(iidBatchMeasure n B) = 0
    rw [hstep, hsum_zero, integral_zero]
  have hg_ae_zero : g =ᵐ[iidBatchMeasure n B] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω ↦ by dsimp only [g]; split_ifs <;> norm_num)
      (integrable_of_dependsOnlyBefore hBn hg_dep)).1 hg_eq_zero
  filter_upwards [hg_ae_zero] with ω hω
  dsimp only [g, Pi.zero_apply] at hω
  by_contra hnot
  rw [ite_eq_right hnot] at hω
  exact one_ne_zero hω

private lemma ae_forall_lt_mem_batchFinset {n B : ℕ} (hBn : B ≤ n) (K : ℕ) :
    ∀ᵐ ω ∂(iidBatchMeasure n B), ∀ j < K, ω j ∈ batchFinset n B := by
  filter_upwards [ae_all_iff.2 fun j ↦ ae_mem_batchFinset_at hBn j] with ω hω j _
  exact hω j

private lemma integrable_sum_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma dependsOnlyBefore_cesaroIter {Ω₀ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℕ → (ℕ → Ω₀) → E) (K : ℕ) (hX : ∀ k < K, dependsOnlyBefore k (X k)) :
    dependsOnlyBefore K (fun ω ↦ cesaroIter (fun k ↦ X k ω) K) := fun ω₁ ω₂ hω ↦ by
  simp only [cesaroIter_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    hX k (Finset.mem_range.1 hk) ω₁ ω₂ fun j hj ↦ hω j (hj.trans (Finset.mem_range.1 hk))

private lemma integrable_sup'_norm_sub_sq {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n B K : ℕ} (hBn : B ≤ n) (hK : 0 < K) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ xStar : H) :
    Integrable (fun ω ↦ (Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne')
      fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2) (iidBatchMeasure n B) := by
  refine integrable_of_dependsOnlyBefore hBn (k := K) fun ω₁ ω₂ hω ↦
    Finset.sup'_congr (Finset.nonempty_range_iff.2 hK.ne') rfl fun k hk ↦ ?_
  have hk_eq := dependsOnlyBefore_decSPSIter f g lStar c γ_b x₀ k ω₁ ω₂
    fun j hj ↦ hω j (hj.trans (Finset.mem_range.1 hk))
  dsimp only at hk_eq
  rw [hk_eq]

private lemma integral_sup'_norm_sub_sq_le {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n B K : ℕ} (hBn : B ≤ n) (hK : 0 < K) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_b : ℝ) (x₀ xStar : H) {D_sq : ℝ}
    (hae : ∀ᵐ ω ∂(iidBatchMeasure n B),
      ∀ k < K, ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2 ≤ D_sq) :
    ∫ ω, ((Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne')
      fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2) ∂(iidBatchMeasure n B) ≤ D_sq := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  have hM_ae : (fun ω ↦ (Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne')
      fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2) ≤ᵐ[iidBatchMeasure n B]
      fun _ ↦ D_sq := by
    filter_upwards [hae] with ω hω
    exact Finset.sup'_le _ _ fun k hk ↦ hω k (Finset.mem_range.1 hk)
  simpa using integral_mono_ae
    (integrable_sup'_norm_sub_sq hBn hK f g lStar c γ_b x₀ xStar)
    (integrable_const D_sq) hM_ae

/-- Expected-max convex convergence rate for `DecSPS`:
`E[f(x̄^K) - f(x^*)] ≤ 2 * c_{K-1} * L_tilde * E[max_{k < K} ‖x^k - x^*‖^2] / K +
  K⁻¹ ∑_{k < K} σ̂_B^2 / c_k`. -/
theorem decSPS_expected_max_convex_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_ge : ∀ k, 1 ≤ c k) (hc_mono : Monotone c) {γ_b : ℝ} (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) :
    ∫ ω, (fullObj f (cesaroIter (decSPSIter f g lStar c γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b *
          (∫ ω, ((Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne')
            fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2)
            ∂(iidBatchMeasure n B)) / K +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sigmaHatSq f lStar xStar B / c k := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  set μ_meas := iidBatchMeasure n B
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by linarith [hc_ge k]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  let X : ℕ → (ℕ → Finset (Fin n)) → H := fun k ω ↦ decSPSIter f g lStar c γ_b x₀ ω k
  let M : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦
    (Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne') fun k ↦ ‖X k ω - xStar‖ ^ 2
  have hX_dep : ∀ k, dependsOnlyBefore k (X k) :=
    fun k ↦ dependsOnlyBefore_decSPSIter f g lStar c γ_b x₀ k
  have hM_int : Integrable M μ_meas :=
    integrable_sup'_norm_sub_sq hBn hK f g lStar c γ_b x₀ xStar
  have hΔ_int : ∀ k, Integrable (fun ω ↦ fullObj f (X k ω) - fullObj f xStar) μ_meas :=
    fun k ↦ integrable_of_dependsOnlyBefore hBn
      ((hX_dep k).comp (fun x ↦ fullObj f x - fullObj f xStar))
  have hces_int : Integrable
      (fun ω ↦ fullObj f (cesaroIter (fun k ↦ X k ω) K) - fullObj f xStar) μ_meas :=
    integrable_of_dependsOnlyBefore (k := K) hBn
      ((dependsOnlyBefore_cesaroIter X K fun k _ ↦ hX_dep k).comp
        (fun x ↦ fullObj f x - fullObj f xStar))
  let lhsTerm : ℕ → (ℕ → Finset (Fin n)) → ℝ := fun k ω ↦
    (2 - 1 / c k) * (batchObj f (ω k) (X k ω) - batchObj f (ω k) xStar)
  let rhsTerm : ℕ → (ℕ → Finset (Fin n)) → ℝ := fun k ω ↦
    (batchObj f (ω k) xStar - lStar (ω k)) / c k
  have hlhs_int : ∀ k ∈ Finset.range K, Integrable (lhsTerm k) μ_meas := fun k hk ↦
    integrable_of_dependsOnlyBefore (k := K) hBn fun ω₁ ω₂ hω ↦ by
      dsimp only [lhsTerm]
      rw [hX_dep k ω₁ ω₂ fun j hj ↦ hω j (hj.trans (Finset.mem_range.1 hk)),
        hω k (Finset.mem_range.1 hk)]
  have hrhs_int : ∀ k ∈ Finset.range K, Integrable (rhsTerm k) μ_meas := fun k hk ↦
    integrable_of_dependsOnlyBefore (k := K) hBn fun ω₁ ω₂ hω ↦ by
      dsimp only [rhsTerm]; rw [hω k (Finset.mem_range.1 hk)]
  let lhsAvg : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, lhsTerm k ω
  let rhsAvg : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦
    2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b * M ω / K +
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, rhsTerm k ω
  have hint_le : ∫ ω, lhsAvg ω ∂μ_meas ≤ ∫ ω, rhsAvg ω ∂μ_meas := by
    refine integral_mono_ae
      ((integrable_sum_aux (Finset.range K) lhsTerm hlhs_int).const_mul (K : ℝ)⁻¹)
      (((hM_int.const_mul (2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b)).div_const (K : ℝ)).add
        ((integrable_sum_aux (Finset.range K) rhsTerm hrhs_int).const_mul (K : ℝ)⁻¹)) ?_
    filter_upwards [ae_forall_lt_mem_batchFinset hBn K] with ω hω
    exact decSPS_pathwise_convex_bound hn hB1 hK lStar hc_pos hc_mono hγb hL hf hsmooth hlStar
      x₀ xStar hω
  have hlhs_exp : ∀ k : ℕ,
      ∫ ω, lhsTerm k ω ∂μ_meas =
        (2 - 1 / c k) * ∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas := by
    intro k
    have hstep := integral_iidBatchMeasure_step hBn (hX_dep k)
      (fun x S ↦ (2 - 1 / c k) * (batchObj f S x - batchObj f S xStar))
    have havg : ∀ x : H,
        (Nat.choose n B : ℝ)⁻¹ *
          ∑ S ∈ batchFinset n B, (2 - 1 / c k) * (batchObj f S x - batchObj f S xStar) =
        (2 - 1 / c k) * (fullObj f x - fullObj f xStar) := fun x ↦ by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib,
        mul_left_comm (Nat.choose n B : ℝ)⁻¹ (2 - 1 / c k), mul_sub,
        batchObj_powersetCard_eq f hB1 hBn x, batchObj_powersetCard_eq f hB1 hBn xStar]
    change ∫ ω, (2 - 1 / c k) * (batchObj f (ω k) (X k ω) - batchObj f (ω k) xStar) ∂μ_meas =
      (2 - 1 / c k) * ∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas
    rw [hstep]; simp_rw [havg]; exact integral_const_mul _ _
  have hrhs_exp : ∀ k : ℕ,
      ∫ ω, rhsTerm k ω ∂μ_meas = sigmaHatSq f lStar xStar B / c k := by
    intro k
    have hstep := integral_iidBatchMeasure_step (k := k) hBn
      ((dependsOnlyBefore_const ()).mono (Nat.zero_le k))
      (fun (_ : Unit) S ↦ (batchObj f S xStar - lStar S) / c k)
    have havg : (Nat.choose n B : ℝ)⁻¹ *
          ∑ S ∈ batchFinset n B, (batchObj f S xStar - lStar S) / c k =
        sigmaHatSq f lStar xStar B / c k := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]; rfl
    change ∫ ω, (batchObj f (ω k) xStar - lStar (ω k)) / c k ∂μ_meas =
      sigmaHatSq f lStar xStar B / c k
    rw [hstep]; simp [havg]
  have hlhsAvg_eq : ∫ ω, lhsAvg ω ∂μ_meas =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (2 - 1 / c k) * ∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas := by
    rw [integral_const_mul, integral_sum_aux (Finset.range K) lhsTerm hlhs_int]
    exact congrArg ((K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ hlhs_exp k)
  have hrhsAvg_eq : ∫ ω, rhsAvg ω ∂μ_meas =
      2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b * (∫ ω, M ω ∂μ_meas) / K +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sigmaHatSq f lStar xStar B / c k := by
    rw [integral_add
        ((hM_int.const_mul (2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b)).div_const (K : ℝ))
        ((integrable_sum_aux (Finset.range K) rhsTerm hrhs_int).const_mul (K : ℝ)⁻¹),
      integral_div, integral_const_mul, integral_const_mul,
      integral_sum_aux (Finset.range K) rhsTerm hrhs_int]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ hrhs_exp k
  have h_drop : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas ≤
      ∫ ω, lhsAvg ω ∂μ_meas := by
    rw [hlhsAvg_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.2 hK_pos.le)
    have h2c : 1 ≤ 2 - 1 / c k :=
      le_sub_iff_add_le.2 ((add_le_add le_rfl (div_le_one_of_le₀ (hc_ge k) (hc_pos k).le)).trans_eq
        one_add_one_eq_two)
    exact le_mul_of_one_le_left
      (integral_nonneg fun ω ↦ sub_nonneg.2 (hmin (mem_univ (X k ω)))) h2c
  have hjensen_pt : ∀ ω,
      fullObj f (cesaroIter (fun k ↦ X k ω) K) - fullObj f xStar ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (fullObj f (X k ω) - fullObj f xStar) := by
    intro ω
    have hw_sum : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
    have hj := (convexOn_univ_fullObj f hf).map_sum_le (p := fun k ↦ X k ω)
      (fun _ _ ↦ inv_nonneg.2 hK_pos.le) hw_sum (fun _ _ ↦ Set.mem_univ _)
    rw [← Finset.smul_sum, ← cesaroIter_def] at hj
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hconst : (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, fullObj f xStar = fullObj f xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hK_pos.ne', one_mul]
    rw [Finset.sum_sub_distrib, mul_sub, hconst]; linarith
  have hjensen_int :
      ∫ ω, (fullObj f (cesaroIter (fun k ↦ X k ω) K) - fullObj f xStar) ∂μ_meas ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas) := by
    have hmono := integral_mono hces_int
      ((integrable_sum_aux (Finset.range K)
        (fun k ω ↦ fullObj f (X k ω) - fullObj f xStar) fun k _ ↦ hΔ_int k).const_mul (K : ℝ)⁻¹)
      hjensen_pt
    rwa [integral_const_mul,
      integral_sum_aux (Finset.range K)
        (fun k ω ↦ fullObj f (X k ω) - fullObj f xStar) fun k _ ↦ hΔ_int k] at hmono
  exact hjensen_int.trans (h_drop.trans (hint_le.trans_eq hrhsAvg_eq))

/-- Convex convergence rate for `DecSPS` under bounded iterates (`‖x^k - x^*‖^2 ≤ D^2` for
`k < K`). -/
theorem decSPS_bounded_domain_convex_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_ge : ∀ k, 1 ≤ c k) (hc_mono : Monotone c) {γ_b : ℝ} (hγb : 0 < γ_b)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) (D_sq : ℝ)
    (hdom : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K, ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2 ≤ D_sq) :
    ∫ ω, (fullObj f (cesaroIter (decSPSIter f g lStar c γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b * D_sq / K +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sigmaHatSq f lStar xStar B / c k := by
  have hbase := decSPS_expected_max_convex_rate hn hB1 hBn hK lStar hc_ge hc_mono hγb hL
    hf hsmooth hlStar x₀ hmin
  have hM_exp := integral_sup'_norm_sub_sq_le hBn hK f g lStar c γ_b x₀ xStar
    (by filter_upwards [ae_forall_lt_mem_batchFinset hBn K] with ω hω k hk; exact hdom ω hω k hk)
  have hc_pos : 0 < c (K - 1) := by linarith [hc_ge (K - 1)]
  have hL_pos : 0 < decSmoothTilde hn L (c 0) γ_b := decSmoothTilde_pos hn hL (c 0) γ_b
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  exact hbase.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM_exp (by positivity)) hK_pos.le) le_rfl)

/-- Standard harmonic-square-root sum bound `∑_{k < K} (k + 1)^{-1/2} ≤ 2 √K`. -/
theorem sum_inv_sqrt_succ_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    set s1 : ℝ := Real.sqrt K
    set s2 : ℝ := Real.sqrt ((K : ℝ) + 1)
    have hs1_nonneg : 0 ≤ s1 := Real.sqrt_nonneg K
    have hs2_pos : 0 < s2 := Real.sqrt_pos.2 (by positivity)
    have hs1_sq : s1 ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
    have hs2_sq : s2 ^ 2 = (K : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hprod_le : 2 * s1 * s2 ≤ 2 * (K : ℝ) + 1 :=
      le_of_sq_le_sq (by calc (2 * s1 * s2) ^ 2 = 4 * s1 ^ 2 * s2 ^ 2 := by ring
        _ = 4 * (K : ℝ) * ((K : ℝ) + 1) := by rw [hs1_sq, hs2_sq]
        _ ≤ (2 * (K : ℝ) + 1) ^ 2 := by nlinarith) (by positivity)
    have hstep : s2⁻¹ ≤ 2 * (s2 - s1) := by
      rw [inv_eq_one_div, div_le_iff₀ hs2_pos]; nlinarith [hs2_sq]
    linarith

private lemma decSPS_sqrt_convex_rate_of_ae_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {γ_b : ℝ} (hγb : 0 < γ_b) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) {D_sq : ℝ}
    (hae_dom : ∀ᵐ ω ∂(iidBatchMeasure n B),
      ∀ k < K, ‖decSPSIter f g lStar (fun k ↦ Real.sqrt ((k : ℝ) + 1)) γ_b x₀ ω k - xStar‖ ^ 2 ≤
        D_sq) :
    ∫ ω, (fullObj f (cesaroIter
          (decSPSIter f g lStar (fun k ↦ Real.sqrt ((k : ℝ) + 1)) γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      (2 * decSmoothTilde hn L (Real.sqrt ((0 : ℝ) + 1)) γ_b * D_sq +
          2 * sigmaHatSq f lStar xStar B) /
        Real.sqrt K := by
  let c : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) + 1)
  have hc_ge : ∀ k, 1 ≤ c k := fun k ↦ by
    dsimp only [c]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by simp)
  have hc_mono : Monotone c := fun k₁ k₂ hk ↦
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hbase := decSPS_expected_max_convex_rate hn hB1 hBn hK lStar hc_ge hc_mono hγb hL
    hf hsmooth hlStar x₀ hmin
  have hM_exp := integral_sup'_norm_sub_sq_le hBn hK f g lStar c γ_b x₀ xStar hae_dom
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.2 hK_pos
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK_pos.le
  have hsK_ne : Real.sqrt K ≠ 0 := hsK_pos.ne'
  have hcKm1 : c (K - 1) = Real.sqrt K := by
    dsimp only [c]
    rw [show ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) by exact_mod_cast Nat.sub_add_cancel hK]
  have hcKm1_pos : 0 < c (K - 1) := by linarith [hc_ge (K - 1)]
  have hL_pos : 0 < decSmoothTilde hn L (c 0) γ_b := decSmoothTilde_pos hn hL (c 0) γ_b
  have hterm1 : 2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b *
        (∫ ω, ((Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne')
          fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2) ∂(iidBatchMeasure n B)) / K ≤
      2 * decSmoothTilde hn L (c 0) γ_b * D_sq / Real.sqrt K := by
    calc 2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b *
          (∫ ω, ((Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne')
            fun k ↦ ‖decSPSIter f g lStar c γ_b x₀ ω k - xStar‖ ^ 2)
            ∂(iidBatchMeasure n B)) / K
        ≤ 2 * c (K - 1) * decSmoothTilde hn L (c 0) γ_b * D_sq / K :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_exp (by positivity)) hK_pos.le
      _ = 2 * Real.sqrt K * decSmoothTilde hn L (c 0) γ_b * D_sq /
            (Real.sqrt K * Real.sqrt K) := by rw [hcKm1, hsq]
      _ = 2 * decSmoothTilde hn L (c 0) γ_b * D_sq / Real.sqrt K := by field_simp
  have hsig_nonneg : 0 ≤ sigmaHatSq f lStar xStar B :=
    sigmaHatSq_nonneg f lStar xStar B fun S hS ↦ hlStar S hS xStar
  have hterm2 : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sigmaHatSq f lStar xStar B / c k ≤
      2 * sigmaHatSq f lStar xStar B / Real.sqrt K := by
    rw [show ∑ k ∈ Finset.range K, sigmaHatSq f lStar xStar B / c k =
      sigmaHatSq f lStar xStar B * ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum, c]]
    calc (K : ℝ)⁻¹ *
          (sigmaHatSq f lStar xStar B * ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹)
        ≤ (K : ℝ)⁻¹ * (sigmaHatSq f lStar xStar B * (2 * Real.sqrt K)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le K) hsig_nonneg)
            (inv_nonneg.2 hK_pos.le)
      _ = (Real.sqrt K * Real.sqrt K)⁻¹ *
            (sigmaHatSq f lStar xStar B * (2 * Real.sqrt K)) := by rw [hsq]
      _ = 2 * sigmaHatSq f lStar xStar B / Real.sqrt K := by field_simp
  have hc0 : c 0 = Real.sqrt ((0 : ℝ) + 1) := by simp [c]
  rw [← hc0]
  exact hbase.trans ((add_le_add hterm1 hterm2).trans_eq (add_div _ _ _).symm)

/-- `O(1 / √K)` convex convergence rate for `DecSPS` with `c_k = √(k + 1)` under bounded
iterates (`‖x^k - x^*‖^2 ≤ D^2` for `k < K`). -/
theorem decSPS_sqrt_convex_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {γ_b : ℝ} (hγb : 0 < γ_b) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) (D_sq : ℝ)
    (hdom : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K, ‖decSPSIter f g lStar (fun k ↦ Real.sqrt ((k : ℝ) + 1)) γ_b x₀ ω k - xStar‖ ^ 2 ≤
        D_sq) :
    ∫ ω, (fullObj f (cesaroIter
          (decSPSIter f g lStar (fun k ↦ Real.sqrt ((k : ℝ) + 1)) γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      (2 * decSmoothTilde hn L (Real.sqrt ((0 : ℝ) + 1)) γ_b * D_sq +
          2 * sigmaHatSq f lStar xStar B) /
        Real.sqrt K :=
  decSPS_sqrt_convex_rate_of_ae_bound hn hB1 hBn hK lStar hγb hL hf hsmooth hlStar x₀ hmin
    (by filter_upwards [ae_forall_lt_mem_batchFinset hBn K] with ω hω k hk; exact hdom ω hω k hk)

end BoundedDomainConvergence

/-! ### Removing the bounded-iterates assumption under strong convexity -/

section UnboundedStronglyConvex

/-- Sublinear contraction recurrence bound: if `0 < a ≤ 1` and
`z_{k+1} ≤ (1 - a / √(k + 1)) * z_k + b / √(k + 1)` for all `k`, then
`z_k ≤ max (z_0) (b / a)` for all `k`. -/
theorem rec_contraction_bound {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {z : ℕ → ℝ}
    (hz : ∀ k, z (k + 1) ≤
      (1 - a / Real.sqrt ((k : ℝ) + 1)) * z k + b / Real.sqrt ((k : ℝ) + 1))
    (k : ℕ) :
    z k ≤ max (z 0) (b / a) := by
  set M : ℝ := max (z 0) (b / a)
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have hs_pos : 0 < Real.sqrt ((k : ℝ) + 1) := by positivity
    have hs_ge : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by simp)
    have ha_div_le : a / Real.sqrt ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one hs_pos).2 (ha1.trans hs_ge)
    have hb_le : b ≤ a * M := (div_le_iff₀' ha0).1 (le_max_right _ _)
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 ha_div_le)
    have h2 := div_le_div_of_nonneg_right hb_le hs_pos.le
    have h3 : (1 - a / Real.sqrt ((k : ℝ) + 1)) * M +
        (a * M) / Real.sqrt ((k : ℝ) + 1) = M := by
      have hs_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := hs_pos.ne'
      field_simp; ring
    exact (hz k).trans ((add_le_add h1 h2).trans_eq h3)

/-- Minimum strong convexity parameter `μ_min = min_{i : Fin n} μ_i` for `0 < n`. -/
def minStrongConvex {n : ℕ} (hn : 0 < n) (μ : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ μ

/-- Defining formula for `Papers.arxiv_2205_04583.minStrongConvex`. -/
theorem minStrongConvex_def {n : ℕ} (hn : 0 < n) (μ : Fin n → ℝ) :
    minStrongConvex hn μ = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ μ := rfl

/-- Componentwise lower bound `minStrongConvex hn μ ≤ μ i`. -/
theorem minStrongConvex_le {n : ℕ} (hn : 0 < n) (μ : Fin n → ℝ) (i : Fin n) :
    minStrongConvex hn μ ≤ μ i :=
  Finset.inf'_le μ (Finset.mem_univ i)

/-- Positivity of `minStrongConvex hn μ` when every component strong convexity constant is
positive. -/
theorem minStrongConvex_pos {n : ℕ} (hn : 0 < n) {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) :
    0 < minStrongConvex hn μ :=
  (Finset.lt_inf'_iff _).2 fun i _ ↦ hμ i

/-- Global squared-radius bound `D_max^2` for strongly convex `DecSPS` iterates with
`c_k = √(k + 1)`. -/
noncomputable def decSPSMaxRadiusSq {H : Type*} [NormedAddCommGroup H] {n : ℕ} (hn : 0 < n)
    (B : ℕ) (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (μ L : Fin n → ℝ)
    (γ_b : ℝ) (x₀ xStar : H) : ℝ :=
  max (‖x₀ - xStar‖ ^ 2)
    (2 * γ_b * sigmaHatMaxSq f lStar xStar B /
      min (minStrongConvex hn μ / (2 * maxSmooth hn L)) (minStrongConvex hn μ * γ_b))

/-- Defining formula for `Papers.arxiv_2205_04583.decSPSMaxRadiusSq`. -/
theorem decSPSMaxRadiusSq_def {H : Type*} [NormedAddCommGroup H] {n : ℕ} (hn : 0 < n)
    (B : ℕ) (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (μ L : Fin n → ℝ)
    (γ_b : ℝ) (x₀ xStar : H) :
    decSPSMaxRadiusSq hn B f lStar μ L γ_b x₀ xStar =
      max (‖x₀ - xStar‖ ^ 2)
        (2 * γ_b * sigmaHatMaxSq f lStar xStar B /
          min (minStrongConvex hn μ / (2 * maxSmooth hn L)) (minStrongConvex hn μ * γ_b)) := rfl

/-- Nonnegativity of `decSPSMaxRadiusSq`. -/
theorem decSPSMaxRadiusSq_nonneg {H : Type*} [NormedAddCommGroup H] {n : ℕ} (hn : 0 < n)
    (B : ℕ) (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (μ L : Fin n → ℝ)
    (γ_b : ℝ) (x₀ xStar : H) :
    0 ≤ decSPSMaxRadiusSq hn B f lStar μ L γ_b x₀ xStar :=
  (sq_nonneg _).trans (le_max_left _ _)

/-- Pathwise global iterate bound: for any mini-batch sequence `ω` in `batchFinset n B`, every
`DecSPS` iterate with `c_k = √(k + 1)` satisfies `‖x^k(ω) - x^*‖^2 ≤ D_max^2`. -/
theorem decSPS_stronglyConvex_iterate_bound_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {μ L : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (hstrong : ∀ i, StrongConvexOn univ (μ i) (f i))
    (hL : ∀ i, 0 < L i) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {γ_b : ℝ} (hγb : 0 < γ_b) (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ xStar : H) {ω : ℕ → Finset (Fin n)} (hω : ∀ j, ω j ∈ batchFinset n B) (k : ℕ) :
    ‖decSPSIter f g lStar (fun j ↦ Real.sqrt ((j : ℝ) + 1)) γ_b x₀ ω k - xStar‖ ^ 2 ≤
      decSPSMaxRadiusSq hn B f lStar μ L γ_b x₀ xStar := by
  let c : ℕ → ℝ := fun j ↦ Real.sqrt ((j : ℝ) + 1)
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have hsub' := hsub
    rw [sub_eq_zero.2 (Subsingleton.elim _ _), norm_zero, sq, mul_zero]
    exact decSPSMaxRadiusSq_nonneg hn B f lStar μ L γ_b x₀ xStar
  · have hnontriv' := hnontriv
    set μ_min : ℝ := minStrongConvex hn μ
    set L_max : ℝ := maxSmooth hn L
    set a : ℝ := min (μ_min / (2 * L_max)) (μ_min * γ_b)
    set b : ℝ := 2 * γ_b * sigmaHatMaxSq f lStar xStar B
    have hμ_pos : 0 < μ_min := minStrongConvex_pos hn hμ
    have hL_pos : 0 < L_max := maxSmooth_pos hn hL
    have ha0 : 0 < a := lt_min (by positivity) (mul_pos hμ_pos hγb)
    have ha1 : a ≤ 1 := by
      let i₀ : Fin n := ⟨0, hn⟩
      have hmin_le : μ_min ≤ L_max := (minStrongConvex_le hn μ i₀).trans
        (((hstrong i₀).le_of_hasLipschitzGrad (hsmooth i₀)).trans (le_maxSmooth hn L i₀))
      exact (min_le_left _ _).trans ((div_le_one (by positivity)).2 (by linarith))
    have hc_pos : ∀ j, 0 < c j := fun j ↦ Real.sqrt_pos.2 (by positivity)
    have hc_ge : ∀ j, 1 ≤ c j := fun j ↦ by
      dsimp only [c]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by simp)
    have hc0 : c 0 = 1 := by simp [c]
    let z : ℕ → ℝ := fun j ↦ ‖decSPSIter f g lStar c γ_b x₀ ω j - xStar‖ ^ 2
    have hz_rec : ∀ j, z (j + 1) ≤
        (1 - a / Real.sqrt ((j : ℝ) + 1)) * z j + b / Real.sqrt ((j : ℝ) + 1) := by
      intro j
      set x := decSPSIter f g lStar c γ_b x₀ ω j
      set S := ω j
      set γ := decSPSStepsize f g lStar c γ_b x₀ ω j
      have hSj : S ∈ batchFinset n B := hω j
      have hS_ne : S.Nonempty := nonempty_of_mem_batchFinset hB1 hSj
      have hγ_pos : 0 < γ :=
        decSPSStepsize_pos hn hB1 lStar hc_pos hγb hL hsmooth hlStar x₀ hω j
      obtain ⟨hγ_low, hγ_upp⟩ :=
        decSPSStepsize_bounds hn hB1 lStar hc_pos hL hsmooth hlStar x₀ hω j
      have hexp : z (j + 1) =
          z j - 2 * γ * ⟪batchGrad g S x, x - xStar⟫_ℝ + γ ^ 2 * ‖batchGrad g S x‖ ^ 2 := by
        dsimp only [z]; rw [decSPSIter_succ]; exact TauCeti.norm_sub_smul_sub_sq x xStar _ γ
      have hγ_sq : γ ^ 2 * ‖batchGrad g S x‖ ^ 2 ≤ (γ / c j) * (batchObj f S x - lStar S) :=
        decSPSStepsize_sq_mul_norm_sq_le lStar hc_pos hγb.le hlStar x₀ hω j
      have hfS_sc : StrongConvexOn univ μ_min (batchObj f S) :=
        strongConvexOn_univ_batchObj f hS_ne fun i _ ↦ (hstrong i).mono (minStrongConvex_le hn μ i)
      have hfS_smooth : TauCeti.HasLipschitzGrad L_max (batchObj f S) (batchGrad g S) :=
        hasLipschitzGrad_batchObj f g hS_ne fun i _ ↦ (hsmooth i).mono (le_maxSmooth hn L i)
      have hsc_ineq := hfS_sc.add_inner_add_half_le_of_hasFDerivAt
        (hfS_smooth.hasFDerivAt x) xStar
      rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, norm_neg] at hsc_ineq
      have hinner : -⟪batchGrad g S x, x - xStar⟫_ℝ ≤
          -(μ_min / 2) * z j - (batchObj f S x - lStar S) + (batchObj f S xStar - lStar S) := by
        dsimp only [z]
        calc -⟪batchGrad g S x, x - xStar⟫_ℝ
            = (batchObj f S x - ⟪batchGrad g S x, x - xStar⟫_ℝ +
                μ_min / 2 * ‖x - xStar‖ ^ 2) - μ_min / 2 * ‖x - xStar‖ ^ 2 -
                batchObj f S x := by ring
          _ ≤ batchObj f S xStar - μ_min / 2 * ‖x - xStar‖ ^ 2 - batchObj f S x :=
              sub_le_sub_right (sub_le_sub_right hsc_ineq _) _
          _ = -(μ_min / 2) * ‖x - xStar‖ ^ 2 - (batchObj f S x - lStar S) +
                (batchObj f S xStar - lStar S) := by ring
      have h2γ_inner : -2 * γ * ⟪batchGrad g S x, x - xStar⟫_ℝ ≤
          -(μ_min * γ) * z j - 2 * γ * (batchObj f S x - lStar S) +
            2 * γ * (batchObj f S xStar - lStar S) :=
        (mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hγ_pos.le)).trans_eq'
          (by ring) |>.trans_eq (by ring)
      have hdrop : 0 ≤ (2 - 1 / c j) * γ * (batchObj f S x - lStar S) :=
        mul_nonneg (mul_nonneg (sub_nonneg.2 ((div_le_one_of_le₀ (hc_ge j)
          (hc_pos j).le).trans one_le_two)) hγ_pos.le) (sub_nonneg.2 (hlStar S hSj x))
      have hcomb : z (j + 1) ≤
          (1 - μ_min * γ) * z j + 2 * γ * (batchObj f S xStar - lStar S) := by
        calc z (j + 1)
            = z j + (-2 * γ * ⟪batchGrad g S x, x - xStar⟫_ℝ) +
                γ ^ 2 * ‖batchGrad g S x‖ ^ 2 := by rw [hexp]; ring
          _ ≤ z j + (-(μ_min * γ) * z j - 2 * γ * (batchObj f S x - lStar S) +
                2 * γ * (batchObj f S xStar - lStar S)) +
                (γ / c j) * (batchObj f S x - lStar S) :=
              add_le_add (add_le_add le_rfl h2γ_inner) hγ_sq
          _ = (1 - μ_min * γ) * z j + 2 * γ * (batchObj f S xStar - lStar S) -
                (2 - 1 / c j) * γ * (batchObj f S x - lStar S) := by ring
          _ ≤ (1 - μ_min * γ) * z j + 2 * γ * (batchObj f S xStar - lStar S) :=
              sub_le_self _ hdrop
      have ha_le : a / c j ≤ μ_min * γ := by
        rcases min_le_iff.1 hγ_low with hA | hB
        · exact (div_le_div_of_nonneg_right (min_le_left _ _) (hc_pos j).le).trans
            ((show (μ_min / (2 * L_max)) / c j = μ_min * (1 / (2 * c j * L_max)) by ring).trans_le
              (mul_le_mul_of_nonneg_left hA hμ_pos.le))
        · exact (div_le_div_of_nonneg_right (min_le_right _ _) (hc_pos j).le).trans
            ((show (μ_min * γ_b) / c j = μ_min * (c 0 * γ_b / c j) by rw [hc0]; ring).trans_le
              (mul_le_mul_of_nonneg_left hB hμ_pos.le))
      have hterm1 : (1 - μ_min * γ) * z j ≤ (1 - a / c j) * z j :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left ha_le 1) (sq_nonneg _)
      have hterm2 : 2 * γ * (batchObj f S xStar - lStar S) ≤ b / c j := by
        have hγ_upp' : γ ≤ γ_b / c j := by simpa [hc0] using hγ_upp
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hγ_upp' zero_le_two)
          (sub_le_sigmaHatMaxSq f lStar xStar hBn hSj)
          (sub_nonneg.2 (hlStar S hSj xStar)) (by positivity)).trans_eq (by dsimp only [b]; ring)
      exact hcomb.trans (add_le_add hterm1 hterm2)
    simpa [z, decSPSMaxRadiusSq_def, μ_min, L_max, a, b] using
      rec_contraction_bound ha0 ha1 hz_rec k

/-- Almost-sure global iterate bound: under componentwise strong convexity and smoothness, `DecSPS`
with `c_k = √(k + 1)` satisfies `‖x^k - x^*‖^2 ≤ D_max^2` for all `k` almost surely under
`iidBatchMeasure n B`. -/
theorem decSPS_stronglyConvex_iterate_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {μ L : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (hstrong : ∀ i, StrongConvexOn univ (μ i) (f i))
    (hL : ∀ i, 0 < L i) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {γ_b : ℝ} (hγb : 0 < γ_b) (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ xStar : H) :
    ∀ᵐ ω ∂(iidBatchMeasure n B), ∀ k : ℕ,
      ‖decSPSIter f g lStar (fun j ↦ Real.sqrt ((j : ℝ) + 1)) γ_b x₀ ω k - xStar‖ ^ 2 ≤
        decSPSMaxRadiusSq hn B f lStar μ L γ_b x₀ xStar := by
  filter_upwards [ae_all_iff.2 fun j ↦ ae_mem_batchFinset_at hBn j] with ω hω k
  exact decSPS_stronglyConvex_iterate_bound_of_mem hn hB1 hBn lStar hμ hstrong hL hsmooth hγb
    hlStar x₀ xStar hω k

/-- Unconstrained `O(1 / √K)` convergence rate for `DecSPS` with `c_k = √(k + 1)` when every
component objective `f_i` is `μ_i`-strongly convex and `L_i`-smooth. -/
theorem decSPS_unbounded_stronglyConvex_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {μ L : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (hstrong : ∀ i, StrongConvexOn univ (μ i) (f i))
    (hL : ∀ i, 0 < L i) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {γ_b : ℝ} (hγb : 0 < γ_b) (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) :
    ∫ ω, (fullObj f (cesaroIter
          (decSPSIter f g lStar (fun k ↦ Real.sqrt ((k : ℝ) + 1)) γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      (2 * decSmoothTilde hn L (Real.sqrt ((0 : ℝ) + 1)) γ_b *
            decSPSMaxRadiusSq hn B f lStar μ L γ_b x₀ xStar +
          2 * sigmaHatSq f lStar xStar B) /
        Real.sqrt K := by
  have hf : ∀ i, ConvexOn ℝ univ (f i) := fun i ↦
    (hstrong i).convexOn fun r ↦ mul_nonneg (div_nonneg (hμ i).le zero_le_two) (sq_nonneg r)
  have hae : ∀ᵐ ω ∂(iidBatchMeasure n B), ∀ k < K,
      ‖decSPSIter f g lStar (fun j ↦ Real.sqrt ((j : ℝ) + 1)) γ_b x₀ ω k - xStar‖ ^ 2 ≤
        decSPSMaxRadiusSq hn B f lStar μ L γ_b x₀ xStar := by
    filter_upwards [decSPS_stronglyConvex_iterate_bound hn hB1 hBn lStar hμ hstrong hL hsmooth hγb
      hlStar x₀ xStar] with ω hω k _
    exact hω k
  exact decSPS_sqrt_convex_rate_of_ae_bound hn hB1 hBn hK lStar hγb hL hf hsmooth hlStar
    x₀ hmin hae

end UnboundedStronglyConvex

/-! ### Source erratum counterexample and non-interpolated 2D quadratic witness -/

section ErrataAndWitness

private lemma hasLipschitzGrad_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c₀ : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - c₀‖ ^ 2 / 2) (fun x : E ↦ x - c₀) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : E ↦
          ‖(x + h) - c₀‖ ^ 2 / 2 - ‖x - c₀‖ ^ 2 / 2 - (innerSL ℝ (x - c₀)) h) =
        fun h : E ↦ ‖h‖ ^ 2 / 2 := by
      ext h
      rw [show (x + h) - c₀ = (x - c₀) + h by abel, norm_add_sq_real, innerSL_apply_apply]
      ring
    rw [hrem, Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨2 * ε, by positivity, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  · simp [sub_sub_sub_cancel_right]

private lemma strongConvexOn_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c₀ : E) :
    StrongConvexOn univ (1 : ℝ) (fun x : E ↦ ‖x - c₀‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  set u := x - c₀
  set v := y - c₀
  have hxy : (a • x + b • y) - c₀ = a • u + b • v := by
    calc (a • x + b • y) - c₀ = (a • x + b • y) - (a + b) • c₀ := by rw [hab, one_smul]
      _ = a • u + b • v := by simp only [u, v]; module
  have hadd : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have huv : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  change ‖(a • x + b • y) - c₀‖ ^ 2 / 2 ≤
    a * (‖u‖ ^ 2 / 2) + b * (‖v‖ ^ 2 / 2) - a * b * (1 / 2 * ‖x - y‖ ^ 2)
  rw [hxy, show x - y = u - v by simp only [u, v]; abel, hadd, huv, show a = 1 - b by linarith]
  ring_nf
  exact le_rfl

/-- Counterexample to the misprinted monotonicity direction `γ_{k-1} ≤ γ_k` in the `DecSPS`
stepsize bounds statement: on `ℝ` with `n = 1`, `B = 1`,
`f_0(x) = x^2 / 2`, `g_0(x) = x`, `lStar = 0`, `c_k = √(k + 1)`, `γ_b = 1`, and `x_0 = 0`, all
hypotheses hold, yet `γ_1 = 1 / √2 < 1 = γ_0`. -/
theorem exists_counterexample_lemma_easy_bounds_direction :
    ∃ (f : Fin 1 → ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (lStar : Finset (Fin 1) → ℝ)
      (c : ℕ → ℝ) (γ_b : ℝ) (L : Fin 1 → ℝ) (x₀ : ℝ) (ω : ℕ → Finset (Fin 1)),
      0 < γ_b ∧ (∀ k, 0 < c k) ∧ Monotone c ∧ (∀ i, 0 < L i) ∧
      (∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
      (∀ S ∈ batchFinset 1 1, ∀ y, lStar S ≤ batchObj f S y) ∧
      (∀ j, ω j ∈ batchFinset 1 1) ∧
      decSPSStepsize f g lStar c γ_b x₀ ω 1 < decSPSStepsize f g lStar c γ_b x₀ ω 0 := by
  let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
  let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  let lStar : Finset (Fin 1) → ℝ := fun _ ↦ 0
  let c : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) + 1)
  let γ_b : ℝ := 1
  let L : Fin 1 → ℝ := fun _ ↦ 1
  let x₀ : ℝ := 0
  let ω : ℕ → Finset (Fin 1) := fun _ ↦ {0}
  have hsmooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad (L i) (f i) (g i) := fun _ ↦ by
    simpa [f, g, L] using hasLipschitzGrad_half_norm_sq_sub (0 : ℝ)
  have hγ0 : decSPSStepsize f g lStar c γ_b x₀ ω 0 = 1 := by
    have hg0 : batchGrad g (ω 0) x₀ = 0 := by simp [ω, g, x₀]
    rw [decSPSStepsize_zero, decSPSStepVal_zero_grad _ _ _ _ _ _ hg0]
    norm_num [c, γ_b]
  have hγ1 : decSPSStepsize f g lStar c γ_b x₀ ω 1 = (Real.sqrt 2)⁻¹ := by
    have hx1 : decSPSIter f g lStar c γ_b x₀ ω 1 = 0 := by rw [decSPSIter_succ]; simp [ω, g, x₀]
    have hg1 : batchGrad g (ω 1) (decSPSIter f g lStar c γ_b x₀ ω 1) = 0 := by
      rw [hx1]; simp [ω, g]
    rw [decSPSStepsize_succ, decSPSStepVal_zero_grad _ _ _ _ _ _ hg1, hγ0]
    norm_num [c]
  have hlStar : ∀ S ∈ batchFinset 1 1, ∀ y, lStar S ≤ batchObj f S y := fun S _ y ↦ by
    rw [batchObj_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by dsimp only [f]; positivity)
  refine ⟨f, g, lStar, c, γ_b, L, x₀, ω, zero_lt_one,
    fun k ↦ Real.sqrt_pos.2 (by positivity),
    fun k₁ k₂ hk ↦ Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hk 1),
    fun _ ↦ zero_lt_one, hsmooth, hlStar, fun _ ↦ by simp [ω], ?_⟩
  rw [hγ0, hγ1]
  have hs2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact inv_lt_one_of_one_lt₀ hs2

/-- Concrete non-interpolated 2D strongly convex quadratic witness on `EuclideanSpace ℝ (Fin 2)`
verifying joint satisfiability of all hypotheses of `decSPS_stronglyConvex_iterate_bound` and
`decSPS_unbounded_stronglyConvex_rate` with `D_max^2 = 2`. -/
theorem exists_noninterpolated_fin2_decSPS_witness :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (lStar : Finset (Fin 2) → ℝ) (μ L : Fin 2 → ℝ) (γ_b : ℝ)
      (x₀ xStar : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < μ i) ∧ (∀ i, StrongConvexOn univ (μ i) (f i)) ∧ (∀ i, 0 < L i) ∧
      (∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧ 0 < γ_b ∧
      (∀ S ∈ batchFinset 2 1, ∀ y, lStar S ≤ batchObj f S y) ∧
      IsMinOn (fullObj f) univ xStar ∧
      decSPSMaxRadiusSq (by decide : 0 < 2) 1 f lStar μ L γ_b x₀ xStar = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
  let c₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := Fin.cases e₀ (fun _ ↦ -e₀)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ ‖x - c₀ i‖ ^ 2 / 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦ x - c₀ i
  have hfull_eq : fullObj f = fun x ↦ ‖x‖ ^ 2 / 2 + 1 / 2 := by
    ext x
    rw [fullObj_def, Fin.sum_univ_two]
    dsimp only [f, c₀]
    rw [Fin.cases_zero, ← Fin.succ_zero_eq_one, Fin.cases_succ,
      norm_sub_sq_real x e₀, sub_neg_eq_add, norm_add_sq_real x e₀, he₀_norm]
    norm_num; ring
  have hmin : IsMinOn (fullObj f) univ 0 := fun y _ ↦ by
    rw [hfull_eq]
    dsimp only
    rw [norm_zero]
    norm_num
    positivity
  have hμmin : minStrongConvex (by decide : 0 < 2) (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 :=
    Finset.inf'_const _ _
  have hLmax : maxSmooth (by decide : 0 < 2) (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 :=
    Finset.sup'_const _ _
  have hsig_max : sigmaHatMaxSq f (fun _ ↦ 0) 0 1 = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [sigmaHatMaxSq_def f (fun _ ↦ 0) 0 (by decide : 1 ≤ 2)]
      refine Finset.sup'_le _ _ fun S hS ↦ ?_
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (mem_batchFinset.1 hS)
      fin_cases i
      · simp [f, c₀, he₀_norm]
      · dsimp only [f, c₀]
        have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
        rw [hi1, batchObj_singleton, zero_sub, ← Fin.succ_zero_eq_one, Fin.cases_succ,
          norm_neg, norm_neg, he₀_norm]
        norm_num
    · have h0 : ({0} : Finset (Fin 2)) ∈ batchFinset 2 1 := by decide
      refine le_trans ?_ (sub_le_sigmaHatMaxSq f (fun _ ↦ 0) 0 (by decide : 1 ≤ 2) h0)
      simp [f, c₀, he₀_norm]
  have hlStar : ∀ S ∈ batchFinset 2 1, ∀ y, (0 : ℝ) ≤ batchObj f S y := fun S _ y ↦ by
    rw [batchObj_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by dsimp only [f]; positivity)
  refine ⟨f, g, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, 1, e₀, 0,
    fun _ ↦ zero_lt_one, fun i ↦ strongConvexOn_half_norm_sq_sub (c₀ i),
    fun _ ↦ zero_lt_one, fun i ↦ hasLipschitzGrad_half_norm_sq_sub (c₀ i),
    zero_lt_one, hlStar, hmin, ?_⟩
  rw [decSPSMaxRadiusSq_def, hμmin, hLmax, hsig_max, sub_zero, he₀_norm]
  norm_num

end ErrataAndWitness

end Papers.arxiv_2205_04583

end
