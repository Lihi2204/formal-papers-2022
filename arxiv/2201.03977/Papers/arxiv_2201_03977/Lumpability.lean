module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Barbara Martinucci,
   Serena Spina, "Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck
   diffusion on a star graph", arXiv:2201.03977v1, https://arxiv.org/abs/2201.03977, DOI:
   https://doi.org/10.1002/mma.8123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Lumpability
public import Papers.arxiv_2201_03977.Model

/-!
# Marginal Lumpability and Generating Function Carriers (`arXiv:2201.03977v1`, Sections 2 & 3)

This module constructs the marginal birth-death Ehrenfest generator `marginalGenerator` on
`Fin (N + 1)`, proves Kemeny--Snell strong lumpability of `starGenerator` onto `marginalGenerator`
under the particle-count projection `Prod.fst`, establishes that summed ray probabilities
`sumJointProb` equal `marginalProb` independently of the ray count $d$, stochastic switching matrix
$C$, and initial ray $l_0$, derives the marginal Kolmogorov forward equations, defines the
transient probability generating function `probGenFun` and ray generating functions `rayGenFun`,
and provides a concrete multi-ray non-vacuity witness.

## Main declarations

* `Papers.arxiv_2201_03977.marginalGenerator`,
  `Papers.arxiv_2201_03977.isMarkovGenerator_marginalGenerator`,
  `Papers.arxiv_2201_03977.isStronglyLumpable_starGenerator`,
  `Papers.arxiv_2201_03977.lumpedMatrix_starGenerator`:
  the marginal birth-death generator on `Fin (N + 1)` and Kemeny--Snell strong lumpability of
  `starGenerator`.
* `Papers.arxiv_2201_03977.marginalProb`, `Papers.arxiv_2201_03977.sumJointProb`,
  `Papers.arxiv_2201_03977.sumJointProb_eq_marginalProb`:
  exact equality of $\sum_{j \in D} p(k, j, t)$ with `marginalProb N lam mu k t`.
* `Papers.arxiv_2201_03977.hasDerivAt_marginalProb`,
  `Papers.arxiv_2201_03977.hasDerivAt_marginalProb_zero`,
  `Papers.arxiv_2201_03977.hasDerivAt_marginalProb_one`,
  `Papers.arxiv_2201_03977.hasDerivAt_marginalProb_mid`,
  `Papers.arxiv_2201_03977.hasDerivAt_marginalProb_top`:
  marginal Kolmogorov forward differential-difference equations.
* `Papers.arxiv_2201_03977.probGenFun`, `Papers.arxiv_2201_03977.rayGenFun`,
  `Papers.arxiv_2201_03977.probGenFun_zero_right`,
  `Papers.arxiv_2201_03977.probGenFun_one_left`,
  `Papers.arxiv_2201_03977.probGenFun_zero_left`,
  `Papers.arxiv_2201_03977.probGenFun_eq_sum_rayGenFun`:
  the probability generating function $F(z, t)$ and ray decompositions $G_j(z, t)$ with initial and
  boundary conditions.
* `Papers.arxiv_2201_03977.swapSwitchMatrix`,
  `Papers.arxiv_2201_03977.starGenerator_witness_two_ray`:
  joint non-vacuity witness on a two-ray, capacity-$2$ multi-type Ehrenfest system.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 2
(lines 399–443) and Section 3 (lines 469–522):

* , , , and marginal forward equations (lines 419–442):
  `marginalGenerator`, `isStronglyLumpable_starGenerator`, `lumpedMatrix_starGenerator`,
  `marginalProb`, `sumJointProb`, `sumJointProb_eq_marginalProb`, `marginalProb_zero_eq`,
  `marginalProb_zero_of_ne_zero`, `hasDerivAt_marginalProb_zero`, `hasDerivAt_marginalProb_one`,
  `hasDerivAt_marginalProb_mid`, `hasDerivAt_marginalProb_top`.
* , , , :
  `probGenFun`, `rayGenFun`, `probGenFun_zero_right`, `probGenFun_one_left`,
  `probGenFun_zero_left`, `probGenFun_eq_sum_rayGenFun`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open scoped BigOperators Matrix

/-! ### 1. Marginal birth-death generator and Kemeny--Snell strong lumpability -/

section MarginalLumpability

/-- Marginal birth-death Ehrenfest generator on `Fin (N + 1)` with upward birth rates
$\lambda (N - k)$ and downward death rates $\mu (N + k)$ for $1 \le k$. -/
def marginalGenerator (N : ℕ) (lam mu : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun k r ↦
    if k.val = 0 then
      if r.val = 0 then -(lam * (N : ℝ))
      else if r.val = 1 then lam * (N : ℝ)
      else 0
    else
      if r.val = k.val then -(lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ))
      else if r.val + 1 = k.val then mu * ((N + k.val : ℕ) : ℝ)
      else if r.val = k.val + 1 then lam * ((N - k.val : ℕ) : ℝ)
      else 0

/-- Definitional expansion of `marginalGenerator`. -/
theorem marginalGenerator_def (N : ℕ) (lam mu : ℝ) (k r : Fin (N + 1)) :
    marginalGenerator N lam mu k r =
      if k.val = 0 then
        if r.val = 0 then -(lam * (N : ℝ))
        else if r.val = 1 then lam * (N : ℝ)
        else 0
      else
        if r.val = k.val then -(lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ))
        else if r.val + 1 = k.val then mu * ((N + k.val : ℕ) : ℝ)
        else if r.val = k.val + 1 then lam * ((N - k.val : ℕ) : ℝ)
        else 0 := by rfl

/-- Off-diagonal upward birth rate of `marginalGenerator` when $r = k + 1$. -/
theorem marginalGenerator_apply_up {N : ℕ} (lam mu : ℝ) {k r : Fin (N + 1)}
    (hr : r.val = k.val + 1) :
    marginalGenerator N lam mu k r = lam * ((N - k.val : ℕ) : ℝ) := by
  by_cases hk : k.val = 0
  · simp [marginalGenerator, hk, hr]
  · have h1 : r.val ≠ k.val := by omega
    have h2 : r.val + 1 ≠ k.val := by omega
    rw [marginalGenerator_def, ite_eq_right hk, ite_eq_right h1, ite_eq_right h2, ite_eq_left hr]

/-- Off-diagonal downward death rate of `marginalGenerator` when $1 \le k$ and $r + 1 = k$. -/
theorem marginalGenerator_apply_down {N : ℕ} (lam mu : ℝ) {k r : Fin (N + 1)}
    (hk : 1 ≤ k.val) (hr : r.val + 1 = k.val) :
    marginalGenerator N lam mu k r = mu * ((N + k.val : ℕ) : ℝ) := by
  have hk0 : k.val ≠ 0 := by omega
  have h1 : r.val ≠ k.val := by omega
  simp [marginalGenerator, hk0, h1, hr]

/-- Diagonal entry of `marginalGenerator` at $k = 0$. -/
@[simp, grind =]
theorem marginalGenerator_apply_zero_zero (N : ℕ) (lam mu : ℝ) :
    marginalGenerator N lam mu 0 0 = -(lam * (N : ℝ)) := by
  simp [marginalGenerator]

/-- Diagonal entry of `marginalGenerator` at $1 \le k$. -/
theorem marginalGenerator_apply_pos_diag {N : ℕ} (lam mu : ℝ) {k : Fin (N + 1)} (hk : 1 ≤ k.val) :
    marginalGenerator N lam mu k k =
      -(lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ)) := by
  have hk0 : k.val ≠ 0 := by omega
  simp [marginalGenerator, hk0]

/-- Skip-free vanishing of `marginalGenerator` when $|r - k| > 1$. -/
theorem marginalGenerator_apply_of_abs_gt_one {N : ℕ} (lam mu : ℝ) {k r : Fin (N + 1)}
    (hskip : r.val ≠ k.val ∧ r.val + 1 ≠ k.val ∧ r.val ≠ k.val + 1) :
    marginalGenerator N lam mu k r = 0 := by
  by_cases hk : k.val = 0
  · have hr0 : r.val ≠ 0 := by omega
    have hr1 : r.val ≠ 1 := by omega
    simp [marginalGenerator, hk, hr0, hr1]
  · simp [marginalGenerator, hk, hskip.1, hskip.2.1, hskip.2.2]

/-- Fiber-sum identity: for every `(k, l)` and target level `r`, summing `starGenerator` over all
rays `j` in fiber `r` equals `marginalGenerator N lam mu k r` independently of `l`. -/
theorem sum_starGenerator_ray {N d : ℕ} (lam mu : ℝ) {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : ProbabilityTheory.IsStochasticMatrix C) (k r : Fin (N + 1)) (l : Fin d) :
    ∑ j : Fin d, starGenerator N d lam mu C (k, l) (r, j) = marginalGenerator N lam mu k r := by
  by_cases hk : k.val = 0
  · by_cases hr0 : r.val = 0
    · simp [starGenerator_def, marginalGenerator_def, hk, hr0]
    · by_cases hr1 : r.val = 1
      · have hterm : ∀ j : Fin d,
            starGenerator N d lam mu C (k, l) (r, j) = C l j * (lam * (N : ℝ)) := by
          intro j
          rw [starGenerator_def, ite_eq_left hk, ite_eq_right hr0, ite_eq_left hr1]
        have hrhs : marginalGenerator N lam mu k r = lam * (N : ℝ) := by
          rw [marginalGenerator_def, ite_eq_left hk, ite_eq_right hr0, ite_eq_left hr1]
        rw [hrhs]
        simp_rw [hterm]
        rw [← Finset.sum_mul, hC.row_sum l, one_mul]
      · simp [starGenerator_def, marginalGenerator_def, hk, hr0, hr1]
  · rw [Finset.sum_eq_single l
      (fun j _ hjl ↦ by simp [starGenerator_def, hk, hjl])
      (fun hl ↦ absurd (Finset.mem_univ l) hl)]
    simp [starGenerator_def, marginalGenerator_def, hk]

/-- Kemeny--Snell strong lumpability: the star-graph QBD generator `starGenerator` is strongly
lumpable under the level projection `Prod.fst : Fin (N + 1) × Fin d → Fin (N + 1)`. -/
theorem isStronglyLumpable_starGenerator {N d : ℕ} (lam mu : ℝ) {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : ProbabilityTheory.IsStochasticMatrix C) :
    ProbabilityTheory.IsStronglyLumpable (starGenerator N d lam mu C) Prod.fst := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ hfst r
  dsimp only at hfst
  subst hfst
  have hfiber (l : Fin d) :
      ∑ s₂ ∈ Finset.univ.filter (fun s : Fin (N + 1) × Fin d ↦ s.1 = r),
        starGenerator N d lam mu C (k₁, l) s₂ = marginalGenerator N lam mu k₁ r := by
    rw [← sum_starGenerator_ray lam mu hC k₁ r l]
    refine Finset.sum_bij (fun s _ ↦ s.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨a₁, b₁⟩ ha₁ ⟨a₂, b₂⟩ ha₂ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact Prod.ext (ha₁.trans ha₂.symm) hab
    · intro j _
      exact ⟨(r, j), by simp, rfl⟩
    · intro ⟨a, b⟩ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      subst ha; rfl
  rw [hfiber l₁, hfiber l₂]

/-- The Kemeny--Snell lumped matrix of `starGenerator` under `Prod.fst` equals
`marginalGenerator`. -/
theorem lumpedMatrix_starGenerator {N d : ℕ} (hd : 0 < d) (lam mu : ℝ)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : ProbabilityTheory.IsStochasticMatrix C)
    (hsurj : Function.Surjective (Prod.fst : Fin (N + 1) × Fin d → Fin (N + 1))) :
    ProbabilityTheory.lumpedMatrix (starGenerator N d lam mu C) Prod.fst hsurj =
      marginalGenerator N lam mu := by
  ext k r
  rw [ProbabilityTheory.lumpedMatrix_apply_eq
    (isStronglyLumpable_starGenerator lam mu hC) hsurj (s := (k, ⟨0, hd⟩)) rfl r]
  rw [← sum_starGenerator_ray lam mu hC k r ⟨0, hd⟩]
  refine Finset.sum_bij (fun s _ ↦ s.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro ⟨a₁, b₁⟩ ha₁ ⟨a₂, b₂⟩ ha₂ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    exact Prod.ext (ha₁.trans ha₂.symm) hab
  · intro j _; exact ⟨(r, j), by simp, rfl⟩
  · intro ⟨a, b⟩ ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    subst ha; rfl

/-- `marginalGenerator` is a conservative finite-state Markov generator for all
$\lambda, \mu \ge 0$. -/
theorem isMarkovGenerator_marginalGenerator {N : ℕ} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    (marginalGenerator N lam mu).IsMarkovGenerator := by
  have hC : ProbabilityTheory.IsStochasticMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    exact ⟨fun i j ↦ by fin_cases i; fin_cases j; simp,
      fun i ↦ by fin_cases i; simp [Matrix.one_apply]⟩
  have hsurj : Function.Surjective (Prod.fst : Fin (N + 1) × Fin 1 → Fin (N + 1)) :=
    fun k ↦ ⟨(k, 0), rfl⟩
  rw [← lumpedMatrix_starGenerator (d := 1) Nat.one_pos lam mu hC hsurj]
  exact ProbabilityTheory.isMarkovGenerator_lumpedMatrix
    (isMarkovGenerator_starGenerator hlam hmu hC) Prod.fst hsurj

/-- Marginal particle-count probability $p(k, t) = (\exp(t Q_{\mathrm{marg}}))_{0, k}$ of the
lumped birth-death Ehrenfest chain on `Fin (N + 1)`. -/
def marginalProb (N : ℕ) (lam mu : ℝ) (k : Fin (N + 1)) (t : ℝ) : ℝ :=
  NormedSpace.exp (t • marginalGenerator N lam mu) 0 k

/-- Definitional expansion of `marginalProb`. -/
theorem marginalProb_def (N : ℕ) (lam mu : ℝ) (k : Fin (N + 1)) (t : ℝ) :
    marginalProb N lam mu k t = NormedSpace.exp (t • marginalGenerator N lam mu) 0 k := by rfl

/-- Summed ray probability $\sum_{j \in D} p(k, j, t)$ at particle count $k$ and time $t$. -/
def sumJointProb (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ : Fin d) (k : Fin (N + 1)) (t : ℝ) : ℝ :=
  ∑ j : Fin d, jointProb N d lam mu C l₀ k j t

/-- Definitional expansion of `sumJointProb`. -/
theorem sumJointProb_def (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ : Fin d) (k : Fin (N + 1)) (t : ℝ) :
    sumJointProb N d lam mu C l₀ k t = ∑ j : Fin d, jointProb N d lam mu C l₀ k j t := by rfl

/-- For every row-stochastic switching matrix $C$ and initial ray $l_0$, the summed transient
probability $\sum_{j \in D} p(k, j, t)$ equals `marginalProb N lam mu k t`, independently of
$d$, $C$, and $l_0$. -/
theorem sumJointProb_eq_marginalProb {N d : ℕ} (lam mu : ℝ) {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : ProbabilityTheory.IsStochasticMatrix C) (l₀ : Fin d) (k : Fin (N + 1)) (t : ℝ) :
    sumJointProb N d lam mu C l₀ k t = marginalProb N lam mu k t := by
  have hd : 0 < d := Fin.pos l₀
  have hsurj : Function.Surjective (Prod.fst : Fin (N + 1) × Fin d → Fin (N + 1)) :=
    fun r ↦ ⟨(r, l₀), rfl⟩
  have hinter := ProbabilityTheory.exp_smul_mul_detKernel
    (isStronglyLumpable_starGenerator (N := N) lam mu hC) hsurj t
  have hentry := congr_fun (congr_fun hinter (0, l₀)) k
  rw [lumpedMatrix_starGenerator hd lam mu hC hsurj] at hentry
  rw [ProbabilityTheory.mul_detKernel_apply, ProbabilityTheory.detKernel_mul_apply] at hentry
  rw [← marginalProb_def N lam mu k t] at hentry
  rw [← hentry, sumJointProb_def]
  refine Finset.sum_bij (fun j _ ↦ (k, j)) (fun _ _ ↦ by simp) ?_ ?_ ?_
  · intro j₁ _ j₂ _ h; exact congr_arg Prod.snd h
  · intro ⟨r, j⟩ hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨j, Finset.mem_univ j, Prod.ext hr.symm rfl⟩
  · intro j _; rw [jointProb_def, starTransition_def]

/-- Initial condition $p(0, 0) = 1$ of `marginalProb`. -/
@[simp, grind =]
theorem marginalProb_zero_eq (N : ℕ) (lam mu : ℝ) :
    marginalProb N lam mu 0 0 = 1 := by
  simp [marginalProb]

/-- Initial condition $p(k, 0) = 0$ of `marginalProb` for $k \ne 0$. -/
@[simp, grind =]
theorem marginalProb_zero_of_ne_zero {N : ℕ} (lam mu : ℝ) {k : Fin (N + 1)} (hk : k ≠ 0) :
    marginalProb N lam mu k 0 = 0 := by
  simp [marginalProb, hk.symm]

/-- Nonnegativity of marginal probabilities $p(k, t) \ge 0$ for $\lambda, \mu \ge 0$ and
$t \ge 0$. -/
theorem marginalProb_nonneg {N : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (k : Fin (N + 1)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ marginalProb N lam mu k t :=
  (Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_marginalGenerator hlam hmu) ht).nonneg 0 k

/-- Normalization $\sum_{k=0}^N p(k, t) = 1$ for $\lambda, \mu \ge 0$ and $t \ge 0$. -/
theorem sum_marginalProb_eq_one {N : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ k : Fin (N + 1), marginalProb N lam mu k t = 1 :=
  (Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_marginalGenerator hlam hmu) ht).row_sum 0

/-- Upper bound $p(k, t) \le 1$ for $\lambda, \mu \ge 0$ and $t \ge 0$. -/
theorem marginalProb_le_one {N : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (k : Fin (N + 1)) {t : ℝ} (ht : 0 ≤ t) :
    marginalProb N lam mu k t ≤ 1 := by
  rw [← sum_marginalProb_eq_one (N := N) hlam hmu ht]
  exact Finset.single_le_sum (fun r _ ↦ marginalProb_nonneg hlam hmu r ht) (Finset.mem_univ k)

/-- General matrix form of the marginal Kolmogorov forward equation:
$\frac{d}{dt} p(k, t) = \sum_{r=0}^N p(r, t) \, Q_{\mathrm{marg}}(r, k)$. -/
theorem hasDerivAt_marginalProb (N : ℕ) (lam mu : ℝ) (k : Fin (N + 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ marginalProb N lam mu k s)
      (∑ r : Fin (N + 1), marginalProb N lam mu r t * marginalGenerator N lam mu r k) t := by
  simpa [marginalProb, Matrix.mul_apply] using
    hasDerivAt_matrix_exp_entry (marginalGenerator N lam mu) 0 k t

/-- Differentiability of $t \mapsto p(k, t)$ on $\mathbb{R}$. -/
theorem differentiable_marginalProb (N : ℕ) (lam mu : ℝ) (k : Fin (N + 1)) :
    Differentiable ℝ (fun t ↦ marginalProb N lam mu k t) :=
  fun t ↦ (hasDerivAt_marginalProb N lam mu k t).differentiableAt

/-- Continuity of $t \mapsto p(k, t)$ on $\mathbb{R}$. -/
theorem continuous_marginalProb (N : ℕ) (lam mu : ℝ) (k : Fin (N + 1)) :
    Continuous (fun t ↦ marginalProb N lam mu k t) :=
  (differentiable_marginalProb N lam mu k).continuous

/-- Marginal Kolmogorov forward equation at $k = 0$ when $1 \le N$:
$\frac{d}{dt} p(0, t) = \mu (N + 1) p(1, t) - \lambda N p(0, t)$. -/
theorem hasDerivAt_marginalProb_zero {N : ℕ} (hN : 1 ≤ N) (lam mu : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ marginalProb N lam mu 0 s)
      (mu * ((N + 1 : ℕ) : ℝ) * marginalProb N lam mu ⟨1, by omega⟩ t -
        lam * (N : ℝ) * marginalProb N lam mu 0 t) t := by
  convert hasDerivAt_marginalProb N lam mu 0 t using 1
  let r0 : Fin (N + 1) := 0
  let r1 : Fin (N + 1) := ⟨1, by omega⟩
  have hne : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
  rw [Finset.sum_eq_add r0 r1 hne
    (fun r _ hr' ↦ by
      have h0 : r.val ≠ 0 := fun h ↦ hr'.1 (Fin.ext h)
      have h1 : r.val ≠ 1 := fun h ↦ hr'.2 (Fin.ext h)
      rw [marginalGenerator_apply_of_abs_gt_one lam mu (by simp; omega), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [marginalGenerator_apply_zero_zero,
    marginalGenerator_apply_down lam mu (by dsimp [r1]; omega) (by dsimp [r1])]
  dsimp [r0, r1]; ring

/-- Marginal Kolmogorov forward equation at $k = 1$ when $2 \le N$:
$\frac{d}{dt} p(1, t) = \mu (N + 2) p(2, t) + \lambda N p(0, t)
  - (\lambda (N - 1) + \mu (N + 1)) p(1, t)$. -/
theorem hasDerivAt_marginalProb_one {N : ℕ} (hN : 2 ≤ N) (lam mu : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ marginalProb N lam mu ⟨1, by omega⟩ s)
      (mu * ((N + 2 : ℕ) : ℝ) * marginalProb N lam mu ⟨2, by omega⟩ t +
        lam * (N : ℝ) * marginalProb N lam mu 0 t -
        (lam * ((N - 1 : ℕ) : ℝ) + mu * ((N + 1 : ℕ) : ℝ)) *
          marginalProb N lam mu ⟨1, by omega⟩ t) t := by
  convert hasDerivAt_marginalProb N lam mu ⟨1, by omega⟩ t using 1
  let r0 : Fin (N + 1) := 0
  let r1 : Fin (N + 1) := ⟨1, by omega⟩
  let r2 : Fin (N + 1) := ⟨2, by omega⟩
  have hsub : ({r0, r1, r2} : Finset (Fin (N + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have h01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
    have h02 : r0 ≠ r2 := by simp [r0, r2, Fin.ext_iff]
    have h12 : r1 ≠ r2 := by simp [r1, r2, Fin.ext_iff]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    rw [marginalGenerator_apply_up lam mu (by dsimp [r0, r1]),
      marginalGenerator_apply_pos_diag lam mu (by dsimp [r1]; omega),
      marginalGenerator_apply_down lam mu (by dsimp [r2]; omega) (by dsimp [r1, r2])]
    dsimp [r0, r1, r2]
    ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have h0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
    have h1 : r.val ≠ 1 := fun h ↦ hr.2.1 (Fin.ext h)
    have h2 : r.val ≠ 2 := fun h ↦ hr.2.2 (Fin.ext h)
    rw [marginalGenerator_apply_of_abs_gt_one lam mu (by dsimp [r1]; omega), mul_zero]

/-- Marginal Kolmogorov forward equation at interior levels $1 < k < N$:
$\frac{d}{dt} p(k, t) = \mu (N + k + 1) p(k + 1, t) + \lambda (N - k + 1) p(k - 1, t)
  - (\lambda (N - k) + \mu (N + k)) p(k, t)$. -/
theorem hasDerivAt_marginalProb_mid {N : ℕ} (lam mu : ℝ) {k : Fin (N + 1)}
    (hk1 : 1 < k.val) (hkN : k.val < N) (t : ℝ) :
    HasDerivAt (fun s ↦ marginalProb N lam mu k s)
      (mu * ((N + k.val + 1 : ℕ) : ℝ) * marginalProb N lam mu ⟨k.val + 1, by omega⟩ t +
        lam * ((N - k.val + 1 : ℕ) : ℝ) * marginalProb N lam mu ⟨k.val - 1, by omega⟩ t -
        (lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ)) *
          marginalProb N lam mu k t) t := by
  convert hasDerivAt_marginalProb N lam mu k t using 1
  let rdown : Fin (N + 1) := ⟨k.val - 1, by omega⟩
  let rup : Fin (N + 1) := ⟨k.val + 1, by omega⟩
  have hsub : ({rdown, k, rup} : Finset (Fin (N + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have h12 : rdown ≠ k := by simp [rdown, Fin.ext_iff]; omega
    have h13 : rdown ≠ rup := by simp [rdown, rup, Fin.ext_iff]
    have h23 : k ≠ rup := by simp [rup, Fin.ext_iff]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    rw [marginalGenerator_apply_up lam mu (by dsimp [rdown]; omega),
      marginalGenerator_apply_pos_diag lam mu (by omega),
      marginalGenerator_apply_down lam mu (by dsimp [rup]; omega) (by dsimp [rup])]
    have hsubeq : N - rdown.val = N - k.val + 1 := by dsimp [rdown]; omega
    have had : N + rup.val = N + k.val + 1 := by dsimp [rup]; omega
    rw [hsubeq, had]
    ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have h1 : k.val ≠ r.val := fun h ↦ hr.2.1 (Fin.ext h.symm)
    have h2 : k.val + 1 ≠ r.val := fun h ↦ hr.2.2 (Fin.ext (by dsimp [rup]; omega))
    have h3 : k.val ≠ r.val + 1 := fun h ↦ hr.1 (Fin.ext (by dsimp [rdown]; omega))
    rw [marginalGenerator_apply_of_abs_gt_one lam mu ⟨h1, h2, h3⟩, mul_zero]

/-- Marginal Kolmogorov forward equation at $k = N$ when $1 \le N$:
$\frac{d}{dt} p(N, t) = \lambda p(N - 1, t) - 2 \mu N p(N, t)$. -/
theorem hasDerivAt_marginalProb_top {N : ℕ} (hN : 1 ≤ N) (lam mu : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ marginalProb N lam mu ⟨N, by omega⟩ s)
      (lam * marginalProb N lam mu ⟨N - 1, by omega⟩ t -
        2 * mu * (N : ℝ) * marginalProb N lam mu ⟨N, by omega⟩ t) t := by
  convert hasDerivAt_marginalProb N lam mu ⟨N, by omega⟩ t using 1
  let rN : Fin (N + 1) := ⟨N, by omega⟩
  let rN1 : Fin (N + 1) := ⟨N - 1, by omega⟩
  have hne : rN1 ≠ rN := by simp [rN, rN1, Fin.ext_iff]; omega
  rw [Finset.sum_eq_add rN1 rN hne
    (fun r _ hr' ↦ by
      have h1 : rN.val ≠ r.val := fun h ↦ hr'.2 (Fin.ext h.symm)
      have h2 : rN.val + 1 ≠ r.val := by dsimp [rN]; omega
      have h3 : rN.val ≠ r.val + 1 := fun h ↦ hr'.1 (Fin.ext (by dsimp [rN, rN1] at h ⊢; omega))
      rw [marginalGenerator_apply_of_abs_gt_one lam mu ⟨h1, h2, h3⟩, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [marginalGenerator_apply_up lam mu (by dsimp [rN, rN1]; omega),
    marginalGenerator_apply_pos_diag lam mu (by dsimp [rN]; omega)]
  have hsub : N - rN1.val = 1 := by dsimp [rN1]; omega
  rw [hsub]
  dsimp [rN]
  rw [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
  ring

end MarginalLumpability

/-! ### 2. Transient probability generating function and ray generating functions -/

section GeneratingFunctionCarriers

/-- Transient probability generating function
$F(z, t) = \sum_{k=0}^N z^k p(k, t) = p(0, t) + \sum_{k=1}^N z^k p(k, t)$ of the particle count
at time $t$. -/
def probGenFun (N : ℕ) (lam mu z t : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), z ^ k.val * marginalProb N lam mu k t

/-- Definitional expansion of `probGenFun`. -/
theorem probGenFun_def (N : ℕ) (lam mu z t : ℝ) :
    probGenFun N lam mu z t = ∑ k : Fin (N + 1), z ^ k.val * marginalProb N lam mu k t := by rfl

/-- Decomposition $F(z, t) = p(0, t) + \sum_{k=1}^N z^k p(k, t)$ separating the empty state. -/
theorem probGenFun_eq_zero_add_sum (N : ℕ) (lam mu z t : ℝ) :
    probGenFun N lam mu z t =
      marginalProb N lam mu 0 t +
        ∑ k : Fin N, z ^ (k.val + 1) * marginalProb N lam mu k.succ t := by
  rw [probGenFun_def, Fin.sum_univ_succ]
  simp

/-- Ray generating function $G_j(z, t) = \sum_{k=1}^N z^k p(k, j, t)$ along ray $j \in D$. -/
def rayGenFun (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ j : Fin d) (z t : ℝ) : ℝ :=
  ∑ k : Fin N, z ^ (k.val + 1) * jointProb N d lam mu C l₀ k.succ j t

/-- Definitional expansion of `rayGenFun`. -/
theorem rayGenFun_def (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ j : Fin d) (z t : ℝ) :
    rayGenFun N d lam mu C l₀ j z t =
      ∑ k : Fin N, z ^ (k.val + 1) * jointProb N d lam mu C l₀ k.succ j t := by rfl

/-- Initial condition $F(z, 0) = 1$ for every $z \in \mathbb{R}$. -/
@[simp, grind =]
theorem probGenFun_zero_right (N : ℕ) (lam mu z : ℝ) :
    probGenFun N lam mu z 0 = 1 := by
  rw [probGenFun_eq_zero_add_sum, marginalProb_zero_eq,
    Finset.sum_eq_zero fun k _ ↦ by simp [Fin.succ_ne_zero]]
  ring

/-- Boundary condition $F(1, t) = 1$ for $\lambda, \mu \ge 0$ and $t \ge 0$. -/
theorem probGenFun_one_left {N : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {t : ℝ} (ht : 0 ≤ t) :
    probGenFun N lam mu 1 t = 1 := by
  simp [probGenFun_def, sum_marginalProb_eq_one hlam hmu ht]

/-- Boundary condition $F(0, t) = p(0, t)$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem probGenFun_zero_left (N : ℕ) (lam mu t : ℝ) :
    probGenFun N lam mu 0 t = marginalProb N lam mu 0 t := by
  rw [probGenFun_eq_zero_add_sum]
  simp

/-- Ray decomposition $F(z, t) = \sum_{j \in D} (p(0, j, t) + G_j(z, t))$ for any row-stochastic
switching matrix $C$ and initial ray $l_0$. -/
theorem probGenFun_eq_sum_rayGenFun {N d : ℕ} (lam mu : ℝ) {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : ProbabilityTheory.IsStochasticMatrix C) (l₀ : Fin d) (z t : ℝ) :
    probGenFun N lam mu z t =
      ∑ j : Fin d, (jointProb N d lam mu C l₀ 0 j t + rayGenFun N d lam mu C l₀ j z t) := by
  rw [probGenFun_eq_zero_add_sum, ← sumJointProb_eq_marginalProb lam mu hC l₀ 0 t,
    sumJointProb_def, Finset.sum_add_distrib]
  congr 1
  simp_rw [rayGenFun_def, ← sumJointProb_eq_marginalProb lam mu hC l₀ _ t, sumJointProb_def,
    Finset.mul_sum]
  exact Finset.sum_comm

end GeneratingFunctionCarriers

/-! ### 3. Non-vacuity witness on a genuine multi-ray star graph -/

section Witness

/-- Two-ray swap switching matrix $C = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def swapSwitchMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- `swapSwitchMatrix` is a row-stochastic switching matrix. -/
theorem isStochasticMatrix_swapSwitchMatrix :
    ProbabilityTheory.IsStochasticMatrix swapSwitchMatrix := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [swapSwitchMatrix]
  · fin_cases i <;> simp [swapSwitchMatrix, Fin.sum_univ_two]

/-- Joint non-vacuity witness on a two-ray, capacity-$2$ multi-type Ehrenfest model with distinct
joining and leaving rates $\lambda = 1, \mu = 2$ and nontrivial ray switching `swapSwitchMatrix`. -/
theorem starGenerator_witness_two_ray :
    (starGenerator 2 2 1 2 swapSwitchMatrix).IsMarkovGenerator ∧
      ProbabilityTheory.IsStronglyLumpable (starGenerator 2 2 1 2 swapSwitchMatrix) Prod.fst ∧
      ProbabilityTheory.lumpedMatrix (starGenerator 2 2 1 2 swapSwitchMatrix) Prod.fst
        (fun k ↦ ⟨(k, 0), rfl⟩) = marginalGenerator 2 1 2 :=
  ⟨isMarkovGenerator_starGenerator (by norm_num) (by norm_num) isStochasticMatrix_swapSwitchMatrix,
    isStronglyLumpable_starGenerator 1 2 isStochasticMatrix_swapSwitchMatrix,
    lumpedMatrix_starGenerator (by decide) 1 2 isStochasticMatrix_swapSwitchMatrix _⟩

end Witness

end Papers.arxiv_2201_03977
