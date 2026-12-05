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

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Multi-Type Ehrenfest Star-Graph Generator and Forward Equations (`arXiv:2201.03977v1`, Section 2)

This module constructs the continuous-time multi-type Ehrenfest Markov chain on a star graph
with $d$ rays of capacity $N$, modeled as a canonical finite-state quasi-birth-death (QBD)
continuous-time Markov chain on `Fin (N + 1) × Fin d`, together with its generator `starGenerator`,
transition semigroup `starTransition`, transient probabilities `jointProb`, and the joint
Kolmogorov forward differential-difference equations.

## Main declarations

* `Papers.arxiv_2201_03977.starGenerator`,
  `Papers.arxiv_2201_03977.isMarkovGenerator_starGenerator`:
  the star-graph QBD rate matrix on `Fin (N + 1) × Fin d` and its verification as a conservative
  `Matrix.IsMarkovGenerator`.
* `Papers.arxiv_2201_03977.starTransition`, `Papers.arxiv_2201_03977.jointProb`,
  `Papers.arxiv_2201_03977.jointProb_zero_eq`,
  `Papers.arxiv_2201_03977.jointProb_zero_of_ne_zero`,
  `Papers.arxiv_2201_03977.jointProb_nonneg`,
  `Papers.arxiv_2201_03977.sum_jointProb_eq_one`:
  the matrix-exponential transition semigroup, transient state probabilities, initial conditions,
  nonnegativity, and normalization.
* `Papers.arxiv_2201_03977.hasDerivAt_jointProb`,
  `Papers.arxiv_2201_03977.hasDerivAt_jointProb_zero`,
  `Papers.arxiv_2201_03977.hasDerivAt_jointProb_one`,
  `Papers.arxiv_2201_03977.hasDerivAt_jointProb_one_of_eq_one`,
  `Papers.arxiv_2201_03977.hasDerivAt_jointProb_mid`,
  `Papers.arxiv_2201_03977.hasDerivAt_jointProb_top`:
  the joint Kolmogorov forward differential-difference system.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 2
(, lines 190–398) and the Section 6 QBD state-space representation (lines
2026–2033):

* : `ProbabilityTheory.IsStochasticMatrix C`.
*  and skip-free rate identities (lines 324–341): `starGenerator`,
  `starGenerator_apply_zero_zero`, `starGenerator_apply_zero_one`,
  `starGenerator_apply_zero_of_two_le`, `starGenerator_apply_pos_down`,
  `starGenerator_apply_pos_up`, `starGenerator_apply_pos_diag`,
  `starGenerator_apply_pos_of_ne_ray`, `starGenerator_apply_pos_of_abs_gt_one`,
  `isMarkovGenerator_starGenerator`.
* , , : `starTransition`,
  `jointProb`, `jointProb_zero_eq`, `jointProb_zero_of_ne_zero`, `jointProb_nonneg`,
  `sum_jointProb_eq_one`.
* : `hasDerivAt_jointProb`, `hasDerivAt_jointProb_zero`,
  `hasDerivAt_jointProb_one`, `hasDerivAt_jointProb_one_of_eq_one`,
  `hasDerivAt_jointProb_mid`, `hasDerivAt_jointProb_top` (with the typographical subscript
  $p(1, l, t)$ in the last term of the $k = 1$ equation written with ray index $j$, matching the
  marginal sum in Section 2 and the generating-function derivation in Section 3).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open scoped BigOperators Matrix

/-! ### 1. Star-graph QBD Markov generator -/

section Generator

/-- Transition rate matrix $Q$ of the multi-type Ehrenfest continuous-time Markov chain on the
augmented QBD state space `Fin (N + 1) × Fin d`, where `(0, l)` denotes the empty state $0$ with
last-visited type $l$ and `(k, j)` ($k \ge 1$) denotes $k$ particles of type $j$. -/
def starGenerator (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (N + 1) × Fin d) (Fin (N + 1) × Fin d) ℝ :=
  fun s₁ s₂ ↦
    let k := s₁.1.val
    let l := s₁.2
    let r := s₂.1.val
    let j := s₂.2
    if k = 0 then
      if r = 0 then
        if j = l then -(lam * (N : ℝ)) else 0
      else if r = 1 then
        C l j * (lam * (N : ℝ))
      else 0
    else
      if j = l then
        if r = k then -(lam * ((N - k : ℕ) : ℝ) + mu * ((N + k : ℕ) : ℝ))
        else if r + 1 = k then mu * ((N + k : ℕ) : ℝ)
        else if r = k + 1 then lam * ((N - k : ℕ) : ℝ)
        else 0
      else 0

/-- Definitional expansion of `starGenerator`. -/
theorem starGenerator_def (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (s₁ s₂ : Fin (N + 1) × Fin d) :
    starGenerator N d lam mu C s₁ s₂ =
      if s₁.1.val = 0 then
        if s₂.1.val = 0 then
          if s₂.2 = s₁.2 then -(lam * (N : ℝ)) else 0
        else if s₂.1.val = 1 then
          C s₁.2 s₂.2 * (lam * (N : ℝ))
        else 0
      else
        if s₂.2 = s₁.2 then
          if s₂.1.val = s₁.1.val then
            -(lam * ((N - s₁.1.val : ℕ) : ℝ) + mu * ((N + s₁.1.val : ℕ) : ℝ))
          else if s₂.1.val + 1 = s₁.1.val then mu * ((N + s₁.1.val : ℕ) : ℝ)
          else if s₂.1.val = s₁.1.val + 1 then lam * ((N - s₁.1.val : ℕ) : ℝ)
          else 0
        else 0 := by rfl

/-- From the empty state `(0, l)` to `(0, j)`, the transition rate is $-\lambda N$ when $j = l$
and $0$ otherwise. -/
@[simp, grind =]
theorem starGenerator_apply_zero_zero (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l j : Fin d) :
    starGenerator N d lam mu C (0, l) (0, j) = if j = l then -(lam * (N : ℝ)) else 0 := by
  simp [starGenerator]

/-- From the empty state `(0, l)` to `(1, j)` when $1 \le N$, the transition rate equals
$C_{l,j} \lambda N$. -/
theorem starGenerator_apply_zero_one {N d : ℕ} (hN : 1 ≤ N) (lam mu : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (l j : Fin d) :
    starGenerator N d lam mu C (0, l) (⟨1, by omega⟩, j) = C l j * (lam * (N : ℝ)) := by
  simp [starGenerator]

/-- From the empty state `(0, l)` to any `(r, j)` with $2 \le r$, the transition rate vanishes. -/
theorem starGenerator_apply_zero_of_two_le {N d : ℕ} (lam mu : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (l j : Fin d) {r : Fin (N + 1)} (hr : 2 ≤ r.val) :
    starGenerator N d lam mu C (0, l) (r, j) = 0 := by
  have hr0 : r.val ≠ 0 := by omega
  have hr1 : r.val ≠ 1 := by omega
  simp [starGenerator, hr0, hr1]

/-- For $1 \le k$ and $r + 1 = k$, the downward transition rate from `(k, j)` to `(r, j)` equals
$\mu (N + k)$. -/
theorem starGenerator_apply_pos_down {N d : ℕ} (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    {k r : Fin (N + 1)} (hk : 1 ≤ k.val) (hr : r.val + 1 = k.val) (j : Fin d) :
    starGenerator N d lam mu C (k, j) (r, j) = mu * ((N + k.val : ℕ) : ℝ) := by
  have hk0 : k.val ≠ 0 := by omega
  have hrk : r.val ≠ k.val := by omega
  simp [starGenerator, hk0, hrk, hr]

/-- For $1 \le k$ and $r = k + 1$, the upward transition rate from `(k, j)` to `(r, j)` equals
$\lambda (N - k)$. -/
theorem starGenerator_apply_pos_up {N d : ℕ} (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    {k r : Fin (N + 1)} (hk : 1 ≤ k.val) (hr : r.val = k.val + 1) (j : Fin d) :
    starGenerator N d lam mu C (k, j) (r, j) = lam * ((N - k.val : ℕ) : ℝ) := by
  have hk0 : k.val ≠ 0 := by omega
  have hrk : r.val ≠ k.val := by omega
  have hrk1 : r.val + 1 ≠ k.val := by omega
  rw [starGenerator_def, ite_eq_right hk0, ite_eq_left rfl, ite_eq_right hrk,
    ite_eq_right hrk1, ite_eq_left hr]

/-- Diagonal entry of `starGenerator` at `(k, j)` for $1 \le k$. -/
theorem starGenerator_apply_pos_diag {N d : ℕ} (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    {k : Fin (N + 1)} (hk : 1 ≤ k.val) (j : Fin d) :
    starGenerator N d lam mu C (k, j) (k, j) =
      -(lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ)) := by
  have hk0 : k.val ≠ 0 := by omega
  simp [starGenerator, hk0]

/-- For $1 \le k$, direct transitions across distinct rays $i \ne j$ have rate $0$. -/
theorem starGenerator_apply_pos_of_ne_ray {N d : ℕ} (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    {k r : Fin (N + 1)} (hk : 1 ≤ k.val) {i j : Fin d} (hij : i ≠ j) :
    starGenerator N d lam mu C (k, i) (r, j) = 0 := by
  have hk0 : k.val ≠ 0 := by omega
  have hji : j ≠ i := hij.symm
  simp [starGenerator, hk0, hji]

/-- Skip-free property: for $1 \le k$ and $|r - k| > 1$, the transition rate from `(k, i)` to
`(r, j)` vanishes. -/
theorem starGenerator_apply_pos_of_abs_gt_one {N d : ℕ} (lam mu : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) {k r : Fin (N + 1)} (hk : 1 ≤ k.val)
    (hskip : r.val ≠ k.val ∧ r.val + 1 ≠ k.val ∧ r.val ≠ k.val + 1) (i j : Fin d) :
    starGenerator N d lam mu C (k, i) (r, j) = 0 := by
  have hk0 : k.val ≠ 0 := by omega
  simp [starGenerator, hk0, hskip.1, hskip.2.1, hskip.2.2]

private lemma sum_fin_eq_zero_of_ne {n : ℕ} (f : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → f j = 0) : ∑ j : Fin n, f j = f i := by
  rw [Finset.sum_eq_single i]
  · intro j _ hj; exact h j hj
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `starGenerator` is a conservative finite-state Markov generator whenever $\lambda, \mu \ge 0$
and $C$ is row-stochastic. -/
theorem isMarkovGenerator_starGenerator {N d : ℕ} {lam mu : ℝ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hC : ProbabilityTheory.IsStochasticMatrix C) :
    (starGenerator N d lam mu C).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨?_, ?_⟩
  · intro ⟨k, l⟩ ⟨r, j⟩ hne
    by_cases hk : k.val = 0
    · by_cases hr0 : r.val = 0
      · have hjl : j ≠ l := by
          intro hjl
          apply hne
          exact Prod.ext (Fin.ext (hk.trans hr0.symm)) hjl.symm
        simp [starGenerator, hk, hr0, hjl]
      · by_cases hr1 : r.val = 1
        · rw [starGenerator_def, ite_eq_left hk, ite_eq_right hr0, ite_eq_left hr1]
          exact mul_nonneg (hC.nonneg l j) (mul_nonneg hlam (Nat.cast_nonneg N))
        · simp [starGenerator, hk, hr0, hr1]
    · by_cases hjl : j = l
      · have hrk : r.val ≠ k.val := by
          intro hrk
          apply hne
          exact Prod.ext (Fin.ext hrk.symm) hjl.symm
        by_cases hdown : r.val + 1 = k.val
        · rw [starGenerator_def, ite_eq_right hk, ite_eq_left hjl, ite_eq_right hrk,
            ite_eq_left hdown]
          exact mul_nonneg hmu (Nat.cast_nonneg _)
        · by_cases hup : r.val = k.val + 1
          · rw [starGenerator_def, ite_eq_right hk, ite_eq_left hjl, ite_eq_right hrk,
              ite_eq_right hdown, ite_eq_left hup]
            exact mul_nonneg hlam (Nat.cast_nonneg _)
          · simp [starGenerator, hk, hjl, hrk, hdown, hup]
      · simp [starGenerator, hk, hjl]
  · intro ⟨k, l⟩
    rw [Fintype.sum_prod_type]
    by_cases hk : k.val = 0
    · by_cases hN : N = 0
      · subst hN
        simp [starGenerator]
      · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
        let r0 : Fin (N + 1) := 0
        let r1 : Fin (N + 1) := ⟨1, by omega⟩
        have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
        have houter : ∀ r : Fin (N + 1), r ≠ r0 → r ≠ r1 →
            (∑ j : Fin d, starGenerator N d lam mu C (k, l) (r, j)) = 0 := by
          intro r hr0' hr1'
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hr0v : r.val ≠ 0 := fun h ↦ hr0' (Fin.ext h)
          have hr1v : r.val ≠ 1 := fun h ↦ hr1' (Fin.ext h)
          simp [starGenerator, hk, hr0v, hr1v]
        rw [Finset.sum_eq_add r0 r1 hr01 (fun r _ hr' ↦ houter r hr'.1 hr'.2)
          (fun h ↦ absurd (Finset.mem_univ r0) h) (fun h ↦ absurd (Finset.mem_univ r1) h)]
        have hs0 : ∑ j : Fin d, starGenerator N d lam mu C (k, l) (r0, j) = -(lam * (N : ℝ)) := by
          simp [starGenerator, hk, r0]
        have hs1 : ∑ j : Fin d, starGenerator N d lam mu C (k, l) (r1, j) = lam * (N : ℝ) := by
          simp only [starGenerator, hk, r1, Nat.one_ne_zero, ↓reduceIte, ← Finset.sum_mul]
          rw [hC.row_sum l, one_mul]
        linarith
    · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk
      have hinner : ∀ r : Fin (N + 1),
          (∑ j : Fin d, starGenerator N d lam mu C (k, l) (r, j)) =
            starGenerator N d lam mu C (k, l) (r, l) := by
        intro r
        exact sum_fin_eq_zero_of_ne _ l fun j hjl ↦ by simp [starGenerator, hk, hjl]
      simp_rw [hinner]
      let rdown : Fin (N + 1) := ⟨k.val - 1, by omega⟩
      by_cases hkN : k.val = N
      · have hne : rdown ≠ k := by simp [rdown, Fin.ext_iff]; omega
        rw [Finset.sum_eq_add rdown k hne
          (fun r _ hr' ↦ by
            have h1 : r.val ≠ k.val := fun h ↦ hr'.2 (Fin.ext h)
            have h2 : r.val + 1 ≠ k.val := fun h ↦ hr'.1 (Fin.ext (by dsimp [rdown]; omega))
            have h3 : r.val ≠ k.val + 1 := by omega
            simp [starGenerator, hk, h1, h2, h3])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hd : starGenerator N d lam mu C (k, l) (rdown, l) = mu * ((N + k.val : ℕ) : ℝ) :=
          starGenerator_apply_pos_down lam mu C hk1 (by dsimp [rdown]; omega) l
        have hdiag : starGenerator N d lam mu C (k, l) (k, l) =
            -(lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ)) :=
          starGenerator_apply_pos_diag lam mu C hk1 l
        rw [hd, hdiag, hkN, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add, add_neg_cancel]
      · have hklt : k.val < N := by omega
        let rup : Fin (N + 1) := ⟨k.val + 1, by omega⟩
        have hset : ({rdown, k, rup} : Finset (Fin (N + 1))) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hset]
        · have h12 : rdown ≠ k := by simp [rdown, Fin.ext_iff]; omega
          have h13 : rdown ≠ rup := by simp [rdown, rup, Fin.ext_iff]
          have h23 : k ≠ rup := by simp [rup, Fin.ext_iff]
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton]
          rw [starGenerator_apply_pos_down lam mu C hk1 (by dsimp [rdown]; omega) l,
            starGenerator_apply_pos_diag lam mu C hk1 l,
            starGenerator_apply_pos_up lam mu C hk1 rfl l]
          ring
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have h1 : r.val ≠ k.val := fun h ↦ hr.2.1 (Fin.ext h)
          have h2 : r.val + 1 ≠ k.val := fun h ↦ hr.1 (Fin.ext (by dsimp [rdown]; omega))
          have h3 : r.val ≠ k.val + 1 := fun h ↦ hr.2.2 (Fin.ext (by dsimp [rup]; exact h))
          simp [starGenerator, hk, h1, h2, h3]

end Generator

/-! ### 2. Transition semigroup, transient probabilities, and forward equations -/

section JointProbabilities

/-- Transition semigroup $P(t) = \exp(t Q)$ of the multi-type Ehrenfest CTMC on
`Fin (N + 1) × Fin d`. -/
def starTransition (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin (N + 1) × Fin d) (Fin (N + 1) × Fin d) ℝ :=
  NormedSpace.exp (t • starGenerator N d lam mu C)

/-- Definitional expansion of `starTransition`. -/
theorem starTransition_def (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    starTransition N d lam mu C t = NormedSpace.exp (t • starGenerator N d lam mu C) := by rfl

/-- Transient state probability $p(k, j, t)$ starting from `(0, l₀)` at time $t = 0$. -/
def jointProb (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ : Fin d) (k : Fin (N + 1)) (j : Fin d) (t : ℝ) : ℝ :=
  starTransition N d lam mu C t (0, l₀) (k, j)

/-- Definitional expansion of `jointProb`. -/
theorem jointProb_def (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ : Fin d) (k : Fin (N + 1)) (j : Fin d) (t : ℝ) :
    jointProb N d lam mu C l₀ k j t = starTransition N d lam mu C t (0, l₀) (k, j) := by rfl

/-- Initial condition $p(0, l, 0) = \delta_{l, l_0}$ at the origin. -/
@[simp, grind =]
theorem jointProb_zero_eq (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ l : Fin d) :
    jointProb N d lam mu C l₀ 0 l 0 = if l = l₀ then 1 else 0 := by
  simp [jointProb, starTransition, Matrix.one_apply, eq_comm]

/-- Initial condition $p(k, j, 0) = 0$ for all non-empty particle counts $k \ne 0$. -/
@[simp, grind =]
theorem jointProb_zero_of_ne_zero {N d : ℕ} (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ j : Fin d) {k : Fin (N + 1)} (hk : k ≠ 0) :
    jointProb N d lam mu C l₀ k j 0 = 0 := by
  simp [jointProb, starTransition, hk.symm]

/-- Nonnegativity of transient probabilities $p(k, j, t) \ge 0$ for $\lambda, \mu \ge 0$,
row-stochastic $C$, and $t \ge 0$. -/
theorem jointProb_nonneg {N d : ℕ} {lam mu : ℝ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hC : ProbabilityTheory.IsStochasticMatrix C)
    (l₀ : Fin d) (k : Fin (N + 1)) (j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ jointProb N d lam mu C l₀ k j t :=
  (Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_starGenerator hlam hmu hC) ht).nonneg
    (0, l₀) (k, j)

/-- Normalization $\sum_{k, j} p(k, j, t) = 1$ for $\lambda, \mu \ge 0$, row-stochastic $C$, and
$t \ge 0$. -/
theorem sum_jointProb_eq_one {N d : ℕ} {lam mu : ℝ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hC : ProbabilityTheory.IsStochasticMatrix C)
    (l₀ : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k : Fin (N + 1), ∑ j : Fin d, jointProb N d lam mu C l₀ k j t = 1 := by
  have hrow :=
    (Matrix.isStochasticMatrix_exp_smul
      (isMarkovGenerator_starGenerator (N := N) hlam hmu hC) ht).row_sum (0, l₀)
  rw [Fintype.sum_prod_type] at hrow
  exact hrow

/-- Entrywise time derivative of the matrix exponential $t \mapsto (\exp(t Q))_{i, j}$. -/
theorem hasDerivAt_matrix_exp_entry {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (i j : S) (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp (s • Q) i j)
      ((NormedSpace.exp (t • Q) * Q) i j) t := by
  have hmat : Filter.Tendsto (slope (fun u : ℝ ↦ NormedSpace.exp (u • Q)) t)
      (nhdsWithin t {t}ᶜ) (nhds (NormedSpace.exp (t • Q) * Q)) := by
    open scoped Matrix.Norms.Operator in
    exact hasDerivAt_iff_tendsto_slope.mp (Matrix.hasDerivAt_exp_smul Q t)
  rw [hasDerivAt_iff_tendsto_slope]
  have heval : Continuous (fun A : Matrix S S ℝ ↦ A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hcomp := (heval.tendsto _).comp hmat
  refine hcomp.congr fun s ↦ ?_
  simp [slope_def_module, Matrix.sub_apply, Matrix.smul_apply]

/-- General matrix form of the Kolmogorov forward equation for `jointProb`:
$\frac{d}{dt} p(k, j, t) = \sum_{r, l} p(r, l, t)\, Q((r, l), (k, j))$. -/
theorem hasDerivAt_jointProb (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ : Fin d) (k : Fin (N + 1)) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ jointProb N d lam mu C l₀ k j s)
      (∑ r : Fin (N + 1), ∑ l : Fin d,
        jointProb N d lam mu C l₀ r l t * starGenerator N d lam mu C (r, l) (k, j)) t := by
  simpa [jointProb, starTransition, Matrix.mul_apply, Fintype.sum_prod_type] using
    hasDerivAt_matrix_exp_entry (starGenerator N d lam mu C) (0, l₀) (k, j) t

/-- Kolmogorov forward equation at level $k = 0$ when $1 \le N$:
$\frac{d}{dt} p(0, j, t) = \mu (N + 1) p(1, j, t) - \lambda N p(0, j, t)$. -/
theorem hasDerivAt_jointProb_zero {N d : ℕ} (hN : 1 ≤ N) (lam mu : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (l₀ j : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ jointProb N d lam mu C l₀ 0 j s)
      (mu * ((N + 1 : ℕ) : ℝ) * jointProb N d lam mu C l₀ ⟨1, by omega⟩ j t -
        lam * (N : ℝ) * jointProb N d lam mu C l₀ 0 j t) t := by
  convert hasDerivAt_jointProb N d lam mu C l₀ 0 j t using 1
  let r0 : Fin (N + 1) := 0
  let r1 : Fin (N + 1) := ⟨1, by omega⟩
  have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
  rw [Finset.sum_eq_add r0 r1 hr01
    (fun r _ hr' ↦ Finset.sum_eq_zero fun l _ ↦ by
      have hr0v : r.val ≠ 0 := fun h ↦ hr'.1 (Fin.ext h)
      have hr1v : r.val ≠ 1 := fun h ↦ hr'.2 (Fin.ext h)
      have hskip : (0 : Fin (N + 1)).val ≠ r.val ∧ (0 : Fin (N + 1)).val + 1 ≠ r.val ∧
          (0 : Fin (N + 1)).val ≠ r.val + 1 := by simp; omega
      rw [starGenerator_apply_pos_of_abs_gt_one lam mu C (by omega) hskip, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have h0 : ∑ l : Fin d, jointProb N d lam mu C l₀ r0 l t *
      starGenerator N d lam mu C (r0, l) (0, j) =
      -(lam * (N : ℝ)) * jointProb N d lam mu C l₀ 0 j t := by
    rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by simp [r0, hlj.symm])]
    simp [r0, mul_comm]
  have h1 : ∑ l : Fin d, jointProb N d lam mu C l₀ r1 l t *
      starGenerator N d lam mu C (r1, l) (0, j) =
      mu * ((N + 1 : ℕ) : ℝ) * jointProb N d lam mu C l₀ r1 j t := by
    rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
      rw [starGenerator_apply_pos_of_ne_ray lam mu C (by dsimp [r1]; omega) hlj, mul_zero])]
    rw [starGenerator_apply_pos_down lam mu C (by dsimp [r1]; omega) (by simp [r1]) j]
    ring
  rw [h0, h1]
  ring

/-- Kolmogorov forward equation at level $k = 1$ when $2 \le N$:
$\frac{d}{dt} p(1, j, t) = \mu (N + 2) p(2, j, t) + \sum_l C_{l,j} \lambda N p(0, l, t)
  - (\lambda (N - 1) + \mu (N + 1)) p(1, j, t)$. -/
theorem hasDerivAt_jointProb_one {N d : ℕ} (hN : 2 ≤ N) (lam mu : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (l₀ j : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ jointProb N d lam mu C l₀ ⟨1, by omega⟩ j s)
      (mu * ((N + 2 : ℕ) : ℝ) * jointProb N d lam mu C l₀ ⟨2, by omega⟩ j t +
        (∑ l : Fin d, C l j * (lam * (N : ℝ)) * jointProb N d lam mu C l₀ 0 l t) -
        (lam * ((N - 1 : ℕ) : ℝ) + mu * ((N + 1 : ℕ) : ℝ)) *
          jointProb N d lam mu C l₀ ⟨1, by omega⟩ j t) t := by
  convert hasDerivAt_jointProb N d lam mu C l₀ ⟨1, by omega⟩ j t using 1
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
    have hs0 : ∑ l : Fin d, jointProb N d lam mu C l₀ r0 l t *
        starGenerator N d lam mu C (r0, l) (r1, j) =
        ∑ l : Fin d, C l j * (lam * (N : ℝ)) * jointProb N d lam mu C l₀ 0 l t := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [starGenerator_apply_zero_one (by omega) lam mu C l j]
      ring
    have hs1 : ∑ l : Fin d, jointProb N d lam mu C l₀ r1 l t *
        starGenerator N d lam mu C (r1, l) (r1, j) =
        -(lam * ((N - 1 : ℕ) : ℝ) + mu * ((N + 1 : ℕ) : ℝ)) *
          jointProb N d lam mu C l₀ r1 j t := by
      rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
        rw [starGenerator_apply_pos_of_ne_ray lam mu C (by dsimp [r1]; omega) hlj, mul_zero])]
      rw [starGenerator_apply_pos_diag lam mu C (by dsimp [r1]; omega) j]
      dsimp [r1]; ring
    have hs2 : ∑ l : Fin d, jointProb N d lam mu C l₀ r2 l t *
        starGenerator N d lam mu C (r2, l) (r1, j) =
        mu * ((N + 2 : ℕ) : ℝ) * jointProb N d lam mu C l₀ r2 j t := by
      rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
        rw [starGenerator_apply_pos_of_ne_ray lam mu C (by dsimp [r2]; omega) hlj, mul_zero])]
      rw [starGenerator_apply_pos_down lam mu C (by dsimp [r2]; omega) (by dsimp [r1, r2]) j]
      dsimp [r2]; ring
    rw [hs0, hs1, hs2]
    ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hr0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
    have hr1 : r.val ≠ 1 := fun h ↦ hr.2.1 (Fin.ext h)
    have hr2 : r.val ≠ 2 := fun h ↦ hr.2.2 (Fin.ext h)
    have hskip : (r1 : Fin (N + 1)).val ≠ r.val ∧ (r1 : Fin (N + 1)).val + 1 ≠ r.val ∧
        (r1 : Fin (N + 1)).val ≠ r.val + 1 := by dsimp [r1]; omega
    rw [starGenerator_apply_pos_of_abs_gt_one lam mu C (by omega) hskip, mul_zero]

/-- Kolmogorov forward equation at $k = 1$ in the capacity-$1$ case $N = 1$:
$\frac{d}{dt} p(1, j, t) = \sum_l C_{l,j} \lambda p(0, l, t) - 2 \mu p(1, j, t)$. -/
theorem hasDerivAt_jointProb_one_of_eq_one {d : ℕ} (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ j : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ jointProb 1 d lam mu C l₀ 1 j s)
      ((∑ l : Fin d, C l j * lam * jointProb 1 d lam mu C l₀ 0 l t) -
        2 * mu * jointProb 1 d lam mu C l₀ 1 j t) t := by
  convert hasDerivAt_jointProb 1 d lam mu C l₀ 1 j t using 1
  rw [Fin.sum_univ_two]
  have hs0 : ∑ l : Fin d, jointProb 1 d lam mu C l₀ 0 l t *
      starGenerator 1 d lam mu C (0, l) (1, j) =
      ∑ l : Fin d, C l j * lam * jointProb 1 d lam mu C l₀ 0 l t := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h := starGenerator_apply_zero_one (N := 1) (le_refl 1) lam mu C l j
    change jointProb 1 d lam mu C l₀ 0 l t *
      starGenerator 1 d lam mu C (0, l) (⟨1, by omega⟩, j) = _
    rw [h]
    simp [mul_comm]
  have hs1 : ∑ l : Fin d, jointProb 1 d lam mu C l₀ 1 l t *
      starGenerator 1 d lam mu C (1, l) (1, j) =
      -(2 * mu) * jointProb 1 d lam mu C l₀ 1 j t := by
    rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
      rw [starGenerator_apply_pos_of_ne_ray lam mu C (by decide) hlj, mul_zero])]
    rw [starGenerator_apply_pos_diag lam mu C (by decide) j]
    norm_num
    ring
  rw [hs0, hs1]
  ring

/-- Interior Kolmogorov forward equation for $1 < k < N$:
$\frac{d}{dt} p(k, j, t) = \mu (N + k + 1) p(k + 1, j, t) + \lambda (N - k + 1) p(k - 1, j, t)
  - (\lambda (N - k) + \mu (N + k)) p(k, j, t)$. -/
theorem hasDerivAt_jointProb_mid {N d : ℕ} (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ j : Fin d) {k : Fin (N + 1)} (hk1 : 1 < k.val) (hkN : k.val < N) (t : ℝ) :
    HasDerivAt (fun s ↦ jointProb N d lam mu C l₀ k j s)
      (mu * ((N + k.val + 1 : ℕ) : ℝ) * jointProb N d lam mu C l₀ ⟨k.val + 1, by omega⟩ j t +
        lam * ((N - k.val + 1 : ℕ) : ℝ) * jointProb N d lam mu C l₀ ⟨k.val - 1, by omega⟩ j t -
        (lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ)) *
          jointProb N d lam mu C l₀ k j t) t := by
  convert hasDerivAt_jointProb N d lam mu C l₀ k j t using 1
  let rdown : Fin (N + 1) := ⟨k.val - 1, by omega⟩
  let rup : Fin (N + 1) := ⟨k.val + 1, by omega⟩
  have hsub : ({rdown, k, rup} : Finset (Fin (N + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have h12 : rdown ≠ k := by simp [rdown, Fin.ext_iff]; omega
    have h13 : rdown ≠ rup := by simp [rdown, rup, Fin.ext_iff]
    have h23 : k ≠ rup := by simp [rup, Fin.ext_iff]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    have hsd : ∑ l : Fin d, jointProb N d lam mu C l₀ rdown l t *
        starGenerator N d lam mu C (rdown, l) (k, j) =
        lam * ((N - k.val + 1 : ℕ) : ℝ) * jointProb N d lam mu C l₀ rdown j t := by
      rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
        rw [starGenerator_apply_pos_of_ne_ray lam mu C (by dsimp [rdown]; omega) hlj, mul_zero])]
      rw [starGenerator_apply_pos_up lam mu C (by dsimp [rdown]; omega)
        (by dsimp [rdown]; omega) j]
      have hsubeq : N - rdown.val = N - k.val + 1 := by dsimp [rdown]; omega
      rw [hsubeq]
      ring
    have hsk : ∑ l : Fin d, jointProb N d lam mu C l₀ k l t *
        starGenerator N d lam mu C (k, l) (k, j) =
        -(lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ)) *
          jointProb N d lam mu C l₀ k j t := by
      rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
        rw [starGenerator_apply_pos_of_ne_ray lam mu C (by omega) hlj, mul_zero])]
      rw [starGenerator_apply_pos_diag lam mu C (by omega) j]
      ring
    have hsu : ∑ l : Fin d, jointProb N d lam mu C l₀ rup l t *
        starGenerator N d lam mu C (rup, l) (k, j) =
        mu * ((N + k.val + 1 : ℕ) : ℝ) * jointProb N d lam mu C l₀ rup j t := by
      rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
        rw [starGenerator_apply_pos_of_ne_ray lam mu C (by dsimp [rup]; omega) hlj, mul_zero])]
      rw [starGenerator_apply_pos_down lam mu C (by dsimp [rup]; omega) (by dsimp [rup]) j]
      have had : N + rup.val = N + k.val + 1 := by dsimp [rup]; omega
      rw [had]
      ring
    rw [hsd, hsk, hsu]
    ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hr0 : r.val = 0
    · have hk2 : 2 ≤ k.val := by omega
      have hrequiv : r = 0 := Fin.ext hr0
      rw [hrequiv, starGenerator_apply_zero_of_two_le lam mu C l j hk2, mul_zero]
    · have h1 : k.val ≠ r.val := fun h ↦ hr.2.1 (Fin.ext h.symm)
      have h2 : k.val + 1 ≠ r.val := fun h ↦ hr.2.2 (Fin.ext (by dsimp [rup]; omega))
      have h3 : k.val ≠ r.val + 1 := fun h ↦ hr.1 (Fin.ext (by dsimp [rdown]; omega))
      rw [starGenerator_apply_pos_of_abs_gt_one lam mu C (by omega) ⟨h1, h2, h3⟩, mul_zero]

/-- Top-level Kolmogorov forward equation at $k = N$ when $2 \le N$:
$\frac{d}{dt} p(N, j, t) = \lambda p(N - 1, j, t) - 2 \mu N p(N, j, t)$. -/
theorem hasDerivAt_jointProb_top {N d : ℕ} (hN : 2 ≤ N) (lam mu : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (l₀ j : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ jointProb N d lam mu C l₀ ⟨N, by omega⟩ j s)
      (lam * jointProb N d lam mu C l₀ ⟨N - 1, by omega⟩ j t -
        2 * mu * (N : ℝ) * jointProb N d lam mu C l₀ ⟨N, by omega⟩ j t) t := by
  convert hasDerivAt_jointProb N d lam mu C l₀ ⟨N, by omega⟩ j t using 1
  let rN : Fin (N + 1) := ⟨N, by omega⟩
  let rN1 : Fin (N + 1) := ⟨N - 1, by omega⟩
  have hne : rN1 ≠ rN := by simp [rN, rN1, Fin.ext_iff]; omega
  rw [Finset.sum_eq_add rN1 rN hne
    (fun r _ hr' ↦ Finset.sum_eq_zero fun l _ ↦ by
      by_cases hr0 : r.val = 0
      · have hrequiv : r = 0 := Fin.ext hr0
        rw [hrequiv, starGenerator_apply_zero_of_two_le lam mu C l j (by dsimp [rN]; omega),
          mul_zero]
      · have h1 : rN.val ≠ r.val := fun h ↦ hr'.2 (Fin.ext h.symm)
        have h2 : rN.val + 1 ≠ r.val := by dsimp [rN]; omega
        have h3 : rN.val ≠ r.val + 1 := fun h ↦ hr'.1 (Fin.ext (by dsimp [rN, rN1] at h ⊢; omega))
        rw [starGenerator_apply_pos_of_abs_gt_one lam mu C (by omega) ⟨h1, h2, h3⟩, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hs1 : ∑ l : Fin d, jointProb N d lam mu C l₀ rN1 l t *
      starGenerator N d lam mu C (rN1, l) (rN, j) =
      lam * jointProb N d lam mu C l₀ rN1 j t := by
    rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
      rw [starGenerator_apply_pos_of_ne_ray lam mu C (by dsimp [rN1]; omega) hlj, mul_zero])]
    rw [starGenerator_apply_pos_up lam mu C (by dsimp [rN1]; omega)
      (by dsimp [rN, rN1]; omega) j]
    have hsub : N - rN1.val = 1 := by dsimp [rN1]; omega
    rw [hsub]
    simp [mul_comm]
  have hs2 : ∑ l : Fin d, jointProb N d lam mu C l₀ rN l t *
      starGenerator N d lam mu C (rN, l) (rN, j) =
      -(2 * mu * (N : ℝ)) * jointProb N d lam mu C l₀ rN j t := by
    rw [sum_fin_eq_zero_of_ne _ j (fun l hlj ↦ by
      rw [starGenerator_apply_pos_of_ne_ray lam mu C (by dsimp [rN]; omega) hlj, mul_zero])]
    rw [starGenerator_apply_pos_diag lam mu C (by dsimp [rN]; omega) j]
    dsimp [rN]
    rw [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add]
    ring
  rw [hs1, hs2]
  ring

end JointProbabilities

end Papers.arxiv_2201_03977
