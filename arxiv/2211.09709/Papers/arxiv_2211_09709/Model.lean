module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Probabilistic Particle Scattering Model (Sections 1–2)

Formalization of Sections 1 and 2 of Kyeong Min Kim, *"Toy model of particle scattering theory"*,
`arXiv:2211.09709v1` (2022), together with Section 7 initial-position invariance for 1D particle
configurations. All results are proved under standard Lean axioms.

## Main declarations

- **Single-collision model (Section 1)**: `surviveProbA`, `surviveProbB`,
  `surviveProbA_add_surviveProbB`, `expectedMomentumAfter`, `expectedMomentumAfter_eq`.
- **Stochastic scattering process (Sections 1–2)**: `ScatteringOutcome`, `scatteringOutcomePMF`,
  `scatteringOutcomePMF_aWins`, `scatteringOutcomePMF_bWins`, `scatteringWinProb`,
  `scatteringWinProb_nonneg`, `scatteringWinProb_le_one`, `scatteringWinProb_add_swap`,
  `scatteringWinProbAt`, `scatteringWinProbAt_eq`, `scatteringWinProb_perm`.
- **1D kinematics & initial-position invariance (Sections 1 & 7)**: `ParticleLineConfig`,
  `KinematicState`, `collisionTime`, `kinematicWinProb`, `kinematicWinProb_eq_scatteringWinProb`,
  `kinematicWinProb_pos_invariant`, `exampleConfig22`, `exampleConfig22Alt`.
- **Section 2 elementary cases & repaired formulas**: `scatteringWinProb_one_one`,
  `scatteringWinProb_one_left`, `scatteringWinProb_one_right`, `scatteringWinProb_two_two`,
  `scatteringWinProb_example_30_20_15_36`, `scatteringWinProb_rec_repaired`,
  `erratum_one_left_sq_counterexample`, `erratum_two_two_seven_terms_counterexample`,
  `erratum_rec_swapped_counterexample`.

## Source correspondence

- Section 1 (single-collision survival, expected momentum conservation, 1D setup): `surviveProbA`,
  `surviveProbB`, `surviveProbA_add_surviveProbB`, `expectedMomentumAfter_eq`,
  `scatteringOutcomePMF`, `scatteringWinProb`, `ParticleLineConfig`.
- Section 2 (cases $m=n=1$, $m=1$, $m=n=2$, benchmark $(30,20)$ vs $(15,36)$, recurrence):
  `scatteringWinProb_one_one`, `scatteringWinProb_one_left`, `scatteringWinProb_two_two`,
  `scatteringWinProb_example_30_20_15_36`, `scatteringWinProb_rec_repaired`.
- Section 3 / Section 7 (arbitrary-pair invariance, permutation invariance, initial-position
  invariance): `scatteringWinProbAt_eq`, `scatteringWinProb_perm`,
  `kinematicWinProb_eq_scatteringWinProb`, `kinematicWinProb_pos_invariant`.

## Formalization Notes

1. For $m = 1$ vs $n$, the displayed numerator wrote $a_1^2$ instead of $a_1^n$
   (`scatteringWinProb_one_left`; counterexample at $a_1 = 2, b = [1, 1, 1]$ in
   `erratum_one_left_sq_counterexample`).
2. For $m = n = 2$, the expanded numerator omitted $a_1 a_2^2 b_2$, leaving 7 of 8 terms
   (`scatteringWinProb_two_two`; on $(30, 20)$ vs $(15, 36)$, the 7-term formula gives $230/539$ vs
   true $270/539$ in `erratum_two_two_seven_terms_counterexample`).
3. In the $m$-vs-$n$ recurrence, prefactors wrote $a_m$ instead of $a_1$ and swapped the
   $(m-1\text{ vs }n)$ and $(m\text{ vs }n-1)$ terms (`scatteringWinProb_rec_repaired`;
   counterexample at $a = [2, 1], b = [1, 3]$ in `erratum_rec_swapped_counterexample`).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2211_09709

noncomputable section

/-! ### Section 1: Single-Collision Probabilities and Expected Momentum -/

/-- Survival probability of a unit-mass type-`A` particle of speed `a` colliding with a unit-mass
type-`B` particle of speed `b`. -/
def surviveProbA (a b : ℝ) : ℝ := a / (a + b)

/-- Survival probability of a unit-mass type-`B` particle of speed `b` colliding with a unit-mass
type-`A` particle of speed `a`. -/
def surviveProbB (a b : ℝ) : ℝ := b / (a + b)

theorem surviveProbA_def (a b : ℝ) : surviveProbA a b = a / (a + b) := rfl

theorem surviveProbB_def (a b : ℝ) : surviveProbB a b = b / (a + b) := rfl

@[simp]
theorem surviveProbA_zero_left (b : ℝ) : surviveProbA 0 b = 0 := by simp [surviveProbA_def]

@[simp]
theorem surviveProbA_zero_right {a : ℝ} (ha : a ≠ 0) : surviveProbA a 0 = 1 := by
  simp [surviveProbA_def, ha]

@[simp]
theorem surviveProbA_self {a : ℝ} (ha : a ≠ 0) : surviveProbA a a = 1 / 2 := by
  rw [surviveProbA_def]; field_simp; norm_num

@[simp]
theorem surviveProbB_eq_surviveProbA (a b : ℝ) : surviveProbB a b = surviveProbA b a := by
  rw [surviveProbB_def, surviveProbA_def, add_comm]

/-- Single-collision survival probabilities sum to `1` whenever `a + b ≠ 0`. -/
theorem surviveProbA_add_surviveProbB {a b : ℝ} (hab : a + b ≠ 0) :
    surviveProbA a b + surviveProbB a b = 1 := by
  rw [surviveProbA_def, surviveProbB_def]; field_simp

/-- Expected total momentum after a single opposite-direction collision of unit-mass particles with
velocities `+a` and `-b`. -/
def expectedMomentumAfter (a b : ℝ) : ℝ :=
  surviveProbA a b * a + surviveProbB a b * (-b)

theorem expectedMomentumAfter_def (a b : ℝ) :
    expectedMomentumAfter a b = surviveProbA a b * a + surviveProbB a b * (-b) := rfl

/-- Conservation of expected momentum in a single collision: `<p_after> = a - b`. -/
@[simp]
theorem expectedMomentumAfter_eq {a b : ℝ} (hab : a + b ≠ 0) :
    expectedMomentumAfter a b = a - b := by
  rw [expectedMomentumAfter_def, surviveProbA_def, surviveProbB_def]; field_simp; ring

/-! ### Multi-Particle Stochastic Scattering Process -/

/-- Terminal outcome of the multi-particle annihilation process. -/
inductive ScatteringOutcome : Type
  | aWins
  | bWins
  deriving DecidableEq

instance : Fintype ScatteringOutcome where
  elems := {.aWins, .bWins}
  complete := fun x => by cases x <;> simp

private lemma div_add_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ x / (x + y) := by
  positivity

private lemma div_add_le_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x / (x + y) ≤ 1 :=
  div_le_one_of_le₀ (by linarith) (by positivity)

private lemma bool_bernoulli_sum {p : ℝ≥0} (hp : p ≤ 1) :
    ∑ b : Bool, cond b (p : ℝ≥0∞) (1 - p) = 1 := by
  rw [Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false]
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_add, add_tsub_cancel_of_le hp,
    ENNReal.coe_one]

private lemma sum_scatteringOutcome (f : ScatteringOutcome → ℝ≥0∞) :
    ∑ o : ScatteringOutcome, f o = f .aWins + f .bWins := by
  rw [Fintype.sum_eq_add .aWins .bWins (by decide)]
  intro o ho; cases o <;> simp_all

/-- Discrete probability mass function of the terminal scattering outcome for positive-speed
particle lists `a` (moving right) and `b` (moving left), colliding the leading pair at each
step. -/
def scatteringOutcomePMF :
    (a b : List ℝ) → (∀ x ∈ a, 0 < x) → (∀ y ∈ b, 0 < y) → PMF ScatteringOutcome
  | [], _, _, _ => PMF.pure .bWins
  | _ :: _, [], _, _ => PMF.pure .aWins
  | x :: xs, y :: ys, ha, hb =>
      let p : ℝ≥0 := Real.toNNReal (x / (x + y))
      have hp : p ≤ 1 := by
        exact Real.toNNReal_le_one.mpr
          (div_le_one_of_le₀ (by linarith [hb y List.mem_cons_self])
            (by positivity [ha x List.mem_cons_self, hb y List.mem_cons_self]))
      (PMF.ofFintype (fun c : Bool => cond c (p : ℝ≥0∞) (1 - p))
        (by exact bool_bernoulli_sum hp)).bind fun aSurvives =>
          if aSurvives then
            scatteringOutcomePMF (x :: xs) ys ha
              (fun z hz => hb z (List.mem_cons_of_mem y hz))
          else
            scatteringOutcomePMF xs (y :: ys)
              (fun z hz => ha z (List.mem_cons_of_mem x hz)) hb
termination_by a b => a.length + b.length

@[simp]
theorem scatteringOutcomePMF_nil_left (b : List ℝ)
    (ha : ∀ x ∈ ([] : List ℝ), 0 < x) (hb : ∀ y ∈ b, 0 < y) :
    scatteringOutcomePMF [] b ha hb = PMF.pure .bWins := by simp [scatteringOutcomePMF]

@[simp]
theorem scatteringOutcomePMF_cons_nil (x : ℝ) (xs : List ℝ)
    (ha : ∀ z ∈ x :: xs, 0 < z) (hb : ∀ y ∈ ([] : List ℝ), 0 < y) :
    scatteringOutcomePMF (x :: xs) [] ha hb = PMF.pure .aWins := by simp [scatteringOutcomePMF]

theorem scatteringOutcomePMF_cons_cons (x : ℝ) (xs : List ℝ) (y : ℝ) (ys : List ℝ)
    (ha : ∀ z ∈ x :: xs, 0 < z) (hb : ∀ w ∈ y :: ys, 0 < w) :
    scatteringOutcomePMF (x :: xs) (y :: ys) ha hb =
      (PMF.ofFintype (fun c : Bool =>
          cond c (Real.toNNReal (x / (x + y)) : ℝ≥0∞) (1 - Real.toNNReal (x / (x + y))))
        (by
          exact bool_bernoulli_sum (Real.toNNReal_le_one.mpr
            (div_add_le_one (ha x List.mem_cons_self) (hb y List.mem_cons_self))))).bind
        fun aSurvives =>
          if aSurvives then
            scatteringOutcomePMF (x :: xs) ys ha
              (fun z hz => hb z (List.mem_cons_of_mem y hz))
          else
            scatteringOutcomePMF xs (y :: ys)
              (fun z hz => ha z (List.mem_cons_of_mem x hz)) hb := by
  rw [scatteringOutcomePMF]

/-- Real-valued probability that type-`A` particles annihilate all type-`B` particles (`A wins`),
defined recursively on lists of particle speeds. -/
def scatteringWinProb : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 1
  | x :: xs, y :: ys =>
      (x / (x + y)) * scatteringWinProb (x :: xs) ys +
        (y / (x + y)) * scatteringWinProb xs (y :: ys)

theorem scatteringWinProb_def (a b : List ℝ) :
    scatteringWinProb a b =
      match a, b with
      | [], _ => 0
      | _ :: _, [] => 1
      | x :: xs, y :: ys =>
          (x / (x + y)) * scatteringWinProb (x :: xs) ys +
            (y / (x + y)) * scatteringWinProb xs (y :: ys) := by
  cases a with
  | nil => simp [scatteringWinProb]
  | cons x xs =>
      cases b with | nil => simp [scatteringWinProb] | cons y ys => rw [scatteringWinProb]

@[simp]
theorem scatteringWinProb_nil_left (b : List ℝ) : scatteringWinProb [] b = 0 := by
  simp [scatteringWinProb]

@[simp]
theorem scatteringWinProb_cons_nil (x : ℝ) (xs : List ℝ) : scatteringWinProb (x :: xs) [] = 1 := by
  simp [scatteringWinProb]

@[simp]
theorem scatteringWinProb_cons_cons (x : ℝ) (xs : List ℝ) (y : ℝ) (ys : List ℝ) :
    scatteringWinProb (x :: xs) (y :: ys) =
      (x / (x + y)) * scatteringWinProb (x :: xs) ys +
        (y / (x + y)) * scatteringWinProb xs (y :: ys) := by
  rw [scatteringWinProb]

/-- The real probability of `.aWins` under `scatteringOutcomePMF` equals `scatteringWinProb`. -/
@[simp]
theorem scatteringOutcomePMF_aWins (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) :
    ((scatteringOutcomePMF a b ha hb) .aWins).toReal = scatteringWinProb a b := by
  match a, b with
  | [], b => simp
  | x :: xs, [] => simp
  | x :: xs, y :: ys =>
      rw [scatteringOutcomePMF_cons_cons, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [PMF.ofFintype_apply, Bool.cond_true, Bool.cond_false, ↓reduceIte,
        Bool.false_eq_true]
      have hx : 0 < x := ha x List.mem_cons_self
      have hy : 0 < y := hb y List.mem_cons_self
      set p : ℝ≥0 := Real.toNNReal (x / (x + y))
      have hp_le : p ≤ 1 := Real.toNNReal_le_one.mpr (div_add_le_one hx hy)
      have hp_real : (p : ℝ) = x / (x + y) := Real.coe_toNNReal _ (div_add_nonneg hx hy)
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, hp_real,
        ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr hp_le) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.coe_toReal, hp_real,
        scatteringOutcomePMF_aWins (x :: xs) ys _ _,
        scatteringOutcomePMF_aWins xs (y :: ys) _ _]
      have hab : x + y ≠ 0 := by linarith
      rw [scatteringWinProb_cons_cons]; field_simp; ring
termination_by a.length + b.length

/-- The real probability of `.bWins` under `scatteringOutcomePMF` equals
`1 - scatteringWinProb a b`. -/
@[simp]
theorem scatteringOutcomePMF_bWins (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) :
    ((scatteringOutcomePMF a b ha hb) .bWins).toReal = 1 - scatteringWinProb a b := by
  set q := scatteringOutcomePMF a b ha hb
  have hsum : q .aWins + q .bWins = 1 := by
    have h := q.tsum_coe; rw [tsum_fintype, sum_scatteringOutcome] at h; exact h
  have hreal : (q .aWins).toReal + (q .bWins).toReal = 1 := by
    rw [← ENNReal.toReal_add (q.apply_ne_top .aWins) (q.apply_ne_top .bWins), hsum,
      ENNReal.toReal_one]
  rw [← scatteringOutcomePMF_aWins a b ha hb]; linarith

private lemma scatteringWinProb_mem_Icc (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) :
    0 ≤ scatteringWinProb a b ∧ scatteringWinProb a b ≤ 1 := by
  match a, b with
  | [], _ => simp
  | _ :: _, [] => simp
  | x :: xs, y :: ys =>
      have hx : 0 < x := ha x List.mem_cons_self
      have hy : 0 < y := hb y List.mem_cons_self
      have ih1 := scatteringWinProb_mem_Icc (x :: xs) ys ha
        (fun z hz => hb z (List.mem_cons_of_mem y hz))
      have ih2 := scatteringWinProb_mem_Icc xs (y :: ys)
        (fun z hz => ha z (List.mem_cons_of_mem x hz)) hb
      rw [scatteringWinProb_cons_cons]
      have h0 : 0 ≤ (x / (x + y)) * scatteringWinProb (x :: xs) ys +
          (y / (x + y)) * scatteringWinProb xs (y :: ys) :=
        add_nonneg (mul_nonneg (div_add_nonneg hx hy) ih1.1) (mul_nonneg (by positivity) ih2.1)
      have h1 := mul_le_of_le_one_right (div_add_nonneg hx hy) ih1.2
      have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ y / (x + y)) ih2.2
      have hab : x + y ≠ 0 := by linarith
      have hsum : x / (x + y) + y / (x + y) = 1 := by field_simp
      exact ⟨h0, by linarith⟩
termination_by a.length + b.length

theorem scatteringWinProb_nonneg (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) : 0 ≤ scatteringWinProb a b :=
  (scatteringWinProb_mem_Icc a b ha hb).1

theorem scatteringWinProb_le_one (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) : scatteringWinProb a b ≤ 1 :=
  (scatteringWinProb_mem_Icc a b ha hb).2

/-- Complementarity between `A wins` and `B wins` whenever at least one particle is present. -/
theorem scatteringWinProb_add_swap (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) (hne : a ≠ [] ∨ b ≠ []) :
    scatteringWinProb a b + scatteringWinProb b a = 1 := by
  match a, b with
  | [], [] => simp at hne
  | [], y :: ys => simp
  | x :: xs, [] => simp
  | x :: xs, y :: ys =>
      have hx : 0 < x := ha x List.mem_cons_self
      have hy : 0 < y := hb y List.mem_cons_self
      have hxs : ∀ u ∈ xs, 0 < u := fun u hu => ha u (List.mem_cons_of_mem x hu)
      have hys : ∀ v ∈ ys, 0 < v := fun v hv => hb v (List.mem_cons_of_mem y hv)
      have ih1 := scatteringWinProb_add_swap (x :: xs) ys ha hys (Or.inl (List.cons_ne_nil x xs))
      have ih2 := scatteringWinProb_add_swap xs (y :: ys) hxs hb (Or.inr (List.cons_ne_nil y ys))
      rw [scatteringWinProb_cons_cons, scatteringWinProb_cons_cons, add_comm y x]
      have hab : x + y ≠ 0 := by linarith
      have h1 : scatteringWinProb ys (x :: xs) = 1 - scatteringWinProb (x :: xs) ys := by linarith
      have h2 : scatteringWinProb (y :: ys) xs = 1 - scatteringWinProb xs (y :: ys) := by linarith
      rw [h1, h2]; field_simp; ring
termination_by a.length + b.length

/-! ### Arbitrary Collision-Pair Invariance and Permutation Invariance -/

/-- Win probability for `A` when particles `A_i` and `B_j` collide first. -/
def scatteringWinProbAt (a b : List ℝ) (i : Fin a.length) (j : Fin b.length) : ℝ :=
  (a[i] / (a[i] + b[j])) * scatteringWinProb a (b.eraseIdx j) +
    (b[j] / (a[i] + b[j])) * scatteringWinProb (a.eraseIdx i) b

theorem scatteringWinProbAt_def (a b : List ℝ) (i : Fin a.length) (j : Fin b.length) :
    scatteringWinProbAt a b i j =
      (a[i] / (a[i] + b[j])) * scatteringWinProb a (b.eraseIdx j) +
        (b[j] / (a[i] + b[j])) * scatteringWinProb (a.eraseIdx i) b := rfl

@[simp]
theorem scatteringWinProbAt_zero_zero (x : ℝ) (xs : List ℝ) (y : ℝ) (ys : List ℝ) :
    scatteringWinProbAt (x :: xs) (y :: ys) 0 0 = scatteringWinProb (x :: xs) (y :: ys) := by
  rw [scatteringWinProbAt_def, scatteringWinProb_cons_cons]; rfl

private lemma scatteringWinProbAt_add_swap (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y)
    (i : Fin a.length) (j : Fin b.length) :
    scatteringWinProbAt a b i j + scatteringWinProbAt b a j i = 1 := by
  have ha_erase : ∀ x ∈ a.eraseIdx i, 0 < x := fun x hx => ha x (List.mem_of_mem_eraseIdx hx)
  have hb_erase : ∀ y ∈ b.eraseIdx j, 0 < y := fun y hy => hb y (List.mem_of_mem_eraseIdx hy)
  have h1 := scatteringWinProb_add_swap a (b.eraseIdx j) ha hb_erase
    (Or.inl (List.ne_nil_of_length_pos i.pos))
  have h2 := scatteringWinProb_add_swap (a.eraseIdx i) b ha_erase hb
    (Or.inr (List.ne_nil_of_length_pos j.pos))
  have hab : a[i] + b[j] ≠ 0 :=
    (add_pos (ha a[i] (List.getElem_mem i.isLt)) (hb b[j] (List.getElem_mem j.isLt))).ne'
  rw [scatteringWinProbAt_def, scatteringWinProbAt_def]
  have hp1 : scatteringWinProb (b.eraseIdx j) a = 1 - scatteringWinProb a (b.eraseIdx j) := by
    linarith
  have hp2 : scatteringWinProb b (a.eraseIdx i) = 1 - scatteringWinProb (a.eraseIdx i) b := by
    linarith
  rw [hp1, hp2, add_comm b[j] a[i]]; field_simp; ring

private lemma scatteringWinProbAt_zero_left (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y)
    (i : Fin a.length) (j : Fin b.length) (hi : i.1 = 0) :
    scatteringWinProbAt a b i j = scatteringWinProb a b := by
  induction hN : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | ind N ih =>
      match a, b with
      | [], _ => exact Fin.elim0 i
      | _, [] => exact Fin.elim0 j
      | x :: xs, y :: ys =>
          have hi0 : i = 0 := Fin.ext hi
          subst hi0
          refine Fin.cases (scatteringWinProbAt_zero_zero x xs y ys) (fun j' => ?_) j
          have hx : 0 < x := ha x List.mem_cons_self
          have hy : 0 < y := hb y List.mem_cons_self
          have hz : 0 < ys[(j' : ℕ)] :=
            hb ys[j'] (List.mem_cons_of_mem y (List.getElem_mem j'.isLt))
          have hxs : ∀ u ∈ xs, 0 < u := fun u hu => ha u (List.mem_cons_of_mem x hu)
          have hys : ∀ v ∈ ys, 0 < v := fun v hv => hb v (List.mem_cons_of_mem y hv)
          have ih_ys := ih ((x :: xs).length + ys.length) (by simp [← hN])
            (x :: xs) ys ha hys 0 j' rfl rfl
          simp only [scatteringWinProbAt_def, Fin.getElem_fin, Fin.val_zero,
            List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons] at ih_ys
          have hrel : (ys[(j' : ℕ)] - y) * scatteringWinProb xs (y :: ys) =
              ys[(j' : ℕ)] * scatteringWinProb xs ys -
                y * scatteringWinProb xs (y :: ys.eraseIdx j') := by
            cases xs with
            | nil => simp
            | cons w xs₂ =>
                have hw : 0 < w := hxs w List.mem_cons_self
                have ih_xs := ih ((w :: xs₂).length + (y :: ys).length) (by simp [← hN])
                  (w :: xs₂) (y :: ys) hxs hb 0 j'.succ rfl rfl
                simp only [scatteringWinProbAt_def, Fin.getElem_fin, Fin.val_zero,
                  List.getElem_cons_zero, List.eraseIdx_zero, Fin.val_succ,
                  List.getElem_cons_succ, List.eraseIdx_cons_succ, List.tail_cons] at ih_xs
                have hcons := scatteringWinProb_cons_cons w xs₂ y ys
                have hwy : w + y ≠ 0 := by linarith
                have hwz : w + ys[(j' : ℕ)] ≠ 0 := by linarith
                have hU1 : (w + y) * scatteringWinProb (w :: xs₂) (y :: ys) =
                    w * scatteringWinProb (w :: xs₂) ys +
                      y * scatteringWinProb xs₂ (y :: ys) := by rw [hcons]; field_simp
                have hU2 : (w + ys[(j' : ℕ)]) * scatteringWinProb (w :: xs₂) (y :: ys) =
                    w * scatteringWinProb (w :: xs₂) (y :: ys.eraseIdx j') +
                      ys[(j' : ℕ)] * scatteringWinProb xs₂ (y :: ys) := by
                  rw [← ih_xs]; field_simp
                exact mul_left_cancel₀ hw.ne' (by linear_combination ys[(j' : ℕ)] * hU1 - y * hU2)
          simp only [scatteringWinProbAt_def, Fin.getElem_fin, Fin.val_zero,
            List.getElem_cons_zero, List.eraseIdx_zero, Fin.val_succ,
            List.getElem_cons_succ, List.eraseIdx_cons_succ, List.tail_cons]
          rw [scatteringWinProb_cons_cons x xs y (ys.eraseIdx j'),
            scatteringWinProb_cons_cons x xs y ys, ← ih_ys]
          have hxy : x + y ≠ 0 := by linarith
          have hxz : x + ys[(j' : ℕ)] ≠ 0 := by linarith
          field_simp; linear_combination x * hrel

private lemma scatteringWinProbAt_zero_right (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y)
    (i : Fin a.length) (j : Fin b.length) (hj : j.1 = 0) :
    scatteringWinProbAt a b i j = scatteringWinProb a b := by
  have hswap1 := scatteringWinProbAt_add_swap a b ha hb i j
  have hswap2 := scatteringWinProb_add_swap a b ha hb (Or.inl (List.ne_nil_of_length_pos i.pos))
  have hleft := scatteringWinProbAt_zero_left b a hb ha j i hj
  linarith

/-- Colliding any pair `(A_i, B_j)` first yields the exact same win probability for `A`. -/
theorem scatteringWinProbAt_eq (a b : List ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y)
    (i : Fin a.length) (j : Fin b.length) :
    scatteringWinProbAt a b i j = scatteringWinProb a b := by
  induction hN : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | ind N ih =>
      match a, b with
      | [], _ => exact Fin.elim0 i
      | _, [] => exact Fin.elim0 j
      | x :: xs, y :: ys =>
          refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
          · exact scatteringWinProbAt_zero_left (x :: xs) (y :: ys) ha hb 0 j rfl
          · exact scatteringWinProbAt_zero_right (x :: xs) (y :: ys) ha hb i'.succ 0 rfl
          · have hxs : ∀ u ∈ xs, 0 < u := fun u hu => ha u (List.mem_cons_of_mem x hu)
            have hys : ∀ v ∈ ys, 0 < v := fun v hv => hb v (List.mem_cons_of_mem y hv)
            have ih1 := ih ((x :: xs).length + ys.length) (by simp [← hN])
              (x :: xs) ys ha hys i'.succ j' rfl
            have ih2 := ih (xs.length + (y :: ys).length) (by simp [← hN])
              xs (y :: ys) hxs hb i' j'.succ rfl
            simp only [scatteringWinProbAt_def, Fin.getElem_fin, Fin.val_succ,
              List.getElem_cons_succ, List.eraseIdx_cons_succ] at ih1 ih2 ⊢
            rw [scatteringWinProb_cons_cons x xs y (ys.eraseIdx j'),
              scatteringWinProb_cons_cons x (xs.eraseIdx i') y ys,
              scatteringWinProb_cons_cons x xs y ys, ← ih1, ← ih2]
            ring

private lemma scatteringWinProb_swap_left (x y : ℝ) (xs b : List ℝ)
    (ha : ∀ u ∈ x :: y :: xs, 0 < u) (hb : ∀ v ∈ b, 0 < v) :
    scatteringWinProb (x :: y :: xs) b = scatteringWinProb (y :: x :: xs) b := by
  match b with
  | [] => simp
  | z :: zs =>
      have ha' : ∀ u ∈ y :: x :: xs, 0 < u :=
        fun u hu => ha u (by simpa [or_assoc, or_left_comm] using hu)
      have ih := scatteringWinProb_swap_left x y xs zs ha
        (fun v hv => hb v (List.mem_cons_of_mem z hv))
      have hat := scatteringWinProbAt_eq (y :: x :: xs) (z :: zs) ha' hb 1 0
      simp only [scatteringWinProbAt_def, Fin.getElem_fin, Fin.val_one, Fin.val_zero,
        List.getElem_cons_succ, List.getElem_cons_zero, List.eraseIdx_cons_succ,
        List.eraseIdx_zero, List.tail_cons] at hat
      rw [scatteringWinProb_cons_cons x (y :: xs) z zs, ih, hat]

private lemma scatteringWinProb_cons_perm_left {a₁ a₂ : List ℝ} (x : ℝ)
    (ih : ∀ b, (∀ u ∈ a₁, 0 < u) → (∀ v ∈ b, 0 < v) →
      scatteringWinProb a₁ b = scatteringWinProb a₂ b)
    (b : List ℝ) (ha : ∀ u ∈ x :: a₁, 0 < u) (hb : ∀ v ∈ b, 0 < v) :
    scatteringWinProb (x :: a₁) b = scatteringWinProb (x :: a₂) b := by
  match b with
  | [] => simp
  | z :: zs =>
      have ha₁ : ∀ u ∈ a₁, 0 < u := fun u hu => ha u (List.mem_cons_of_mem x hu)
      have ih_b := scatteringWinProb_cons_perm_left x ih zs ha
        (fun v hv => hb v (List.mem_cons_of_mem z hv))
      rw [scatteringWinProb_cons_cons, scatteringWinProb_cons_cons, ih_b, ih (z :: zs) ha₁ hb]

private lemma scatteringWinProb_perm_left {a₁ a₂ : List ℝ} (hperm : a₁.Perm a₂) :
    ∀ (b : List ℝ), (∀ u ∈ a₁, 0 < u) → (∀ v ∈ b, 0 < v) →
      scatteringWinProb a₁ b = scatteringWinProb a₂ b := by
  induction hperm with
  | nil => intro b _ _; rfl
  | cons x _ ih => exact scatteringWinProb_cons_perm_left x ih
  | swap x y xs => intro b ha hb; exact scatteringWinProb_swap_left y x xs b ha hb
  | trans h₁ _ ih₁ ih₂ =>
      intro b ha hb
      exact (ih₁ b ha hb).trans (ih₂ b (fun u hu => ha u (h₁.symm.mem_iff.mp hu)) hb)

/-- Invariance of `scatteringWinProb` under arbitrary permutations of both particle lists. -/
theorem scatteringWinProb_perm {a₁ a₂ b₁ b₂ : List ℝ}
    (ha_perm : a₁.Perm a₂) (hb_perm : b₁.Perm b₂)
    (ha : ∀ x ∈ a₁, 0 < x) (hb : ∀ y ∈ b₁, 0 < y) :
    scatteringWinProb a₁ b₁ = scatteringWinProb a₂ b₂ := by
  have h1 := scatteringWinProb_perm_left ha_perm b₁ ha hb
  have ha₂ : ∀ x ∈ a₂, 0 < x := fun x hx => ha x (ha_perm.symm.mem_iff.mp hx)
  cases a₂ with
  | nil => simpa using h1
  | cons x xs =>
      have hb₂ : ∀ y ∈ b₂, 0 < y := fun y hy => hb y (hb_perm.symm.mem_iff.mp hy)
      have hs1 := scatteringWinProb_add_swap (x :: xs) b₁ ha₂ hb
        (Or.inl (List.cons_ne_nil x xs))
      have hs2 := scatteringWinProb_add_swap (x :: xs) b₂ ha₂ hb₂
        (Or.inl (List.cons_ne_nil x xs))
      have h2 := scatteringWinProb_perm_left hb_perm (x :: xs) hb ha₂
      linarith

/-! ### Section 1 & Section 7: 1D Kinematic Configuration and Initial-Position Invariance -/

/-- One-dimensional initial configuration of `m` right-moving type-`A` particles and `n`
left-moving type-`B` particles with all `B` particles initially strictly to the right of all `A`
particles and strictly positive speeds. -/
@[ext]
structure ParticleLineConfig (m n : ℕ) where
  /-- Initial 1D positions of the `m` type-`A` particles. -/
  posA : Fin m → ℝ
  /-- Initial 1D positions of the `n` type-`B` particles. -/
  posB : Fin n → ℝ
  /-- Constant speeds of the `m` type-`A` particles moving in the `+x` direction. -/
  speedA : Fin m → ℝ
  /-- Constant speeds of the `n` type-`B` particles moving in the `-x` direction. -/
  speedB : Fin n → ℝ
  separated : ∀ i j, posA i < posB j
  pos_speedA : ∀ i, 0 < speedA i
  pos_speedB : ∀ j, 0 < speedB j

/-- Intermediate 1D kinematic state at collision instants where particles have not yet crossed
(`posA i ≤ posB j`). -/
@[ext]
structure KinematicState (m n : ℕ) where
  /-- Current 1D positions of the `m` surviving type-`A` particles. -/
  posA : Fin m → ℝ
  /-- Current 1D positions of the `n` surviving type-`B` particles. -/
  posB : Fin n → ℝ
  /-- Constant speeds of the `m` surviving type-`A` particles. -/
  speedA : Fin m → ℝ
  /-- Constant speeds of the `n` surviving type-`B` particles. -/
  speedB : Fin n → ℝ
  noncrossing : ∀ i j, posA i ≤ posB j
  pos_speedA : ∀ i, 0 < speedA i
  pos_speedB : ∀ j, 0 < speedB j

/-- Embed a strictly separated initial configuration into `KinematicState`. -/
def ParticleLineConfig.toKinematicState {m n : ℕ} (cfg : ParticleLineConfig m n) :
    KinematicState m n :=
  ⟨cfg.posA, cfg.posB, cfg.speedA, cfg.speedB,
    by intro i j; exact (cfg.separated i j).le, cfg.pos_speedA, cfg.pos_speedB⟩

theorem ParticleLineConfig.toKinematicState_def {m n : ℕ} (cfg : ParticleLineConfig m n) :
    cfg.toKinematicState =
      ⟨cfg.posA, cfg.posB, cfg.speedA, cfg.speedB,
        by intro i j; exact (cfg.separated i j).le, cfg.pos_speedA, cfg.pos_speedB⟩ := rfl

@[simp]
theorem ParticleLineConfig.toKinematicState_speedA {m n : ℕ} (cfg : ParticleLineConfig m n) :
    cfg.toKinematicState.speedA = cfg.speedA := rfl

@[simp]
theorem ParticleLineConfig.toKinematicState_speedB {m n : ℕ} (cfg : ParticleLineConfig m n) :
    cfg.toKinematicState.speedB = cfg.speedB := rfl

/-- Pairwise collision time `(y_j - x_i) / (a_i + b_j)` between `A_i` and `B_j`. -/
def collisionTime {m n : ℕ} (cfg : ParticleLineConfig m n) (i : Fin m) (j : Fin n) : ℝ :=
  (cfg.posB j - cfg.posA i) / (cfg.speedA i + cfg.speedB j)

theorem collisionTime_def {m n : ℕ} (cfg : ParticleLineConfig m n) (i : Fin m) (j : Fin n) :
    collisionTime cfg i j = (cfg.posB j - cfg.posA i) / (cfg.speedA i + cfg.speedB j) := rfl

theorem collisionTime_pos {m n : ℕ} (cfg : ParticleLineConfig m n) (i : Fin m) (j : Fin n) :
    0 < collisionTime cfg i j := by
  rw [collisionTime_def]
  exact div_pos (sub_pos.mpr (cfg.separated i j))
    (add_pos (cfg.pos_speedA i) (cfg.pos_speedB j))

/-- Pairwise time-to-collision in a non-crossing kinematic state. -/
def KinematicState.collisionTime {m n : ℕ} (st : KinematicState m n)
    (i : Fin m) (j : Fin n) : ℝ :=
  (st.posB j - st.posA i) / (st.speedA i + st.speedB j)

/-- Earliest-colliding pair `(i*, j*)` in a nonempty kinematic state. -/
def KinematicState.earliestPair {m n : ℕ} (st : KinematicState (m + 1) (n + 1)) :
    Fin (m + 1) × Fin (n + 1) :=
  Classical.choose
    (Finset.univ.exists_min_image
      (fun p : Fin (m + 1) × Fin (n + 1) => st.collisionTime p.1 p.2) Finset.univ_nonempty)

theorem KinematicState.earliestPair_le {m n : ℕ} (st : KinematicState (m + 1) (n + 1))
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    st.collisionTime st.earliestPair.1 st.earliestPair.2 ≤ st.collisionTime i j :=
  (Classical.choose_spec
    (Finset.univ.exists_min_image
      (fun p : Fin (m + 1) × Fin (n + 1) => st.collisionTime p.1 p.2)
      Finset.univ_nonempty)).2 (i, j) (Finset.mem_univ _)

/-- Advance all particle positions by duration `t ≤ min_{(i,j)} collisionTime i j`. -/
def KinematicState.advance {m n : ℕ} (st : KinematicState m n) (t : ℝ)
    (ht : ∀ i j, t ≤ st.collisionTime i j) : KinematicState m n :=
  ⟨fun i => st.posA i + st.speedA i * t, fun j => st.posB j - st.speedB j * t,
    st.speedA, st.speedB,
    by
      intro i j
      have hpos : 0 < st.speedA i + st.speedB j := add_pos (st.pos_speedA i) (st.pos_speedB j)
      have hle := (le_div_iff₀ hpos).mp (ht i j)
      linarith,
    st.pos_speedA, st.pos_speedB⟩

@[simp]
theorem KinematicState.advance_speedA {m n : ℕ} (st : KinematicState m n) (t : ℝ)
    (ht : ∀ i j, t ≤ st.collisionTime i j) : (st.advance t ht).speedA = st.speedA := rfl

@[simp]
theorem KinematicState.advance_speedB {m n : ℕ} (st : KinematicState m n) (t : ℝ)
    (ht : ∀ i j, t ≤ st.collisionTime i j) : (st.advance t ht).speedB = st.speedB := rfl

/-- Remove the `i`-th type-`A` particle after annihilation. -/
def KinematicState.removeA {m n : ℕ} (st : KinematicState (m + 1) n) (i : Fin (m + 1)) :
    KinematicState m n :=
  ⟨st.posA ∘ i.succAbove, st.posB, st.speedA ∘ i.succAbove, st.speedB,
    by intro i' j; exact st.noncrossing (i.succAbove i') j,
    by intro i'; exact st.pos_speedA (i.succAbove i'), st.pos_speedB⟩

@[simp]
theorem KinematicState.removeA_speedA {m n : ℕ} (st : KinematicState (m + 1) n)
    (i : Fin (m + 1)) : (st.removeA i).speedA = st.speedA ∘ i.succAbove := rfl

@[simp]
theorem KinematicState.removeA_speedB {m n : ℕ} (st : KinematicState (m + 1) n)
    (i : Fin (m + 1)) : (st.removeA i).speedB = st.speedB := rfl

/-- Remove the `j`-th type-`B` particle after annihilation. -/
def KinematicState.removeB {m n : ℕ} (st : KinematicState m (n + 1)) (j : Fin (n + 1)) :
    KinematicState m n :=
  ⟨st.posA, st.posB ∘ j.succAbove, st.speedA, st.speedB ∘ j.succAbove,
    by intro i j'; exact st.noncrossing i (j.succAbove j'),
    st.pos_speedA, by intro j'; exact st.pos_speedB (j.succAbove j')⟩

@[simp]
theorem KinematicState.removeB_speedA {m n : ℕ} (st : KinematicState m (n + 1))
    (j : Fin (n + 1)) : (st.removeB j).speedA = st.speedA := rfl

@[simp]
theorem KinematicState.removeB_speedB {m n : ℕ} (st : KinematicState m (n + 1))
    (j : Fin (n + 1)) : (st.removeB j).speedB = st.speedB ∘ j.succAbove := rfl

/-- Probability that `A` wins starting from a 1D kinematic state by advancing to the earliest
collision time and colliding the earliest-meeting pair `(i*, j*)`. -/
def kinematicWinProbState : ∀ {m n : ℕ}, KinematicState m n → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 1
  | _ + 1, _ + 1, st =>
      let pStar := st.earliestPair
      let st' := st.advance (st.collisionTime pStar.1 pStar.2) st.earliestPair_le
      (st.speedA pStar.1 / (st.speedA pStar.1 + st.speedB pStar.2)) *
          kinematicWinProbState (st'.removeB pStar.2) +
        (st.speedB pStar.2 / (st.speedA pStar.1 + st.speedB pStar.2)) *
          kinematicWinProbState (st'.removeA pStar.1)
termination_by m n _ => m + n

@[simp]
theorem kinematicWinProbState_zero_left {n : ℕ} (st : KinematicState 0 n) :
    kinematicWinProbState st = 0 := by simp [kinematicWinProbState]

@[simp]
theorem kinematicWinProbState_succ_zero {m : ℕ} (st : KinematicState (m + 1) 0) :
    kinematicWinProbState st = 1 := by simp [kinematicWinProbState]

theorem kinematicWinProbState_succ_succ {m n : ℕ} (st : KinematicState (m + 1) (n + 1)) :
    kinematicWinProbState st =
      let pStar := st.earliestPair
      let st' := st.advance (st.collisionTime pStar.1 pStar.2) st.earliestPair_le
      (st.speedA pStar.1 / (st.speedA pStar.1 + st.speedB pStar.2)) *
          kinematicWinProbState (st'.removeB pStar.2) +
        (st.speedB pStar.2 / (st.speedA pStar.1 + st.speedB pStar.2)) *
          kinematicWinProbState (st'.removeA pStar.1) := by
  rw [kinematicWinProbState]

/-- Win probability for type-`A` particles in a 1D kinematic configuration `cfg`, evolved
chronologically through earliest pairwise collisions. -/
def kinematicWinProb {m n : ℕ} (cfg : ParticleLineConfig m n) : ℝ :=
  kinematicWinProbState cfg.toKinematicState

theorem kinematicWinProb_def {m n : ℕ} (cfg : ParticleLineConfig m n) :
    kinematicWinProb cfg = kinematicWinProbState cfg.toKinematicState := rfl

@[simp]
theorem kinematicWinProb_zero_left {n : ℕ} (cfg : ParticleLineConfig 0 n) :
    kinematicWinProb cfg = 0 := by rw [kinematicWinProb_def, kinematicWinProbState_zero_left]

@[simp]
theorem kinematicWinProb_succ_zero {m : ℕ} (cfg : ParticleLineConfig (m + 1) 0) :
    kinematicWinProb cfg = 1 := by rw [kinematicWinProb_def, kinematicWinProbState_succ_zero]

private lemma eraseIdx_ofFn {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (k : Fin (n + 1)) :
    (List.ofFn f).eraseIdx k = List.ofFn (f ∘ k.succAbove) := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
  · rw [List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; exact k.isLt),
      List.length_ofFn, List.length_ofFn, Nat.add_sub_cancel]
  · simp only [List.getElem_eraseIdx, List.getElem_ofFn, Function.comp_apply]
    have hi_n : i < n := by simpa using hi₂
    split_ifs with h
    · exact congrArg f
        (Fin.ext (congrArg Fin.val (Fin.succAbove_of_castSucc_lt k ⟨i, hi_n⟩ h)).symm)
    · exact congrArg f
        (Fin.ext (congrArg Fin.val
          (Fin.succAbove_of_le_castSucc k ⟨i, hi_n⟩ (Nat.le_of_not_lt h))).symm)

theorem kinematicWinProbState_eq_scatteringWinProb (m n : ℕ) (st : KinematicState m n) :
    kinematicWinProbState st =
      scatteringWinProb (List.ofFn st.speedA) (List.ofFn st.speedB) := by
  induction hN : m + n using Nat.strong_induction_on generalizing m n with
  | ind N ih =>
      match m, n, st with
      | 0, _, _ => simp
      | _ + 1, 0, st => simp [List.ofFn_succ]
      | m + 1, n + 1, st =>
          rw [kinematicWinProbState_succ_succ]
          dsimp only
          set pStar := st.earliestPair
          set st' := st.advance (st.collisionTime pStar.1 pStar.2) st.earliestPair_le
          have ihB := ih (m + 1 + n) (by omega) (m + 1) n (st'.removeB pStar.2) rfl
          have ihA := ih (m + (n + 1)) (by omega) m (n + 1) (st'.removeA pStar.1) rfl
          have hstA : st'.speedA = st.speedA := rfl; have hstB : st'.speedB = st.speedB := rfl
          simp only [KinematicState.removeB_speedA, KinematicState.removeB_speedB,
            KinematicState.removeA_speedA, KinematicState.removeA_speedB, hstA, hstB] at ihB ihA
          rw [ihB, ihA]
          let i : Fin (List.ofFn st.speedA).length := ⟨pStar.1, by simp [pStar.1.isLt]⟩
          let j : Fin (List.ofFn st.speedB).length := ⟨pStar.2, by simp [pStar.2.isLt]⟩
          have hat := scatteringWinProbAt_eq (List.ofFn st.speedA) (List.ofFn st.speedB)
            (List.forall_mem_ofFn_iff.mpr st.pos_speedA)
            (List.forall_mem_ofFn_iff.mpr st.pos_speedB) i j
          rw [scatteringWinProbAt_def] at hat
          simp only [Fin.getElem_fin, i, j, List.getElem_ofFn, eraseIdx_ofFn] at hat
          exact hat

/-- **Initial-position invariance**: for any 1D configuration `cfg`, the kinematic win probability
equals `scatteringWinProb (List.ofFn cfg.speedA) (List.ofFn cfg.speedB)`, independent of the
initial positions `posA` and `posB`. -/
theorem kinematicWinProb_eq_scatteringWinProb {m n : ℕ} (cfg : ParticleLineConfig m n) :
    kinematicWinProb cfg = scatteringWinProb (List.ofFn cfg.speedA) (List.ofFn cfg.speedB) :=
  kinematicWinProbState_eq_scatteringWinProb m n cfg.toKinematicState

/-- Any two 1D configurations with matching particle speeds have identical win probability,
regardless of initial positions. -/
theorem kinematicWinProb_pos_invariant {m n : ℕ} {cfg₁ cfg₂ : ParticleLineConfig m n}
    (hA : cfg₁.speedA = cfg₂.speedA) (hB : cfg₁.speedB = cfg₂.speedB) :
    kinematicWinProb cfg₁ = kinematicWinProb cfg₂ := by
  rw [kinematicWinProb_eq_scatteringWinProb, kinematicWinProb_eq_scatteringWinProb, hA, hB]

/-- Non-degenerate `2 × 2` benchmark configuration with speeds `(30, 20)` and `(15, 36)` and
distinct pairwise collision times. -/
def exampleConfig22 : ParticleLineConfig 2 2 :=
  ⟨![-2, -1], ![1, 3], ![30, 20], ![15, 36],
    by intro i j; fin_cases i <;> fin_cases j <;> norm_num,
    by intro i; fin_cases i <;> norm_num, by intro j; fin_cases j <;> norm_num⟩

/-- Alternative `2 × 2` configuration with the same speeds `(30, 20)` and `(15, 36)` and shifted
initial positions. -/
def exampleConfig22Alt : ParticleLineConfig 2 2 :=
  ⟨![-10, -3], ![2, 20], ![30, 20], ![15, 36],
    by intro i j; fin_cases i <;> fin_cases j <;> norm_num,
    by intro i; fin_cases i <;> norm_num, by intro j; fin_cases j <;> norm_num⟩

/-- Non-degenerate `2 × 2` kinematic state corresponding to `exampleConfig22`. -/
def exampleKinematicState22 : KinematicState 2 2 := exampleConfig22.toKinematicState

/-! ### Section 2: Elementary Cases, Recurrence, and Errata Counterexamples -/

/-- Exact `1`-vs-`1` win probability `a₁ / (a₁ + b₁)`. -/
theorem scatteringWinProb_one_one {a₁ b₁ : ℝ} :
    scatteringWinProb [a₁] [b₁] = a₁ / (a₁ + b₁) := by simp

/-- Exact `1`-vs-`n` win probability `a₁ ^ n / ∏ j, (a₁ + b_j)` (repaired from `a₁ ^ 2` in the
source paper). -/
theorem scatteringWinProb_one_left (a₁ : ℝ) (b : List ℝ)
    (ha : 0 < a₁) (hb : ∀ y ∈ b, 0 < y) :
    scatteringWinProb [a₁] b = a₁ ^ b.length / (b.map (fun y => a₁ + y)).prod := by
  induction b with
  | nil => simp
  | cons y ys ih =>
      have hy : 0 < y := hb y List.mem_cons_self
      rw [scatteringWinProb_cons_cons, scatteringWinProb_nil_left, mul_zero, add_zero,
        ih (fun z hz => hb z (List.mem_cons_of_mem y hz))]
      simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
      have hay : a₁ + y ≠ 0 := by linarith
      field_simp

/-- Exact `m`-vs-`1` win probability `1 - b₁ ^ m / ∏ i, (b₁ + a_i)`. -/
theorem scatteringWinProb_one_right (a : List ℝ) (b₁ : ℝ)
    (ha : ∀ x ∈ a, 0 < x) (hb : 0 < b₁) :
    scatteringWinProb a [b₁] = 1 - b₁ ^ a.length / (a.map (fun x => b₁ + x)).prod := by
  have hswap := scatteringWinProb_add_swap a [b₁] ha (by simpa using hb) (Or.inr (by simp))
  have hone := scatteringWinProb_one_left b₁ a hb ha
  linarith

/-- Erratum counterexample for the `1`-vs-`n` formula: for `a₁ = 2` and `b = [1, 1, 1]` (`n = 3`),
the true win probability is `8 / 27`, whereas the source paper's `a₁ ^ 2` numerator gives
`4 / 27`. -/
theorem erratum_one_left_sq_counterexample :
    scatteringWinProb [2] [1, 1, 1] = 8 / 27 ∧
      (2 : ℝ) ^ 2 / (([1, 1, 1] : List ℝ).map (fun y => 2 + y)).prod = 4 / 27 ∧
      (2 : ℝ) ^ 2 / (([1, 1, 1] : List ℝ).map (fun y => 2 + y)).prod ≠
        scatteringWinProb [2] [1, 1, 1] := by
  have h1 : scatteringWinProb [2] [1, 1, 1] = 8 / 27 := by
    rw [scatteringWinProb_one_left 2 [1, 1, 1] (by norm_num) (by simp)]; norm_num
  have h2 : (2 : ℝ) ^ 2 / (([1, 1, 1] : List ℝ).map (fun y => 2 + y)).prod = 4 / 27 := by
    norm_num
  refine ⟨h1, h2, ?_⟩; rw [h1, h2]; norm_num

/-- Exact `2`-vs-`2` win probability with all 8 positive numerator terms (repaired by restoring the
missing `a₁ * a₂ ^ 2 * b₂` term omitted in the source paper). -/
theorem scatteringWinProb_two_two {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    scatteringWinProb [a₁, a₂] [b₁, b₂] =
      (a₁ ^ 2 * a₂ ^ 2 + a₁ ^ 2 * a₂ * b₁ + a₁ ^ 2 * a₂ * b₂ + a₁ * a₂ ^ 2 * b₁ +
        a₁ * a₂ ^ 2 * b₂ + a₁ ^ 2 * b₁ * b₂ + a₁ * a₂ * b₁ * b₂ + a₂ ^ 2 * b₁ * b₂) /
        ((a₁ + b₁) * (a₁ + b₂) * (a₂ + b₁) * (a₂ + b₂)) := by
  have h11 : a₁ + b₁ ≠ 0 := (add_pos ha₁ hb₁).ne'; have h12 : a₁ + b₂ ≠ 0 := (add_pos ha₁ hb₂).ne'
  have h21 : a₂ + b₁ ≠ 0 := (add_pos ha₂ hb₁).ne'; have h22 : a₂ + b₂ ≠ 0 := (add_pos ha₂ hb₂).ne'
  simp only [scatteringWinProb_cons_cons, scatteringWinProb_nil_left, scatteringWinProb_cons_nil,
    mul_zero, mul_one, add_zero]
  field_simp; ring

/-- Verification of the numerical benchmark `(a₁, a₂) = (30, 20)` against `(b₁, b₂) = (15, 36)`,
yielding `270 / 539 > 1 / 2`. -/
theorem scatteringWinProb_example_30_20_15_36 :
    scatteringWinProb [30, 20] [15, 36] = 270 / 539 ∧
      (1 / 2 : ℝ) < scatteringWinProb [30, 20] [15, 36] := by
  have h : scatteringWinProb [30, 20] [15, 36] = 270 / 539 := by
    rw [scatteringWinProb_two_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  refine ⟨h, ?_⟩; rw [h]; norm_num

/-- Kinematic verification on `exampleConfig22` and `exampleConfig22Alt`: both yield `270 / 539`. -/
theorem kinematicWinProb_example22_eq :
    kinematicWinProb exampleConfig22 = 270 / 539 ∧
      kinematicWinProb exampleConfig22Alt = 270 / 539 := by
  have h1 : kinematicWinProb exampleConfig22 = 270 / 539 := by
    rw [kinematicWinProb_eq_scatteringWinProb]
    have hA : List.ofFn exampleConfig22.speedA = [30, 20] := by
      simp [exampleConfig22, List.ofFn_succ]
    have hB : List.ofFn exampleConfig22.speedB = [15, 36] := by
      simp [exampleConfig22, List.ofFn_succ]
    rw [hA, hB]; exact scatteringWinProb_example_30_20_15_36.1
  exact ⟨h1,
    (kinematicWinProb_pos_invariant (cfg₁ := exampleConfig22Alt) (cfg₂ := exampleConfig22)
      rfl rfl).trans h1⟩

/-- Erratum counterexample for the `2`-vs-`2` expanded formula: on `(30, 20)` vs `(15, 36)`, the
source paper's 7-term numerator (missing `a₁ * a₂ ^ 2 * b₂`) evaluates to `230 / 539` rather than
`270 / 539`. -/
theorem erratum_two_two_seven_terms_counterexample :
    let a₁ : ℝ := 30; let a₂ : ℝ := 20; let b₁ : ℝ := 15; let b₂ : ℝ := 36
    let sevenTermNum : ℝ :=
      a₁ ^ 2 * a₂ ^ 2 + a₁ ^ 2 * a₂ * b₂ + a₁ * a₂ ^ 2 * b₁ + a₁ * a₂ * b₁ * b₂ +
        a₂ ^ 2 * b₁ * b₂ + a₁ ^ 2 * a₂ * b₁ + a₁ ^ 2 * b₁ * b₂
    let denom : ℝ := (a₁ + b₁) * (a₁ + b₂) * (a₂ + b₁) * (a₂ + b₂)
    sevenTermNum / denom = 230 / 539 ∧
      sevenTermNum / denom ≠ scatteringWinProb [a₁, a₂] [b₁, b₂] := by
  intro a₁ a₂ b₁ b₂ sevenTermNum denom
  have h7 : sevenTermNum / denom = 230 / 539 := by
    dsimp [sevenTermNum, denom, a₁, a₂, b₁, b₂]; norm_num
  refine ⟨h7, ?_⟩; rw [h7, scatteringWinProb_example_30_20_15_36.1]; norm_num

/-- Repaired general recurrence relation for `A` winning (fixing both the `a_m` prefactor typo and
the swapped `(m - 1 vs n)` / `(m vs n - 1)` recursive terms in the source paper). -/
theorem scatteringWinProb_rec_repaired (a₁ : ℝ) (a : List ℝ) (b₁ : ℝ) (b : List ℝ) :
    scatteringWinProb (a₁ :: a) (b₁ :: b) =
      (a₁ / (a₁ + b₁)) * scatteringWinProb (a₁ :: a) b +
        (b₁ / (a₁ + b₁)) * scatteringWinProb a (b₁ :: b) :=
  scatteringWinProb_cons_cons a₁ a b₁ b

/-- Erratum counterexample for the `m`-vs-`n` recurrence relation on `a = [2, 1]`, `b = [1, 3]`
(`m = n = 2`, `a₁ = 2 ≠ 1 = a₂`): the true win probability is `49 / 120`, whereas the printed RHS
`(a₂ / (a₂ + b₁)) * P([1], [1, 3]) + (b₁ / (a₂ + b₁)) * P([2, 1], [3])` equals `27 / 80`, keeping
`a₂` with unswapped continuations also equals `27 / 80`, and fixing `a₂ → a₁` while keeping swapped
continuations equals `4 / 15`. -/
theorem erratum_rec_swapped_counterexample :
    scatteringWinProb [2, 1] [1, 3] = 49 / 120 ∧
      (1 / (1 + 1 : ℝ)) * scatteringWinProb [1] [1, 3] +
          (1 / (1 + 1 : ℝ)) * scatteringWinProb [2, 1] [3] = 27 / 80 ∧
      (1 / (1 + 1 : ℝ)) * scatteringWinProb [1] [1, 3] +
          (1 / (1 + 1 : ℝ)) * scatteringWinProb [2, 1] [3] ≠
        scatteringWinProb [2, 1] [1, 3] ∧
      (1 / (1 + 1 : ℝ)) * scatteringWinProb [2, 1] [3] +
          (1 / (1 + 1 : ℝ)) * scatteringWinProb [1] [1, 3] = 27 / 80 ∧
      (2 / (2 + 1 : ℝ)) * scatteringWinProb [1] [1, 3] +
          (1 / (2 + 1 : ℝ)) * scatteringWinProb [2, 1] [3] = 4 / 15 ∧
      (2 / (2 + 1 : ℝ)) * scatteringWinProb [1] [1, 3] +
          (1 / (2 + 1 : ℝ)) * scatteringWinProb [2, 1] [3] ≠
        scatteringWinProb [2, 1] [1, 3] := by
  have htrue : scatteringWinProb [2, 1] [1, 3] = 49 / 120 := by
    rw [scatteringWinProb_two_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hsub1 : scatteringWinProb [1] [1, 3] = 1 / 8 := by
    rw [scatteringWinProb_one_left 1 [1, 3] (by norm_num) (by simp)]; norm_num
  have hsub2 : scatteringWinProb [2, 1] [3] = 11 / 20 := by
    rw [scatteringWinProb_one_right [2, 1] 3 (by simp) (by norm_num)]; norm_num
  rw [htrue, hsub1, hsub2]
  norm_num

end

end Papers.arxiv_2211_09709
