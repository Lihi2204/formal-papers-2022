module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.Asymptotics
public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.FrequentBuckets
public import Papers.arxiv_2204_07676.FrequentMeans
public import Papers.arxiv_2204_07676.FrequentPartition
public import Papers.arxiv_2204_07676.FrequentTransitions
public import Papers.arxiv_2204_07676.MomentLimits
public import Papers.arxiv_2204_07676.TridentCherry

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Frequent Patterns `(c-i)` and `(c-ii)`: Shifted-Mean Trivariate Recurrence

Formalizes the shifted-mean trivariate central moments `centralC1Moment` and `centralC2Moment`,
the lower lexicographic index box `lowerLexBox`, the toll sequence coefficients `tollC1` and
`tollC2`, and the exact one-step mixed-moment recurrences (`Lemma 9`, ) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07676.meanY`, `Papers.arxiv_2204_07676.meanX`,
  `Papers.arxiv_2204_07676.centralCMoment`,
  `Papers.arxiv_2204_07676.centralC1Moment`, `Papers.arxiv_2204_07676.centralC2Moment`,
  `Papers.arxiv_2204_07676.lowerLexBox`,
  `Papers.arxiv_2204_07676.tollCoeffGen`, `Papers.arxiv_2204_07676.tollC`,
  `Papers.arxiv_2204_07676.tollC1`, `Papers.arxiv_2204_07676.tollC2`.
* `Papers.arxiv_2204_07676.centralCMoment_succ`,
  `Papers.arxiv_2204_07676.centralC1Moment_succ`,
  `Papers.arxiv_2204_07676.centralC2Moment_succ`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 3
(`Lemma 9`, , , ).

## Formalization Notes

None in Lemma 9's recurrence (–).
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory FreqPart
open scoped BigOperators

private lemma integral_forwardMeasure_finset_sum {ι : Type*} (n : NatGe2) (s : Finset ι)
    (f : ι → ForwardHistory n.1 → ℝ) :
    ∫ h, (∑ i ∈ s, f i h) ∂(forwardMeasure n) = ∑ i ∈ s, ∫ h, f i h ∂(forwardMeasure n) := by
  simp only [integral_forwardMeasure_eq_sum]; rw [Finset.sum_comm, Finset.sum_div]

/-- Mean `E[Y_n]` of overlapping `(c-i)`/`(c-ii)` occurrences (`0` for `n < 2`). -/
noncomputable def meanY (mode : CMode) (n : ℕ) : ℝ :=
  match mode with | .c1 => meanOverlapC1 n | .c2 => meanOverlapC2 n

@[simp] theorem meanY_c1 (n : ℕ) : meanY .c1 n = meanOverlapC1 n := by rfl
@[simp] theorem meanY_c2 (n : ℕ) : meanY .c2 n = meanOverlapC2 n := by rfl

/-- Mean `E[X_n]` of total `(c-i)`/`(c-ii)` occurrences (`0` for `n < 2`). -/
noncomputable def meanX (mode : CMode) (n : ℕ) : ℝ :=
  match mode with | .c1 => meanC1 n | .c2 => meanC2 n

@[simp] theorem meanX_c1 (n : ℕ) : meanX .c1 n = meanC1 n := by rfl
@[simp] theorem meanX_c2 (n : ℕ) : meanX .c2 n = meanC2 n := by rfl

/-- Unified shifted-mean trivariate central moment for pattern mode `mode` (`0` for `n < 2`). -/
noncomputable def centralCMoment (mode : CMode) (n r s t : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    ∫ h, ((countOverlapC mode h : ℝ) - meanY mode n) ^ r *
      ((countC mode h : ℝ) - meanX mode n) ^ s *
      ((tridentCount h : ℝ) - tridentMean n) ^ t ∂(forwardMeasure ⟨n, hn⟩)
  else 0

theorem centralCMoment_def (mode : CMode) (n r s t : ℕ) :
    centralCMoment mode n r s t =
      if hn : 2 ≤ n then
        ∫ h, ((countOverlapC mode h : ℝ) - meanY mode n) ^ r *
          ((countC mode h : ℝ) - meanX mode n) ^ s *
          ((tridentCount h : ℝ) - tridentMean n) ^ t ∂(forwardMeasure ⟨n, hn⟩)
      else 0 := by rfl

theorem centralCMoment_of_two_le (mode : CMode) {n : ℕ} (hn : 2 ≤ n) (r s t : ℕ) :
    centralCMoment mode n r s t =
      ∫ h, ((countOverlapC mode h : ℝ) - meanY mode n) ^ r *
        ((countC mode h : ℝ) - meanX mode n) ^ s *
        ((tridentCount h : ℝ) - tridentMean n) ^ t ∂(forwardMeasure ⟨n, hn⟩) := by
  simp only [centralCMoment_def, hn, ↓reduceDIte]

/-- Shifted-mean trivariate central moment
`E[(Y_n - τ_n)^r (X_n - ρ_n)^s (T_n - μ_n)^t]` for `(c-i)` (`0` for `n < 2`). -/
noncomputable def centralC1Moment (n r s t : ℕ) : ℝ := centralCMoment .c1 n r s t

/-- Shifted-mean trivariate central moment for `(c-ii)` (`0` for `n < 2`). -/
noncomputable def centralC2Moment (n r s t : ℕ) : ℝ := centralCMoment .c2 n r s t

theorem centralC1Moment_def (n r s t : ℕ) : centralC1Moment n r s t =
    if hn : 2 ≤ n then
      ∫ h, ((countOverlapC1 h : ℝ) - meanOverlapC1 n) ^ r *
        ((countC1 h : ℝ) - meanC1 n) ^ s *
        ((tridentCount h : ℝ) - tridentMean n) ^ t ∂(forwardMeasure ⟨n, hn⟩)
    else 0 := by
  simp only [centralC1Moment, centralCMoment_def, meanY_c1, meanX_c1, countOverlapC_c1, countC_c1]

theorem centralC2Moment_def (n r s t : ℕ) : centralC2Moment n r s t =
    if hn : 2 ≤ n then
      ∫ h, ((countOverlapC2 h : ℝ) - meanOverlapC2 n) ^ r *
        ((countC2 h : ℝ) - meanC2 n) ^ s *
        ((tridentCount h : ℝ) - tridentMean n) ^ t ∂(forwardMeasure ⟨n, hn⟩)
    else 0 := by
  simp only [centralC2Moment, centralCMoment_def, meanY_c2, meanX_c2, countOverlapC_c2, countC_c2]

@[simp] theorem centralC1Moment_zero_zero {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    centralC1Moment n 0 0 t = tridentCentralMoment n t := by
  simp [centralC1Moment_def, hn]

@[simp] theorem centralC2Moment_zero_zero {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    centralC2Moment n 0 0 t = tridentCentralMoment n t := by
  simp [centralC2Moment_def, hn]

/-- Finite box of index triples `(r', s', t')` strictly below `(s, r, t)` in `(s', r', t')`
lexicographic order (`Lemma 9`, ). -/
def lowerLexBox (r s t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (r + 3) ×ˢ Finset.range (s + 3) ×ˢ Finset.range (t + 3)).filter
    fun q ↦ Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q.2.1, q.1, q.2.2) (s, r, t)

theorem lowerLexBox_def (r s t : ℕ) :
    lowerLexBox r s t =
      (Finset.range (r + 3) ×ˢ Finset.range (s + 3) ×ˢ Finset.range (t + 3)).filter
        fun q ↦ Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q.2.1, q.1, q.2.2) (s, r, t) := by
  rfl

/-- General shifted toll coefficient `Λ_{r', s', t'}` parameterized by shifts `(dy, dx, dt)`. -/
noncomputable def tollCoeffGen (q : ℤ) (y0 x0 t0 dy dx dt n0 : ℝ)
    (r s t r' s' t' : ℕ) : ℝ :=
  ∑ m : Fin 10,
    let a := (monPow m).1; let b := (monPow m).2.1; let c := (monPow m).2.2
    if a ≤ r' ∧ b ≤ s' ∧ c ≤ t' ∧ r' - a ≤ r ∧ s' - b ≤ s ∧ t' - c ≤ t then
      let j1 := r' - a; let j2 := s' - b; let j3 := t' - c
      (r.choose j1 : ℝ) * (s.choose j2 : ℝ) * (t.choose j3 : ℝ) *
        (keys28ABC.map fun k ↦
          quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
            (dy + ((deltaYXT k).1 : ℝ)) ^ (r - j1) *
            (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - j2) *
            (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - j3)).sum / n0 ^ 2
    else 0

theorem tollCoeffGen_def (q : ℤ) (y0 x0 t0 dy dx dt n0 : ℝ) (r s t r' s' t' : ℕ) :
    tollCoeffGen q y0 x0 t0 dy dx dt n0 r s t r' s' t' =
      ∑ m : Fin 10,
        let a := (monPow m).1; let b := (monPow m).2.1; let c := (monPow m).2.2
        if a ≤ r' ∧ b ≤ s' ∧ c ≤ t' ∧ r' - a ≤ r ∧ s' - b ≤ s ∧ t' - c ≤ t then
          let j1 := r' - a; let j2 := s' - b; let j3 := t' - c
          (r.choose j1 : ℝ) * (s.choose j2 : ℝ) * (t.choose j3 : ℝ) *
            (keys28ABC.map fun k ↦
              quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
                (dy + ((deltaYXT k).1 : ℝ)) ^ (r - j1) *
                (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - j2) *
                (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - j3)).sum / n0 ^ 2
        else 0 := by rfl

/-- Toll coefficient `Λ_{r', s', t'}(n)` in the unified central-moment recurrence for `mode`. -/
noncomputable def tollC (mode : CMode) (r s t r' s' t' n : ℕ) : ℝ :=
  tollCoeffGen (qualCount mode) (meanY mode n) (meanX mode n) (tridentMean n)
    (meanY mode n - meanY mode (n + 1)) (meanX mode n - meanX mode (n + 1))
    (tridentMean n - tridentMean (n + 1)) n r s t r' s' t'

theorem tollC_def (mode : CMode) (r s t r' s' t' n : ℕ) :
    tollC mode r s t r' s' t' n =
      tollCoeffGen (qualCount mode) (meanY mode n) (meanX mode n) (tridentMean n)
        (meanY mode n - meanY mode (n + 1)) (meanX mode n - meanX mode (n + 1))
        (tridentMean n - tridentMean (n + 1)) n r s t r' s' t' := by rfl

/-- Toll coefficient `Λ_{r', s', t'}(n)` in the `(c-i)` central-moment recurrence
(`Lemma 9`, ). -/
noncomputable def tollC1 (r s t r' s' t' n : ℕ) : ℝ := tollC .c1 r s t r' s' t' n

/-- Toll coefficient in the `(c-ii)` central-moment recurrence. -/
noncomputable def tollC2 (r s t r' s' t' n : ℕ) : ℝ := tollC .c2 r s t r' s' t' n

theorem tollC1_def (r s t r' s' t' n : ℕ) :
    tollC1 r s t r' s' t' n = tollC .c1 r s t r' s' t' n := by rfl

theorem tollC2_def (r s t r' s' t' n : ℕ) :
    tollC2 r s t r' s' t' n = tollC .c2 r s t r' s' t' n := by rfl

theorem qualCount_mem (mode : CMode) : (qualCount mode : ℤ) ∈ ([2, 1] : List ℤ) := by
  cases mode <;> simp [qualCount_def]

private lemma sum_range_shift_ite (r a : ℕ) (ha : a ≤ 2) (f : ℕ → ℝ) :
    (∑ r' ∈ Finset.range (r + 3), if a ≤ r' ∧ r' - a ≤ r then f (r' - a) else 0) =
      ∑ j ∈ Finset.range (r + 1), f j := by
  rw [show r + 3 = a + (r + 3 - a) by omega, Finset.sum_range_add]
  have h1 : (∑ i ∈ Finset.range a, if a ≤ i ∧ i - a ≤ r then f (i - a) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [show ¬(a ≤ i) by omega]
  have h2 : (∑ i ∈ Finset.range (r + 3 - a),
        if a ≤ a + i ∧ (a + i) - a ≤ r then f ((a + i) - a) else 0) =
      ∑ j ∈ Finset.range (r + 1), f j := by
    rw [show r + 3 - a = (r + 1) + (2 - a) by omega, Finset.sum_range_add]
    have ha' : (∑ i ∈ Finset.range (r + 1),
          if a ≤ a + i ∧ (a + i) - a ≤ r then f ((a + i) - a) else 0) =
        ∑ j ∈ Finset.range (r + 1), f j := Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [Nat.add_sub_cancel_left]
      split_ifs with h <;> [rfl; exact absurd ⟨Nat.le_add_right a j, by omega⟩ h]
    have hb' : (∑ i ∈ Finset.range (2 - a),
          if a ≤ a + (r + 1 + i) ∧ (a + (r + 1 + i)) - a ≤ r then
            f ((a + (r + 1 + i)) - a) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [Nat.add_sub_cancel_left, show ¬(r + 1 + i ≤ r) by omega, and_false, ↓reduceIte]
    rw [ha', hb', add_zero]
  rw [h1, zero_add, h2]

private lemma sum_fin_keys_swap {α : Type*} (l : List α) (F : α → Fin 10 → ℝ) :
    (∑ m : Fin 10, (l.map fun k ↦ F k m).sum) = (l.map fun k ↦ ∑ m : Fin 10, F k m).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ← ih, Finset.sum_add_distrib]

private lemma sum_step_shifted_expand (mode : CMode) {n : ℕ} (h : ForwardHistory n)
    (r s t : ℕ) :
    (∑ p : Fin n × Fin n,
        ((countOverlapC mode (h.step p) : ℝ) - meanY mode (n + 1)) ^ r *
        ((countC mode (h.step p) : ℝ) - meanX mode (n + 1)) ^ s *
        ((tridentCount (h.step p) : ℝ) - tridentMean (n + 1)) ^ t) / (n : ℝ) ^ 2 =
      ∑ q ∈ Finset.range (r + 3) ×ˢ Finset.range (s + 3) ×ˢ Finset.range (t + 3),
        tollC mode r s t q.1 q.2.1 q.2.2 n *
          ((countOverlapC mode h : ℝ) - meanY mode n) ^ q.1 *
          ((countC mode h : ℝ) - meanX mode n) ^ q.2.1 *
          ((tridentCount h : ℝ) - tridentMean n) ^ q.2.2 := by
  let y0 := meanY mode n; let x0 := meanX mode n; let t0 := tridentMean n
  let dy := y0 - meanY mode (n + 1); let dx := x0 - meanX mode (n + 1)
  let dt := t0 - tridentMean (n + 1)
  let Yb := (countOverlapC mode h : ℝ) - y0
  let Xb := (countC mode h : ℝ) - x0
  let Tb := (tridentCount h : ℝ) - t0
  have h1 := sum_step_yxt_cCounts mode h fun d ↦
    (Yb + (dy + (d.1 : ℝ))) ^ r * (Xb + (dx + (d.2.1 : ℝ))) ^ s * (Tb + (dt + (d.2.2 : ℝ))) ^ t
  have hrew : (∑ p : Fin n × Fin n,
        ((countOverlapC mode (h.step p) : ℝ) - meanY mode (n + 1)) ^ r *
        ((countC mode (h.step p) : ℝ) - meanX mode (n + 1)) ^ s *
        ((tridentCount (h.step p) : ℝ) - tridentMean (n + 1)) ^ t) =
      (keys28ABC.map fun k ↦
        (evalQuad3 (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n)
            Yb Xb Tb) *
          (Yb + (dy + ((deltaYXT k).1 : ℝ))) ^ r *
          (Xb + (dx + ((deltaYXT k).2.1 : ℝ))) ^ s *
          (Tb + (dt + ((deltaYXT k).2.2 : ℝ))) ^ t).sum := by
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) (Eq.trans h1 ?_)
    · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · congr 1; dsimp only [Yb, dy, y0]; push_cast; ring
      · congr 1; dsimp only [Xb, dx, x0]; push_cast; ring
      · congr 1; dsimp only [Tb, dt, t0]; push_cast; ring
    · congr 1; apply List.map_congr_left; intro k hk
      rw [← stepPoly_eq_stepPolySpec mode hk, eval_stepPoly_eq_substYXT, cast_evalPoly4,
        evalQuad3_shiftPoly4R]
      push_cast
      dsimp only [Yb, Xb, Tb, y0, x0, t0]
      rw [show (countOverlapC mode h : ℝ) - meanY mode n + meanY mode n =
          (countOverlapC mode h : ℝ) by ring,
        show (countC mode h : ℝ) - meanX mode n + meanX mode n = (countC mode h : ℝ) by ring,
        show (tridentCount h : ℝ) - tridentMean n + tridentMean n = (tridentCount h : ℝ) by ring]
      ring
  rw [hrew]
  have hrhs : (∑ q ∈ Finset.range (r + 3) ×ˢ Finset.range (s + 3) ×ˢ Finset.range (t + 3),
        tollC mode r s t q.1 q.2.1 q.2.2 n * Yb ^ q.1 * Xb ^ q.2.1 * Tb ^ q.2.2) =
      ∑ m : Fin 10,
        (keys28ABC.map fun k ↦
          quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n) *
            Yb ^ (monPow m).1 * Xb ^ (monPow m).2.1 * Tb ^ (monPow m).2.2 *
            (Yb + (dy + ((deltaYXT k).1 : ℝ))) ^ r *
            (Xb + (dx + ((deltaYXT k).2.1 : ℝ))) ^ s *
            (Tb + (dt + ((deltaYXT k).2.2 : ℝ))) ^ t).sum / (n : ℝ) ^ 2 := by
    simp only [tollC, tollCoeffGen, y0, x0, t0, dy, dx, dt]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_le := monPow_le_two m
    have hsplit_box : (∑ q ∈ Finset.range (r + 3) ×ˢ Finset.range (s + 3) ×ˢ Finset.range (t + 3),
          (if (monPow m).1 ≤ q.1 ∧ (monPow m).2.1 ≤ q.2.1 ∧ (monPow m).2.2 ≤ q.2.2 ∧
              q.1 - (monPow m).1 ≤ r ∧ q.2.1 - (monPow m).2.1 ≤ s ∧
              q.2.2 - (monPow m).2.2 ≤ t then
            (r.choose (q.1 - (monPow m).1) : ℝ) * (s.choose (q.2.1 - (monPow m).2.1) : ℝ) *
              (t.choose (q.2.2 - (monPow m).2.2) : ℝ) *
              (keys28ABC.map fun k ↦
                quadField m
                  (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n) *
                  (dy + ((deltaYXT k).1 : ℝ)) ^ (r - (q.1 - (monPow m).1)) *
                  (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - (q.2.1 - (monPow m).2.1)) *
                  (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (q.2.2 - (monPow m).2.2))).sum /
                (n : ℝ) ^ 2
          else 0) * Yb ^ q.1 * Xb ^ q.2.1 * Tb ^ q.2.2) =
        ∑ j1 ∈ Finset.range (r + 1), ∑ j2 ∈ Finset.range (s + 1), ∑ j3 ∈ Finset.range (t + 1),
          (r.choose j1 : ℝ) * (s.choose j2 : ℝ) * (t.choose j3 : ℝ) *
            (keys28ABC.map fun k ↦
              quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n) *
                (dy + ((deltaYXT k).1 : ℝ)) ^ (r - j1) *
                (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - j2) *
                (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - j3)).sum / (n : ℝ) ^ 2 *
              Yb ^ (j1 + (monPow m).1) * Xb ^ (j2 + (monPow m).2.1) *
              Tb ^ (j3 + (monPow m).2.2) := by
      simp_rw [Finset.sum_product, ite_mul, zero_mul]
      rw [← sum_range_shift_ite r (monPow m).1 hm_le.1]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have hb2 : ∀ g : ℕ → ℕ → ℝ,
          (∑ s' ∈ Finset.range (s + 3), ∑ t' ∈ Finset.range (t + 3),
            if (monPow m).1 ≤ r' ∧ (monPow m).2.1 ≤ s' ∧ (monPow m).2.2 ≤ t' ∧
                r' - (monPow m).1 ≤ r ∧ s' - (monPow m).2.1 ≤ s ∧ t' - (monPow m).2.2 ≤ t then
              g s' t' else 0) =
          if (monPow m).1 ≤ r' ∧ r' - (monPow m).1 ≤ r then
            ∑ s' ∈ Finset.range (s + 3),
              if (monPow m).2.1 ≤ s' ∧ s' - (monPow m).2.1 ≤ s then
                ∑ t' ∈ Finset.range (t + 3),
                  if (monPow m).2.2 ≤ t' ∧ t' - (monPow m).2.2 ≤ t then g s' t' else 0
              else 0
          else 0 := fun g ↦ by
        by_cases hr' : (monPow m).1 ≤ r' ∧ r' - (monPow m).1 ≤ r
        · simp only [hr', true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          by_cases hs' : (monPow m).2.1 ≤ s' ∧ s' - (monPow m).2.1 ≤ s
          · simp only [hs', true_and, ↓reduceIte]
          · split_ifs; exact Finset.sum_eq_zero fun x _ ↦ by
              split_ifs with h <;> [exact absurd ⟨h.1, h.2.2.1⟩ hs'; rfl]
        · split_ifs; exact Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun t' _ ↦ by
            split_ifs with h <;> [exact absurd ⟨h.1, h.2.2.2.1⟩ hr'; rfl]
      rw [hb2]; clear hb2
      split_ifs with hr'
      · rw [← sum_range_shift_ite s (monPow m).2.1 hm_le.2.1]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        split_ifs with hs'
        · rw [← sum_range_shift_ite t (monPow m).2.2 hm_le.2.2]
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          split_ifs with ht'
          · rw [Nat.sub_add_cancel hr'.1, Nat.sub_add_cancel hs'.1, Nat.sub_add_cancel ht'.1]
          · rfl
        · rfl
      · rfl
    rw [hsplit_box]
    have hexp (k : ℤ × ℤ × ℤ) :
        (Yb + (dy + ((deltaYXT k).1 : ℝ))) ^ r * (Xb + (dx + ((deltaYXT k).2.1 : ℝ))) ^ s *
            (Tb + (dt + ((deltaYXT k).2.2 : ℝ))) ^ t =
          ∑ j1 ∈ Finset.range (r + 1), ∑ j2 ∈ Finset.range (s + 1), ∑ j3 ∈ Finset.range (t + 1),
            (r.choose j1 : ℝ) * (s.choose j2 : ℝ) * (t.choose j3 : ℝ) *
              (dy + ((deltaYXT k).1 : ℝ)) ^ (r - j1) *
              (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - j2) *
              (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - j3) * Yb ^ j1 * Xb ^ j2 * Tb ^ j3 := by
      rw [add_pow, add_pow, add_pow]
      have h12 : (∑ x ∈ Finset.range (r + 1), Yb ^ x * (dy + ((deltaYXT k).1 : ℝ)) ^ (r - x) *
            (r.choose x : ℝ)) *
          (∑ x ∈ Finset.range (s + 1), Xb ^ x * (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - x) *
            (s.choose x : ℝ)) =
          ∑ j1 ∈ Finset.range (r + 1), ∑ j2 ∈ Finset.range (s + 1),
            (Yb ^ j1 * (dy + ((deltaYXT k).1 : ℝ)) ^ (r - j1) * (r.choose j1 : ℝ)) *
            (Xb ^ j2 * (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - j2) * (s.choose j2 : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      rw [h12, Finset.sum_mul]; refine Finset.sum_congr rfl fun j1 _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j2 _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j3 _ ↦ by ring
    have hswap (S : Finset (ℕ × ℕ × ℕ)) (F : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ → ℝ) :
        (keys28ABC.map fun k ↦ ∑ u ∈ S, F k u).sum =
          ∑ u ∈ S, (keys28ABC.map fun k ↦ F k u).sum := by
      induction keys28ABC with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    have hbox3 : (∑ j1 ∈ Finset.range (r + 1), ∑ j2 ∈ Finset.range (s + 1),
          ∑ j3 ∈ Finset.range (t + 1),
          (r.choose j1 : ℝ) * (s.choose j2 : ℝ) * (t.choose j3 : ℝ) *
            (keys28ABC.map fun k ↦
              quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n) *
                (dy + ((deltaYXT k).1 : ℝ)) ^ (r - j1) *
                (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - j2) *
                (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - j3)).sum / (n : ℝ) ^ 2 *
              Yb ^ (j1 + (monPow m).1) * Xb ^ (j2 + (monPow m).2.1) *
              Tb ^ (j3 + (monPow m).2.2)) =
        (∑ u ∈ Finset.range (r + 1) ×ˢ Finset.range (s + 1) ×ˢ Finset.range (t + 1),
          (keys28ABC.map fun k ↦
            quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n) *
              Yb ^ (monPow m).1 * Xb ^ (monPow m).2.1 * Tb ^ (monPow m).2.2 *
              ((r.choose u.1 : ℝ) * (s.choose u.2.1 : ℝ) * (t.choose u.2.2 : ℝ) *
                (dy + ((deltaYXT k).1 : ℝ)) ^ (r - u.1) *
                (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - u.2.1) *
                (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - u.2.2) *
                Yb ^ u.1 * Xb ^ u.2.1 * Tb ^ u.2.2)).sum) / (n : ℝ) ^ 2 := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_product]
      congr 1
      refine Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦
        Finset.sum_congr rfl fun j3 _ ↦ ?_
      rw [show Yb ^ (j1 + (monPow m).1) = Yb ^ j1 * Yb ^ (monPow m).1 by rw [pow_add],
        show Xb ^ (j2 + (monPow m).2.1) = Xb ^ j2 * Xb ^ (monPow m).2.1 by rw [pow_add],
        show Tb ^ (j3 + (monPow m).2.2) = Tb ^ j3 * Tb ^ (monPow m).2.2 by rw [pow_add]]
      clear h1 hrew hsplit_box hexp hswap; induction keys28ABC with
      | nil => simp
      | cons k ks ihk => simp only [List.map_cons, List.sum_cons]; linarith
    rw [hbox3, ← hswap]; congr 1; congr 1; apply List.map_congr_left; intro k _
    rw [← Finset.mul_sum]; simp_rw [Finset.sum_product]; rw [← hexp k]; ring
  rw [hrhs, ← Finset.sum_div, sum_fin_keys_swap]
  congr 1; congr 1; apply List.map_congr_left; intro k _
  rw [evalQuad3_eq_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

private lemma fin10_cases (m : Fin 10) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by
  fin_cases m <;> simp

private lemma tollCoeffGen_eq_zero_of_s_lt (mode : CMode) (y0 x0 t0 dy dx dt n0 : ℝ)
    {r s t r' s' t' : ℕ} (hs : s < s') :
    tollCoeffGen (qualCount mode) y0 x0 t0 dy dx dt n0 r s t r' s' t' = 0 := by
  rw [tollCoeffGen_def]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  dsimp only; split_ifs with hf
  · have hm_in : m = 2 ∨ m = 5 ∨ m = 7 ∨ m = 8 := by
      rcases fin10_cases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (simp only [monPow_apply] at hf; omega)
    have hq_mem := qualCount_mem mode
    have hb0 (e1 e3 : ℕ) : (keys28ABC.map fun k ↦
        quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
          ((dy + ((deltaYXT k).1 : ℝ)) ^ e1 *
           (dt + ((deltaYXT k).2.2 : ℝ)) ^ e3)).sum = 0 := by
      rw [bucket_quadField_sum keys28ABC ytPairs (fun k ↦ ((deltaYXT k).1, (deltaYXT k).2.2))
        ytPairs_nodup keys28ABC_yt_mem (fun k ↦ substYXT (stepPolySpec (qualCount mode) k))
        (fun p ↦ (dy + (p.1 : ℝ)) ^ e1 * (dt + (p.2 : ℝ)) ^ e3) m y0 x0 t0 n0]
      refine List.sum_eq_zero fun v hv ↦ ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      rw [yt_bucket_zero hq_mem hp hm_in y0 x0 t0 n0, zero_mul]
    have hm2 := (monPow_le_two m).2.1
    rcases Nat.eq_or_lt_of_le (show s - (s' - (monPow m).2.1) ≤ 1 by omega) with he1 | he0
    · obtain rfl : m = 7 := by
        rcases hm_in with rfl | rfl | rfl | rfl
        · exfalso; simp only [monPow_apply] at hf he1; omega
        · exfalso; simp only [monPow_apply] at hf he1; omega
        · rfl
        · exfalso; simp only [monPow_apply] at hf he1; omega
      simp_rw [he1, pow_one]
      have hsplit : (keys28ABC.map fun k ↦
            quadField 7 (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
              (dy + ((deltaYXT k).1 : ℝ)) ^ (r - (r' - (monPow 7).1)) *
              (dx + ((deltaYXT k).2.1 : ℝ)) *
              (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 7).2.2))).sum =
          dx * (keys28ABC.map fun k ↦
            quadField 7 (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
              ((dy + ((deltaYXT k).1 : ℝ)) ^ (r - (r' - (monPow 7).1)) *
               (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 7).2.2)))).sum +
          (keys28ABC.map fun k ↦
            quadField 7 (shiftPoly4R (polySMul (deltaYXT k).2.1
                (substYXT (stepPolySpec (qualCount mode) k))) y0 x0 t0 n0) *
              ((dy + ((deltaYXT k).1 : ℝ)) ^ (r - (r' - (monPow 7).1)) *
               (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 7).2.2)))).sum := by
        clear hb0; induction keys28ABC with
        | nil => simp
        | cons k ks ih =>
          simp only [List.map_cons, List.sum_cons, quadField_shiftPoly4R_polySMul] at ih ⊢
          linarith
      have hbucket1 : (keys28ABC.map fun k ↦
            quadField 7 (shiftPoly4R (polySMul (deltaYXT k).2.1
                (substYXT (stepPolySpec (qualCount mode) k))) y0 x0 t0 n0) *
              ((dy + ((deltaYXT k).1 : ℝ)) ^ (r - (r' - (monPow 7).1)) *
               (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 7).2.2)))).sum = 0 := by
        rw [bucket_quadField_sum keys28ABC ytPairs
          (fun k ↦ ((deltaYXT k).1, (deltaYXT k).2.2)) ytPairs_nodup keys28ABC_yt_mem
          (fun k ↦ polySMul (deltaYXT k).2.1 (substYXT (stepPolySpec (qualCount mode) k)))
          (fun p ↦ (dy + (p.1 : ℝ)) ^ (r - (r' - (monPow 7).1)) *
            (dt + (p.2 : ℝ)) ^ (t - (t' - (monPow 7).2.2))) 7 y0 x0 t0 n0]
        refine List.sum_eq_zero fun v hv ↦ ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        rw [yt_dX_bucket_zero hq_mem hp y0 x0 t0 n0, zero_mul]
      rw [hsplit, hb0, hbucket1, mul_zero, zero_add]; simp
    · have he0' : s - (s' - (monPow m).2.1) = 0 := by omega
      simp_rw [he0', pow_zero, mul_one]
      have hmul_eq : (keys28ABC.map fun k ↦
            quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
              (dy + ((deltaYXT k).1 : ℝ)) ^ (r - (r' - (monPow m).1)) *
              (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow m).2.2))).sum = 0 := by
        rw [← hb0 (r - (r' - (monPow m).1)) (t - (t' - (monPow m).2.2))]
        congr 1; apply List.map_congr_left; intro _ _; ring
      rw [hmul_eq]; simp
  · rfl

private lemma tollCoeffGen_eq_zero_of_s_eq_r_lt (mode : CMode) (y0 x0 t0 dy dx dt n0 : ℝ)
    {r s t r' t' : ℕ} (hr : r < r') :
    tollCoeffGen (qualCount mode) y0 x0 t0 dy dx dt n0 r s t r' s t' = 0 := by
  rw [tollCoeffGen_def]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  dsimp only; split_ifs with hf
  · have hq_mem := qualCount_mem mode
    have hbT (f : ℤ × ℤ × ℤ → Poly4)
        (hzero : ∀ v ∈ tVals, quadField m (shiftPoly4R (keys28ABC.foldl (fun acc k ↦
          if (deltaYXT k).2.2 = v then polyAdd acc (f k) else acc) polyZero) y0 x0 t0 n0) = 0)
        (c : ℝ) :
        (keys28ABC.map fun k ↦ quadField m (shiftPoly4R (f k) y0 x0 t0 n0) *
          (c * (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow m).2.2)))).sum = 0 := by
      rw [bucket_quadField_sum keys28ABC tVals (fun k ↦ (deltaYXT k).2.2) tVals_nodup
        keys28ABC_t_mem f (fun v ↦ c * (dt + (v : ℝ)) ^ (t - (t' - (monPow m).2.2)))
        m y0 x0 t0 n0]
      refine List.sum_eq_zero fun w hw ↦ ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      rw [hzero v hv, zero_mul]
    have hm_in : m = 1 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by
      rcases fin10_cases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (simp only [monPow_apply] at hf; omega)
    have hb0 : ∀ v ∈ tVals, quadField m (shiftPoly4R (keys28ABC.foldl (fun acc k ↦
        if (deltaYXT k).2.2 = v then polyAdd acc (substYXT (stepPolySpec (qualCount mode) k))
        else acc) polyZero) y0 x0 t0 n0) = 0 := fun _ hv ↦ t_bucket_zero hq_mem hv hm_in y0 x0 t0 n0
    have hsplit_zero (e1 e2 : ℕ) (h1 : e1 = r - (r' - (monPow m).1))
        (h2 : e2 = s - (s - (monPow m).2.1))
        (hres : (keys28ABC.map fun k ↦
          quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
            (dy + ((deltaYXT k).1 : ℝ)) ^ e1 *
            (dx + ((deltaYXT k).2.1 : ℝ)) ^ e2 *
            (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow m).2.2))).sum = 0) :
        (r.choose (r' - (monPow m).1) : ℝ) * (s.choose (s - (monPow m).2.1) : ℝ) *
          (t.choose (t' - (monPow m).2.2) : ℝ) *
          (keys28ABC.map fun k ↦
            quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
              (dy + ((deltaYXT k).1 : ℝ)) ^ (r - (r' - (monPow m).1)) *
              (dx + ((deltaYXT k).2.1 : ℝ)) ^ (s - (s - (monPow m).2.1)) *
              (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow m).2.2))).sum /
          n0 ^ 2 = 0 := by
      rw [← h1, ← h2, hres]; simp
    rcases hm_in with rfl | rfl | rfl | rfl
    · refine hsplit_zero 0 0 (by simp only [monPow_apply] at hf ⊢; omega)
        (by simp only [monPow_apply] at hf ⊢; omega) ?_
      simpa [mul_assoc] using hbT (fun k ↦ substYXT (stepPolySpec (qualCount mode) k)) hb0 1
    · rcases Nat.eq_or_lt_of_le (show r - (r' - (monPow 4).1) ≤ 1 by
          simp only [monPow_apply] at hf ⊢; omega) with he1 | he0
      · refine hsplit_zero 1 0 he1.symm (by simp only [monPow_apply] at hf ⊢; omega) ?_
        have hsum_eq : (keys28ABC.map fun k ↦
              quadField 4 (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
                (dy + ((deltaYXT k).1 : ℝ)) ^ 1 * (dx + ((deltaYXT k).2.1 : ℝ)) ^ 0 *
                (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 4).2.2))).sum =
            (keys28ABC.map fun k ↦
              quadField 4 (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
                (dy * (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 4).2.2)))).sum +
            (keys28ABC.map fun k ↦
              quadField 4 (shiftPoly4R (polySMul (deltaYXT k).1
                  (substYXT (stepPolySpec (qualCount mode) k))) y0 x0 t0 n0) *
                (1 * (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 4).2.2)))).sum := by
          clear hb0; induction keys28ABC with
          | nil => simp
          | cons k ks ih =>
            simp only [List.map_cons, List.sum_cons, quadField_shiftPoly4R_polySMul, pow_one,
              pow_zero, mul_one] at ih ⊢
            linarith
        have hb1 := hbT
          (fun k ↦ polySMul (deltaYXT k).1 (substYXT (stepPolySpec (qualCount mode) k)))
          (fun _ hv ↦ t_dY_bucket_zero hq_mem hv y0 x0 t0 n0) 1
        rw [hsum_eq, hbT _ hb0 dy, hb1, add_zero]
      · refine hsplit_zero 0 0 (by omega) (by simp only [monPow_apply] at hf ⊢; omega) ?_
        simpa [mul_assoc] using hbT (fun k ↦ substYXT (stepPolySpec (qualCount mode) k)) hb0 1
    · refine hsplit_zero 0 1 (by simp only [monPow_apply] at hf ⊢; omega)
        (by simp only [monPow_apply] at hf ⊢; omega) ?_
      have hsum_eq : (keys28ABC.map fun k ↦
            quadField 5 (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
              (dy + ((deltaYXT k).1 : ℝ)) ^ 0 * (dx + ((deltaYXT k).2.1 : ℝ)) ^ 1 *
              (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 5).2.2))).sum =
          (keys28ABC.map fun k ↦
            quadField 5 (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k)) y0 x0 t0 n0) *
              (dx * (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 5).2.2)))).sum +
          (keys28ABC.map fun k ↦
            quadField 5 (shiftPoly4R (polySMul (deltaYXT k).2.1
                (substYXT (stepPolySpec (qualCount mode) k))) y0 x0 t0 n0) *
              (1 * (dt + ((deltaYXT k).2.2 : ℝ)) ^ (t - (t' - (monPow 5).2.2)))).sum := by
        clear hb0; induction keys28ABC with
        | nil => simp
        | cons k ks ih =>
          simp only [List.map_cons, List.sum_cons, quadField_shiftPoly4R_polySMul, pow_one,
            pow_zero, mul_one] at ih ⊢
          linarith
      have hb1 := hbT
        (fun k ↦ polySMul (deltaYXT k).2.1 (substYXT (stepPolySpec (qualCount mode) k)))
        (fun _ hv ↦ t_dX_bucket_zero hq_mem hv y0 x0 t0 n0) 1
      rw [hsum_eq, hbT _ hb0 dx, hb1, add_zero]
    · refine hsplit_zero 0 0 (by simp only [monPow_apply] at hf ⊢; omega)
        (by simp only [monPow_apply] at hf ⊢; omega) ?_
      simpa [mul_assoc] using hbT (fun k ↦ substYXT (stepPolySpec (qualCount mode) k)) hb0 1
  · rfl

private lemma tollCoeffGen_eq_zero_of_s_eq_r_eq_t_lt (mode : CMode)
    (y0 x0 t0 dy dx dt n0 : ℝ) {r s t t' : ℕ} (ht : t < t') :
    tollCoeffGen (qualCount mode) y0 x0 t0 dy dx dt n0 r s t r s t' = 0 := by
  rw [tollCoeffGen_def]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  dsimp only; split_ifs with hf
  · have hm_in : m = 3 ∨ m = 6 ∨ m = 8 ∨ m = 9 := by
      rcases fin10_cases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (simp only [monPow_apply] at hf; omega)
    have hr1 : r - (r - (monPow m).1) = (monPow m).1 := Nat.sub_sub_self hf.1
    have hs1 : s - (s - (monPow m).2.1) = (monPow m).2.1 := Nat.sub_sub_self hf.2.1
    rw [hr1, hs1, wSum_of_le2]
    have hsum0 : (∑ i1 ∈ Finset.range ((monPow m).1 + 1),
        ∑ i2 ∈ Finset.range ((monPow m).2.1 + 1),
        ∑ i3 ∈ Finset.range (t - (t' - (monPow m).2.2) + 1),
          ((monPow m).1.choose i1 : ℝ) * ((monPow m).2.1.choose i2 : ℝ) *
            ((t - (t' - (monPow m).2.2)).choose i3 : ℝ) *
            dy ^ ((monPow m).1 - i1) * dx ^ ((monPow m).2.1 - i2) *
            dt ^ (t - (t' - (monPow m).2.2) - i3) *
            quadField m (shiftPoly4R (wPoly (qualCount mode) i1 i2 i3) y0 x0 t0 n0)) = 0 := by
      refine Finset.sum_eq_zero fun i1 hi1 ↦ Finset.sum_eq_zero fun i2 hi2 ↦
        Finset.sum_eq_zero fun i3 hi3 ↦ ?_
      rw [Finset.mem_range] at hi1 hi2 hi3
      have hi3' : if m = 9 then i3 ≤ 1 else i3 = 0 := by
        rcases hm_in with rfl | rfl | rfl | rfl <;>
          simp only [monPow_apply, Fin.reduceEq, ↓reduceIte] at hi3 hf ⊢ <;> omega
      rw [quadField_shiftPoly4R_wPoly_m3689_zero (qualCount_mem mode) hm_in y0 x0 t0 n0
        (Nat.lt_succ_iff.mp hi1) (Nat.lt_succ_iff.mp hi2) hi3', mul_zero]
    rw [hsum0]; simp
  · rfl

private lemma tollCoeffGen_diag (mode : CMode) (y0 x0 t0 dy dx dt : ℝ) {n0 : ℝ}
    (hn0 : n0 ≠ 0) (r s t : ℕ) :
    tollCoeffGen (qualCount mode) y0 x0 t0 dy dx dt n0 r s t r s t =
      (1 - (7 * (r : ℝ) + 5 * (s : ℝ) + 3 * (t : ℝ)) / n0) ^ 2 := by
  rw [tollCoeffGen_def, ← sum_m_wSum_diag (qualCount_mem mode) y0 x0 t0 dy dx dt hn0 r s t]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hiff : ((monPow m).1 ≤ r ∧ (monPow m).2.1 ≤ s ∧ (monPow m).2.2 ≤ t ∧
      r - (monPow m).1 ≤ r ∧ s - (monPow m).2.1 ≤ s ∧ t - (monPow m).2.2 ≤ t) ↔
      ((monPow m).1 ≤ r ∧ (monPow m).2.1 ≤ s ∧ (monPow m).2.2 ≤ t) := by omega
  dsimp only
  by_cases hcond : (monPow m).1 ≤ r ∧ (monPow m).2.1 ≤ s ∧ (monPow m).2.2 ≤ t
  · have h1 := hiff.mpr hcond
    split_ifs
    rw [Nat.sub_sub_self hcond.1, Nat.sub_sub_self hcond.2.1, Nat.sub_sub_self hcond.2.2]
  · have h1 : ¬((monPow m).1 ≤ r ∧ (monPow m).2.1 ≤ s ∧ (monPow m).2.2 ≤ t ∧
        r - (monPow m).1 ≤ r ∧ s - (monPow m).2.1 ≤ s ∧ t - (monPow m).2.2 ≤ t) :=
      fun h ↦ hcond (hiff.mp h)
    split_ifs; rfl

/-- Exact shifted-mean trivariate central moment recurrence for either mode
(`Lemma 9`, ). -/
theorem centralCMoment_succ (mode : CMode) {n : ℕ} (hn : 2 ≤ n) (r s t : ℕ) :
    centralCMoment mode (n + 1) r s t =
      (1 - (7 * (r : ℝ) + 5 * (s : ℝ) + 3 * (t : ℝ)) / (n : ℝ)) ^ 2 *
        centralCMoment mode n r s t +
      ∑ q ∈ lowerLexBox r s t,
        centralCMoment mode n q.1 q.2.1 q.2.2 * tollC mode r s t q.1 q.2.1 q.2.2 n := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [centralCMoment_def, show 2 ≤ n + 1 by omega, ↓reduceDIte, hn]
  rw [integral_forwardMeasure_step hn]
  simp_rw [sum_step_shifted_expand mode]
  rw [integral_forwardMeasure_finset_sum ⟨n, hn⟩]
  let box := Finset.range (r + 3) ×ˢ Finset.range (s + 3) ×ˢ Finset.range (t + 3)
  have hdiag_mem : (r, s, t) ∈ box := by simp [box]
  have hzero : ∀ q ∈ box,
      ¬Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q.2.1, q.1, q.2.2) (s, r, t) →
      q ≠ (r, s, t) → tollC mode r s t q.1 q.2.1 q.2.2 n = 0 := by
    rintro ⟨r', s', t'⟩ _ hnot hne
    rcases lt_trichotomy s s' with hs | rfl | hs
    · exact tollCoeffGen_eq_zero_of_s_lt mode _ _ _ _ _ _ _ hs
    · rcases lt_trichotomy r r' with hr | rfl | hr
      · exact tollCoeffGen_eq_zero_of_s_eq_r_lt mode _ _ _ _ _ _ _ hr
      · rcases lt_trichotomy t t' with ht | rfl | ht
        · exact tollCoeffGen_eq_zero_of_s_eq_r_eq_t_lt mode _ _ _ _ _ _ _ ht
        · exact absurd rfl hne
        · exfalso; exact hnot (Prod.Lex.right _ (Prod.Lex.right _ ht))
      · exfalso; exact hnot (Prod.Lex.right _ (Prod.Lex.left _ _ hr))
    · exfalso; exact hnot (Prod.Lex.left _ _ hs)
  have hsum_box : (∑ q ∈ box, ∫ h, tollC mode r s t q.1 q.2.1 q.2.2 n *
        ((countOverlapC mode h : ℝ) - meanY mode n) ^ q.1 *
        ((countC mode h : ℝ) - meanX mode n) ^ q.2.1 *
        ((tridentCount h : ℝ) - tridentMean n) ^ q.2.2 ∂(forwardMeasure ⟨n, hn⟩)) =
      (∫ h, tollC mode r s t r s t n *
        ((countOverlapC mode h : ℝ) - meanY mode n) ^ r *
        ((countC mode h : ℝ) - meanX mode n) ^ s *
        ((tridentCount h : ℝ) - tridentMean n) ^ t ∂(forwardMeasure ⟨n, hn⟩)) +
      ∑ q ∈ lowerLexBox r s t, ∫ h, tollC mode r s t q.1 q.2.1 q.2.2 n *
        ((countOverlapC mode h : ℝ) - meanY mode n) ^ q.1 *
        ((countC mode h : ℝ) - meanX mode n) ^ q.2.1 *
        ((tridentCount h : ℝ) - tridentMean n) ^ q.2.2 ∂(forwardMeasure ⟨n, hn⟩) := by
    rw [← Finset.add_sum_erase box _ hdiag_mem]
    congr 1
    rw [lowerLexBox_def, ← Finset.sum_filter_add_sum_filter_not (box.erase (r, s, t))
      (fun q ↦ Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q.2.1, q.1, q.2.2) (s, r, t))]
    have hfilt_eq : (box.erase (r, s, t)).filter
        (fun q ↦ Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q.2.1, q.1, q.2.2) (s, r, t)) =
        box.filter
          (fun q ↦ Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q.2.1, q.1, q.2.2) (s, r, t)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hq⟩, hl⟩ ↦ ⟨hq, hl⟩, fun ⟨hq, hl⟩ ↦ ⟨⟨fun heq ↦ by
        rw [heq] at hl
        cases hl with
        | left _ _ hlt => exact Nat.lt_irrefl _ hlt
        | right _ hl2 =>
          cases hl2 with
          | left _ _ hlt => exact Nat.lt_irrefl _ hlt
          | right _ hlt => exact Nat.lt_irrefl _ hlt, hq⟩, hl⟩⟩
    have hzero_sum : (∑ q ∈ (box.erase (r, s, t)).filter
        (fun q ↦ ¬Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q.2.1, q.1, q.2.2) (s, r, t)),
        ∫ h, tollC mode r s t q.1 q.2.1 q.2.2 n *
          ((countOverlapC mode h : ℝ) - meanY mode n) ^ q.1 *
          ((countC mode h : ℝ) - meanX mode n) ^ q.2.1 *
          ((tridentCount h : ℝ) - tridentMean n) ^ q.2.2 ∂(forwardMeasure ⟨n, hn⟩)) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      obtain ⟨hqe, hnot⟩ := Finset.mem_filter.mp hq
      obtain ⟨hne, hqb⟩ := Finset.mem_erase.mp hqe
      simp [hzero q hqb hnot hne]
    rw [hfilt_eq, hzero_sum, add_zero]
  rw [hsum_box]
  have hdiag_int : (∫ h, tollC mode r s t r s t n *
        ((countOverlapC mode h : ℝ) - meanY mode n) ^ r *
        ((countC mode h : ℝ) - meanX mode n) ^ s *
        ((tridentCount h : ℝ) - tridentMean n) ^ t ∂(forwardMeasure ⟨n, hn⟩)) =
      (1 - (7 * (r : ℝ) + 5 * (s : ℝ) + 3 * (t : ℝ)) / (n : ℝ)) ^ 2 *
        ∫ h, ((countOverlapC mode h : ℝ) - meanY mode n) ^ r *
          ((countC mode h : ℝ) - meanX mode n) ^ s *
          ((tridentCount h : ℝ) - tridentMean n) ^ t ∂(forwardMeasure ⟨n, hn⟩) := by
    have hmul : ∀ h : ForwardHistory n,
        tollC mode r s t r s t n *
          ((countOverlapC mode h : ℝ) - meanY mode n) ^ r *
          ((countC mode h : ℝ) - meanX mode n) ^ s *
          ((tridentCount h : ℝ) - tridentMean n) ^ t =
        tollC mode r s t r s t n *
          (((countOverlapC mode h : ℝ) - meanY mode n) ^ r *
          ((countC mode h : ℝ) - meanX mode n) ^ s *
          ((tridentCount h : ℝ) - tridentMean n) ^ t) := fun _ ↦ by ring
    simp_rw [hmul, integral_const_mul]
    rw [tollC_def, tollCoeffGen_diag mode _ _ _ _ _ _ hn_ne r s t]
  rw [hdiag_int]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmul : ∀ h : ForwardHistory n,
      tollC mode r s t q.1 q.2.1 q.2.2 n *
        ((countOverlapC mode h : ℝ) - meanY mode n) ^ q.1 *
        ((countC mode h : ℝ) - meanX mode n) ^ q.2.1 *
        ((tridentCount h : ℝ) - tridentMean n) ^ q.2.2 =
      (((countOverlapC mode h : ℝ) - meanY mode n) ^ q.1 *
        ((countC mode h : ℝ) - meanX mode n) ^ q.2.1 *
        ((tridentCount h : ℝ) - tridentMean n) ^ q.2.2) *
        tollC mode r s t q.1 q.2.1 q.2.2 n := fun _ ↦ by ring
  simp_rw [hmul, integral_mul_const]

/-- Exact shifted-mean trivariate central moment recurrence for `(c-i)`
(`Lemma 9`, ). -/
theorem centralC1Moment_succ {n : ℕ} (hn : 2 ≤ n) (r s t : ℕ) :
    centralC1Moment (n + 1) r s t =
      (1 - (7 * (r : ℝ) + 5 * (s : ℝ) + 3 * (t : ℝ)) / (n : ℝ)) ^ 2 * centralC1Moment n r s t +
      ∑ q ∈ lowerLexBox r s t,
        centralC1Moment n q.1 q.2.1 q.2.2 * tollC1 r s t q.1 q.2.1 q.2.2 n :=
  centralCMoment_succ .c1 hn r s t

/-- Exact shifted-mean trivariate central moment recurrence for `(c-ii)`. -/
theorem centralC2Moment_succ {n : ℕ} (hn : 2 ≤ n) (r s t : ℕ) :
    centralC2Moment (n + 1) r s t =
      (1 - (7 * (r : ℝ) + 5 * (s : ℝ) + 3 * (t : ℝ)) / (n : ℝ)) ^ 2 * centralC2Moment n r s t +
      ∑ q ∈ lowerLexBox r s t,
        centralC2Moment n q.1 q.2.1 q.2.2 * tollC2 r s t q.1 q.2.1 q.2.2 n :=
  centralCMoment_succ .c2 hn r s t

end Papers.arxiv_2204_07676
