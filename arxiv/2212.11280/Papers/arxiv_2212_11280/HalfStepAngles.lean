module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2212_11280.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Logarithmic Half-Step Angles and Minimal-Period Criteria

Subharmonic counts `nuCount`/`muCount`, logarithmic half-step iterates `logHalfStep`, cumulative
rotation angles `halfStepAngle`, reversibility (`(ii.31)`), and coprime minimal-periodicity
criteria (`\label{sec2.1}`–`\label{sec2.3}` of `arXiv:2212.11280v1`, `LG-MH-Z4.tex`). -/

@[expose] public section
namespace Papers.arxiv_2212_11280
open Function Real Set
open Finset (range)

/-! ### 1. Subharmonic Counts and Logarithmic Half-Step Iterations -/
/-- Lower subharmonic count `ν_n = n` for even `n` and `n - 1` for odd `n`. -/
def nuCount (n : ℕ) : ℕ := if Even n then n else n - 1
theorem nuCount_def (n : ℕ) : nuCount n = if Even n then n else n - 1 := rfl
theorem nuCount_eq (n : ℕ) : nuCount n = 2 * (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> simp [nuCount]; omega
/-- Lower diagonal subharmonic count `μ_n = n - 2` for even `n` and `n - 1` for odd `n`. -/
def muCount (n : ℕ) : ℕ := if Even n then n - 2 else n - 1
theorem muCount_def (n : ℕ) : muCount n = if Even n then n - 2 else n - 1 := rfl
theorem muCount_eq (n : ℕ) : muCount n = 2 * ((n - 1) / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp only [muCount, even_two_mul, ↓reduceIte]; omega
  · simp only [muCount, show ¬ Even (2 * k + 1) from fun ⟨m, hm⟩ ↦ by omega, ↓reduceIte]; omega
/-- Logarithmic `α`-shear half-step `(x, y) ↦ (x + r(1 - e^y), y)`. -/
noncomputable def logAlphaStep (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + r * (1 - exp p.2), p.2)
theorem logAlphaStep_apply (r : ℝ) (p : ℝ × ℝ) :
    logAlphaStep r p = (p.1 + r * (1 - exp p.2), p.2) := rfl
/-- Logarithmic `β`-shear half-step `(x, y) ↦ (x, y + r(e^x - 1))`. -/
noncomputable def logBetaStep (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + r * (exp p.1 - 1))
theorem logBetaStep_apply (r : ℝ) (p : ℝ × ℝ) :
    logBetaStep r p = (p.1, p.2 + r * (exp p.1 - 1)) := rfl
/-- Single half-step selector for logarithmic `AB` (`b = true`) or `BA` (`b = false`) orbits. -/
noncomputable def logHalfStepAt (b : Bool) (r : ℝ) (s : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if (if b then Even s else Odd s) then logAlphaStep r p else logBetaStep r p
theorem logHalfStepAt_apply (b : Bool) (r : ℝ) (s : ℕ) (p : ℝ × ℝ) :
    logHalfStepAt b r s p =
      if (if b then Even s else Odd s) then logAlphaStep r p else logBetaStep r p := rfl
/-- `n`-th logarithmic half-step map (`b = true` for `AB`, `b = false` for `BA`). -/
noncomputable def logHalfStep (b : Bool) (r : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | s + 1, p => logHalfStepAt b r s (logHalfStep b r s p)
@[simp] theorem logHalfStep_zero (b : Bool) (r : ℝ) (p : ℝ × ℝ) :
    logHalfStep b r 0 p = p := rfl
theorem logHalfStep_succ (b : Bool) (r : ℝ) (s : ℕ) (p : ℝ × ℝ) :
    logHalfStep b r (s + 1) p = logHalfStepAt b r s (logHalfStep b r s p) := rfl
/-- `n`-th logarithmic half-step map for single-hump `AB`. -/
noncomputable def logHalfStepAB (r : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := logHalfStep true r n p
theorem logHalfStepAB_def (r : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    logHalfStepAB r n p = logHalfStep true r n p := rfl
/-- `n`-th logarithmic half-step map for single-hump `BA`. -/
noncomputable def logHalfStepBA (r : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := logHalfStep false r n p
theorem logHalfStepBA_def (r : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    logHalfStepBA r n p = logHalfStep false r n p := rfl
/-- Positive polar angle increment `arccos ((p · q) / (‖p‖ ‖q‖))` between planar vectors. -/
noncomputable def stepAngle (p q : ℝ × ℝ) : ℝ :=
  arccos ((p.1 * q.1 + p.2 * q.2) / (√(p.1 ^ 2 + p.2 ^ 2) * √(q.1 ^ 2 + q.2 ^ 2)))
theorem stepAngle_def (p q : ℝ × ℝ) : stepAngle p q =
    arccos ((p.1 * q.1 + p.2 * q.2) / (√(p.1 ^ 2 + p.2 ^ 2) * √(q.1 ^ 2 + q.2 ^ 2))) := rfl
/-- Cumulative logarithmic half-step angle `Θ_n(X)` starting at `(X, X)`. -/
noncomputable def halfStepAngle (b : Bool) (r : ℝ) (n : ℕ) (X : ℝ) : ℝ :=
  ∑ s ∈ range n, stepAngle (logHalfStep b r s (X, X)) (logHalfStep b r (s + 1) (X, X))
theorem halfStepAngle_def (b : Bool) (r : ℝ) (n : ℕ) (X : ℝ) : halfStepAngle b r n X =
    ∑ s ∈ range n, stepAngle (logHalfStep b r s (X, X)) (logHalfStep b r (s + 1) (X, X)) := rfl
/-- Cumulative half-step angle `Θ_n^{AB}(r, X)` for single-hump `AB`. -/
noncomputable def halfStepAngleAB (r : ℝ) (n : ℕ) (X : ℝ) : ℝ := halfStepAngle true r n X
theorem halfStepAngleAB_def (r : ℝ) (n : ℕ) (X : ℝ) :
    halfStepAngleAB r n X = halfStepAngle true r n X := rfl
/-- Cumulative half-step angle `Θ_n^{BA}(r, X)` for single-hump `BA`. -/
noncomputable def halfStepAngleBA (r : ℝ) (n : ℕ) (X : ℝ) : ℝ := halfStepAngle false r n X
theorem halfStepAngleBA_def (r : ℝ) (n : ℕ) (X : ℝ) :
    halfStepAngleBA r n X = halfStepAngle false r n X := rfl

private lemma logAlphaStep_inv (r : ℝ) (p : ℝ × ℝ) : logAlphaStep (-r) (logAlphaStep r p) = p := by
  ext <;> simp [logAlphaStep]
private lemma logBetaStep_inv (r : ℝ) (p : ℝ × ℝ) : logBetaStep (-r) (logBetaStep r p) = p := by
  ext <;> simp [logBetaStep]
private lemma swap_logAlphaStep (r : ℝ) (p : ℝ × ℝ) :
    Prod.swap (logAlphaStep r p) = logBetaStep (-r) (Prod.swap p) := by
  ext <;> simp [logAlphaStep, logBetaStep]; ring
private lemma swap_logBetaStep (r : ℝ) (p : ℝ × ℝ) :
    Prod.swap (logBetaStep r p) = logAlphaStep (-r) (Prod.swap p) := by
  ext <;> simp [logAlphaStep, logBetaStep]; ring
private lemma logHalfStepAt_inv (b : Bool) (r : ℝ) (s : ℕ) (p : ℝ × ℝ) :
    logHalfStepAt b (-r) s (logHalfStepAt b r s p) = p := by
  unfold logHalfStepAt; split_ifs <;> simp [logAlphaStep_inv, logBetaStep_inv]
private lemma swap_logHalfStepAt (b : Bool) (r : ℝ) (s t : ℕ) (hst : (s + t) % 2 = 1) (p : ℝ × ℝ) :
    Prod.swap (logHalfStepAt b r s p) = logHalfStepAt b (-r) t (Prod.swap p) := by
  unfold logHalfStepAt
  have hopp : (if b then Even t else Odd t) ↔ ¬ (if b then Even s else Odd s) := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.even_iff, Nat.odd_iff] <;> omega
  by_cases hs : (if b then Even s else Odd s)
  · simp only [hs, mt hopp.mp (not_not.mpr hs), ↓reduceIte, swap_logAlphaStep]
  · simp only [hs, hopp.mpr hs, ↓reduceIte, swap_logBetaStep]
/-- Shift law `logHalfStep b r (2 * m + s) p = logHalfStep b r s (logHalfStep b r (2 * m) p)`. -/
theorem logHalfStep_two_mul_add (b : Bool) (r : ℝ) (m s : ℕ) (p : ℝ × ℝ) :
    logHalfStep b r (2 * m + s) p = logHalfStep b r s (logHalfStep b r (2 * m) p) := by
  induction s with | zero => rfl | succ k ih =>
    rw [← Nat.add_assoc, logHalfStep, logHalfStep, ih]; unfold logHalfStepAt
    have heq : (if b then Even (2 * m + k) else Odd (2 * m + k)) ↔
        (if b then Even k else Odd k) := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact ⟨fun ⟨w, hw⟩ ↦ ⟨w - m, by omega⟩, fun ⟨w, hw⟩ ↦ ⟨m + w, by omega⟩⟩
    by_cases hk : (if b then Even k else Odd k)
    · simp only [heq.mpr hk, hk, ↓reduceIte]
    · simp only [mt heq.mp hk, hk, ↓reduceIte]
/-- Exponential conjugacy relating `2 * k` half-steps (`AB`) to `k` iterates of
`singleHumpMapAB`. -/
theorem expCoord_logHalfStepAB (r : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    expCoord (logHalfStep true r (2 * k) p) = (singleHumpMapAB 1 r r)^[k] (expCoord p) := by
  induction k with | zero => rfl | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, logHalfStep, logHalfStep, iterate_succ_apply']
    simp only [logHalfStepAt, ↓reduceIte, show Even (2 * m) from ⟨m, by omega⟩,
      show ¬ Even (2 * m + 1) from fun ⟨j, _⟩ ↦ by omega, ← ih]
    ext <;> simp only [expCoord_apply, logAlphaStep, logBetaStep, singleHumpMapAB_apply,
      alphaShear_apply, betaShear_apply, exp_add, mul_one] <;> ring_nf
/-- Exponential conjugacy relating `2 * k` half-steps (`BA`) to `k` iterates of
`singleHumpMapBA`. -/
theorem expCoord_logHalfStepBA (r : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    expCoord (logHalfStep false r (2 * k) p) = (singleHumpMapBA 1 r r)^[k] (expCoord p) := by
  induction k with | zero => rfl | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, logHalfStep, logHalfStep, iterate_succ_apply']
    simp only [logHalfStepAt, Bool.false_eq_true, ↓reduceIte, show ¬ Odd (2 * m) by simp,
      show Odd (2 * m + 1) from ⟨m, by omega⟩, ← ih]
    ext <;> simp only [expCoord_apply, logAlphaStep, logBetaStep, singleHumpMapBA_apply,
      alphaShear_apply, betaShear_apply, exp_add, mul_one] <;> ring_nf
private lemma logHalfStep_symm_of_diag {b : Bool} {r : ℝ} {g : ℕ} {X : ℝ}
    (hdiag : (logHalfStep b r g (X, X)).1 = (logHalfStep b r g (X, X)).2) :
    ∀ k ≤ g, logHalfStep b r (g + k) (X, X) = Prod.swap (logHalfStep b r (g - k) (X, X)) := by
  intro k hk; induction k with | zero => exact Prod.ext hdiag hdiag.symm | succ m ih =>
    rw [show g + (m + 1) = (g + m) + 1 by omega, logHalfStep, ih (by omega)]
    have h1 := swap_logHalfStepAt b (-r) (g - (m + 1)) (g + m) (by omega)
      (logHalfStep b r (g - m) (X, X))
    rw [neg_neg] at h1
    rw [← h1, show g - m = (g - (m + 1)) + 1 by omega, logHalfStep, logHalfStepAt_inv]
/-- Orbit-reversal symmetry `(ii.31)`: if `logHalfStep b r (2 * g) (X, X) = (X, X)`, then
half-steps `2 * g - s` and `s` are coordinate-swapped. -/
theorem logHalfStep_rev_of_period {b : Bool} {r : ℝ} {g : ℕ} {X : ℝ}
    (hfix : logHalfStep b r (2 * g) (X, X) = (X, X)) :
    ∀ s ≤ 2 * g, logHalfStep b r (2 * g - s) (X, X) = Prod.swap (logHalfStep b r s (X, X)) := by
  intro s hs; induction s with | zero => simpa [Prod.swap, logHalfStep] using hfix | succ k ih =>
    have hk := ih (by omega)
    rw [show 2 * g - k = (2 * g - (k + 1)) + 1 by omega, logHalfStep] at hk
    have hinv := congrArg (logHalfStepAt b (-r) (2 * g - (k + 1))) hk
    rw [logHalfStepAt_inv] at hinv
    rw [hinv, logHalfStep, swap_logHalfStepAt b r k (2 * g - (k + 1)) (by omega)]
/-- Diagonal half-step symmetry: `logHalfStep b r (2 * n) (X, X) = (X, X)` iff step `n`
hits `x = y`. -/
theorem logHalfStep_two_mul_eq_iff (b : Bool) (r : ℝ) (n : ℕ) (X : ℝ) :
    logHalfStep b r (2 * n) (X, X) = (X, X) ↔
      (logHalfStep b r n (X, X)).1 = (logHalfStep b r n (X, X)).2 :=
  ⟨fun h ↦ by
      have hr := logHalfStep_rev_of_period h n (by omega)
      rw [show 2 * n - n = n by omega] at hr; exact congrArg Prod.fst hr,
   fun h ↦ by
      have hs := logHalfStep_symm_of_diag h n le_rfl
      rwa [show n + n = 2 * n by omega, Nat.sub_self] at hs⟩

/-! ### 2. Polar Angle Increments, Angle Multiples, and Coprime Minimal Periodicity -/
/-- Strict positivity of Euclidean radius `√(p.1 ^ 2 + p.2 ^ 2)` for `p ≠ (0, 0)`. -/
theorem pNorm_pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < √(p.1 ^ 2 + p.2 ^ 2) :=
  sqrt_pos.mpr (lt_of_le_of_ne (by positivity) fun h ↦ hp <| Prod.ext
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2] : 0 = p.1 ^ 2).symm)
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2] : 0 = p.2 ^ 2).symm))
/-- Coordinate swap leaves `stepAngle` invariant. -/
theorem stepAngle_swap (p q : ℝ × ℝ) : stepAngle p.swap q.swap = stepAngle p q := by
  simp only [stepAngle, Prod.swap]; ring_nf
/-- Nonzero radial scaling leaves `stepAngle` invariant. -/
theorem stepAngle_smul {t : ℝ} (ht : t ≠ 0) (p q : ℝ × ℝ) :
    stepAngle (t • p) (t • q) = stepAngle p q := by
  simp only [stepAngle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add,
    sqrt_mul (sq_nonneg t), sqrt_sq_eq_abs]; congr 1
  rw [show |t| * √(p.1 ^ 2 + p.2 ^ 2) * (|t| * √(q.1 ^ 2 + q.2 ^ 2)) =
      (|t| * |t|) * (√(p.1 ^ 2 + p.2 ^ 2) * √(q.1 ^ 2 + q.2 ^ 2)) by ring, ← sq, sq_abs,
    show (t * p.1) * (t * q.1) + (t * p.2) * (t * q.2) = t ^ 2 * (p.1 * q.1 + p.2 * q.2) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ht)
/-- Fundamental step-angle rotation properties when `det(p, q) ≥ 0`. -/
theorem stepAngle_step_props {p q : ℝ × ℝ} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0))
    (hdet : 0 ≤ p.1 * q.2 - p.2 * q.1) (hzero : p.1 * q.2 - p.2 * q.1 = 0 → p = q) :
    0 ≤ stepAngle p q ∧ stepAngle p q < π ∧ (0 < p.1 * q.2 - p.2 * q.1 → 0 < stepAngle p q) ∧
      ∀ θ : ℝ, p.1 / √(p.1 ^ 2 + p.2 ^ 2) = cos θ → p.2 / √(p.1 ^ 2 + p.2 ^ 2) = sin θ →
        q.1 / √(q.1 ^ 2 + q.2 ^ 2) = cos (θ + stepAngle p q) ∧
          q.2 / √(q.1 ^ 2 + q.2 ^ 2) = sin (θ + stepAngle p q) := by
  set np := √(p.1 ^ 2 + p.2 ^ 2); set nq := √(q.1 ^ 2 + q.2 ^ 2)
  have hnp : 0 < np := pNorm_pos hp; have hnq : 0 < nq := pNorm_pos hq
  have hnp2 : np ^ 2 = p.1 ^ 2 + p.2 ^ 2 := sq_sqrt (by positivity)
  have hnq2 : nq ^ 2 = q.1 ^ 2 + q.2 ^ 2 := sq_sqrt (by positivity)
  set c := (p.1 * q.1 + p.2 * q.2) / (np * nq); set s := (p.1 * q.2 - p.2 * q.1) / (np * nq)
  have hs_nn : 0 ≤ s := div_nonneg hdet (by positivity)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), mul_pow,
      hnp2, hnq2]; ring
  have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_gt : -1 < c := lt_of_le_of_ne hc_ge fun heq ↦ by
    obtain rfl := hzero ((div_eq_zero_iff.mp (by nlinarith [sq_nonneg s] : s = 0)).resolve_right
      (by positivity))
    have hc1 : c = 1 := by
      dsimp [c]; rw [div_eq_one_iff_eq (by positivity)]; ring_nf; rw [← hnp2]; ring
    linarith
  have hΔ_cos : cos (stepAngle p q) = c := cos_arccos hc_ge hc_le
  have hΔ_sin : sin (stepAngle p q) = s := by
    change sin (arccos c) = s; rw [sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, sqrt_sq hs_nn]
  refine ⟨arccos_nonneg _, arccos_lt_pi.mpr hc_gt, fun hpos ↦ arccos_pos.mpr ?_, fun θ hpx hpy ↦ ?_⟩
  · have hs_pos : 0 < s := div_pos hpos (by positivity)
    rcases lt_or_ge c 0 with _ | _ <;> nlinarith [sq_nonneg (1 - c)]
  · rw [cos_add, sin_add, hΔ_cos, hΔ_sin, ← hpx, ← hpy]
    refine ⟨(by dsimp [c, s]; field_simp [hnp.ne', hnq.ne']; linear_combination -q.1 * hnp2 :
        p.1 / np * c - p.2 / np * s = q.1 / nq).symm,
      (by dsimp [c, s]; field_simp [hnp.ne', hnq.ne']; linear_combination -q.2 * hnp2 :
        p.2 / np * c + p.1 / np * s = q.2 / nq).symm⟩
/-- Smooth-at-zero exponential slope `ψ(u) = (e^u - 1) / u` (`ψ(0) = 1`). -/
noncomputable def expSlopePsi (u : ℝ) : ℝ := if u = 0 then 1 else (exp u - 1) / u
theorem expSlopePsi_def (u : ℝ) : expSlopePsi u = if u = 0 then 1 else (exp u - 1) / u := rfl
/-- Strict positivity `expSlopePsi u > 0` for all `u : ℝ`. -/
theorem expSlopePsi_pos (u : ℝ) : 0 < expSlopePsi u := by
  by_cases hu : u = 0; · simp [expSlopePsi, hu]
  simp only [expSlopePsi, hu, ↓reduceIte]; rcases lt_or_gt_of_ne hu with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h
  · exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h
/-- Linearization-reparametrizing half-step `approxHalfStep b r t s p` satisfying
`t • approxHalfStep b r t s p = logHalfStep b r s (t • p)` for `t ≠ 0`. -/
noncomputable def approxHalfStep (b : Bool) (r t : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | s + 1, p =>
    let q := approxHalfStep b r t s p
    if (if b then Even s else Odd s) then (q.1 - r * q.2 * expSlopePsi (t * q.2), q.2)
    else (q.1, q.2 + r * q.1 * expSlopePsi (t * q.1))
@[simp] theorem approxHalfStep_zero (b : Bool) (r t : ℝ) (p : ℝ × ℝ) :
    approxHalfStep b r t 0 p = p := rfl
theorem approxHalfStep_succ (b : Bool) (r t : ℝ) (s : ℕ) (p : ℝ × ℝ) :
    approxHalfStep b r t (s + 1) p =
      let q := approxHalfStep b r t s p
      if (if b then Even s else Odd s) then (q.1 - r * q.2 * expSlopePsi (t * q.2), q.2)
      else (q.1, q.2 + r * q.1 * expSlopePsi (t * q.1)) := rfl
private lemma logHalfStep_eq_approxHalfStep_one (b : Bool) (r : ℝ) (s : ℕ) (p : ℝ × ℝ) :
    logHalfStep b r s p = approxHalfStep b r 1 s p := by
  induction s with | zero => rfl | succ k ih =>
    rw [logHalfStep, approxHalfStep, ih]; unfold logHalfStepAt; set q := approxHalfStep b r 1 k p
    by_cases hk : (if b then Even k else Odd k) <;> simp only [hk, ↓reduceIte, one_mul]
    · by_cases h2 : q.2 = 0; · simp [logAlphaStep, expSlopePsi, h2]
      simp only [logAlphaStep, expSlopePsi, h2, ↓reduceIte]; ext
      · field_simp [h2]; ring
      · rfl
    · by_cases h1 : q.1 = 0; · simp [logBetaStep, expSlopePsi, h1]
      simp only [logBetaStep, expSlopePsi, h1, ↓reduceIte]; ext
      · rfl
      · field_simp [h1]
/-- An `approxHalfStep` orbit starting away from `(0, 0)` never hits `(0, 0)`. -/
theorem approxHalfStep_ne_zero (b : Bool) (r t : ℝ) (s : ℕ) {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    approxHalfStep b r t s p ≠ (0, 0) := by
  induction s with | zero => exact hp | succ k ih =>
    intro h0; apply ih; set q := approxHalfStep b r t k p
    by_cases hk : (if b then Even k else Odd k)
    · rcases Prod.mk.inj (show (q.1 - r * q.2 * expSlopePsi (t * q.2), q.2) = (0, 0) by
        simpa [approxHalfStep, hk] using h0) with ⟨h1, h2⟩
      rw [h2, mul_zero, zero_mul, sub_zero] at h1; exact Prod.ext h1 h2
    · rcases Prod.mk.inj (show (q.1, q.2 + r * q.1 * expSlopePsi (t * q.1)) = (0, 0) by
        simpa [approxHalfStep, hk] using h0) with ⟨h1, h2⟩
      rw [h1, mul_zero, zero_mul, add_zero] at h2; exact Prod.ext h1 h2
/-- Each `approxHalfStep` for `r ≥ 0` preserves nonnegative determinant
`x_s y_{s+1} - y_s x_{s+1}`. -/
theorem approxHalfStep_det {b : Bool} {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (s : ℕ) (p : ℝ × ℝ) :
    0 ≤ (approxHalfStep b r t s p).1 * (approxHalfStep b r t (s + 1) p).2 -
        (approxHalfStep b r t s p).2 * (approxHalfStep b r t (s + 1) p).1 ∧
      ((approxHalfStep b r t s p).1 * (approxHalfStep b r t (s + 1) p).2 -
        (approxHalfStep b r t s p).2 * (approxHalfStep b r t (s + 1) p).1 = 0 →
        approxHalfStep b r t s p = approxHalfStep b r t (s + 1) p) := by
  set q := approxHalfStep b r t s p
  by_cases hs : (if b then Even s else Odd s) <;> simp only [approxHalfStep, hs, ↓reduceIte]
  · rw [show q.1 * q.2 - q.2 * (q.1 - r * q.2 * expSlopePsi (t * q.2)) =
      r * q.2 ^ 2 * expSlopePsi (t * q.2) by ring]
    refine ⟨mul_nonneg (mul_nonneg hr (sq_nonneg _)) (expSlopePsi_pos _).le, fun h ↦ ?_⟩
    rcases eq_or_ne r 0 with rfl | hr0; · exact Prod.ext (by simp [q]) rfl
    have hq2 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
      (expSlopePsi_pos _).ne')).resolve_left hr0)
    exact Prod.ext (by simp [q, hq2]) rfl
  · rw [show q.1 * (q.2 + r * q.1 * expSlopePsi (t * q.1)) - q.2 * q.1 =
      r * q.1 ^ 2 * expSlopePsi (t * q.1) by ring]
    refine ⟨mul_nonneg (mul_nonneg hr (sq_nonneg _)) (expSlopePsi_pos _).le, fun h ↦ ?_⟩
    rcases eq_or_ne r 0 with rfl | hr0; · exact Prod.ext rfl (by simp [q])
    have hq1 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
      (expSlopePsi_pos _).ne')).resolve_left hr0)
    exact Prod.ext rfl (by simp [q, hq1])
/-- A `logHalfStep` orbit starting away from `(0, 0)` never hits `(0, 0)`. -/
theorem logHalfStep_ne_zero (b : Bool) (r : ℝ) (s : ℕ) {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    logHalfStep b r s p ≠ (0, 0) :=
  (logHalfStep_eq_approxHalfStep_one b r s p) ▸ approxHalfStep_ne_zero b r 1 s hp
/-- Each half-step for `r ≥ 0` preserves nonnegative determinant `x_s y_{s+1} - y_s x_{s+1} ≥ 0`. -/
theorem logHalfStep_det {b : Bool} {r : ℝ} (hr : 0 ≤ r) (s : ℕ) (p : ℝ × ℝ) :
    0 ≤ (logHalfStep b r s p).1 * (logHalfStep b r (s + 1) p).2 -
        (logHalfStep b r s p).2 * (logHalfStep b r (s + 1) p).1 ∧
      ((logHalfStep b r s p).1 * (logHalfStep b r (s + 1) p).2 -
        (logHalfStep b r s p).2 * (logHalfStep b r (s + 1) p).1 = 0 →
        logHalfStep b r s p = logHalfStep b r (s + 1) p) := by
  simpa only [logHalfStep_eq_approxHalfStep_one] using approxHalfStep_det hr 1 s p
/-- Polar-angle representation of `logHalfStep b r n (X, X)` via `halfStepAngle b r n X`. -/
theorem halfStepAngle_polar {b : Bool} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {X : ℝ} (hX : X ≠ 0) :
    let q := logHalfStep b r n (X, X); let sgn := if 0 < X then (1 : ℝ) else -1
    q.1 / √(q.1 ^ 2 + q.2 ^ 2) = sgn * cos (π / 4 + halfStepAngle b r n X) ∧
      q.2 / √(q.1 ^ 2 + q.2 ^ 2) = sgn * sin (π / 4 + halfStepAngle b r n X) := by
  have hp0 : (X, X) ≠ (0, 0) := fun h ↦ hX (congrArg Prod.fst h)
  induction n with
  | zero =>
    have hnorm : √(X ^ 2 + X ^ 2) = √2 * |X| := by
      rw [← two_mul, mul_comm, sqrt_mul (sq_nonneg X), sqrt_sq_eq_abs, mul_comm]
    have hsgn : X / (√2 * |X|) = (if 0 < X then (1 : ℝ) else -1) * (√2 / 2) := by
      rcases lt_or_gt_of_ne hX with h | h <;>
        simp only [h, h.not_gt, ↓reduceIte, abs_of_neg, abs_of_pos, neg_one_mul, one_mul]
      · field_simp [h.ne]; rw [sq_sqrt two_pos.le]
      · field_simp [h.ne']; rw [sq_sqrt two_pos.le]
    exact ⟨by simpa [logHalfStep, halfStepAngle, cos_pi_div_four, hnorm] using hsgn,
      by simpa [logHalfStep, halfStepAngle, sin_pi_div_four, hnorm] using hsgn⟩
  | succ m ih =>
    set p := logHalfStep b r m (X, X); set q := logHalfStep b r (m + 1) (X, X)
    set Θ := halfStepAngle b r m X
    have hΘ : halfStepAngle b r (m + 1) X = Θ + stepAngle p q := Finset.sum_range_succ _ m
    have hstep := (stepAngle_step_props (logHalfStep_ne_zero b r m hp0)
      (logHalfStep_ne_zero b r (m + 1) hp0) (logHalfStep_det hr m (X, X)).1
      (logHalfStep_det hr m (X, X)).2).2.2.2
    rcases lt_or_gt_of_ne hX with hneg | hpos
    · obtain ⟨hq1, hq2⟩ := hstep ((π / 4 + Θ) + π)
        (by rw [cos_add_pi]; simpa [hneg.not_gt] using ih.1)
        (by rw [sin_add_pi]; simpa [hneg.not_gt] using ih.2)
      have hang : (π / 4 + Θ + π) + stepAngle p q = (π / 4 + (Θ + stepAngle p q)) + π := by ring
      rw [hang, cos_add_pi] at hq1; rw [hang, sin_add_pi] at hq2
      simpa [hneg.not_gt, hΘ] using ⟨hq1, hq2⟩
    · have h1 := ih.1; have h2 := ih.2; simp only [hpos, ↓reduceIte, one_mul] at h1 h2
      obtain ⟨hq1, hq2⟩ := hstep (π / 4 + Θ) h1 h2; rw [add_assoc (π / 4) Θ] at hq1 hq2
      simpa [hpos, hΘ] using ⟨hq1, hq2⟩
/-- Nonnegativity of cumulative half-step angle `halfStepAngle b r n X` for `r ≥ 0`. -/
theorem halfStepAngle_nonneg {b : Bool} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {X : ℝ} (hX : X ≠ 0) :
    0 ≤ halfStepAngle b r n X :=
  have hp0 : (X, X) ≠ (0, 0) := fun h ↦ hX (congrArg Prod.fst h)
  Finset.sum_nonneg fun s _ ↦ (stepAngle_step_props (logHalfStep_ne_zero b r s hp0)
    (logHalfStep_ne_zero b r (s + 1) hp0) (logHalfStep_det hr s (X, X)).1
    (logHalfStep_det hr s (X, X)).2).1
/-- A logarithmic half-step orbit hits `x = y` iff `halfStepAngle b r n X ∈ π ℕ`. -/
theorem halfStepAngle_diag_iff {b : Bool} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {X : ℝ} (hX : X ≠ 0) :
    (logHalfStep b r n (X, X)).1 = (logHalfStep b r n (X, X)).2 ↔
      ∃ j : ℕ, halfStepAngle b r n X = (j : ℝ) * π := by
  set q := logHalfStep b r n (X, X); set Θ := halfStepAngle b r n X
  have hp0 : (X, X) ≠ (0, 0) := fun h ↦ hX (congrArg Prod.fst h)
  have hnorm := pNorm_pos (logHalfStep_ne_zero b r n hp0)
  obtain ⟨hq1, hq2⟩ := halfStepAngle_polar (b := b) hr n hX
  set sgn : ℝ := if 0 < X then 1 else -1
  have hsgn : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hdiff : cos (π / 4 + Θ) - sin (π / 4 + Θ) = -(√2 * sin Θ) := by
    rw [cos_add, sin_add, cos_pi_div_four, sin_pi_div_four]; ring
  have hsin : q.1 = q.2 ↔ sin Θ = 0 := by
    rw [← div_left_inj₀ hnorm.ne', hq1, hq2, mul_right_inj' hsgn, ← sub_eq_zero, hdiff,
      neg_eq_zero, mul_eq_zero, or_iff_right (sqrt_ne_zero'.mpr two_pos)]
  rw [hsin, sin_eq_zero_iff]; refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  have hk_nn : 0 ≤ k := by
    by_contra hlt; have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    linarith [halfStepAngle_nonneg (b := b) hr n hX, show (k : ℝ) * π < 0 by nlinarith [pi_pos]]
  exact ⟨k.toNat, by rw [← hk]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk_nn).symm⟩
/-- Positive diagonal periodic points `(exp X, exp X)` (`X ≠ 0`) of `singleHumpMapAB 1 r r`
are characterized by `halfStepAngleAB r n X ∈ π ℕ`. -/
theorem singleHumpMapAB_iterate_expCoord_diag_iff_angle (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {X : ℝ} (hX : X ≠ 0) : (singleHumpMapAB 1 r r)^[n] (exp X, exp X) = (exp X, exp X) ↔
      ∃ j : ℕ, halfStepAngleAB r n X = (j : ℝ) * π := by
  rw [show (exp X, exp X) = expCoord (X, X) from rfl, ← expCoord_logHalfStepAB,
    expCoord_injective.eq_iff, logHalfStep_two_mul_eq_iff, halfStepAngle_diag_iff hr n hX]; rfl
/-- Positive diagonal periodic points `(exp X, exp X)` (`X ≠ 0`) of `singleHumpMapBA 1 r r`
are characterized by `halfStepAngleBA r n X ∈ π ℕ`. -/
theorem singleHumpMapBA_iterate_expCoord_diag_iff_angle (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {X : ℝ} (hX : X ≠ 0) : (singleHumpMapBA 1 r r)^[n] (exp X, exp X) = (exp X, exp X) ↔
      ∃ j : ℕ, halfStepAngleBA r n X = (j : ℝ) * π := by
  rw [show (exp X, exp X) = expCoord (X, X) from rfl, ← expCoord_logHalfStepBA,
    expCoord_injective.eq_iff, logHalfStep_two_mul_eq_iff, halfStepAngle_diag_iff hr n hX]; rfl
private lemma halfStepAngle_mul_of_period {b : Bool} {r : ℝ} {g : ℕ} {X : ℝ}
    (hfix : logHalfStep b r (2 * g) (X, X) = (X, X)) (k : ℕ) :
    halfStepAngle b r (k * g) X = (k : ℝ) * halfStepAngle b r g X := by
  have hrev := logHalfStep_rev_of_period hfix
  have h2g : halfStepAngle b r (2 * g) X = 2 * halfStepAngle b r g X := by
    have hsplit : halfStepAngle b r (2 * g) X = halfStepAngle b r g X + ∑ s ∈ range g,
        stepAngle (logHalfStep b r (g + s) (X, X)) (logHalfStep b r (g + s + 1) (X, X)) := by
      unfold halfStepAngle; rw [show 2 * g = g + g by omega, Finset.sum_range_add]
    have hback : ∑ s ∈ range g, stepAngle (logHalfStep b r (g + s) (X, X))
          (logHalfStep b r (g + s + 1) (X, X)) = halfStepAngle b r g X := by
      unfold halfStepAngle; rw [← Finset.sum_range_reflect (fun m ↦
        stepAngle (logHalfStep b r m (X, X)) (logHalfStep b r (m + 1) (X, X))) g]
      refine Finset.sum_congr rfl fun s hs ↦ ?_; have := Finset.mem_range.mp hs
      rw [show g - 1 - s + 1 = g - s by omega, ← stepAngle_swap, ← hrev (g + s) (by omega),
        ← hrev (g + s + 1) (by omega), show 2 * g - (g + s) = g - s by omega,
        show 2 * g - (g + s + 1) = g - 1 - s by omega]; simp only [stepAngle, mul_comm]
    rw [hsplit, hback, two_mul]
  have hadd (m s : ℕ) (hm : logHalfStep b r (2 * g * m) (X, X) = (X, X)) :
      halfStepAngle b r (2 * (g * m) + s) X =
        halfStepAngle b r (2 * g * m) X + halfStepAngle b r s X := by
    unfold halfStepAngle; rw [Finset.sum_range_add, show 2 * (g * m) = 2 * g * m by ring]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [Nat.add_assoc (2 * g * m) j 1, show 2 * g * m = 2 * (g * m) by ring,
        logHalfStep_two_mul_add, logHalfStep_two_mul_add, show 2 * (g * m) = 2 * g * m by ring, hm])
  have hper (m : ℕ) : logHalfStep b r (2 * g * m) (X, X) = (X, X) ∧
      halfStepAngle b r (2 * g * m) X = (2 * (m : ℝ)) * halfStepAngle b r g X := by
    induction m with | zero => simp [halfStepAngle, logHalfStep] | succ m ih =>
      refine ⟨by rw [show 2 * g * (m + 1) = 2 * (g * m) + 2 * g by ring, logHalfStep_two_mul_add,
        show 2 * (g * m) = 2 * g * m by ring, ih.1, hfix], ?_⟩
      rw [show 2 * g * (m + 1) = 2 * (g * m) + 2 * g by ring, hadd m (2 * g) ih.1, ih.2, h2g]
      push_cast; ring
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * m * g = 2 * g * m by ring, (hper m).2]; push_cast; ring
  · rw [show (2 * m + 1) * g = 2 * (g * m) + g by ring, hadd m g (hper m).1, (hper m).2]
    push_cast; ring
private lemma halfStepAngle_minimalPeriod_aux {b : Bool} {n j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {X : ℝ} (hX : X ≠ 0) (hang : halfStepAngle b r n X = (j : ℝ) * π) (hcop : Nat.Coprime j n) :
    ∀ d : ℕ, 1 ≤ d → d < n → logHalfStep b r (2 * d) (X, X) ≠ (X, X) := by
  intro d hd1 hdn hlogd
  have hlogn : logHalfStep b r (2 * n) (X, X) = (X, X) :=
    (logHalfStep_two_mul_eq_iff b r n X).mpr ((halfStepAngle_diag_iff hr n hX).mpr ⟨j, hang⟩)
  set F : ℝ × ℝ → ℝ × ℝ := fun p ↦ logHalfStep b r 2 p
  have hF_it (m : ℕ) (p : ℝ × ℝ) : F^[m] p = logHalfStep b r (2 * m) p := by
    induction m with | zero => rfl | succ m ih =>
      rw [iterate_succ_apply', ih, show 2 * (m + 1) = 2 * m + 2 by omega, logHalfStep_two_mul_add]
  have hfg : logHalfStep b r (2 * Nat.gcd d n) (X, X) = (X, X) := by
    rw [← hF_it]; exact (Function.IsPeriodicPt.gcd (show F^[d] (X, X) = (X, X) by
      rw [hF_it]; exact hlogd) (show F^[n] (X, X) = (X, X) by rw [hF_it]; exact hlogn)).eq
  set g := Nat.gcd d n
  obtain ⟨j', hj'⟩ :=
    (halfStepAngle_diag_iff hr g hX).mp ((logHalfStep_two_mul_eq_iff b r g X).mp hfg)
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right d n
  have hmul := halfStepAngle_mul_of_period hfg k; rw [mul_comm k g, ← hk, hang, hj'] at hmul
  have hjk : (j : ℝ) = ((k * j' : ℕ) : ℝ) :=
    mul_right_cancel₀ pi_ne_zero (by push_cast; linarith [hmul])
  have hk1 : k = 1 := Nat.eq_one_of_dvd_coprimes hcop ⟨j', Nat.cast_inj.mp hjk⟩
    ⟨g, by rw [hk, mul_comm]⟩
  have hglt : g < n := lt_of_le_of_lt (Nat.gcd_le_left n hd1) hdn
  rw [hk1, mul_one] at hk; omega
/-- Coprimality `Nat.Coprime j n` with `halfStepAngleAB r n X = j * π` implies minimal period `n`
for `(exp X, exp X)` under `singleHumpMapAB 1 r r`. -/
theorem halfStepAngleAB_minimalPeriod_of_coprime {n j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {X : ℝ} (hX : X ≠ 0) (hang : halfStepAngleAB r n X = (j : ℝ) * π) (hcop : Nat.Coprime j n) :
    ∀ d : ℕ, 1 ≤ d → d < n → (singleHumpMapAB 1 r r)^[d] (exp X, exp X) ≠ (exp X, exp X) :=
  fun d hd1 hdn heq ↦ halfStepAngle_minimalPeriod_aux hr hX hang hcop d hd1 hdn <|
    expCoord_injective (by rw [expCoord_logHalfStepAB]; exact heq)
/-- Coprimality `Nat.Coprime j n` with `halfStepAngleBA r n X = j * π` implies minimal period `n`
for `(exp X, exp X)` under `singleHumpMapBA 1 r r`. -/
theorem halfStepAngleBA_minimalPeriod_of_coprime {n j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {X : ℝ} (hX : X ≠ 0) (hang : halfStepAngleBA r n X = (j : ℝ) * π) (hcop : Nat.Coprime j n) :
    ∀ d : ℕ, 1 ≤ d → d < n → (singleHumpMapBA 1 r r)^[d] (exp X, exp X) ≠ (exp X, exp X) :=
  fun d hd1 hdn heq ↦ halfStepAngle_minimalPeriod_aux hr hX hang hcop d hd1 hdn <|
    expCoord_injective (by rw [expCoord_logHalfStepBA]; exact heq)
/-- Upper angle bound `halfStepAngle b r n X < π` for sufficiently large positive `X`. -/
theorem halfStepAngle_lt_pi_large_pos {b : Bool} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {X : ℝ}
    (hX : (n : ℝ) * r + 1 ≤ X) : halfStepAngle b r n X < π := by
  have hXpos : 0 < X := by linarith [show (0 : ℝ) ≤ (n : ℝ) * r by positivity]
  have hp0 : (X, X) ≠ (0, 0) := fun h ↦ hXpos.ne' (congrArg Prod.fst h)
  have hy (s : ℕ) : X - (s : ℝ) * r ≤ (logHalfStep b r s (X, X)).2 := by
    induction s with | zero => simp [logHalfStep] | succ k ih =>
      rw [logHalfStep]; unfold logHalfStepAt; push_cast
      by_cases hk : (if b then Even k else Odd k) <;> simp only [hk, ↓reduceIte, logAlphaStep,
        logBetaStep]
      · linarith
      · nlinarith [exp_pos (logHalfStep b r k (X, X)).1]
  have hphi : ∀ s ≤ n, π / 4 + halfStepAngle b r s X ∈ Ioo 0 π := by
    intro s hs
    induction s with
    | zero => simp [halfStepAngle]; constructor <;> linarith [pi_pos]
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      set p := logHalfStep b r k (X, X); set q := logHalfStep b r (k + 1) (X, X)
      have hq := logHalfStep_ne_zero b r (k + 1) hp0
      obtain ⟨hΔ0, hΔpi, _⟩ := stepAngle_step_props (logHalfStep_ne_zero b r k hp0) hq
        (logHalfStep_det hr k (X, X)).1 (logHalfStep_det hr k (X, X)).2
      have hsum : halfStepAngle b r (k + 1) X = halfStepAngle b r k X + stepAngle p q :=
        Finset.sum_range_succ _ k
      have hsin_pos : 0 < sin (π / 4 + halfStepAngle b r (k + 1) X) := by
        have hpol := (halfStepAngle_polar (b := b) hr (k + 1) hXpos.ne').2
        simp only [hXpos, ↓reduceIte, one_mul] at hpol; rw [← hpol]
        have hkr : ((k + 1 : ℕ) : ℝ) * r ≤ (n : ℝ) * r :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hr
        exact div_pos (by linarith [hy (k + 1)]) (pNorm_pos hq)
      refine ⟨by rw [hsum]; linarith, ?_⟩; by_contra hge; push Not at hge
      have h1 : π / 4 + halfStepAngle b r (k + 1) X - 2 * π ≤ 0 := by rw [hsum]; linarith
      have hsin_le := sin_nonpos_of_nonpos_of_neg_pi_le h1 (by linarith)
      rw [sin_sub_two_pi] at hsin_le; linarith
  linarith [(hphi n le_rfl).2, pi_pos]
/-- Upper angle bound `halfStepAngle b r n X < π` for sufficiently negative `X`. -/
theorem halfStepAngle_lt_pi_large_neg {b : Bool} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {X : ℝ}
    (hX : X ≤ -((n : ℝ) * r + 1)) : halfStepAngle b r n X < π := by
  have hXneg : X < 0 := by linarith [show (0 : ℝ) ≤ (n : ℝ) * r by positivity]
  have hp0 : (X, X) ≠ (0, 0) := fun h ↦ hXneg.ne (congrArg Prod.fst h)
  have hx (s : ℕ) : (logHalfStep b r s (X, X)).1 ≤ X + (s : ℝ) * r := by
    induction s with | zero => simp [logHalfStep] | succ k ih =>
      rw [logHalfStep]; unfold logHalfStepAt; push_cast
      by_cases hk : (if b then Even k else Odd k) <;> simp only [hk, ↓reduceIte, logAlphaStep,
        logBetaStep]
      · nlinarith [exp_pos (logHalfStep b r k (X, X)).2]
      · linarith
  have hphi : ∀ s ≤ n, π / 4 + halfStepAngle b r s X ∈ Ioo (-(π / 2)) (π / 2) := by
    intro s hs
    induction s with
    | zero => simp [halfStepAngle]; constructor <;> linarith [pi_pos]
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      set p := logHalfStep b r k (X, X); set q := logHalfStep b r (k + 1) (X, X)
      have hq := logHalfStep_ne_zero b r (k + 1) hp0
      obtain ⟨hΔ0, hΔpi, _⟩ := stepAngle_step_props (logHalfStep_ne_zero b r k hp0) hq
        (logHalfStep_det hr k (X, X)).1 (logHalfStep_det hr k (X, X)).2
      have hsum : halfStepAngle b r (k + 1) X = halfStepAngle b r k X + stepAngle p q :=
        Finset.sum_range_succ _ k
      have hcos_pos : 0 < cos (π / 4 + halfStepAngle b r (k + 1) X) := by
        have hpol := (halfStepAngle_polar (b := b) hr (k + 1) hXneg.ne).1
        simp only [hXneg.not_gt, ↓reduceIte, neg_one_mul] at hpol
        have hkr : ((k + 1 : ℕ) : ℝ) * r ≤ (n : ℝ) * r :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hr
        have hq1_neg : q.1 < 0 := by linarith [hx (k + 1)]
        linarith [div_neg_of_neg_of_pos hq1_neg (pNorm_pos hq)]
      refine ⟨by rw [hsum]; linarith, ?_⟩; by_contra hge; push Not at hge
      linarith [cos_nonpos_of_pi_div_two_le_of_le hge (by rw [hsum]; linarith)]
  linarith [(hphi n le_rfl).2, pi_pos]

end Papers.arxiv_2212_11280
