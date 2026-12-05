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

public import Papers.arxiv_2211_09709.Model
public import Papers.arxiv_2211_09709.ContourDirect
public import Papers.arxiv_2211_09709.ResidueApplications
public import Papers.arxiv_2211_09709.PerturbationApprox
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Parameter-Differentiation Solution for Non-Distinct Speeds (Section 6.2.2)

Formalization of Section 6.2.2 (*"Differentiation respect to parameters"*, Eq. 6.4) of
Kyeong Min Kim, *"Toy model of particle scattering theory"*, `arXiv:2211.09709v1` (2022),
expressing `scatteringWinProb` for arbitrary speed multiplicities via iterated partial derivatives
of a simple-pole kernel sum. All results are proved under standard Lean axioms.

## Main declarations

- **Multiplicity contour representation**:
  `scatteringWinProb_multiplicitySpeedList_eq_contourIntegral`.
- **Kernel differentiation identity**: `iteratedDeriv_one_div_one_sub_mul_pow`,
  `iteratedDeriv_one_div_one_sub_mul`.
- **Parameter-derivative operator**: `partialIteratedDeriv`, `multiIteratedDeriv`,
  `multiIteratedDeriv_succ`, `multiIteratedDeriv_ofReal`.
- **Kernel, residues, and main theorem**: `kernelPhi`, `multiplicityKernelSum`,
  `residue_kernelPhi`, `contourIntegral_kernelPhi_eq_multiplicityKernelSum`,
  `multiIteratedDeriv_contourIntegral_kernelPhi`, `scatteringWinProb_eq_paramDeriv`.
- **Verifications and source discrepancies**: `scatteringWinProb_eq_paramDeriv_example_one_two`,
  `scatteringWinProb_eq_paramDeriv_example_two_one`, `erratum_eq_6_4_missing_y_pow_counterexample`.

## Source correspondence

- Section 6.2.2, Eq. (6.4), line 1: `scatteringWinProb_multiplicitySpeedList_eq_contourIntegral`
  (building on `multiplicitySpeedList` and `multiplicityContourIntegralW` from Section 6.1).
- Section 6.2.2, Eq. (6.4), line 2: `iteratedDeriv_one_div_one_sub_mul_pow`,
  `iteratedDeriv_one_div_one_sub_mul`.
- Section 6.2.2, Eq. (6.4), lines 2–3: `partialIteratedDeriv`, `multiIteratedDeriv`,
  `multiIteratedDeriv_succ`, `multiIteratedDeriv_ofReal`, `kernelPhi`,
  `multiIteratedDeriv_contourIntegral_kernelPhi`.
- Section 6.2.2, Eq. (6.4), lines 4–5: `multiplicityKernelSum`, `residue_kernelPhi`,
  `contourIntegral_kernelPhi_eq_multiplicityKernelSum`, `scatteringWinProb_eq_paramDeriv`,
  `scatteringWinProb_eq_paramDeriv_example_one_two`,
  `scatteringWinProb_eq_paramDeriv_example_two_one`,
  `erratum_eq_6_4_missing_y_pow_counterexample`.

## Formalization Notes

1. Section 6.2.2, Eq. (6.4), lines 2–5: prints `\partial a^{x_i-1}` / `\partial a^{x_l-1}`
   omitting the index `i` / `l` (`\partial a_i^{x_i-1}` / `\partial a_l^{x_l-1}`).
2. Section 6.2.2, Eq. (6.4), line 5: omits the multiplicity exponent `y_j` on
   `\prod_{j=1}^n (a_i / (a_i + b_j))^{y_j}`, printing `\prod_{j=1}^n a_i / (a_i + b_j)`.
   At `m = 1, x = ![2], n = 1, y = ![2], a = ![1], b = ![1]`, the true win probability is `1 / 2`,
   whereas omitting `y_j` yields `3 / 4` (`erratum_eq_6_4_missing_y_pow_counterexample`).
-/

public section

open Complex Metric MeasureTheory Filter Topology
open scoped Real NNReal

namespace Papers.arxiv_2211_09709

noncomputable section

/-! ### Multiplicity-Expanded Lists: Nonemptiness and Product Helpers -/

private lemma multiplicitySpeedList_ne_nil {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    {x : Fin m → ℕ} (hx : ∀ i, 1 ≤ x i) : multiplicitySpeedList a x ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, multiplicitySpeedList_length]
  rcases m with _ | m'
  · exact absurd hm (Nat.lt_irrefl 0)
  · exact lt_of_lt_of_le (hx 0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (0 : Fin (m' + 1))))

private lemma prod_ofFn_multiplicitySpeedList {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (g : ℝ → ℂ) :
    (∏ k : Fin (multiplicitySpeedList a x).length, g ((multiplicitySpeedList a x)[k])) =
      ∏ i : Fin m, g (a i) ^ x i := by
  have hmap :
      List.ofFn (fun k : Fin (multiplicitySpeedList a x).length =>
        g (multiplicitySpeedList a x)[k]) = (multiplicitySpeedList a x).map g :=
    List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
  rw [← List.prod_ofFn, hmap, multiplicitySpeedList_def, List.map_flatMap, List.flatMap_def,
    List.prod_flatten, List.map_map]
  simp_rw [Function.comp_def, List.map_replicate, List.prod_replicate]
  exact (Fin.prod_univ_def (fun i => g (a i) ^ x i)).symm

/-! ### Kernel Differentiation Identity -/

/-- Generalized iterated derivative of the reciprocal power kernel `u ↦ 1 / (1 - u * w) ^ (p + 1)`:
`p! * iteratedDeriv k (u ↦ 1 / (1 - u * w) ^ (p + 1)) a`
`= (p + k)! * w ^ k / (1 - a * w) ^ (p + k + 1)`. -/
theorem iteratedDeriv_one_div_one_sub_mul_pow (k p : ℕ) {w a : ℂ} (haw : 1 - a * w ≠ 0) :
    (p.factorial : ℂ) * iteratedDeriv k (fun u : ℂ => 1 / (1 - u * w) ^ (p + 1)) a =
      ((p + k).factorial : ℂ) * w ^ k / (1 - a * w) ^ (p + k + 1) := by
  induction k generalizing p with
  | zero => simp [div_eq_mul_inv]
  | succ k ih =>
      rw [iteratedDeriv_succ']
      have hev : ∀ᶠ u in 𝓝 a, 1 - u * w ≠ 0 :=
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.eventually_ne haw
      have hderiv : deriv (fun u : ℂ => 1 / (1 - u * w) ^ (p + 1)) =ᶠ[𝓝 a]
          fun u : ℂ => ((p + 1 : ℕ) : ℂ) * w * (1 / (1 - u * w) ^ (p + 2)) := by
        filter_upwards [hev] with u hu
        have hd1 : HasDerivAt (fun v : ℂ => 1 - v * w) (-w) u := by
          simpa using ((hasDerivAt_id u).mul_const w).const_sub 1
        have hd3 := (hasDerivAt_const u (1 : ℂ)).div (hd1.pow (p + 1)) (pow_ne_zero (p + 1) hu)
        change HasDerivAt (fun v : ℂ => 1 / (1 - v * w) ^ (p + 1)) _ u at hd3
        rw [hd3.deriv]
        simp only [Pi.pow_apply, Nat.add_sub_cancel, zero_mul, one_mul, zero_sub]
        rw [show ((1 - u * w) ^ (p + 1)) ^ 2 =
            (1 - u * w) ^ p * (1 - u * w) ^ (p + 2) from by
          rw [← pow_mul, ← pow_add]; congr 1; omega]
        have hp0 : (1 - u * w) ^ p ≠ 0 := pow_ne_zero p hu
        have hp2 : (1 - u * w) ^ (p + 2) ≠ 0 := pow_ne_zero (p + 2) hu
        field_simp [hp0, hp2]
      rw [hderiv.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
      have hih := ih (p + 1)
      rw [show p + 1 + 1 = p + 2 from rfl, show p + 1 + k + 1 = p + (k + 1) + 1 from by omega,
        show p + 1 + k = p + (k + 1) from by omega] at hih
      calc (p.factorial : ℂ) * (((p + 1 : ℕ) : ℂ) * w *
              iteratedDeriv k (fun u : ℂ => 1 / (1 - u * w) ^ (p + 2)) a)
          = w * (((p + 1).factorial : ℂ) *
              iteratedDeriv k (fun u : ℂ => 1 / (1 - u * w) ^ (p + 2)) a) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ = w * (((p + (k + 1)).factorial : ℂ) * w ^ k /
              (1 - a * w) ^ (p + (k + 1) + 1)) := by rw [hih]
        _ = ((p + (k + 1)).factorial : ℂ) * w ^ (k + 1) /
              (1 - a * w) ^ (p + (k + 1) + 1) := by rw [pow_succ]; ring

private lemma iteratedDeriv_one_div_one_sub_mul_of_ne_zero (k : ℕ) {w a : ℂ}
    (haw : 1 - a * w ≠ 0) :
    iteratedDeriv k (fun u : ℂ => 1 / (1 - u * w)) a =
      (k.factorial : ℂ) * w ^ k / (1 - a * w) ^ (k + 1) := by
  simpa using iteratedDeriv_one_div_one_sub_mul_pow k 0 haw

/-- Iterated derivative of the simple-pole factor `u ↦ 1 / (1 - u * w)` at any `a ≠ w⁻¹`. -/
theorem iteratedDeriv_one_div_one_sub_mul (k : ℕ) {w a : ℂ} (ha : a ≠ w⁻¹) :
    iteratedDeriv k (fun u : ℂ => 1 / (1 - u * w)) a =
      (k.factorial : ℂ) * w ^ k / (1 - a * w) ^ (k + 1) := by
  apply iteratedDeriv_one_div_one_sub_mul_of_ne_zero
  by_cases hw : w = 0
  · subst hw; simp
  · intro heq; apply ha
    have haw1 : a * w = 1 := by linear_combination -heq
    rw [show a = (a * w) * w⁻¹ from by field_simp [hw], haw1, one_mul]

/-! ### Iterated Partial-Derivative Operator -/

/-- Partial `k`-th derivative of `f : (Fin m → ℝ) → E` with respect to coordinate `i`. -/
def partialIteratedDeriv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin m) (k : ℕ) (f : (Fin m → ℝ) → E) (a : Fin m → ℝ) : E :=
  iteratedDeriv k (fun u : ℝ => f (Function.update a i u)) (a i)

/-- Definitional equation for `partialIteratedDeriv`. -/
theorem partialIteratedDeriv_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin m) (k : ℕ) (f : (Fin m → ℝ) → E) (a : Fin m → ℝ) :
    partialIteratedDeriv i k f a =
      iteratedDeriv k (fun u : ℝ => f (Function.update a i u)) (a i) := by
  rw [partialIteratedDeriv]

/-- Zeroth partial derivative of `f` with respect to coordinate `i` equals `f`. -/
@[simp]
theorem partialIteratedDeriv_zero {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin m) (f : (Fin m → ℝ) → E) (a : Fin m → ℝ) :
    partialIteratedDeriv i 0 f a = f a := by simp [partialIteratedDeriv_def]

/-- Successor recurrence `partialIteratedDeriv i (k + 1) = partialIteratedDeriv i 1 ∘ ...`. -/
theorem partialIteratedDeriv_succ {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin m) (k : ℕ) (f : (Fin m → ℝ) → E) (a : Fin m → ℝ) :
    partialIteratedDeriv i (k + 1) f a =
      partialIteratedDeriv i 1 (partialIteratedDeriv i k f) a := by
  simp only [partialIteratedDeriv_def, iteratedDeriv_succ]
  congr 1; ext u; simp [Function.update_idem]

/-- Inner-first successor recurrence for `partialIteratedDeriv`. -/
theorem partialIteratedDeriv_succ' {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin m) (k : ℕ) (f : (Fin m → ℝ) → E) (a : Fin m → ℝ) :
    partialIteratedDeriv i (k + 1) f a =
      partialIteratedDeriv i k (partialIteratedDeriv i 1 f) a := by
  rw [partialIteratedDeriv_def, partialIteratedDeriv_def, iteratedDeriv_succ']
  congr 1; ext u
  rw [partialIteratedDeriv_def, iteratedDeriv_one, Function.update_self]
  congr 1; ext v; simp [Function.update_idem]

private lemma deriv_ofReal_comp (h : ℝ → ℝ) (u : ℝ) :
    deriv (fun x : ℝ => (h x : ℂ)) u = ((deriv h u : ℝ) : ℂ) := by
  by_cases hd : DifferentiableAt ℝ h u
  · exact hd.hasDerivAt.ofReal_comp.deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun x : ℝ => (h x : ℂ)) u := fun hc =>
      hd (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp u hc)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal_comp (k : ℕ) (h : ℝ → ℝ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ => (h x : ℂ)) u = ((iteratedDeriv k h u : ℝ) : ℂ) := by
  induction k generalizing h u with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      rw [show (iteratedDeriv k fun x : ℝ => (h x : ℂ)) =
          fun x : ℝ => ((iteratedDeriv k h x : ℝ) : ℂ) from funext (ih h)]
      exact deriv_ofReal_comp (iteratedDeriv k h) u

private lemma partialIteratedDeriv_const_mul {m : ℕ} (i : Fin m) (k : ℕ) (c : ℂ)
    (f : (Fin m → ℝ) → ℂ) (a : Fin m → ℝ) :
    partialIteratedDeriv i k (fun a' => c * f a') a = c * partialIteratedDeriv i k f a := by
  simp only [partialIteratedDeriv_def, iteratedDeriv_const_mul_field]

private lemma partialIteratedDeriv_congr_of_nhds {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {i : Fin m} {k : ℕ} {f g : (Fin m → ℝ) → E} {a : Fin m → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hai : a i ∈ s)
    (hfg : ∀ u ∈ s, f (Function.update a i u) = g (Function.update a i u)) :
    partialIteratedDeriv i k f a = partialIteratedDeriv i k g a := by
  rw [partialIteratedDeriv_def, partialIteratedDeriv_def]
  have hev : (fun u : ℝ => f (Function.update a i u)) =ᶠ[𝓝 (a i)]
      fun u : ℝ => g (Function.update a i u) :=
    Filter.eventually_of_mem (hs.mem_nhds hai) hfg
  exact hev.iteratedDeriv_eq k

/-- Multi-parameter iterated partial-derivative operator applying `∂^{k l} / ∂ a_l^{k l}` for
every coordinate `l : Fin m`. -/
def multiIteratedDeriv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin m → ℕ) (f : (Fin m → ℝ) → E) (a : Fin m → ℝ) : E :=
  ((List.finRange m).foldr (fun i g => partialIteratedDeriv i (k i) g) f) a

/-- Definitional equation for `multiIteratedDeriv`. -/
theorem multiIteratedDeriv_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin m → ℕ) (f : (Fin m → ℝ) → E) (a : Fin m → ℝ) :
    multiIteratedDeriv k f a =
      ((List.finRange m).foldr (fun i g => partialIteratedDeriv i (k i) g) f) a := by
  rw [multiIteratedDeriv]

/-- In dimension `0`, `multiIteratedDeriv` is the identity operator. -/
@[simp]
theorem multiIteratedDeriv_zero_dim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin 0 → ℕ) (f : (Fin 0 → ℝ) → E) (a : Fin 0 → ℝ) :
    multiIteratedDeriv k f a = f a := by
  rw [multiIteratedDeriv_def, List.finRange_zero, List.foldr_nil]

private lemma foldr_map_succ {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin (m + 1) → ℕ) (ls : List (Fin m)) (f : (Fin (m + 1) → ℝ) → E) (u : ℝ)
    (tail : Fin m → ℝ) :
    ((ls.map Fin.succ).foldr (fun i g => partialIteratedDeriv i (k i) g) f) (Fin.cons u tail) =
      (ls.foldr (fun i g => partialIteratedDeriv i (k (Fin.succ i)) g)
        (fun t => f (Fin.cons u t))) tail := by
  induction ls generalizing f tail with
  | nil => rfl
  | cons j js ih =>
      simp only [List.map_cons, List.foldr_cons, partialIteratedDeriv_def, Fin.cons_succ]
      congr 1; ext v
      rw [← Fin.cons_update]
      exact ih f (Function.update tail j v)

/-- Inductive recurrence for `multiIteratedDeriv` in dimension `m + 1`. -/
theorem multiIteratedDeriv_succ {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin (m + 1) → ℕ) (f : (Fin (m + 1) → ℝ) → E) (a : Fin (m + 1) → ℝ) :
    multiIteratedDeriv k f a =
      iteratedDeriv (k 0) (fun u : ℝ =>
        multiIteratedDeriv (k ∘ Fin.succ) (fun tail => f (Fin.cons u tail)) (Fin.tail a))
        (a 0) := by
  rw [multiIteratedDeriv_def, List.finRange_succ, List.foldr_cons, partialIteratedDeriv_def]
  congr 1; ext u
  have hupd : Function.update a 0 u = Fin.cons u (Fin.tail a) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
  rw [hupd, foldr_map_succ k (List.finRange m) f u (Fin.tail a), multiIteratedDeriv_def]
  rfl

/-- Applying `multiIteratedDeriv` with zero derivative orders at every coordinate returns `f a`. -/
@[simp]
theorem multiIteratedDeriv_zero_order {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin m → ℝ) → E) (a : Fin m → ℝ) :
    multiIteratedDeriv (fun _ => 0) f a = f a := by
  induction m with
  | zero => rw [multiIteratedDeriv_zero_dim]
  | succ m ih => rw [multiIteratedDeriv_succ]; simp [ih, Function.comp_def, Fin.cons_self_tail]

/-- Real-to-complex coercion commutes with `multiIteratedDeriv`. -/
theorem multiIteratedDeriv_ofReal {m : ℕ} (k : Fin m → ℕ) (f : (Fin m → ℝ) → ℝ)
    (a : Fin m → ℝ) :
    ((multiIteratedDeriv k f a : ℝ) : ℂ) =
      multiIteratedDeriv k (fun a' => (f a' : ℂ)) a := by
  induction m with
  | zero => simp [multiIteratedDeriv_zero_dim]
  | succ m ih =>
      rw [multiIteratedDeriv_succ, multiIteratedDeriv_succ, ← iteratedDeriv_ofReal_comp]
      congr 1; ext u; exact ih (k ∘ Fin.succ) (fun tail => f (Fin.cons u tail)) (Fin.tail a)

private lemma multiIteratedDeriv_const_mul {m : ℕ} (k : Fin m → ℕ) (c : ℂ)
    (f : (Fin m → ℝ) → ℂ) (a : Fin m → ℝ) :
    multiIteratedDeriv k (fun a' => c * f a') a = c * multiIteratedDeriv k f a := by
  have hls : ∀ (ls : List (Fin m)) (g : (Fin m → ℝ) → ℂ) (a' : Fin m → ℝ),
      (ls.foldr (fun i h => partialIteratedDeriv i (k i) h) (fun x => c * g x)) a' =
        c * (ls.foldr (fun i h => partialIteratedDeriv i (k i) h) g) a' := by
    intro ls g; induction ls with
    | nil => intro a'; rfl
    | cons i is ih =>
        intro a'; simp only [List.foldr_cons]
        rw [show (is.foldr (fun i h => partialIteratedDeriv i (k i) h) fun x => c * g x) =
            fun x => c * (is.foldr (fun i h => partialIteratedDeriv i (k i) h) g) x from
          funext ih, partialIteratedDeriv_const_mul]
  exact hls (List.finRange m) f a

private lemma multiIteratedDeriv_congr_box {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : Fin m → ℕ) {f g : (Fin m → ℝ) → E} {a₀ : Fin m → ℝ} {δ : ℝ}
    (hfg : ∀ a' : Fin m → ℝ, (∀ r, dist (a' r) (a₀ r) < δ) → f a' = g a') :
    ∀ a' : Fin m → ℝ, (∀ r, dist (a' r) (a₀ r) < δ) →
      multiIteratedDeriv k f a' = multiIteratedDeriv k g a' := by
  have hls : ∀ (ls : List (Fin m)), ∀ a' : Fin m → ℝ, (∀ r, dist (a' r) (a₀ r) < δ) →
      (ls.foldr (fun i h => partialIteratedDeriv i (k i) h) f) a' =
        (ls.foldr (fun i h => partialIteratedDeriv i (k i) h) g) a' := by
    intro ls; induction ls with
    | nil => exact hfg
    | cons i is ih =>
        intro a' ha'; simp only [List.foldr_cons]
        refine partialIteratedDeriv_congr_of_nhds Metric.isOpen_ball (ha' i) fun u hu => ?_
        exact ih (Function.update a' i u) fun r => by
          by_cases hri : r = i <;> [subst hri; skip] <;> simp_all [Function.update_of_ne]
  intro a' ha'
  rw [multiIteratedDeriv_def, multiIteratedDeriv_def]
  exact hls (List.finRange m) a' ha'

/-! ### Kernel Function, Residues, and Contour Differentiation -/

private def multiplicityKernelIntegrand {m n : ℕ} (x : Fin m → ℕ) (b : Fin n → ℝ)
    (y : Fin n → ℕ) (p : Fin m → ℕ) (a : Fin m → ℝ) (w : ℂ) : ℂ :=
  w ^ ((m : ℤ) - 1 - ∑ i : Fin m, (x i : ℤ) + ∑ i : Fin m, (p i : ℤ)) *
    (∏ i : Fin m, 1 / (1 - (a i : ℂ) * w) ^ (p i + 1)) *
    (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j)

private lemma multiplicityKernelIntegrand_def {m n : ℕ} (x : Fin m → ℕ) (b : Fin n → ℝ)
    (y : Fin n → ℕ) (p : Fin m → ℕ) (a : Fin m → ℝ) (w : ℂ) :
    multiplicityKernelIntegrand x b y p a w =
      w ^ ((m : ℤ) - 1 - ∑ i : Fin m, (x i : ℤ) + ∑ i : Fin m, (p i : ℤ)) *
        (∏ i : Fin m, 1 / (1 - (a i : ℂ) * w) ^ (p i + 1)) *
        (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j) := by
  rw [multiplicityKernelIntegrand]

/-- Rational simple-pole kernel
`Φ(w) = w ^ (m - 1 - ∑ x_i) * (∏ i, 1 / (1 - a_i * w)) * (∏ j, 1 / (1 + b_j * w) ^ y_j)`
whose iterated parameter derivatives recover the multiplicity contour integrand. -/
def kernelPhi {m n : ℕ} (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ)
    (a : Fin m → ℝ) (w : ℂ) : ℂ :=
  w ^ ((m : ℤ) - 1 - ∑ i : Fin m, (x i : ℤ)) *
    (∏ i : Fin m, 1 / (1 - (a i : ℂ) * w)) *
    (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j)

/-- Definitional equation for `kernelPhi`. -/
theorem kernelPhi_def {m n : ℕ} (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ)
    (a : Fin m → ℝ) (w : ℂ) :
    kernelPhi x b y a w =
      w ^ ((m : ℤ) - 1 - ∑ i : Fin m, (x i : ℤ)) *
        (∏ i : Fin m, 1 / (1 - (a i : ℂ) * w)) *
        (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j) := by
  rw [kernelPhi]

private lemma multiplicityKernelIntegrand_zero {m n : ℕ} (x : Fin m → ℕ) (b : Fin n → ℝ)
    (y : Fin n → ℕ) (a : Fin m → ℝ) (w : ℂ) :
    multiplicityKernelIntegrand x b y 0 a w = kernelPhi x b y a w := by
  simp [multiplicityKernelIntegrand_def, kernelPhi_def]

private lemma multiplicityKernelIntegrand_sub_one {m n : ℕ} (x : Fin m → ℕ) (b : Fin n → ℝ)
    (y : Fin n → ℕ) (hx : ∀ i, 1 ≤ x i) (a : Fin m → ℝ) (w : ℂ) :
    multiplicityKernelIntegrand x b y (fun i => x i - 1) a w =
      (∏ i : Fin m, 1 / (1 - (a i : ℂ) * w) ^ x i) *
        (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j) * (1 / w) := by
  rw [multiplicityKernelIntegrand_def]
  have hsum : ∑ i : Fin m, ((x i - 1 : ℕ) : ℤ) = (∑ i : Fin m, (x i : ℤ)) - m := by
    have hpt : ∀ i : Fin m, ((x i - 1 : ℕ) : ℤ) = (x i : ℤ) - 1 := fun i =>
      by exact_mod_cast Nat.cast_sub (hx i)
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum, show (m : ℤ) - 1 - ∑ i : Fin m, (x i : ℤ) + (∑ i : Fin m, (x i : ℤ) - m) = -1
      from by ring, zpow_neg_one, ← one_div]
  rw [Finset.prod_congr rfl fun i _ => by rw [Nat.sub_add_cancel (hx i)]]; ring

/-- Simple-pole residue sum
`∑ i, a_i ^ (∑ x_k - m) * (∏_{k ≠ i} a_i / (a_i - a_k)) * (∏ j, (a_i / (a_i + b_j)) ^ y_j)`
evaluating the `A`-pole contour integral of `kernelPhi`. -/
def multiplicityKernelSum {m n : ℕ} (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ)
    (a : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m,
    (a i) ^ (∑ k : Fin m, (x k : ℤ) - (m : ℤ)) *
      (∏ k ∈ Finset.univ.erase i, a i / (a i - a k)) *
      (∏ j : Fin n, (a i / (a i + b j)) ^ y j)

/-- Definitional equation for `multiplicityKernelSum`. -/
theorem multiplicityKernelSum_def {m n : ℕ} (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ)
    (a : Fin m → ℝ) :
    multiplicityKernelSum x b y a =
      ∑ i : Fin m,
        (a i) ^ (∑ k : Fin m, (x k : ℤ) - (m : ℤ)) *
          (∏ k ∈ Finset.univ.erase i, a i / (a i - a k)) *
          (∏ j : Fin n, (a i / (a i + b j)) ^ y j) := by
  rw [multiplicityKernelSum]

private lemma meromorphicAt_fin_prod {m : ℕ} (f : Fin m → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i, MeromorphicAt (f i) z₀) : MeromorphicAt (fun z => ∏ i, f i z) z₀ := by
  induction m with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact analyticAt_const.meromorphicAt
  | succ m ih => simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih _ fun i => hf i.succ)

private lemma analyticAt_fin_prod {m : ℕ} (f : Fin m → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) z₀) : AnalyticAt ℂ (fun z => ∏ i, f i z) z₀ := by
  induction m with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact analyticAt_const
  | succ m ih => simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih _ fun i => hf i.succ)

private lemma continuousAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) z₀) : ContinuousAt (fun z => ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma eq_inv_of_one_sub_mul {x : ℝ} {w : ℂ} (hx : (x : ℂ) ≠ 0) (h : 1 - x * w = 0) :
    w = (x : ℂ)⁻¹ := by
  have h1 : (x : ℂ) * w = 1 := by linear_combination -h
  rw [show w = (x : ℂ)⁻¹ * ((x : ℂ) * w) from by field_simp [hx], h1, mul_one]

private lemma eq_neg_inv_of_one_add_mul {y : ℝ} {w : ℂ} (hy : (y : ℂ) ≠ 0) (h : 1 + y * w = 0) :
    w = -(y : ℂ)⁻¹ := by
  have h1 : (y : ℂ) * w = -1 := by linear_combination h
  rw [show w = (y : ℂ)⁻¹ * ((y : ℂ) * w) from by field_simp [hy], h1]; ring

private lemma meromorphicOn_multiplicityKernelIntegrand {m n : ℕ} (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (p : Fin m → ℕ) (a : Fin m → ℝ) :
    MeromorphicOn (multiplicityKernelIntegrand x b y p a) Set.univ := by
  rw [show multiplicityKernelIntegrand x b y p a = _ from
    funext (multiplicityKernelIntegrand_def x b y p a)]
  intro w _
  refine ((analyticAt_id.meromorphicAt.zpow _).mul
    (meromorphicAt_fin_prod _ w fun i => analyticAt_const.meromorphicAt.div
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow _).meromorphicAt)).mul
    (meromorphicAt_fin_prod _ w fun j => analyticAt_const.meromorphicAt.div
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).pow _).meromorphicAt)

private lemma analyticAt_multiplicityKernelIntegrand {m n : ℕ} (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (p : Fin m → ℕ) (a : Fin m → ℝ) {w : ℂ}
    (hw0 : w ≠ 0) (ha : ∀ i, w ≠ (a i : ℂ)⁻¹)
    (hb : ∀ j, y j ≠ 0 → w ≠ -(b j : ℂ)⁻¹) :
    AnalyticAt ℂ (multiplicityKernelIntegrand x b y p a) w := by
  rw [show multiplicityKernelIntegrand x b y p a = _ from
    funext (multiplicityKernelIntegrand_def x b y p a)]
  refine ((analyticAt_id.zpow hw0).mul (analyticAt_fin_prod _ w fun i => ?_)).mul
    (analyticAt_fin_prod _ w fun j => ?_)
  · refine analyticAt_const.div
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow _) (pow_ne_zero _ ?_)
    intro heq; by_cases hai : (a i : ℂ) = 0
    · simp [hai] at heq
    · exact ha i (eq_inv_of_one_sub_mul hai heq)
  · by_cases hy : y j = 0
    · simp only [hy, pow_zero, div_one]; exact analyticAt_const
    · refine analyticAt_const.div
        ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).pow _) (pow_ne_zero _ ?_)
      intro heq; by_cases hbj : (b j : ℂ) = 0
      · simp [hbj] at heq
      · exact hb j hy (eq_neg_inv_of_one_add_mul hbj heq)

private lemma circleIntegral_multiplicityKernelIntegrand_eq_sum {m n : ℕ} (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (p : Fin m → ℕ) (a : Fin m → ℝ) (c : ℂ) {R : ℝ}
    (hR : 0 < R) (U : Finset ℂ) (hU : ∀ s ∈ U, s ∈ Metric.ball c R)
    (h0 : (0 : ℂ) ∈ Metric.closedBall c R → (0 : ℂ) ∈ U)
    (ha : ∀ i, (a i : ℂ)⁻¹ ∈ Metric.closedBall c R → (a i : ℂ)⁻¹ ∈ U)
    (hb : ∀ j, y j ≠ 0 → -(b j : ℂ)⁻¹ ∈ Metric.closedBall c R → -(b j : ℂ)⁻¹ ∈ U) :
    ∮ w in C(c, R), multiplicityKernelIntegrand x b y p a w =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ s ∈ U, TauCeti.Contour.residue (multiplicityKernelIntegrand x b y p a) s := by
  refine TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR U
    (fun w _ => meromorphicOn_multiplicityKernelIntegrand x b y p a w (Set.mem_univ w)) hU ?_
  intro w hw hneg; by_contra hwU
  exact absurd (analyticAt_multiplicityKernelIntegrand x b y p a
    (fun h => by subst h; exact hwU (h0 hw))
    (fun i h => by subst h; exact hwU (ha i hw))
    (fun j hy h => by subst h; exact hwU (hb j hy hw))).meromorphicOrderAt_nonneg (not_le.mpr hneg)

private lemma contourIntegralW_empty_right {m n : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ) (ha : ∀ i, 0 < a i) (hx : ∀ i, 1 ≤ x i)
    (hy0 : ∀ j, y j = 0) {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ w in C(c, R), (∏ i : Fin m, 1 / (1 - (a i : ℂ) * w) ^ x i) *
          (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j) * (1 / w) = 1 := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  rw [IsAPoleCircleW_def] at hc; rcases hc with ⟨hR, ha_ball, h0_out, hb_out⟩
  let p : Fin (m' + 1) → ℕ := fun i => x i - 1
  have hfun : (fun w : ℂ => (∏ i, 1 / (1 - (a i : ℂ) * w) ^ x i) *
      (∏ j, 1 / (1 + (b j : ℂ) * w) ^ y j) * (1 / w)) =
      multiplicityKernelIntegrand x b y p a :=
    funext fun w => (multiplicityKernelIntegrand_sub_one x b y hx a w).symm
  let S : Finset ℂ := Finset.univ.image fun i : Fin (m' + 1) => (a i : ℂ)⁻¹
  have hS_int := circleIntegral_multiplicityKernelIntegrand_eq_sum x b y p a c hR S
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_ball i)
    (fun h => absurd h h0_out) (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    (fun j _ h => absurd h (hb_out j))
  let Rbig : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m' + 1) => (a i)⁻¹) + 1
  have hRbig : 0 < Rbig := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (m' + 1) => (a i)⁻¹)
    have : 0 < (a i₀)⁻¹ := inv_pos.mpr (ha i₀); dsimp only [Rbig]; linarith
  have ha_big : ∀ i : Fin (m' + 1), (a i : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) Rbig := fun i => by
    rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ha i)]
    have := Finset.le_sup' (fun k : Fin (m' + 1) => (a k)⁻¹) (Finset.mem_univ i)
    dsimp only [Rbig]; linarith
  have hM : 0 < (multiplicitySpeedList a x).length :=
    List.length_pos_iff_ne_nil.mpr (multiplicitySpeedList_ne_nil (Nat.succ_pos m') a hx)
  obtain ⟨M', hMM'⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  let c₀ : Fin (M' + 1) → ℝ := fun k => -(multiplicitySpeedList a x)[k.cast hMM'.symm]
  have hbig_zero := lemma_4_2_1_circleIntegral_eq_zero c₀
    (fun k => neg_ne_zero.mpr (multiplicitySpeedList_pos x ha _ (List.getElem_mem _)).ne')
    (z₀ := 0) hRbig (by simp [hRbig]) (fun k => by
      obtain ⟨i, _, hi⟩ :=
        (mem_multiplicitySpeedList a x _).mp (List.getElem_mem (k.cast hMM'.symm).isLt)
      have hc₀ : c₀ k = -a i := by dsimp only [c₀, Fin.getElem_fin]; rw [hi]
      simpa [hc₀] using ha_big i)
  have hby1 : ∀ w : ℂ, (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w) ^ y j) = 1 := fun w =>
    Finset.prod_eq_one fun j _ => by simp [hy0 j]
  have hbig_val : ∮ w in C(0, Rbig), multiplicityKernelIntegrand x b y p a w = 0 := by
    rw [circleIntegral.integral_congr hRbig.le fun w _ => ?_]
    · exact (mul_eq_zero.mp hbig_zero).resolve_left (by simp)
    · rw [multiplicityKernelIntegrand_sub_one x b y hx a w, hby1 w, mul_one]
      have hcast : (∏ k : Fin (M' + 1), (1 : ℂ) / (1 + (c₀ k : ℂ) * w)) =
          ∏ k : Fin (multiplicitySpeedList a x).length,
            (1 : ℂ) / (1 - ((multiplicitySpeedList a x)[k] : ℂ) * w) :=
        Fintype.prod_equiv (finCongr hMM'.symm) _ _ fun k => by
          have hck : c₀ k = -(multiplicitySpeedList a x)[finCongr hMM'.symm k] := rfl
          rw [hck, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      rw [hcast, prod_ofFn_multiplicitySpeedList a x (fun r => 1 / (1 - (r : ℂ) * w))]
      simp only [one_div_pow]; ring
  have hres0 : TauCeti.Contour.residue (multiplicityKernelIntegrand x b y p a) 0 = 1 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      (meromorphicOn_multiplicityKernelIntegrand x b y p a 0 (Set.mem_univ 0)) ?_
    have heq : (fun w : ℂ => (w - 0) * multiplicityKernelIntegrand x b y p a w) =ᶠ[𝓝[≠] 0]
        fun w : ℂ => ∏ i : Fin (m' + 1), 1 / (1 - (a i : ℂ) * w) ^ x i := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : w ≠ 0 := hw
      rw [multiplicityKernelIntegrand_sub_one x b y hx a w, hby1 w, mul_one, sub_zero]
      field_simp [hw0]
    rw [tendsto_congr' heq]
    have hcont : ContinuousAt (fun w : ℂ => ∏ i : Fin (m' + 1), 1 / (1 - (a i : ℂ) * w) ^ x i)
        0 := by fun_prop (disch := simp)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h0_notS : (0 : ℂ) ∉ S := fun h0 => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ha i).ne') hi
  have hbig_res := circleIntegral_multiplicityKernelIntegrand_eq_sum x b y p a 0 hRbig
    (insert (0 : ℂ) S)
    (fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · simp [hRbig]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_big i)
    (fun _ => Finset.mem_insert_self 0 S)
    (fun i _ => Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    (fun j hy _ => absurd (hy0 j) hy)
  rw [hbig_val, Finset.sum_insert h0_notS, hres0] at hbig_res
  have hsum_neg :
      ∑ s ∈ S, TauCeti.Contour.residue (multiplicityKernelIntegrand x b y p a) s = -1 := by
    have hz := (mul_eq_zero.mp hbig_res.symm).resolve_left Complex.two_pi_I_ne_zero
    linear_combination hz
  rw [hfun, hS_int, hsum_neg]; field_simp [Complex.two_pi_I_ne_zero]

/-- Contour-integral representation of `scatteringWinProb` for multiplicity-expanded speed lists
`multiplicitySpeedList a x` and `multiplicitySpeedList b y` over any `A`-pole circle
`IsAPoleCircleW a b c R`. -/
theorem scatteringWinProb_multiplicitySpeedList_eq_contourIntegral {m n : ℕ} (hm : 0 < m)
    {a : Fin m → ℝ} {x : Fin m → ℕ} {b : Fin n → ℝ} {y : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hx : ∀ i, 1 ≤ x i) (hb : ∀ j, 0 < b j) {c : ℂ} {R : ℝ}
    (hc : IsAPoleCircleW a b c R) :
    (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ w in C(c, R),
          (∏ i : Fin m, 1 / (1 - (a i : ℂ) * w) ^ x i) *
            (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j) * (1 / w) := by
  rcases Nat.eq_zero_or_pos (∑ j : Fin n, y j) with hN | hN
  · have hy0 : ∀ j, y j = 0 :=
      fun j => Finset.sum_eq_zero_iff.mp hN j (Finset.mem_univ j)
    have hb_nil : multiplicitySpeedList b y = [] :=
      List.eq_nil_of_length_eq_zero (by rw [multiplicitySpeedList_length]; exact hN)
    have hwin : scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) = 1 := by
      rw [hb_nil]
      cases hL : multiplicitySpeedList a x with
      | nil => exact absurd hL (multiplicitySpeedList_ne_nil hm a hx)
      | cons hd tl => exact scatteringWinProb_cons_nil hd tl
    rw [hwin, Complex.ofReal_one]
    exact (contourIntegralW_empty_right hm a x b y ha hx hy0 hc).symm
  · have hM : 0 < ∑ i : Fin m, x i := by
      rw [← multiplicitySpeedList_length a x, List.length_pos_iff_ne_nil]
      exact multiplicitySpeedList_ne_nil hm a hx
    rw [multiplicityContourIntegralW a x b y hM hN ha hb hc]
    congr 1
    refine circleIntegral.integral_congr hc.1.le fun w _ => ?_
    rw [multiplicityIntegrandW_def]
    simp only [one_div_pow]

/-- Simple-pole residue of `kernelPhi` at `w = (a i)⁻¹` when `a` is injective and speeds are
positive. -/
theorem residue_kernelPhi {m n : ℕ} {x : Fin m → ℕ} {b : Fin n → ℝ} {y : Fin n → ℕ}
    {a : Fin m → ℝ} (ha_inj : Function.Injective a) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (i : Fin m) :
    TauCeti.Contour.residue (kernelPhi x b y a) (a i : ℂ)⁻¹ =
      -(((a i : ℂ) ^ (∑ k : Fin m, (x k : ℤ) - (m : ℤ))) *
        (∏ k ∈ Finset.univ.erase i, (a i : ℂ) / ((a i : ℂ) - (a k : ℂ))) *
        (∏ j : Fin n, ((a i : ℂ) / ((a i : ℂ) + (b j : ℂ))) ^ y j)) := by
  let w₀ : ℂ := (a i : ℂ)⁻¹
  have hai : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i).ne'
  have hw₀ : w₀ ≠ 0 := inv_ne_zero hai
  have hm_mero : MeromorphicAt (kernelPhi x b y a) w₀ := by
    have hfun : kernelPhi x b y a = multiplicityKernelIntegrand x b y 0 a :=
      funext fun w => (multiplicityKernelIntegrand_zero x b y a w).symm
    rw [hfun]
    exact meromorphicOn_multiplicityKernelIntegrand x b y 0 a w₀ (Set.mem_univ w₀)
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm_mero ?_
  have heq : (fun w : ℂ => (w - w₀) * kernelPhi x b y a w) =ᶠ[𝓝[≠] w₀]
      fun w : ℂ => -(a i : ℂ)⁻¹ * w ^ ((m : ℤ) - 1 - ∑ k : Fin m, (x k : ℤ)) *
        (∏ k ∈ Finset.univ.erase i, (1 : ℂ) / (1 - (a k : ℂ) * w)) *
        (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w) ^ y j) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hww₀ : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
    have hfac : 1 - (a i : ℂ) * w = -(a i : ℂ) * (w - w₀) := by
      simp only [w₀]; field_simp [hai]; ring
    rw [kernelPhi_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hfac]
    field_simp [hww₀, hai]
  rw [tendsto_congr' heq]
  have ha_ne : ∀ k ∈ Finset.univ.erase i, 1 - (a k : ℂ) * w₀ ≠ 0 := fun k hk => by
    have hd : (a i : ℂ) - (a k : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hk (ha_inj h).symm
    rw [show 1 - (a k : ℂ) * w₀ = ((a i : ℂ) - (a k : ℂ)) / (a i : ℂ) from by
      simp only [w₀]; field_simp [hai]]; exact div_ne_zero hd hai
  have hb_ne : ∀ j : Fin n, 1 + (b j : ℂ) * w₀ ≠ 0 := fun j => by
    have hs : (a i : ℂ) + (b j : ℂ) ≠ 0 := by exact_mod_cast (add_pos (ha i) (hb j)).ne'
    rw [show 1 + (b j : ℂ) * w₀ = ((a i : ℂ) + (b j : ℂ)) / (a i : ℂ) from by
      simp only [w₀]; field_simp [hai]]; exact div_ne_zero hs hai
  have hcont : ContinuousAt (fun w : ℂ => -(a i : ℂ)⁻¹ *
      w ^ ((m : ℤ) - 1 - ∑ k : Fin m, (x k : ℤ)) *
      (∏ k ∈ Finset.univ.erase i, (1 : ℂ) / (1 - (a k : ℂ) * w)) *
      (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w) ^ y j)) w₀ :=
    (((continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl hw₀))).mul
      (continuousAt_finset_prod _ _ w₀ fun k hk =>
        continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (ha_ne k hk))).mul (continuousAt_finset_prod _ _ w₀ fun j _ =>
      continuousAt_const.div
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow _)
        (pow_ne_zero _ (hb_ne j))))
  have hpow : -(a i : ℂ)⁻¹ * w₀ ^ ((m : ℤ) - 1 - ∑ k : Fin m, (x k : ℤ)) =
      -((a i : ℂ) ^ (∑ k : Fin m, (x k : ℤ) - (m : ℤ))) := by
    rw [show w₀ = (a i : ℂ) ^ (-1 : ℤ) from (zpow_neg_one _).symm, ← zpow_mul,
      show -(a i : ℂ)⁻¹ = -((a i : ℂ) ^ (-1 : ℤ)) from by rw [zpow_neg_one],
      neg_mul, ← zpow_add₀ hai]; congr 2; ring
  have hA : ∏ k ∈ Finset.univ.erase i, (1 : ℂ) / (1 - (a k : ℂ) * w₀) =
      ∏ k ∈ Finset.univ.erase i, (a i : ℂ) / ((a i : ℂ) - (a k : ℂ)) :=
    Finset.prod_congr rfl fun k hk => by
      have := ha_ne k hk; simp only [w₀] at this ⊢; field_simp [hai]
  have hB : ∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w₀) ^ y j =
      ∏ j : Fin n, ((a i : ℂ) / ((a i : ℂ) + (b j : ℂ))) ^ y j :=
    Finset.prod_congr rfl fun j _ => by
      have := hb_ne j
      simp only [w₀] at this ⊢
      rw [one_div, ← inv_pow, ← one_div]
      congr 1
      field_simp [hai]
  have heval : -(a i : ℂ)⁻¹ * w₀ ^ ((m : ℤ) - 1 - ∑ k : Fin m, (x k : ℤ)) *
      (∏ k ∈ Finset.univ.erase i, (1 : ℂ) / (1 - (a k : ℂ) * w₀)) *
      (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w₀) ^ y j) =
      -(((a i : ℂ) ^ (∑ k : Fin m, (x k : ℤ) - (m : ℤ))) *
        (∏ k ∈ Finset.univ.erase i, (a i : ℂ) / ((a i : ℂ) - (a k : ℂ))) *
        (∏ j : Fin n, ((a i : ℂ) / ((a i : ℂ) + (b j : ℂ))) ^ y j)) := by
    rw [hpow, hA, hB]; ring
  rw [← heval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Normalized contour integral of `kernelPhi` around any `A`-pole circle equals
`multiplicityKernelSum x b y a` when `a` is injective and speeds are positive. -/
theorem contourIntegral_kernelPhi_eq_multiplicityKernelSum {m n : ℕ}
    {x : Fin m → ℕ} {b : Fin n → ℝ} {y : Fin n → ℕ} {a : Fin m → ℝ}
    (ha_inj : Function.Injective a) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ w in C(c, R), kernelPhi x b y a w =
      (multiplicityKernelSum x b y a : ℂ) := by
  rw [IsAPoleCircleW_def] at hc; rcases hc with ⟨hR, ha_ball, h0_out, hb_out⟩
  let S : Finset ℂ := Finset.univ.image fun i : Fin m => (a i : ℂ)⁻¹
  have hS := circleIntegral_multiplicityKernelIntegrand_eq_sum x b y 0 a c hR S
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_ball i)
    (fun h => absurd h h0_out) (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    (fun j _ h => absurd h (hb_out j))
  rw [show multiplicityKernelIntegrand x b y 0 a = kernelPhi x b y a from
    funext (multiplicityKernelIntegrand_zero x b y a)] at hS
  have hinjC : Function.Injective (fun i : Fin m => (a i : ℂ)⁻¹) := fun i k h =>
    ha_inj (Complex.ofReal_injective (inv_injective h))
  rw [hS, Finset.sum_image (fun i _ k _ h => hinjC h)]
  simp_rw [residue_kernelPhi ha_inj ha hb]
  rw [Finset.sum_neg_distrib]
  have hcast : (multiplicityKernelSum x b y a : ℂ) =
      ∑ i : Fin m, ((a i : ℂ) ^ (∑ k : Fin m, (x k : ℤ) - (m : ℤ))) *
        (∏ k ∈ Finset.univ.erase i, (a i : ℂ) / ((a i : ℂ) - (a k : ℂ))) *
        (∏ j : Fin n, ((a i : ℂ) / ((a i : ℂ) + (b j : ℂ))) ^ y j) := by
    rw [multiplicityKernelSum_def]; push_cast; rfl
  rw [hcast]; field_simp [Complex.two_pi_I_ne_zero]

/-! ### Differentiating Under the Contour Integral -/

private lemma hasDerivAt_multiplicityKernelIntegrand_update {m n : ℕ} (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (p : Fin m → ℕ) (a : Fin m → ℝ) (l : Fin m) {w : ℂ}
    (hw0 : w ≠ 0) (u₀ : ℝ) (hu₀ : 1 - (u₀ : ℂ) * w ≠ 0) :
    HasDerivAt (fun u : ℝ => multiplicityKernelIntegrand x b y p (Function.update a l u) w)
      (((p l + 1 : ℕ) : ℂ) * multiplicityKernelIntegrand x b y
        (Function.update p l (p l + 1)) (Function.update a l u₀) w) u₀ := by
  let rest : ℂ := w ^ ((m : ℤ) - 1 - ∑ i : Fin m, (x i : ℤ) + ∑ i : Fin m, (p i : ℤ)) *
    (∏ k ∈ Finset.univ.erase l, 1 / (1 - (a k : ℂ) * w) ^ (p k + 1)) *
    (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j)
  have hfun : (fun u : ℝ => multiplicityKernelIntegrand x b y p (Function.update a l u) w) =
      fun u : ℝ => rest * ((1 - (u : ℂ) * w) ^ (p l + 1))⁻¹ := by
    ext u
    rw [multiplicityKernelIntegrand_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)],
      Function.update_self, one_div]
    dsimp only [rest]; ring
  have hd_sub : HasDerivAt (fun z : ℂ => 1 - z * w) (-w) (u₀ : ℂ) := by
    simpa using ((hasDerivAt_id (u₀ : ℂ)).mul_const w).const_sub 1
  have hd_real := ((hd_sub.pow (p l + 1)).inv (pow_ne_zero _ hu₀)).comp_ofReal.const_mul rest
  rw [hfun]; refine hd_real.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_sub_cancel]
  rw [multiplicityKernelIntegrand_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  have hsum : ∑ i : Fin m, ((Function.update p l (p l + 1) i : ℕ) : ℤ) =
      (∑ i : Fin m, (p i : ℤ)) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase Finset.univ (fun i => (p i : ℤ)) (Finset.mem_univ l),
      Function.update_self, Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    push_cast; ring
  have hprod_rest :
      ∏ k ∈ Finset.univ.erase l, 1 / (1 - (Function.update a l u₀ k : ℂ) * w) ^
        (Function.update p l (p l + 1) k + 1) =
      ∏ k ∈ Finset.univ.erase l, 1 / (1 - (a k : ℂ) * w) ^ (p k + 1) :=
    Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum, hprod_rest, Function.update_self, Function.update_self,
    show (m : ℤ) - 1 - ∑ i : Fin m, (x i : ℤ) + ((∑ i : Fin m, (p i : ℤ)) + 1) =
      ((m : ℤ) - 1 - ∑ i : Fin m, (x i : ℤ) + ∑ i : Fin m, (p i : ℤ)) + 1 from by ring,
    zpow_add_one₀ hw0, show p l + 1 + 1 = p l + 2 from rfl,
    show ((1 - (u₀ : ℂ) * w) ^ (p l + 1)) ^ 2 =
      (1 - (u₀ : ℂ) * w) ^ p l * (1 - (u₀ : ℂ) * w) ^ (p l + 2) from by
      rw [← pow_mul, ← pow_add]; congr 1; omega]
  have hne_p : (1 - (u₀ : ℂ) * w) ^ p l ≠ 0 := pow_ne_zero _ hu₀
  have hfrac : -(((p l + 1 : ℕ) : ℂ) * (1 - (u₀ : ℂ) * w) ^ p l * -w) /
        ((1 - (u₀ : ℂ) * w) ^ p l * (1 - (u₀ : ℂ) * w) ^ (p l + 2)) =
      ((p l + 1 : ℕ) : ℂ) * w * (1 / (1 - (u₀ : ℂ) * w) ^ (p l + 2)) := by
    have hne_p2 : (1 - (u₀ : ℂ) * w) ^ (p l + 2) ≠ 0 := pow_ne_zero _ hu₀
    field_simp [hne_p, hne_p2]
  rw [hfrac]; dsimp only [rest]; ring

private lemma circle_denom_ne_zero {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ} {c : ℂ} {R : ℝ}
    (hc : IsAPoleCircleW a b c R) {w : ℂ} (hw : w ∈ Metric.sphere c R) :
    w ≠ 0 ∧ (∀ i, 1 - (a i : ℂ) * w ≠ 0) ∧ (∀ j, 1 + (b j : ℂ) * w ≠ 0) := by
  rw [IsAPoleCircleW_def] at hc
  refine ⟨fun h => hc.2.2.1 (h ▸ Metric.sphere_subset_closedBall hw), ?_, ?_⟩
  · intro i heq; by_cases hai : (a i : ℂ) = 0
    · simp [hai] at heq
    · exact Metric.sphere_disjoint_ball.notMem_of_mem_right (hc.2.1 i)
        (eq_inv_of_one_sub_mul hai heq ▸ hw)
  · intro j heq; by_cases hbj : (b j : ℂ) = 0
    · simp [hbj] at heq
    · exact hc.2.2.2 j (eq_neg_inv_of_one_add_mul hbj heq ▸ Metric.sphere_subset_closedBall hw)

private lemma continuousOn_multiplicityKernelIntegrand_update {m n : ℕ} (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (q : Fin m → ℕ) (a : Fin m → ℝ) (l : Fin m)
    {c : ℂ} {R : ℝ} {s : Set ℝ}
    (hs : ∀ u ∈ s, IsAPoleCircleW (Function.update a l u) b c R) :
    ContinuousOn (fun z : ℝ × ℝ =>
        deriv (circleMap c R) z.2 *
          multiplicityKernelIntegrand x b y q (Function.update a l z.1) (circleMap c R z.2))
      (s ×ˢ Set.univ) := by
  have hw : ∀ z ∈ s ×ˢ (Set.univ : Set ℝ), circleMap c R z.2 ∈ Metric.sphere c R := fun z hz => by
    have hrad : 0 < R := (hs z.1 hz.1).1
    simp [abs_of_pos hrad]
  have hderiv : Continuous (fun z : ℝ × ℝ => deriv (circleMap c R) z.2) := by
    simp_rw [deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul_const Complex.I).comp continuous_snd
  refine hderiv.continuousOn.mul ?_; simp_rw [multiplicityKernelIntegrand_def]
  refine (ContinuousOn.mul ?_ ?_).mul ?_
  · exact ((continuous_circleMap c R).comp continuous_snd).continuousOn.zpow₀ _ fun z hz =>
      Or.inl (circle_denom_ne_zero (hs z.1 hz.1) (hw z hz)).1
  · refine continuousOn_finsetProd _ fun i _ => continuousOn_const.div ?_ fun z hz =>
        pow_ne_zero _ ((circle_denom_ne_zero (hs z.1 hz.1) (hw z hz)).2.1 i)
    have hupd : Continuous (fun u : ℝ => (Function.update a l u i : ℂ)) := by
      by_cases hi : i = l
      · subst hi; simp only [Function.update_self]; exact Complex.continuous_ofReal
      · simp only [Function.update_of_ne hi]; exact continuous_const
    exact (continuousOn_const.sub ((hupd.comp continuous_fst).continuousOn.mul
      ((continuous_circleMap c R).comp continuous_snd).continuousOn)).pow _
  · refine continuousOn_finsetProd _ fun j _ => continuousOn_const.div
      ((continuousOn_const.add (continuousOn_const.mul
        ((continuous_circleMap c R).comp continuous_snd).continuousOn)).pow _)
      fun z hz => pow_ne_zero _ ((circle_denom_ne_zero (hs z.1 hz.1) (hw z hz)).2.2 j)

private lemma hasDerivAt_circleIntegral_multiplicityKernelIntegrand {m n : ℕ}
    (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ) (p : Fin m → ℕ)
    {a : Fin m → ℝ} (l : Fin m) {c : ℂ} {R : ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (has : a l ∈ s) (hs : ∀ u ∈ s, IsAPoleCircleW (Function.update a l u) b c R) :
    HasDerivAt
      (fun u : ℝ => ∮ w in C(c, R), multiplicityKernelIntegrand x b y p (Function.update a l u) w)
      (((p l + 1 : ℕ) : ℂ) *
        ∮ w in C(c, R), multiplicityKernelIntegrand x b y (Function.update p l (p l + 1)) a w)
      (a l) := by
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hs_open (a l) has
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcl_sub : Metric.closedBall (a l) r ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hε_sub
  let F : ℝ → ℝ → ℂ := fun u θ => deriv (circleMap c R) θ *
    multiplicityKernelIntegrand x b y p (Function.update a l u) (circleMap c R θ)
  let F' : ℝ → ℝ → ℂ := fun u θ => ((p l + 1 : ℕ) : ℂ) * (deriv (circleMap c R) θ *
    multiplicityKernelIntegrand x b y (Function.update p l (p l + 1)) (Function.update a l u)
      (circleMap c R θ))
  have hF_cont := continuousOn_multiplicityKernelIntegrand_update x b y p a l hs
  have hF'_cont :=
    (continuousOn_const (c := ((p l + 1 : ℕ) : ℂ)) (s := s ×ˢ (Set.univ : Set ℝ))).mul
      (continuousOn_multiplicityKernelIntegrand_update x b y (Function.update p l (p l + 1)) a l
        hs)
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (a l) r).prod isCompact_uIcc).exists_bound_of_continuousOn
      (hF'_cont.mono (Set.prod_mono hcl_sub (Set.subset_univ _)))
  have hF_cont_u : ∀ u ∈ s, Continuous (F u) := fun u hu =>
    continuous_iff_continuousAt.mpr fun θ =>
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hu, trivial⟩)).continuousAt Filter.univ_mem
  have hF'_cont_al : Continuous (F' (a l)) := continuous_iff_continuousAt.mpr fun θ =>
    (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨has, trivial⟩)).continuousAt Filter.univ_mem
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := F) (F' := F') (x₀ := a l) (a := 0) (b := 2 * π) (μ := volume)
    (Metric.ball_mem_nhds (a l) hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (a l) hr) fun u hu =>
      (hF_cont_u u (hcl_sub (Metric.ball_subset_closedBall hu))).aestronglyMeasurable)
    ((hF_cont_u (a l) has).intervalIntegrable 0 (2 * π)) hF'_cont_al.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ hθ u hu =>
      hM (u, θ) ⟨Metric.ball_subset_closedBall hu, Set.uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ u hu => by
      have hu_s := hcl_sub (Metric.ball_subset_closedBall hu)
      have hrad : 0 < R := (hs u hu_s).1
      have hw_sph : circleMap c R θ ∈ Metric.sphere c R := by
        simp [abs_of_pos hrad]
      have hne := circle_denom_ne_zero (hs u hu_s) hw_sph
      refine ((hasDerivAt_multiplicityKernelIntegrand_update x b y p a l hne.1 u
        (by simpa [Function.update_self] using hne.2.1 l)).const_mul
        (deriv (circleMap c R) θ)).congr_deriv ?_
      dsimp only [F']; ring)
  have hcircle : (fun u : ℝ => ∫ θ in (0 : ℝ)..(2 * π), F u θ) = fun u =>
      ∮ w in C(c, R), multiplicityKernelIntegrand x b y p (Function.update a l u) w :=
    funext fun u => by simp only [circleIntegral, smul_eq_mul, F]
  have hderiv_circle : ∫ θ in (0 : ℝ)..(2 * π), F' (a l) θ = ((p l + 1 : ℕ) : ℂ) *
      ∮ w in C(c, R), multiplicityKernelIntegrand x b y (Function.update p l (p l + 1)) a w := by
    rw [show F' (a l) = fun θ => ((p l + 1 : ℕ) : ℂ) * (deriv (circleMap c R) θ *
        multiplicityKernelIntegrand x b y (Function.update p l (p l + 1)) a (circleMap c R θ))
      from funext fun θ => by simp [F', Function.update_eq_self],
      intervalIntegral.integral_const_mul]
    simp only [circleIntegral, smul_eq_mul]
  rw [hcircle, hderiv_circle] at hmain; exact hmain.2

private lemma partialIteratedDeriv_circleIntegral_multiplicityKernelIntegrand {m n : ℕ}
    (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ) (l : Fin m) {c : ℂ} {R : ℝ}
    (U : Fin m → Set ℝ) (hU_open : ∀ i, IsOpen (U i))
    (hU_pole : ∀ a' : Fin m → ℝ, (∀ i, a' i ∈ U i) → IsAPoleCircleW a' b c R) (r : ℕ) :
    ∀ (p : Fin m → ℕ) (a' : Fin m → ℝ), (∀ i, a' i ∈ U i) →
      ((p l).factorial : ℂ) * partialIteratedDeriv l r
          (fun a'' => ∮ w in C(c, R), multiplicityKernelIntegrand x b y p a'' w) a' =
        ((p l + r).factorial : ℂ) * ∮ w in C(c, R),
          multiplicityKernelIntegrand x b y (Function.update p l (p l + r)) a' w := by
  induction r with
  | zero => intro p a' _; simp [Function.update_eq_self]
  | succ r ih =>
      intro p a' ha'
      rw [partialIteratedDeriv_succ']
      have hcongr : partialIteratedDeriv l r (partialIteratedDeriv l 1
            (fun v => ∮ w in C(c, R), multiplicityKernelIntegrand x b y p v w)) a' =
          partialIteratedDeriv l r (fun a'' => ((p l + 1 : ℕ) : ℂ) * ∮ w in C(c, R),
            multiplicityKernelIntegrand x b y (Function.update p l (p l + 1)) a'' w) a' := by
        refine partialIteratedDeriv_congr_of_nhds (hU_open l) (ha' l) fun u hu => ?_
        have hU_l'' : ∀ v ∈ U l, IsAPoleCircleW (Function.update (Function.update a' l u) l v)
            b c R := fun v hv => hU_pole _ fun i => by
          by_cases hi : i = l <;> [subst hi; skip] <;> simp_all [Function.update_of_ne]
        rw [partialIteratedDeriv_def, iteratedDeriv_one]
        simpa [Function.update_self] using
          (hasDerivAt_circleIntegral_multiplicityKernelIntegrand x b y p l (hU_open l)
            (by simpa [Function.update_self] using hu) hU_l'').deriv
      rw [hcongr, partialIteratedDeriv_const_mul]
      have hih := ih (Function.update p l (p l + 1)) a' ha'
      rw [Function.update_self, Function.update_idem,
        show p l + 1 + r = p l + (r + 1) from by omega] at hih
      calc ((p l).factorial : ℂ) * (((p l + 1 : ℕ) : ℂ) * partialIteratedDeriv l r
              (fun a'' => ∮ w in C(c, R),
                multiplicityKernelIntegrand x b y (Function.update p l (p l + 1)) a'' w) a')
          = ((p l + 1).factorial : ℂ) * partialIteratedDeriv l r (fun a'' => ∮ w in C(c, R),
              multiplicityKernelIntegrand x b y (Function.update p l (p l + 1)) a'' w) a' := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ = ((p l + (r + 1)).factorial : ℂ) * ∮ w in C(c, R),
              multiplicityKernelIntegrand x b y (Function.update p l (p l + (r + 1))) a' w := hih

private lemma foldr_circleIntegral_multiplicityKernelIntegrand {m n : ℕ} (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) {c : ℂ} {R : ℝ} (U : Fin m → Set ℝ)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_pole : ∀ a' : Fin m → ℝ, (∀ i, a' i ∈ U i) → IsAPoleCircleW a' b c R)
    (k : Fin m → ℕ) :
    ∀ (ls : List (Fin m)), ls.Nodup → ∀ (p : Fin m → ℕ), (∀ i ∈ ls, p i = 0) →
      ∀ (a' : Fin m → ℝ), (∀ i, a' i ∈ U i) →
        (ls.foldr (fun i g => partialIteratedDeriv i (k i) g)
          (fun a'' => ∮ w in C(c, R), multiplicityKernelIntegrand x b y p a'' w)) a' =
          (∏ i ∈ ls.toFinset, ((k i).factorial : ℂ)) *
            ∮ w in C(c, R), multiplicityKernelIntegrand x b y
              (fun j => if j ∈ ls then k j else p j) a' w := by
  classical
  intro ls; induction ls with
  | nil => intro _ p _ a' _; simp
  | cons i is ih =>
      intro hnodup p hp a' ha'; rw [List.nodup_cons] at hnodup
      let p' : Fin m → ℕ := fun j => if j ∈ is then k j else p j
      have hcongr : partialIteratedDeriv i (k i)
          (is.foldr (fun r g => partialIteratedDeriv r (k r) g)
            (fun a'' => ∮ w in C(c, R), multiplicityKernelIntegrand x b y p a'' w)) a' =
          partialIteratedDeriv i (k i) (fun a'' => (∏ r ∈ is.toFinset, ((k r).factorial : ℂ)) *
            ∮ w in C(c, R), multiplicityKernelIntegrand x b y p' a'' w) a' :=
        partialIteratedDeriv_congr_of_nhds (hU_open i) (ha' i) fun u hu =>
          ih hnodup.2 p (fun j hj => hp j (List.mem_cons_of_mem i hj)) (Function.update a' i u)
            fun r => by
              by_cases hri : r = i <;> [subst hri; skip] <;> simp_all [Function.update_of_ne]
      have hstep := partialIteratedDeriv_circleIntegral_multiplicityKernelIntegrand x b y i U
        hU_open hU_pole (k i) p' a' ha'
      have hpi : p' i = 0 := by simp [p', hnodup.1, hp i List.mem_cons_self]
      rw [hpi, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at hstep
      have hupd : Function.update p' i (k i) = fun j => if j ∈ i :: is then k j else p j := by
        ext j; by_cases hj : j = i <;> simp [p', hj]
      rw [List.foldr_cons, hcongr, partialIteratedDeriv_const_mul, hstep, hupd,
        List.toFinset_cons, Finset.prod_insert (by simpa using hnodup.1)]
      ring

private lemma exists_box_isAPoleCircleW {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    ∃ δ > 0, ∀ a' : Fin m → ℝ, (∀ i, dist (a' i) (a i) < δ) →
      (∀ i, 0 < a' i) ∧ IsAPoleCircleW a' b c R := by
  rcases m with _ | m'
  · refine ⟨1, one_pos, fun a' _ => ⟨fun i => i.elim0, ?_⟩⟩
    rw [IsAPoleCircleW_def] at hc ⊢; exact ⟨hc.1, fun i => i.elim0, hc.2.2.1, hc.2.2.2⟩
  · rw [IsAPoleCircleW_def] at hc
    have hδ_pos : ∀ i : Fin (m' + 1), ∃ δ > 0, ∀ u : ℝ, dist u (a i) < δ →
        0 < u ∧ (u : ℂ)⁻¹ ∈ Metric.ball c R := fun i =>
      Metric.mem_nhds_iff.mp (Filter.inter_mem
        ((isOpen_lt continuous_const continuous_id).mem_nhds (ha i))
        ((Complex.continuous_ofReal.continuousAt.inv₀
          (Complex.ofReal_ne_zero.mpr (ha i).ne')).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (hc.2.1 i))))
    choose δ_fn hδ_pos hδ_spec using hδ_pos
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_fn
    have hδ : 0 < δ := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δ_fn
      dsimp only [δ]; rw [hi₀]; exact hδ_pos i₀
    refine ⟨δ, hδ, fun a' ha' => ⟨fun i => (hδ_spec i (a' i)
        (lt_of_lt_of_le (ha' i) (Finset.inf'_le δ_fn (Finset.mem_univ i)))).1, ?_⟩⟩
    rw [IsAPoleCircleW_def]
    exact ⟨hc.1, fun i => (hδ_spec i (a' i)
        (lt_of_lt_of_le (ha' i) (Finset.inf'_le δ_fn (Finset.mem_univ i)))).2,
      hc.2.2.1, hc.2.2.2⟩

private lemma exists_box_injective {m : ℕ} {a : Fin m → ℝ} (ha_inj : Function.Injective a) :
    ∃ δ > 0, ∀ a' : Fin m → ℝ, (∀ i, dist (a' i) (a i) < δ) → Function.Injective a' := by
  classical
  let pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m => p.1 ≠ p.2
  by_cases hne : pairs.Nonempty
  · let δ : ℝ := (pairs.inf' hne fun p => dist (a p.1) (a p.2)) / 2
    have hδ : 0 < δ := by
      obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hne fun p => dist (a p.1) (a p.2)
      dsimp only [δ]; rw [hp₀_eq]
      exact half_pos (dist_pos.mpr fun h => (Finset.mem_filter.mp hp₀).2 (ha_inj h))
    refine ⟨δ, hδ, fun a' ha' i k hik => ?_⟩; by_contra hne_ik
    have hle : 2 * δ ≤ dist (a i) (a k) := by
      have hmem : (i, k) ∈ pairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ k⟩, hne_ik⟩
      have := Finset.inf'_le (fun p : Fin m × Fin m => dist (a p.1) (a p.2)) hmem
      dsimp only [δ]; linarith
    have htri := dist_triangle4 (a i) (a' i) (a' k) (a k)
    have hd1 : dist (a i) (a' i) < δ := by simpa [dist_comm] using ha' i
    have hd2 : dist (a' i) (a' k) = 0 := dist_eq_zero.mpr hik
    linarith [ha' k]
  · refine ⟨1, one_pos, fun a' _ i k _ => ?_⟩; by_contra hne_ik
    exact hne ⟨(i, k), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ k⟩, hne_ik⟩⟩

/-- Differentiating `∮ w in C(c, R), kernelPhi x b y a' w` `x l - 1` times with respect to each
coordinate `a l` yields `(∏ l, (x l - 1)!)` times the multiplicity-expanded contour integral. -/
theorem multiIteratedDeriv_contourIntegral_kernelPhi {m n : ℕ}
    {x : Fin m → ℕ} {b : Fin n → ℝ} {y : Fin n → ℕ} {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hx : ∀ i, 1 ≤ x i) {c : ℂ} {R : ℝ}
    (hc : IsAPoleCircleW a b c R) :
    multiIteratedDeriv (fun l => x l - 1) (fun a' => ∮ w in C(c, R), kernelPhi x b y a' w) a =
      (∏ l : Fin m, ((x l - 1).factorial : ℂ)) *
        ∮ w in C(c, R),
          (∏ i : Fin m, 1 / (1 - (a i : ℂ) * w) ^ x i) *
            (∏ j : Fin n, 1 / (1 + (b j : ℂ) * w) ^ y j) * (1 / w) := by
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_box_isAPoleCircleW ha hc
  have hbox : ∀ a' : Fin m → ℝ, (∀ r, dist (a' r) (a r) < δ) →
      (∮ w in C(c, R), kernelPhi x b y a' w) =
        ∮ w in C(c, R), multiplicityKernelIntegrand x b y 0 a' w := fun a' _ =>
    circleIntegral.integral_congr hc.1.le fun w _ =>
      (multiplicityKernelIntegrand_zero x b y a' w).symm
  rw [multiIteratedDeriv_congr_box (fun l => x l - 1) hbox a (fun _ => Metric.mem_ball_self hδ),
    multiIteratedDeriv_def]
  have hfold := foldr_circleIntegral_multiplicityKernelIntegrand x b y
    (fun i => Metric.ball (a i) δ) (fun _ => Metric.isOpen_ball)
    (fun a' ha' => (hδ_spec a' ha').2) (fun l => x l - 1)
    (List.finRange m) (List.nodup_finRange m) 0 (fun _ _ => rfl) a
    (fun _ => Metric.mem_ball_self hδ)
  rw [List.toFinset_finRange] at hfold; rw [hfold]
  congr 1; refine circleIntegral.integral_congr hc.1.le fun w _ => ?_
  rw [show (fun j : Fin m => if j ∈ List.finRange m then x j - 1 else (0 : Fin m → ℕ) j) =
      fun j => x j - 1 from
    funext fun j => ite_eq_left_iff.mpr fun h => absurd (List.mem_finRange j) h,
    multiplicityKernelIntegrand_sub_one x b y hx a w]

/-! ### Main Theorem, Examples, and Source Erratum Counterexample -/

/-- General parameter-differentiation formula for `scatteringWinProb`: for `0 < m`, distinct
positive `A`-speeds `a`, multiplicities `x ≥ 1`, positive `B`-speeds `b`, and multiplicities `y`,
`scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y)` equals
`(∏ l, ((x l - 1)! : ℝ)⁻¹) * multiIteratedDeriv (fun l => x l - 1) (multiplicityKernelSum x b y) a`.
-/
theorem scatteringWinProb_eq_paramDeriv {m n : ℕ} (hm : 0 < m)
    {a : Fin m → ℝ} {x : Fin m → ℕ} {b : Fin n → ℝ} {y : Fin n → ℕ}
    (ha_inj : Function.Injective a) (ha : ∀ i, 0 < a i) (hx : ∀ i, 1 ≤ x i)
    (hb : ∀ j, 0 < b j) :
    scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) =
      (∏ l : Fin m, ((x l - 1).factorial : ℝ)⁻¹) *
        multiIteratedDeriv (fun l => x l - 1) (multiplicityKernelSum x b y) a := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  let c : ℂ := canonicalRightCenter a
  let R : ℝ := canonicalRightRadius a
  have hc : IsAPoleCircleW a b c R := isAPoleCircleW_canonicalRight a b ha hb
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := exists_box_isAPoleCircleW ha hc
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := exists_box_injective ha_inj
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let Cconst : ℂ := -(1 / (2 * (Real.pi : ℂ) * Complex.I))
  have hbox : ∀ a' : Fin (m' + 1) → ℝ, (∀ i, dist (a' i) (a i) < δ) →
      (multiplicityKernelSum x b y a' : ℂ) = Cconst * ∮ w in C(c, R), kernelPhi x b y a' w :=
    fun a' ha' => by
      have h1 := hδ₁_spec a' fun i => lt_of_lt_of_le (ha' i) (min_le_left _ _)
      have h2 := hδ₂_spec a' fun i => lt_of_lt_of_le (ha' i) (min_le_right _ _)
      exact (contourIntegral_kernelPhi_eq_multiplicityKernelSum h2 h1.1 hb h1.2).symm
  have hderiv_C :
      ((multiIteratedDeriv (fun l => x l - 1) (multiplicityKernelSum x b y) a : ℝ) : ℂ) =
        (∏ l : Fin (m' + 1), ((x l - 1).factorial : ℂ)) *
          (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) : ℂ) := by
    rw [multiIteratedDeriv_ofReal,
      multiIteratedDeriv_congr_box (fun l => x l - 1) hbox a (fun _ => Metric.mem_ball_self hδ),
      multiIteratedDeriv_const_mul, multiIteratedDeriv_contourIntegral_kernelPhi ha hx hc,
      scatteringWinProb_multiplicitySpeedList_eq_contourIntegral (Nat.succ_pos m') ha hx hb hc]
    dsimp only [Cconst]; ring
  have hfac_ne : (∏ l : Fin (m' + 1), ((x l - 1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply Complex.ofReal_injective
  have hcalc : (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) : ℂ) =
      (∏ l : Fin (m' + 1), ((x l - 1).factorial : ℂ))⁻¹ *
        ((multiIteratedDeriv (fun l => x l - 1) (multiplicityKernelSum x b y) a : ℝ) : ℂ) := by
    calc (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) : ℂ)
        = (∏ l : Fin (m' + 1), ((x l - 1).factorial : ℂ))⁻¹ *
            ((∏ l : Fin (m' + 1), ((x l - 1).factorial : ℂ)) *
              (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) : ℂ)) := by
            field_simp [hfac_ne]
      _ = (∏ l : Fin (m' + 1), ((x l - 1).factorial : ℂ))⁻¹ *
            ((multiIteratedDeriv (fun l => x l - 1)
              (multiplicityKernelSum x b y) a : ℝ) : ℂ) := by
            rw [hderiv_C]
  simpa [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_inv] using hcalc

/-- Concrete verification of `scatteringWinProb_eq_paramDeriv` for
`m = 1, x = ![2], n = 1, y = ![1]`. -/
theorem scatteringWinProb_eq_paramDeriv_example_one_two {a₁ b₁ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    scatteringWinProb (multiplicitySpeedList ![a₁] ![2]) (multiplicitySpeedList ![b₁] ![1]) =
        (a₁ ^ 2 + 2 * a₁ * b₁) / (a₁ + b₁) ^ 2 ∧
      (∏ l : Fin 1, ((![2] l - 1).factorial : ℝ)⁻¹) *
        multiIteratedDeriv (fun l => ![2] l - 1) (multiplicityKernelSum ![2] ![b₁] ![1]) ![a₁] =
        (a₁ ^ 2 + 2 * a₁ * b₁) / (a₁ + b₁) ^ 2 := by
  have hwin :
      scatteringWinProb (multiplicitySpeedList ![a₁] ![2]) (multiplicitySpeedList ![b₁] ![1]) =
        (a₁ ^ 2 + 2 * a₁ * b₁) / (a₁ + b₁) ^ 2 := by
    rw [show multiplicitySpeedList ![a₁] ![2] = [a₁, a₁] by
        simp [multiplicitySpeedList_def, List.finRange_succ, List.replicate_succ],
      show multiplicitySpeedList ![b₁] ![1] = [b₁] by
        simp [multiplicitySpeedList_def, List.finRange_succ]]
    have h1 := scatteringWinProb_one_right [a₁, a₁] b₁ (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> exact ha₁) hb₁
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at h1
    have hab : b₁ + a₁ ≠ 0 := by linarith
    rw [h1]; field_simp; ring
  have hderiv : (∏ l : Fin 1, ((![2] l - 1).factorial : ℝ)⁻¹) *
      multiIteratedDeriv (fun l => ![2] l - 1) (multiplicityKernelSum ![2] ![b₁] ![1]) ![a₁] =
      (a₁ ^ 2 + 2 * a₁ * b₁) / (a₁ + b₁) ^ 2 := by
    rw [Fin.prod_univ_one, show (![2] (0 : Fin 1) - 1) = 1 from rfl, Nat.factorial_one,
      Nat.cast_one, inv_one, one_mul, multiIteratedDeriv_succ]
    simp only [multiIteratedDeriv_zero_dim, Matrix.cons_val_zero, Nat.reduceSub, iteratedDeriv_one]
    have hev : (fun u : ℝ =>
        multiplicityKernelSum ![2] ![b₁] ![1] (Fin.cons u (Fin.tail ![a₁]))) =ᶠ[𝓝 a₁]
        fun u : ℝ => u ^ 2 / (u + b₁) := by
      refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds ha₁)
        fun u hu => ?_
      dsimp only
      have hu_pos : 0 < u := hu
      rw [show Fin.cons u (Fin.tail ![a₁]) = ![u] from by ext i; fin_cases i; rfl,
        multiplicityKernelSum_def, Fin.sum_univ_one]
      simp; ring
    rw [hev.deriv_eq]
    have hab : a₁ + b₁ ≠ 0 := by linarith
    have hd : HasDerivAt (fun u : ℝ => u ^ 2 / (u + b₁))
        ((a₁ ^ 2 + 2 * a₁ * b₁) / (a₁ + b₁) ^ 2) a₁ :=
      ((hasDerivAt_pow 2 a₁).div ((hasDerivAt_id a₁).add_const b₁) hab).congr_deriv
        (by simp only [id_eq]; field_simp; ring)
    exact hd.deriv
  exact ⟨hwin, hderiv⟩

/-- Concrete verification of `scatteringWinProb_eq_paramDeriv` for `m = 2, x = ![2, 1], n = 1,
y = ![1], a = ![2, 1], b = ![1]`, evaluating both sides to `17 / 18`. -/
theorem scatteringWinProb_eq_paramDeriv_example_two_one :
    scatteringWinProb (multiplicitySpeedList ![2, 1] ![2, 1]) (multiplicitySpeedList ![1] ![1]) =
        17 / 18 ∧
      (∏ l : Fin 2, ((![2, 1] l - 1).factorial : ℝ)⁻¹) *
        multiIteratedDeriv (fun l => ![2, 1] l - 1) (multiplicityKernelSum ![2, 1] ![1] ![1])
          ![2, 1] = 17 / 18 := by
  have hwin :
      scatteringWinProb (multiplicitySpeedList ![2, 1] ![2, 1]) (multiplicitySpeedList ![1] ![1]) =
        17 / 18 := by
    rw [show multiplicitySpeedList ![2, 1] ![2, 1] = [2, 2, 1] by
        simp [multiplicitySpeedList_def, List.finRange_succ, List.replicate_succ],
      show multiplicitySpeedList ![1] ![1] = [1] by
        simp [multiplicitySpeedList_def, List.finRange_succ]]
    simp only [scatteringWinProb_cons_cons, scatteringWinProb_nil_left, scatteringWinProb_cons_nil]
    norm_num
  have hderiv : (∏ l : Fin 2, ((![2, 1] l - 1).factorial : ℝ)⁻¹) *
      multiIteratedDeriv (fun l => ![2, 1] l - 1) (multiplicityKernelSum ![2, 1] ![1] ![1])
        ![2, 1] = 17 / 18 := by
    rw [Fin.prod_univ_two, show (![2, 1] (0 : Fin 2) - 1) = 1 from rfl,
      show (![2, 1] (1 : Fin 2) - 1) = 0 from rfl, Nat.factorial_one, Nat.factorial_zero,
      Nat.cast_one, inv_one, mul_one, one_mul, multiIteratedDeriv_succ]
    simp only [Matrix.cons_val_zero, show (2 - 1 : ℕ) = 1 from rfl, iteratedDeriv_one]
    have hinner : (fun u : ℝ => multiIteratedDeriv ((fun l => ![2, 1] l - 1) ∘ Fin.succ)
        (fun tail => multiplicityKernelSum ![2, 1] ![1] ![1] (Fin.cons u tail))
        (Fin.tail ![2, 1])) =ᶠ[𝓝 (2 : ℝ)]
        fun u : ℝ => u ^ 3 / ((u - 1) * (u + 1)) + (-1) / (2 * (u - 1)) := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self
        (by norm_num : (0 : ℝ) < 1 / 2))) fun u hu => ?_
      dsimp only
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      have hu1 : u - 1 ≠ 0 := by linarith
      have hu1' : (1 : ℝ) - u ≠ 0 := by linarith
      have hu_add : u + 1 ≠ 0 := by linarith
      have hzero : ((fun l : Fin 2 => ![2, 1] l - 1) ∘ Fin.succ) = fun (_ : Fin 1) => 0 := by
        ext i; fin_cases i; rfl
      simp_rw [hzero, multiIteratedDeriv_zero_order]
      rw [show Fin.cons u (Fin.tail ![2, 1]) = ![u, 1] from by ext i; fin_cases i <;> rfl,
        multiplicityKernelSum_def, Fin.sum_univ_two,
        show Finset.univ.erase (0 : Fin 2) = {1} by decide,
        show Finset.univ.erase (1 : Fin 2) = {0} by decide]
      simp only [Finset.prod_singleton, Fintype.prod_unique, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one]
      rw [show (∑ k : Fin 2, ((![2, 1] k : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 1 from by
        rw [Fin.sum_univ_two]; norm_num, zpow_one, zpow_one]
      field_simp; ring
    rw [hinner.deriv_eq]
    have hd1 : HasDerivAt (fun u : ℝ => u ^ 3 / ((u - 1) * (u + 1))) (4 / 9) 2 :=
      ((((hasDerivAt_id (2 : ℝ)).pow 3).div
        (((hasDerivAt_id (2 : ℝ)).sub_const 1).mul ((hasDerivAt_id (2 : ℝ)).add_const 1))
        (by norm_num)).congr_deriv (by norm_num))
    have hd2 : HasDerivAt (fun u : ℝ => (-1 : ℝ) / (2 * (u - 1))) (1 / 2) 2 :=
      (((hasDerivAt_const (2 : ℝ) (-1)).div
        (((hasDerivAt_id (2 : ℝ)).sub_const 1).const_mul 2) (by norm_num)).congr_deriv
        (by norm_num))
    rw [show deriv (fun u : ℝ => u ^ 3 / ((u - 1) * (u + 1)) + (-1) / (2 * (u - 1))) 2 =
        4 / 9 + 1 / 2 from (hd1.add hd2).deriv]
    norm_num
  exact ⟨hwin, hderiv⟩

/-- Counterexample showing that omitting the multiplicity exponent `y j` on
`∏ j, (a i / (a i + b j)) ^ y j` in `multiplicityKernelSum` fails: for
`m = 1, x = ![2], n = 1, y = ![2], a = ![1], b = ![1]`, the true win probability is `1 / 2`,
whereas replacing `y = ![2]` by `![1]` in `multiplicityKernelSum` yields `3 / 4`. -/
theorem erratum_eq_6_4_missing_y_pow_counterexample :
    scatteringWinProb (multiplicitySpeedList ![1] ![2]) (multiplicitySpeedList ![1] ![2]) =
        1 / 2 ∧
      (∏ l : Fin 1, ((![2] l - 1).factorial : ℝ)⁻¹) *
        multiIteratedDeriv (fun l => ![2] l - 1) (multiplicityKernelSum ![2] ![1] ![1]) ![1] =
        3 / 4 ∧
      (∏ l : Fin 1, ((![2] l - 1).factorial : ℝ)⁻¹) *
        multiIteratedDeriv (fun l => ![2] l - 1) (multiplicityKernelSum ![2] ![1] ![1]) ![1] ≠
        scatteringWinProb (multiplicitySpeedList ![1] ![2]) (multiplicitySpeedList ![1] ![2]) := by
  have htrue :
      scatteringWinProb (multiplicitySpeedList ![1] ![2]) (multiplicitySpeedList ![1] ![2]) =
        1 / 2 := by
    rw [show multiplicitySpeedList ![1] ![2] = List.replicate 2 (1 : ℝ) by
        simp [multiplicitySpeedList_def, List.finRange_succ, List.replicate_succ],
      ← sameSpeedWinProb_def]
    exact sameSpeedWinProb_diag (by norm_num)
  have hprinted : (∏ l : Fin 1, ((![2] l - 1).factorial : ℝ)⁻¹) *
      multiIteratedDeriv (fun l => ![2] l - 1) (multiplicityKernelSum ![2] ![1] ![1]) ![1] =
      3 / 4 := by
    have h := (scatteringWinProb_eq_paramDeriv_example_one_two (a₁ := 1) (b₁ := 1)
      one_pos one_pos).2
    rw [h]; norm_num
  refine ⟨htrue, hprinted, ?_⟩; rw [htrue, hprinted]; norm_num

end

end Papers.arxiv_2211_09709
