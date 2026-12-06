module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Thron, "Proving Taylor's
   Theorem from the Fundamental Theorem of Calculus by Fixed-point Iteration", arXiv:2211.01318
   (v1), https://arxiv.org/abs/2211.01318. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01318.Operators
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Taylor's Theorem via Fixed-Point Iteration of the Fundamental Theorem of Calculus

Formalization of Theorem 2 and Section 3.1 (Eqs. (19)–(28)) of Christopher Thron,
*Proving Taylor's Theorem from the Fundamental Theorem of Calculus by Fixed-point Iteration*
(`arXiv:2211.01318v1`).

## Main declarations

- `Papers.arxiv_2211_01318.taylorOpSum`: the operator-form Taylor partial sum
  $\sum_{k=0}^N (\mathcal{D}^k f)(a)(\mathcal{I}_a^k \mathbf{1})(x)$.
- `Papers.arxiv_2211_01318.taylorPoly`, `taylorPolyWithin`: classical Taylor polynomials using
  ambient `iteratedDeriv` and intrinsic `[a, b]` `iteratedDerivWithin`.
- `Papers.arxiv_2211_01318.taylorRemainder`, `taylorRemainderWithin`: iterated-integral
  remainders $R_N(x)$.
- `Papers.arxiv_2211_01318.ftoc_fixedPt_step`: single fixed-point replacement step.
- `Papers.arxiv_2211_01318.taylor_operator_expansion`: operator-form Taylor identity.
- `Papers.arxiv_2211_01318.intOp_iterate_oneFn`: closed form
  $(\mathcal{I}_a^n \mathbf{1})(x) = (x-a)^n / n!$.
- `Papers.arxiv_2211_01318.integral_integral_swap_triangle`: exchange of triangular iterated
  integrals.
- `Papers.arxiv_2211_01318.taylorRemainder_eq_integral`, `taylorRemainderWithin_eq_integral`:
  exact integral remainders.
- `Papers.arxiv_2211_01318.taylor_theorem`: full statement of Theorem 2 with unconditional
  extended-real (`EReal`) supremum bound.
- `Papers.arxiv_2211_01318.taylor_theorem_within`, `taylor_theorem_Icc`: intrinsic `[a, b]`
  formulations of Theorem 2 with one-sided endpoint derivatives and unconditional `EReal` bound.

## Source correspondence

- Eqs. (19)–(21) (`TaylorLatex.tex:190-215`): `ftoc_fixedPt_step`,
  `taylor_operator_expansion_two`, `taylor_operator_expansion_three`, `taylor_operator_expansion`.
- Eq. (22) (`TaylorLatex.tex:217-225`): `intOp_iterate_oneFn`.
- Eq. (3) (`TaylorLatex.tex:81-83`, `227-232`): `taylor_remainder_bound_of_le`,
  `taylor_remainder_bound_ereal`, `taylor_remainder_bound`.
- Eqs. (4), (24)–(28) (`TaylorLatex.tex:85-87`, `236-270`): `integral_integral_swap_triangle`,
  `intOp_iterate_eq_integral_remainder`, `taylorRemainder_eq_integral`.
- Theorem 2, Eq. (2) (`TaylorLatex.tex:72-89`): `taylor_poly_expansion`, `taylor_theorem`,
  `taylor_theorem_real_sSup`, `taylor_theorem_within`, `taylor_theorem_Icc`.
-/

public section

namespace Papers.arxiv_2211_01318

open MeasureTheory Set Filter

/-! ### Taylor partial sums and remainder -/

/-- Operator-form Taylor partial sum
$\sum_{k=0}^{N} (\mathcal{D}^k f)(a)(\mathcal{I}_a^k \mathbf{1})(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def taylorOpSum (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (diffOp^[k]) f a * (intOp a)^[k] oneFn x

theorem taylorOpSum_def (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    taylorOpSum N f a x = ∑ k ∈ Finset.range (N + 1), (diffOp^[k]) f a * (intOp a)^[k] oneFn x :=
  rfl

@[simp]
theorem taylorOpSum_zero (f : ℝ → ℝ) (a x : ℝ) : taylorOpSum 0 f a x = f a := by
  simp [taylorOpSum_def]

theorem taylorOpSum_succ (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    taylorOpSum (N + 1) f a x =
      taylorOpSum N f a x + (diffOp^[N + 1]) f a * (intOp a)^[N + 1] oneFn x := by
  simp [taylorOpSum_def, Finset.sum_range_succ]

/-- Classical Taylor polynomial
$\sum_{k=0}^{N} \frac{(x-a)^k}{k!} f^{(k)}(a)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def taylorPoly (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (x - a) ^ k / (Nat.factorial k) * iteratedDeriv k f a

theorem taylorPoly_def (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    taylorPoly N f a x =
      ∑ k ∈ Finset.range (N + 1), (x - a) ^ k / (Nat.factorial k) * iteratedDeriv k f a := rfl

@[simp]
theorem taylorPoly_zero (f : ℝ → ℝ) (a x : ℝ) : taylorPoly 0 f a x = f a := by
  simp [taylorPoly_def]

theorem taylorPoly_succ (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    taylorPoly (N + 1) f a x =
      taylorPoly N f a x +
        (x - a) ^ (N + 1) / (Nat.factorial (N + 1)) * iteratedDeriv (N + 1) f a := by
  simp [taylorPoly_def, Finset.sum_range_succ]

/-- The iterated-integral remainder $R_N(x) := (\mathcal{I}_a^{N+1} \mathcal{D}^{N+1} f)(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def taylorRemainder (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  (intOp a)^[N + 1] ((diffOp^[N + 1]) f) x

theorem taylorRemainder_def (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    taylorRemainder N f a x = (intOp a)^[N + 1] ((diffOp^[N + 1]) f) x := rfl

/-- Intrinsic `[a, b]` Taylor polynomial using within-interval derivatives
`iteratedDerivWithin k f (Icc a b) a` (one-sided at the endpoint `a`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def taylorPolyWithin (N : ℕ) (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    (x - a) ^ k / (Nat.factorial k) * iteratedDerivWithin k f (Icc a b) a

theorem taylorPolyWithin_def (N : ℕ) (f : ℝ → ℝ) (a b x : ℝ) :
    taylorPolyWithin N f a b x =
      ∑ k ∈ Finset.range (N + 1),
        (x - a) ^ k / (Nat.factorial k) * iteratedDerivWithin k f (Icc a b) a := rfl

@[simp]
theorem taylorPolyWithin_zero (f : ℝ → ℝ) (a b x : ℝ) :
    taylorPolyWithin 0 f a b x = f a := by
  simp [taylorPolyWithin_def]

theorem taylorPolyWithin_succ (N : ℕ) (f : ℝ → ℝ) (a b x : ℝ) :
    taylorPolyWithin (N + 1) f a b x =
      taylorPolyWithin N f a b x +
        (x - a) ^ (N + 1) / (Nat.factorial (N + 1)) *
          iteratedDerivWithin (N + 1) f (Icc a b) a := by
  simp [taylorPolyWithin_def, Finset.sum_range_succ]

/-- Intrinsic `[a, b]` iterated-integral remainder using `iteratedDerivWithin`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def taylorRemainderWithin (N : ℕ) (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (intOp a)^[N + 1] (iteratedDerivWithin (N + 1) f (Icc a b)) x

theorem taylorRemainderWithin_def (N : ℕ) (f : ℝ → ℝ) (a b x : ℝ) :
    taylorRemainderWithin N f a b x =
      (intOp a)^[N + 1] (iteratedDerivWithin (N + 1) f (Icc a b)) x := rfl

/-- Zero extension of a subtype function `f : Icc a b → ℝ` to `ℝ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def extendIcc (a b : ℝ) (f : Icc a b → ℝ) : ℝ → ℝ :=
  Function.extend Subtype.val f (fun _ ↦ 0)

theorem extendIcc_apply {a b : ℝ} (f : Icc a b → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    extendIcc a b f x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f (fun _ ↦ 0) ⟨x, hx⟩

/-! ### Absolute continuity of lower-order derivatives (`TaylorLatex.tex:212`) -/

/-- If $f^{(k)}$ is differentiable on $[a,b]$ for every $k < N$ and $f^{(N)}$ is absolutely
continuous on $[a,b]$ ($a \le b$), then every lower-order derivative $f^{(k)}$ ($k \le N$) is
absolutely continuous on $[a,b]$ (`TaylorLatex.tex:212`). -/
theorem absolutelyContinuousOnInterval_iteratedDeriv_of_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {N : ℕ} (hdiff : ∀ k < N, ∀ x ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b) :
    ∀ k ≤ N, AbsolutelyContinuousOnInterval (iteratedDeriv k f) a b := by
  have hdown : ∀ m ≤ N, AbsolutelyContinuousOnInterval (iteratedDeriv (N - m) f) a b := by
    intro m hm
    induction m with
    | zero => simpa using hacN
    | succ m ih =>
        have hmle : m ≤ N := Nat.le_of_succ_le hm
        have hlt : N - (m + 1) < N := Nat.sub_lt_of_pos_le (Nat.succ_pos m) hm
        have hsucc_eq : N - (m + 1) + 1 = N - m := by omega
        have hac_succ : AbsolutelyContinuousOnInterval (iteratedDeriv (N - (m + 1) + 1) f) a b :=
          hsucc_eq ▸ ih hmle
        have hcont : ContinuousOn (iteratedDeriv (N - (m + 1) + 1) f) (Icc a b) := by
          simpa only [uIcc_of_le hab] using hac_succ.continuousOn
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
        have hderiv : ∀ x ∈ Icc a b,
            HasDerivWithinAt (iteratedDeriv (N - (m + 1)) f)
              (iteratedDeriv (N - (m + 1) + 1) f x) (Icc a b) x := by
          intro x hx
          rw [iteratedDeriv_succ]
          exact (hdiff (N - (m + 1)) hlt x hx).hasDerivAt.hasDerivWithinAt
        have hlip : LipschitzOnWith ⟨max M 0, le_max_right M 0⟩
            (iteratedDeriv (N - (m + 1)) f) (Icc a b) := by
          refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hderiv ?_
          intro x hx
          change ‖iteratedDeriv (N - (m + 1) + 1) f x‖ ≤ max M 0
          exact (hM x hx).trans (le_max_left M 0)
        rw [← uIcc_of_le hab] at hlip
        exact hlip.absolutelyContinuousOnInterval
  intro k hk
  have hsub : N - (N - k) = k := Nat.sub_sub_self hk
  exact hsub ▸ hdown (N - k) (Nat.sub_le N k)

/-! ### Fixed-point iteration expansion -/

/-- Interval congruence for the $k$-fold iterated integral operator $\mathcal{I}_a^k$. -/
theorem intOp_iterate_congr (k : ℕ) {a x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hcongr : EqOn g₁ g₂ (uIcc a x)) :
    (intOp a)^[k] g₁ x = (intOp a)^[k] g₂ x := by
  induction k generalizing x with
  | zero => exact hcongr right_mem_uIcc
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', intOp_apply, intOp_apply]
      exact intervalIntegral.integral_congr fun s hs ↦
        ih (hcongr.mono (uIcc_subset_uIcc_left hs))

/-- Single fixed-point iteration step: if $\mathcal{D}^k f$ is
absolutely continuous on $[a,b]$ ($a \le b$), then for every $x \in [a,b]$,
$(\mathcal{I}_a^k \mathcal{D}^k f)(x) =
(\mathcal{D}^k f)(a)(\mathcal{I}_a^k \mathbf{1})(x) +
(\mathcal{I}_a^{k+1} \mathcal{D}^{k+1} f)(x)$. -/
theorem ftoc_fixedPt_step (k : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hack : AbsolutelyContinuousOnInterval ((diffOp^[k]) f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (intOp a)^[k] ((diffOp^[k]) f) x =
      (diffOp^[k]) f a * (intOp a)^[k] oneFn x +
        (intOp a)^[k + 1] ((diffOp^[k + 1]) f) x := by
  have hx_uIcc : x ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact hx
  have hcongr : EqOn ((diffOp^[k]) f)
      ((fun t ↦ (diffOp^[k]) f a * oneFn t) + intOp a (diffOp ((diffOp^[k]) f)))
      (uIcc a x) := by
    intro t ht
    have htIcc : t ∈ Icc a b := by
      rw [← uIcc_of_le hab]
      exact uIcc_subset_uIcc_left hx_uIcc ht
    simpa only [Pi.add_apply, oneFn_apply, mul_one, ftocOp_apply] using
      (ftocOp_fixedPt_on hab hack htIcc).symm
  have hint1 : IntervalIntegrable (fun t ↦ (diffOp^[k]) f a * oneFn t) volume a b := by
    simpa only [oneFn_apply, mul_one] using (intervalIntegrable_const (c := (diffOp^[k]) f a))
  have hint2 : IntervalIntegrable (intOp a (diffOp ((diffOp^[k]) f))) volume a b :=
    (continuousOn_intOp (ftoc_lebesgue_forward hab hack).2.1).intervalIntegrable
  rw [intOp_iterate_congr k hcongr, intOp_iterate_add k hint1 hint2 hx_uIcc,
    intOp_iterate_const_mul k a ((diffOp^[k]) f a) oneFn x,
    Function.iterate_add_apply, Function.iterate_one, Function.iterate_succ_apply']

/-- Two-step fixed-point expansion (Eq. (19), `TaylorLatex.tex:198`):
$f(x) = f(a)\mathbf{1}(x) + \mathcal{D}f(a)(\mathcal{I}_a \mathbf{1})(x) +
(\mathcal{I}_a^2 \mathcal{D}^2 f)(x)$. -/
theorem taylor_operator_expansion_two {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac0 : AbsolutelyContinuousOnInterval f a b)
    (hac1 : AbsolutelyContinuousOnInterval (diffOp f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x = f a * oneFn x + diffOp f a * intOp a oneFn x +
      (intOp a)^[2] ((diffOp^[2]) f) x := by
  have h0 := ftoc_fixedPt_step 0 hab (by simpa using hac0) hx
  have h1 := ftoc_fixedPt_step 1 hab (by simpa using hac1) hx
  simp only [Function.iterate_zero_apply, Function.iterate_one, zero_add] at h0 h1
  linarith

/-- Three-step fixed-point expansion (Eq. (20), `TaylorLatex.tex:209`):
$f(x) = f(a)\mathbf{1}(x) + \mathcal{D}f(a)(\mathcal{I}_a \mathbf{1})(x) +
\mathcal{D}^2 f(a)(\mathcal{I}_a^2 \mathbf{1})(x) + (\mathcal{I}_a^3 \mathcal{D}^3 f)(x)$. -/
theorem taylor_operator_expansion_three {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac0 : AbsolutelyContinuousOnInterval f a b)
    (hac1 : AbsolutelyContinuousOnInterval (diffOp f) a b)
    (hac2 : AbsolutelyContinuousOnInterval ((diffOp^[2]) f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x = f a * oneFn x + diffOp f a * intOp a oneFn x +
      (diffOp^[2]) f a * (intOp a)^[2] oneFn x + (intOp a)^[3] ((diffOp^[3]) f) x := by
  have h12 := taylor_operator_expansion_two hab hac0 hac1 hx
  have h2 := ftoc_fixedPt_step 2 hab hac2 hx
  linarith

/-- Inductive $N$-step fixed-point expansion (Eq. (21), `TaylorLatex.tex:214`):
if $\mathcal{D}^k f$ is absolutely continuous on $[a,b]$ for all $k \le N$, then for every
$x \in [a,b]$, $f(x) = \sum_{k=0}^N (\mathcal{D}^k f)(a)(\mathcal{I}_a^k \mathbf{1})(x) +
(\mathcal{I}_a^{N+1} \mathcal{D}^{N+1} f)(x)$. -/
theorem taylor_operator_expansion (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : ∀ k ≤ N, AbsolutelyContinuousOnInterval ((diffOp^[k]) f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x = taylorOpSum N f a x + taylorRemainder N f a x := by
  induction N with
  | zero =>
      have h0 := ftoc_fixedPt_step 0 hab (hac 0 le_rfl) hx
      simpa only [Function.iterate_zero_apply, taylorOpSum_zero, oneFn_apply, mul_one,
        taylorRemainder_def, zero_add, Function.iterate_one] using h0
  | succ N ih =>
      rw [ih (fun k hk ↦ hac k (Nat.le_succ_of_le hk)), taylorOpSum_succ, taylorRemainder_def,
        ftoc_fixedPt_step (N + 1) hab (hac (N + 1) le_rfl) hx, taylorRemainder_def]
      ring

/-! ### Iterated integral of $\mathbf{1}$ and Taylor polynomial expansion -/

/-- Closed-form evaluation $(\mathcal{I}_a^n \mathbf{1})(x) = \frac{(x-a)^n}{n!}$
(`TaylorLatex.tex:217-225`, Eq. (22)). -/
theorem intOp_iterate_oneFn (n : ℕ) (a x : ℝ) :
    (intOp a)^[n] oneFn x = (x - a) ^ n / (Nat.factorial n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', intOp_apply]
      have hcongr : EqOn ((intOp a)^[n] oneFn)
          (fun t ↦ (t - a) ^ n / (Nat.factorial n)) (uIcc a x) := fun t _ ↦ ih t
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ n) a, integral_pow]
      simp [Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm]

/-- Equality between operator-form and classical Taylor partial sums. -/
theorem taylorOpSum_eq_taylorPoly (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    taylorOpSum N f a x = taylorPoly N f a x := by
  simp only [taylorOpSum_def, taylorPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diffOp_iterate_eq_iteratedDeriv, intOp_iterate_oneFn, mul_comm]

/-- Polynomial Taylor expansion (Eq. (2), `TaylorLatex.tex:75-79`) under absolute
continuity of $f^{(N)}$ and differentiability of lower-order derivatives $f^{(k)}$ ($k < N$). -/
theorem taylor_poly_expansion (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ k < N, ∀ x ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x = taylorPoly N f a x + taylorRemainder N f a x := by
  have hacAll := absolutelyContinuousOnInterval_iteratedDeriv_of_lt hab hdiff hacN
  have hacOp : ∀ k ≤ N, AbsolutelyContinuousOnInterval ((diffOp^[k]) f) a b := by
    intro k hk
    rw [diffOp_iterate_eq_iteratedDeriv]
    exact hacAll k hk
  rw [← taylorOpSum_eq_taylorPoly]
  exact taylor_operator_expansion N hab hacOp hx

/-! ### Remainder upper bound -/

/-- Remainder upper bound under a uniform bound $|f^{(N+1)}(c)| \le M$ on $[a,x]$. -/
theorem taylor_remainder_bound_of_le (N : ℕ) {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b)
    {x : ℝ} (hx : x ∈ Icc a b)
    (hbound : ∀ c ∈ Icc a x, |iteratedDeriv (N + 1) f c| ≤ M) :
    |taylorRemainder N f a x| ≤ M * ((x - a) ^ (N + 1) / (Nat.factorial (N + 1))) := by
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hx.2
  have hintN1 : IntervalIntegrable ((diffOp^[N + 1]) f) volume a x := by
    rw [diffOp_iterate_eq_iteratedDeriv, iteratedDeriv_succ]
    exact (hacN.mono hsub).intervalIntegrable_deriv
  rw [taylorRemainder_def, ← intOp_iterate_oneFn (N + 1) a x]
  exact abs_intOp_iterate_le_of_bound (N + 1) hx.1 hintN1 fun c hc ↦ by
    simpa only [diffOp_iterate_apply] using hbound c hc

/-- Real-valued supremum remainder bound under `BddAbove` (Eq. (3), `TaylorLatex.tex:82`,
`229-230`): $|R_N(x)| \le \sup_{c \in [a,x]} |f^{(N+1)}(c)| \frac{(x-a)^{N+1}}{(N+1)!}$. -/
theorem taylor_remainder_bound (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b)
    {x : ℝ} (hx : x ∈ Icc a b)
    (hbdd : BddAbove ((fun c ↦ |iteratedDeriv (N + 1) f c|) '' Icc a x)) :
    |taylorRemainder N f a x| ≤
      sSup ((fun c ↦ |iteratedDeriv (N + 1) f c|) '' Icc a x) *
        ((x - a) ^ (N + 1) / (Nat.factorial (N + 1))) := by
  refine taylor_remainder_bound_of_le N hab hacN hx fun c hc ↦ ?_
  exact le_csSup hbdd ⟨c, hc, rfl⟩

/-- Unconditional extended-real supremum remainder bound (Eq. (3), `TaylorLatex.tex:82`,
`229-230`): $|R_N(x)| \le \sup_{c \in [a,x]} |f^{(N+1)}(c)| \frac{(x-a)^{N+1}}{(N+1)!}$ in
`EReal`, requiring no boundedness hypothesis on $f^{(N+1)}$. -/
theorem taylor_remainder_bound_ereal (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ((|taylorRemainder N f a x| : ℝ) : EReal) ≤
      sSup ((fun c ↦ ((|iteratedDeriv (N + 1) f c| : ℝ) : EReal)) '' Icc a x) *
        (((x - a) ^ (N + 1) / (Nat.factorial (N + 1)) : ℝ) : EReal) := by
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hx.2
  have hintN1 : IntervalIntegrable ((diffOp^[N + 1]) f) volume a x := by
    rw [diffOp_iterate_eq_iteratedDeriv, iteratedDeriv_succ]
    exact (hacN.mono hsub).intervalIntegrable_deriv
  have hbound := abs_intOp_iterate_le_ereal (N + 1) hx.1 hintN1
  rw [← taylorRemainder_def, intOp_iterate_oneFn] at hbound
  simpa only [diffOp_iterate_apply] using hbound

/-! ### Exact integral remainder via exchange of integration order (Eqs. (4), (24)–(28)) -/

/-- Exchange of triangular iterated integrals (`TaylorLatex.tex:237`, Eq. (24)):
$\int_a^x \int_a^u g(t,u)\,dt\,du = \int_a^x \int_t^x g(t,u)\,du\,dt$. -/
theorem integral_integral_swap_triangle {a x : ℝ} (hax : a ≤ x) {g : ℝ → ℝ → ℝ}
    (hint : Integrable (Function.uncurry fun u t ↦ g t u)
      ((volume.restrict (Ioc a x)).prod (volume.restrict (Ioc a x)))) :
    (∫ u in a..x, ∫ t in a..u, g t u) = ∫ t in a..x, ∫ u in t..x, g t u := by
  let μ := volume.restrict (Ioc a x)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let F : ℝ → ℝ → ℝ := fun u t ↦ S.indicator (Function.uncurry fun u t ↦ g t u) (u, t)
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hintF : Integrable (Function.uncurry F) (μ.prod μ) := hint.indicator hS
  have hL : (∫ u in a..x, ∫ t in a..u, g t u) = ∫ u, ∫ t, F u t ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hax]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [intervalIntegral.integral_of_le hu.1.le]
    have hIoc : Ioc a u = Ioc a x ∩ Iic u := by
      ext t
      simp only [mem_Ioc, mem_inter_iff, mem_Iic]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hu.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [hIoc, ← setIntegral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases htu : t ≤ u <;> simp [F, S, indicator, htu]
  have hR : (∫ t in a..x, ∫ u in t..x, g t u) = ∫ t, ∫ u, F u t ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hax]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.2]
    have hIoc : Ioc t x = Ioc a x ∩ Ioi t := by
      ext u
      simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
      exact ⟨fun h ↦ ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
    rw [hIoc, ← setIntegral_indicator measurableSet_Ioi]
    have hae_ne : ∀ᵐ u ∂μ, u ≠ t := ae_iff.mpr (by simp [μ])
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with u hut
    by_cases htu : t < u
    · have hle : t ≤ u := htu.le
      simp [F, S, indicator, htu, hle]
    · have hnotle : ¬ t ≤ u := fun h ↦ htu (lt_of_le_of_ne h hut.symm)
      simp [F, S, indicator, htu, hnotle]
  rw [hL, hR, MeasureTheory.integral_integral_swap hintF]

/-- Reduction of the $(N+1)$-fold iterated integral $(\mathcal{I}_a^{N+1} g)(x)$ to a single
integral $\int_a^x \frac{(x-t)^N}{N!} g(t)\,dt$ (Eqs. (25)–(28),
`TaylorLatex.tex:241-270`). -/
theorem intOp_iterate_eq_integral_remainder (N : ℕ) {a x : ℝ} (hax : a ≤ x) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x) :
    (intOp a)^[N + 1] g x = ∫ t in a..x, (x - t) ^ N / (Nat.factorial N) * g t := by
  induction N generalizing x with
  | zero =>
      simp [intOp_apply]
  | succ N ih =>
      rw [Function.iterate_succ_apply', intOp_apply]
      have hcongr : EqOn ((intOp a)^[N + 1] g)
          (fun u ↦ ∫ t in a..u, (u - t) ^ N / (Nat.factorial N) * g t) (uIcc a x) := by
        intro u hu
        rw [uIcc_of_le hax] at hu
        exact ih hu.1 (hg.mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le hax]
          exact Icc_subset_Icc_right hu.2))
      rw [intervalIntegral.integral_congr hcongr]
      let μ := volume.restrict (Ioc a x)
      have hg_int : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp hg
      have hpoly_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ N / (Nat.factorial N)) := by
        fun_prop
      have hpoly_bdd : ∃ C, ∀ p ∈ Icc a x ×ˢ Icc a x,
          ‖(p.1 - p.2) ^ N / (Nat.factorial N)‖ ≤ C :=
        (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpoly_cont.continuousOn
      obtain ⟨C, hC⟩ := hpoly_bdd
      have hprod_int : Integrable
          (Function.uncurry fun u t ↦ (u - t) ^ N / (Nat.factorial N) * g t) (μ.prod μ) := by
        have hg_snd : Integrable (fun p : ℝ × ℝ ↦ g p.2) (μ.prod μ) := hg_int.comp_snd μ
        refine hg_snd.bdd_mul (c := C) (hpoly_cont.aestronglyMeasurable) ?_
        have hae_mem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Icc a x ×ˢ Icc a x := by
          have h1 : ∀ᵐ u ∂μ, u ∈ Icc a x :=
            ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ Ioc_subset_Icc_self hu
          have h2 : ∀ᵐ t ∂μ, t ∈ Icc a x :=
            ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ Ioc_subset_Icc_self ht
          rw [Measure.ae_prod_iff_ae_ae]
          · filter_upwards [h1] with u hu
            filter_upwards [h2] with t ht
            exact ⟨hu, ht⟩
          · exact (isClosed_Icc.prod isClosed_Icc).measurableSet
        filter_upwards [hae_mem] with p hp using hC p hp
      rw [integral_integral_swap_triangle hax hprod_int]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hax] at ht
      simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
      have hpow : (∫ u in t..x, (u - t) ^ N) = (x - t) ^ (N + 1) / (N + 1 : ℕ) := by
        rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ N) t, integral_pow]
        simp
      rw [hpow]
      have hfac : (Nat.factorial (N + 1) : ℝ) = (N + 1 : ℕ) * (Nat.factorial N : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      rw [hfac]
      ring

/-- Exact integral form of the Taylor remainder (Eq. (4), `TaylorLatex.tex:86`, `267`):
$R_N(x) = \int_a^x \frac{(x-t)^N}{N!} f^{(N+1)}(t)\,dt$. -/
theorem taylorRemainder_eq_integral (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    taylorRemainder N f a x =
      ∫ t in a..x, (x - t) ^ N / (Nat.factorial N) * iteratedDeriv (N + 1) f t := by
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hx.2
  have hintN1 : IntervalIntegrable (iteratedDeriv (N + 1) f) volume a x := by
    rw [iteratedDeriv_succ]
    exact (hacN.mono hsub).intervalIntegrable_deriv
  rw [taylorRemainder_def, diffOp_iterate_eq_iteratedDeriv]
  exact intOp_iterate_eq_integral_remainder N hx.1 hintN1

/-! ### Theorem 2: Taylor's theorem -/

/-- Complete statement of Theorem 2 (`TaylorLatex.tex:72-89`): if $f^{(k)}$ is differentiable on
$[a,b]$ for all $k < N$ and $f^{(N)}$ is absolutely continuous on $[a,b]$ ($a \le b$), then for
every $x \in [a,b]$:
1. $f(x) = \sum_{k=0}^N \frac{(x-a)^k}{k!} f^{(k)}(a) + R_N(x)$ (Eq. (2));
2. $R_N(x) = \int_a^x \frac{(x-t)^N}{N!} f^{(N+1)}(t)\,dt$ (Eq. (4));
3. $|R_N(x)| \le \sup_{c \in [a,x]} |f^{(N+1)}(c)| \frac{(x-a)^{N+1}}{(N+1)!}$ in `EReal`
   (Eq. (3), unconditional without boundedness assumptions). -/
theorem taylor_theorem (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ k < N, ∀ x ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x = taylorPoly N f a x + taylorRemainder N f a x ∧
      taylorRemainder N f a x =
        (∫ t in a..x, (x - t) ^ N / (Nat.factorial N) * iteratedDeriv (N + 1) f t) ∧
      ((|taylorRemainder N f a x| : ℝ) : EReal) ≤
        sSup ((fun c ↦ ((|iteratedDeriv (N + 1) f c| : ℝ) : EReal)) '' Icc a x) *
          (((x - a) ^ (N + 1) / (Nat.factorial (N + 1)) : ℝ) : EReal) :=
  ⟨taylor_poly_expansion N hab hdiff hacN hx,
    taylorRemainder_eq_integral N hab hacN hx,
    taylor_remainder_bound_ereal N hab hacN hx⟩

/-- Real-valued supremum corollary of Theorem 2 (`TaylorLatex.tex:72-89`) when $|f^{(N+1)}|$
is bounded above on $[a, x]$. -/
theorem taylor_theorem_real_sSup (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ k < N, ∀ x ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b)
    {x : ℝ} (hx : x ∈ Icc a b)
    (hbdd : BddAbove ((fun c ↦ |iteratedDeriv (N + 1) f c|) '' Icc a x)) :
    f x = taylorPoly N f a x + taylorRemainder N f a x ∧
      taylorRemainder N f a x =
        (∫ t in a..x, (x - t) ^ N / (Nat.factorial N) * iteratedDeriv (N + 1) f t) ∧
      |taylorRemainder N f a x| ≤
        sSup ((fun c ↦ |iteratedDeriv (N + 1) f c|) '' Icc a x) *
          ((x - a) ^ (N + 1) / (Nat.factorial (N + 1))) :=
  ⟨taylor_poly_expansion N hab hdiff hacN hx,
    taylorRemainder_eq_integral N hab hacN hx,
    taylor_remainder_bound N hab hacN hx hbdd⟩

/-! ### Intrinsic `[a, b]` formalization of Theorem 2 (`iteratedDerivWithin`) -/

/-- If `iteratedDerivWithin k f (Icc a b)` is differentiable within `[a, b]` for every `k < N`
and `iteratedDerivWithin N f (Icc a b)` is absolutely continuous on `[a, b]`, then every
lower-order within-interval derivative `iteratedDerivWithin k f (Icc a b)` (`k ≤ N`) is
absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_iteratedDerivWithin_of_lt {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) {N : ℕ}
    (hdiff : ∀ k < N, DifferentiableOn ℝ (iteratedDerivWithin k f (Icc a b)) (Icc a b))
    (hacN : AbsolutelyContinuousOnInterval (iteratedDerivWithin N f (Icc a b)) a b) :
    ∀ k ≤ N, AbsolutelyContinuousOnInterval (iteratedDerivWithin k f (Icc a b)) a b := by
  have hdown :
      ∀ m ≤ N, AbsolutelyContinuousOnInterval (iteratedDerivWithin (N - m) f (Icc a b)) a b := by
    intro m hm
    induction m with
    | zero => simpa using hacN
    | succ m ih =>
        have hmle : m ≤ N := Nat.le_of_succ_le hm
        have hlt : N - (m + 1) < N := Nat.sub_lt_of_pos_le (Nat.succ_pos m) hm
        have hsucc_eq : N - (m + 1) + 1 = N - m := by omega
        have hac_succ : AbsolutelyContinuousOnInterval
            (iteratedDerivWithin (N - (m + 1) + 1) f (Icc a b)) a b :=
          hsucc_eq ▸ ih hmle
        have hcont : ContinuousOn
            (iteratedDerivWithin (N - (m + 1) + 1) f (Icc a b)) (Icc a b) := by
          simpa only [uIcc_of_le hab] using hac_succ.continuousOn
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
        have hderiv : ∀ x ∈ Icc a b,
            HasDerivWithinAt (iteratedDerivWithin (N - (m + 1)) f (Icc a b))
              (iteratedDerivWithin (N - (m + 1) + 1) f (Icc a b) x) (Icc a b) x := by
          intro x hx
          rw [iteratedDerivWithin_succ]
          exact (hdiff (N - (m + 1)) hlt x hx).hasDerivWithinAt
        have hlip : LipschitzOnWith ⟨max M 0, le_max_right M 0⟩
            (iteratedDerivWithin (N - (m + 1)) f (Icc a b)) (Icc a b) := by
          refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hderiv ?_
          intro x hx
          change ‖iteratedDerivWithin (N - (m + 1) + 1) f (Icc a b) x‖ ≤ max M 0
          exact (hM x hx).trans (le_max_left M 0)
        have hlip' : LipschitzOnWith ⟨max M 0, le_max_right M 0⟩
            (iteratedDerivWithin (N - (m + 1)) f (Icc a b)) (uIcc a b) := by
          rwa [uIcc_of_le hab]
        exact hlip'.absolutelyContinuousOnInterval
  intro k hk
  have hsub : N - (N - k) = k := Nat.sub_sub_self hk
  exact hsub ▸ hdown (N - k) (Nat.sub_le N k)

private lemma derivWithin_Icc_ae_eq_deriv (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ t ∂volume, t ∈ uIcc a b → derivWithin g (Icc a b) t = deriv g t := by
  have hae_ne : ∀ᵐ t ∂volume, t ≠ a ∧ t ≠ b :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hae_ne] with t ⟨hta, htb⟩ ht
  rw [uIcc_of_le hab] at ht
  have htIoo : t ∈ Ioo a b :=
    ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
  exact derivWithin_of_mem_nhds
    (mem_of_superset (Ioo_mem_nhds htIoo.1 htIoo.2) Ioo_subset_Icc_self)

private lemma intervalIntegrable_derivWithin_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    IntervalIntegrable (derivWithin g (Icc a b)) volume a b := by
  have hint := (ftoc_lebesgue_forward hab hg).2.1
  refine hint.congr_ae ?_
  have hae := derivWithin_Icc_ae_eq_deriv g hab
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae] with t ht hteq
  exact (hteq (uIoc_subset_uIcc ht)).symm

private lemma intOp_derivWithin_Icc_eq {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hx : x ∈ Icc a b) :
    intOp a (derivWithin g (Icc a b)) x = intOp a (deriv g) x := by
  simp only [intOp_apply]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := derivWithin_Icc_ae_eq_deriv g hab
  filter_upwards [hae] with t ht htuIoc
  have hsub : uIoc a x ⊆ uIcc a b := by
    rw [uIoc_of_le hx.1, uIcc_of_le hab]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)
  exact ht (hsub htuIoc)

/-- Single fixed-point replacement step using intrinsic `[a, b]` within-interval derivatives. -/
theorem ftoc_fixedPt_within_step (k : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hack : AbsolutelyContinuousOnInterval (iteratedDerivWithin k f (Icc a b)) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (intOp a)^[k] (iteratedDerivWithin k f (Icc a b)) x =
      iteratedDerivWithin k f (Icc a b) a * (intOp a)^[k] oneFn x +
        (intOp a)^[k + 1] (iteratedDerivWithin (k + 1) f (Icc a b)) x := by
  have hx_uIcc : x ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact hx
  have hcongr : EqOn (iteratedDerivWithin k f (Icc a b))
      ((fun t ↦ iteratedDerivWithin k f (Icc a b) a * oneFn t) +
        intOp a (iteratedDerivWithin (k + 1) f (Icc a b))) (uIcc a x) := by
    intro t ht
    have htIcc : t ∈ Icc a b := by
      rw [← uIcc_of_le hab]
      exact uIcc_subset_uIcc_left hx_uIcc ht
    have hfp := (ftocOp_fixedPt_on hab hack htIcc).symm
    simp only [ftocOp_apply, diffOp_def] at hfp
    rw [← intOp_derivWithin_Icc_eq (g := iteratedDerivWithin k f (Icc a b)) hab htIcc] at hfp
    simpa only [Pi.add_apply, oneFn_apply, mul_one, iteratedDerivWithin_succ] using hfp
  have hint1 : IntervalIntegrable (fun t ↦ iteratedDerivWithin k f (Icc a b) a * oneFn t)
      volume a b := by
    simpa only [oneFn_apply, mul_one] using
      (intervalIntegrable_const (c := iteratedDerivWithin k f (Icc a b) a))
  have hint2 : IntervalIntegrable (intOp a (iteratedDerivWithin (k + 1) f (Icc a b)))
      volume a b := by
    rw [iteratedDerivWithin_succ]
    exact (continuousOn_intOp (intervalIntegrable_derivWithin_Icc hab hack)).intervalIntegrable
  rw [intOp_iterate_congr k hcongr, intOp_iterate_add k hint1 hint2 hx_uIcc,
    intOp_iterate_const_mul k a (iteratedDerivWithin k f (Icc a b) a) oneFn x,
    Function.iterate_add_apply, Function.iterate_one]

/-- Polynomial Taylor expansion using intrinsic `[a, b]` within-interval derivatives
(one-sided differentiability at endpoints `a` and `b`). -/
theorem taylor_poly_expansion_within (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ k < N, DifferentiableOn ℝ (iteratedDerivWithin k f (Icc a b)) (Icc a b))
    (hacN : AbsolutelyContinuousOnInterval (iteratedDerivWithin N f (Icc a b)) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x = taylorPolyWithin N f a b x + taylorRemainderWithin N f a b x := by
  have hacAll := absolutelyContinuousOnInterval_iteratedDerivWithin_of_lt hab hdiff hacN
  have hexp : ∀ n ≤ N,
      f x = taylorPolyWithin n f a b x +
        (intOp a)^[n + 1] (iteratedDerivWithin (n + 1) f (Icc a b)) x := by
    intro n hn
    induction n with
    | zero =>
        have h0 := ftoc_fixedPt_within_step 0 hab (hacAll 0 hn) hx
        simpa only [Function.iterate_zero_apply, iteratedDerivWithin_zero,
          taylorPolyWithin_zero, oneFn_apply, mul_one, zero_add, Function.iterate_one] using h0
    | succ n ih =>
        rw [ih (Nat.le_of_succ_le hn), taylorPolyWithin_succ,
          ftoc_fixedPt_within_step (n + 1) hab (hacAll (n + 1) hn) hx, intOp_iterate_oneFn]
        ring
  simpa only [taylorRemainderWithin_def] using hexp N le_rfl

/-- Exact integral form of `taylorRemainderWithin`. -/
theorem taylorRemainderWithin_eq_integral (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDerivWithin N f (Icc a b)) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    taylorRemainderWithin N f a b x =
      ∫ t in a..x,
        (x - t) ^ N / (Nat.factorial N) * iteratedDerivWithin (N + 1) f (Icc a b) t := by
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hx.2
  have hintN1 : IntervalIntegrable (iteratedDerivWithin (N + 1) f (Icc a b)) volume a x := by
    rw [iteratedDerivWithin_succ]
    exact (intervalIntegrable_derivWithin_Icc hab hacN).mono_set hsub
  rw [taylorRemainderWithin_def]
  exact intOp_iterate_eq_integral_remainder N hx.1 hintN1

/-- Unconditional extended-real supremum remainder bound for `taylorRemainderWithin`. -/
theorem taylor_remainder_bound_within_ereal (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDerivWithin N f (Icc a b)) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ((|taylorRemainderWithin N f a b x| : ℝ) : EReal) ≤
      sSup ((fun c ↦ ((|iteratedDerivWithin (N + 1) f (Icc a b) c| : ℝ) : EReal)) '' Icc a x) *
        (((x - a) ^ (N + 1) / (Nat.factorial (N + 1)) : ℝ) : EReal) := by
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hx.2
  have hintN1 : IntervalIntegrable (iteratedDerivWithin (N + 1) f (Icc a b)) volume a x := by
    rw [iteratedDerivWithin_succ]
    exact (intervalIntegrable_derivWithin_Icc hab hacN).mono_set hsub
  have hbound := abs_intOp_iterate_le_ereal (N + 1) hx.1 hintN1
  rw [← taylorRemainderWithin_def, intOp_iterate_oneFn] at hbound
  exact hbound

/-- Intrinsic `[a, b]` formulation of Theorem 2 (`TaylorLatex.tex:72-89`) requiring only
within-interval differentiability `DifferentiableOn ℝ (iteratedDerivWithin k f (Icc a b)) (Icc a b)`
(one-sided derivatives at `a` and `b`) and no boundedness hypothesis on $f^{(N+1)}$. -/
theorem taylor_theorem_within (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ k < N, DifferentiableOn ℝ (iteratedDerivWithin k f (Icc a b)) (Icc a b))
    (hacN : AbsolutelyContinuousOnInterval (iteratedDerivWithin N f (Icc a b)) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x = taylorPolyWithin N f a b x + taylorRemainderWithin N f a b x ∧
      taylorRemainderWithin N f a b x =
        (∫ t in a..x,
          (x - t) ^ N / (Nat.factorial N) * iteratedDerivWithin (N + 1) f (Icc a b) t) ∧
      ((|taylorRemainderWithin N f a b x| : ℝ) : EReal) ≤
        sSup ((fun c ↦
          ((|iteratedDerivWithin (N + 1) f (Icc a b) c| : ℝ) : EReal)) '' Icc a x) *
          (((x - a) ^ (N + 1) / (Nat.factorial (N + 1)) : ℝ) : EReal) :=
  ⟨taylor_poly_expansion_within N hab hdiff hacN hx,
    taylorRemainderWithin_eq_integral N hab hacN hx,
    taylor_remainder_bound_within_ereal N hab hacN hx⟩

/-- Subtype-domain formulation of Theorem 2 (`TaylorLatex.tex:72-89`) for functions
$f : [a, b] \to \mathbb{R}$, via `extendIcc a b f` and intrinsic `[a, b]` derivatives. -/
theorem taylor_theorem_Icc (N : ℕ) {a b : ℝ} (hab : a ≤ b) (f : Icc a b → ℝ)
    (hdiff : ∀ k < N,
      DifferentiableOn ℝ (iteratedDerivWithin k (extendIcc a b f) (Icc a b)) (Icc a b))
    (hacN : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin N (extendIcc a b f) (Icc a b)) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f ⟨x, hx⟩ =
        taylorPolyWithin N (extendIcc a b f) a b x +
          taylorRemainderWithin N (extendIcc a b f) a b x ∧
      taylorRemainderWithin N (extendIcc a b f) a b x =
        (∫ t in a..x,
          (x - t) ^ N / (Nat.factorial N) *
            iteratedDerivWithin (N + 1) (extendIcc a b f) (Icc a b) t) ∧
      ((|taylorRemainderWithin N (extendIcc a b f) a b x| : ℝ) : EReal) ≤
        sSup ((fun c ↦
          ((|iteratedDerivWithin (N + 1) (extendIcc a b f) (Icc a b) c| : ℝ) : EReal)) ''
            Icc a x) *
          (((x - a) ^ (N + 1) / (Nat.factorial (N + 1)) : ℝ) : EReal) := by
  have h := taylor_theorem_within N hab hdiff hacN hx
  rwa [extendIcc_apply f hx] at h

end Papers.arxiv_2211_01318
