module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran, "New
   Hohlov Type Integral Operator involving Clausen's Hypergeometric Functions",
   arXiv:2205.13389, https://arxiv.org/abs/2205.13389. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import Papers.arxiv_2205_13389.ClausenWeightedSums

/-!
# The Clausen–Hohlov Convolution Operator

This module formalizes the Clausen–Hohlov kernel `clausenKernel`, the convolution integral
operator `clausenHohlovOp` (`\eqref{inteq7}`, `\eqref{inteq007}`), their Taylor coefficient
identities and explicit action on linear and quadratic test functions, and an elementary
telescoping tail bound witness for joint non-vacuity verification from Section 1 of
K. Chandrasekran and D. J. Prabhakaran, *New Hohlov Type Integral Operator involving Clausen's
Hypergeometric Functions* (`arXiv:2205.13389`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_13389.clausenKernel`, `Papers.arxiv_2205_13389.clausenHohlovOp`:
  the Clausen kernel $z \,{}_3F_2(a, b/2, (b+1)/2; c/2, (c+1)/2; z)$ and its Hadamard convolution
  operator $\mathcal{I}^{a, b/2, (b+1)/2}_{c/2, (c+1)/2}$.
- `Papers.arxiv_2205_13389.isNormalizedAnalytic_clausenKernel`,
  `Papers.arxiv_2205_13389.taylorCoeffZero_clausenKernel_succ`,
  `Papers.arxiv_2205_13389.isNormalizedAnalytic_clausenHohlovOp`,
  `Papers.arxiv_2205_13389.taylorCoeffZero_clausenHohlovOp_succ`,
  `Papers.arxiv_2205_13389.norm_taylorCoeffZero_clausenHohlovOp_succ_le`,
  `Papers.arxiv_2205_13389.eqOn_clausenHohlovOp_id`,
  `Papers.arxiv_2205_13389.eqOn_clausenHohlovOp_quadratic`.
- `Papers.arxiv_2205_13389.tsum_mul_cube_realClausenUnitCoeff_witness_le`:
  explicit telescoping bound for `(a, b, c) = (1 / 10, 1 / 2, 13 / 2)` used in joint non-vacuity
  verification across the main theorems.

## Source correspondence

In `main.tex` (Section 1, lines 223–231):
- Lines 223–231 (`\eqref{inteq7}`, `\eqref{inteq007}`): `clausenKernel`, `clausenHohlovOp`,
  `isNormalizedAnalytic_clausenKernel`, `isNormalizedAnalytic_clausenHohlovOp`,
  `taylorCoeffZero_clausenKernel_succ`, `taylorCoeffZero_clausenHohlovOp_succ`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2205_13389

private lemma ascPochhammer_eval_add_real (x : ℝ) (m k : ℕ) :
    (ascPochhammer ℝ (m + k)).eval x =
      (ascPochhammer ℝ m).eval x * (ascPochhammer ℝ k).eval (x + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]
    ring

private lemma ascPochhammer_eval_pos_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-! ### 3. The Clausen–Hohlov Kernel and Convolution Operator -/

/-- The Clausen hypergeometric kernel
`z ↦ z * ₃F₂(a, b / 2, (b + 1) / 2; c / 2, (c + 1) / 2; z)`. -/
noncomputable def clausenKernel (a b c z : ℂ) : ℂ :=
  z * clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) z

theorem clausenKernel_def (a b c : ℂ) :
    clausenKernel a b c = fun z ↦
      z * clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) z := by
  rfl

@[simp, grind =] theorem clausenKernel_apply (a b c z : ℂ) :
    clausenKernel a b c z =
      z * clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) z := by
  rfl

/-- The Clausen–Hohlov convolution operator `f ↦ (clausenKernel a b c) * f` acting on functions on
the unit disc via Hadamard product. -/
noncomputable def clausenHohlovOp (a b c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  Complex.hadamardProd (clausenKernel a b c) f

theorem clausenHohlovOp_def (a b c : ℂ) (f : ℂ → ℂ) :
    clausenHohlovOp a b c f = Complex.hadamardProd (clausenKernel a b c) f := by
  rfl

@[simp, grind =] theorem clausenHohlovOp_apply (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    clausenHohlovOp a b c f z = Complex.hadamardProd (clausenKernel a b c) f z := by
  rfl

theorem differentiableOn_clausenKernel {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0) :
    DifferentiableOn ℂ (clausenKernel a b c) (Metric.ball 0 1) :=
  differentiableOn_id.mul (analyticOnNhd_clausenHypergeom_ball hc₁ hc₂).differentiableOn

theorem hasSum_clausenKernel {a b c z : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else clausenUnitCoeff a b c (n - 1)) * z ^ n)
      (clausenKernel a b c z) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hs := (hasSum_clausenHypergeom (a₁ := a) (a₂ := b / 2) (a₃ := (b + 1) / 2)
    hc₁ hc₂ hz').mul_left z
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
  rw [clausenKernel_apply]
  refine hs.congr_fun fun m ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    clausenUnitCoeff_def, pow_succ]
  ring

/-- The Clausen kernel belongs to the normalized analytic class `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_clausenKernel {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0) :
    Complex.IsNormalizedAnalytic (clausenKernel a b c) := by
  rw [← Complex.isNormalizedHolomorphicOn_ball_iff]
  refine ⟨differentiableOn_clausenKernel hc₁ hc₂, by simp, ?_⟩
  have ha : DifferentiableAt ℂ
      (clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2)) 0 :=
    (analyticOnNhd_clausenHypergeom_ball hc₁ hc₂ 0
      (Metric.mem_ball_self zero_lt_one)).differentiableAt
  have hd : HasDerivAt (fun z ↦ z *
      clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) z)
      (1 * clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 0 +
        0 * deriv (clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2)) 0) 0 :=
    (hasDerivAt_id 0).mul ha.hasDerivAt
  have hderiv : deriv (clausenKernel a b c) 0 =
      clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 0 := by
    rw [clausenKernel_def, hd.deriv, one_mul, zero_mul, add_zero]
  rw [hderiv, clausenHypergeom_eq_tsum]
  have h0 : (∑' n : ℕ, ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (b / 2) *
        (ascPochhammer ℂ n).eval ((b + 1) / 2)) /
      ((ascPochhammer ℂ n).eval (c / 2) * (ascPochhammer ℂ n).eval ((c + 1) / 2) *
        (n.factorial : ℂ)) * (0 : ℂ) ^ n) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow hn, mul_zero]
  exact h0

theorem isNormalizedAnalytic_clausenKernel_of_pos (a b : ℂ) {c : ℝ} (hc : 0 < c) :
    Complex.IsNormalizedAnalytic (clausenKernel a b (c : ℂ)) :=
  isNormalizedAnalytic_clausenKernel
    (fun n ↦ by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : c / 2 + n ≠ 0))
    (fun n ↦ by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (c + 1) / 2 + n ≠ 0))

theorem taylorCoeffZero_clausenKernel_zero (a b c : ℂ) :
    Complex.taylorCoeffZero (clausenKernel a b c) 0 = 0 := by
  simp

theorem taylorCoeffZero_clausenKernel_one {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0) :
    Complex.taylorCoeffZero (clausenKernel a b c) 1 = 1 := by
  rw [Complex.taylorCoeffZero_one]
  exact (isNormalizedAnalytic_clausenKernel hc₁ hc₂).deriv_zero

theorem taylorCoeffZero_clausenKernel_succ {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0) (n : ℕ) :
    Complex.taylorCoeffZero (clausenKernel a b c) (n + 1) = clausenUnitCoeff a b c n := by
  have heq := Complex.taylorCoeffZero_eq_of_hasSum_on_ball
    (f := clausenKernel a b c)
    (a := fun k : ℕ ↦ if k = 0 then (0 : ℂ) else clausenUnitCoeff a b c (k - 1))
    (fun _ hz ↦ hasSum_clausenKernel hc₁ hc₂ hz) (n + 1)
  simpa [Nat.succ_ne_zero] using heq

/-- The Clausen–Hohlov operator preserves `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_clausenHohlovOp {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.IsNormalizedAnalytic (clausenHohlovOp a b c f) := by
  rw [← Complex.isNormalizedHolomorphicOn_ball_iff] at hf ⊢
  rw [clausenHohlovOp_def]
  exact ((Complex.isNormalizedHolomorphicOn_ball_iff.mpr
    (isNormalizedAnalytic_clausenKernel hc₁ hc₂))).hadamardProd hf

theorem isNormalizedAnalytic_clausenHohlovOp_of_pos (a b : ℂ) {c : ℝ} (hc : 0 < c)
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.IsNormalizedAnalytic (clausenHohlovOp a b (c : ℂ) f) :=
  isNormalizedAnalytic_clausenHohlovOp
    (fun n ↦ by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : c / 2 + n ≠ 0))
    (fun n ↦ by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (c + 1) / 2 + n ≠ 0))
    hf

theorem taylorCoeffZero_clausenHohlovOp_zero {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Complex.taylorCoeffZero (clausenHohlovOp a b c f) 0 = 0 := by
  rw [clausenHohlovOp_def,
    Complex.taylorCoeffZero_hadamardProd (differentiableOn_clausenKernel hc₁ hc₂) hf 0]
  simp

theorem taylorCoeffZero_clausenHohlovOp_succ {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (clausenHohlovOp a b c f) (n + 1) =
      clausenUnitCoeff a b c n * Complex.taylorCoeffZero f (n + 1) := by
  rw [clausenHohlovOp_def,
    Complex.taylorCoeffZero_hadamardProd (differentiableOn_clausenKernel hc₁ hc₂) hf (n + 1),
    taylorCoeffZero_clausenKernel_succ hc₁ hc₂ n]

theorem norm_taylorCoeffZero_clausenHohlovOp_succ_le (a b : ℂ) {c : ℝ} (hc : 0 < c)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 1)‖ ≤
      realClausenUnitCoeff ‖a‖ ‖b‖ c n * ‖Complex.taylorCoeffZero f (n + 1)‖ := by
  have hc₁ : ∀ k : ℕ, (c : ℂ) / 2 + k ≠ 0 := fun k ↦ by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) k] : c / 2 + k ≠ 0)
  have hc₂ : ∀ k : ℕ, ((c : ℂ) + 1) / 2 + k ≠ 0 := fun k ↦ by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) k] : (c + 1) / 2 + k ≠ 0)
  rw [taylorCoeffZero_clausenHohlovOp_succ hc₁ hc₂ hf n, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_clausenUnitCoeff_le a b hc n) (norm_nonneg _)

/-- The Clausen–Hohlov operator fixes `id` on the unit disc (since `id` has only a linear Taylor
term). -/
theorem eqOn_clausenHohlovOp_id {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0) :
    Set.EqOn (clausenHohlovOp a b c id) id (Metric.ball 0 1) := by
  intro z hz
  have h1 := Complex.hasSum_hadamardProd (differentiableOn_clausenKernel (a := a) (b := b) hc₁ hc₂)
    (differentiableOn_id (s := Metric.ball (0 : ℂ) 1)) hz
  have hid_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 1 then (1 : ℂ) else 0) * w ^ n) (id w) := fun w _ ↦ by
    have hfin : ∑ n ∈ Finset.range 2, (if n = 1 then (1 : ℂ) else 0) * w ^ n = id w := by
      simp
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hn2 : 2 ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
      have hne : n ≠ 1 := by omega
      simp [hne]
  have hid_coeff : ∀ n : ℕ, Complex.taylorCoeffZero id n = if n = 1 then 1 else 0 := fun n ↦
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball hid_sum n
  have h2 : HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero (clausenKernel a b c) n *
      Complex.taylorCoeffZero id n * z ^ n) (id z) := by
    have hfin : ∑ n ∈ Finset.range 2, Complex.taylorCoeffZero (clausenKernel a b c) n *
        Complex.taylorCoeffZero id n * z ^ n = id z := by
      simp [hid_coeff, taylorCoeffZero_clausenKernel_one hc₁ hc₂]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hn2 : 2 ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
      have hne : n ≠ 1 := by omega
      simp [hid_coeff, hne]
  rw [clausenHohlovOp_apply]
  exact h1.unique h2

/-- Convolving the Clausen kernel with the Hadamard identity `z ↦ z / (1 - z)`
(`Complex.ruscheweyhKernel 1`) recovers `clausenKernel a b c` on the unit disc. -/
theorem eqOn_clausenHohlovOp_ruscheweyhKernel_one {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0) :
    Set.EqOn (clausenHohlovOp a b c (Complex.ruscheweyhKernel 1))
      (clausenKernel a b c) (Metric.ball 0 1) := by
  intro z hz
  rw [clausenHohlovOp_apply, Complex.hadamardProd_comm]
  exact Complex.ruscheweyhOp_one_eqOn (differentiableOn_clausenKernel hc₁ hc₂) (by simp) hz

theorem eqOn_clausenHohlovOp_quadratic {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0) (d : ℂ) :
    Set.EqOn (clausenHohlovOp a b c (fun z : ℂ ↦ z + d * z ^ 2))
      (fun z : ℂ ↦ z + (clausenUnitCoeff a b c 1 * d) * z ^ 2) (Metric.ball 0 1) := by
  intro z _
  let q : ℂ → ℂ := fun w ↦ w + d * w ^ 2
  have hq_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 1 then (1 : ℂ) else if n = 2 then d else 0) * w ^ n) (q w) := by
    intro w _
    have hfin : ∑ n ∈ Finset.range 3,
        (if n = 1 then (1 : ℂ) else if n = 2 then d else 0) * w ^ n = q w := by
      simp [Finset.sum_range_succ, q]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hn3 : 3 ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      simp [h1, h2]
  have hq0 : Complex.taylorCoeffZero q 0 = 0 := by simp [q]
  have hq1 : Complex.taylorCoeffZero q 1 = 1 := by
    simpa using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hq_sum 1
  have hq2 : Complex.taylorCoeffZero q 2 = d := by
    simpa using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hq_sum 2
  have hq_hi : ∀ k : ℕ, Complex.taylorCoeffZero q (k + 3) = 0 := fun k ↦ by
    simpa [Nat.succ_ne_zero] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hq_sum (k + 3)
  have hk0 : Complex.taylorCoeffZero (clausenKernel a b c) 0 = 0 :=
    taylorCoeffZero_clausenKernel_zero a b c
  have hk1 : Complex.taylorCoeffZero (clausenKernel a b c) 1 = 1 :=
    taylorCoeffZero_clausenKernel_one hc₁ hc₂
  have hk2 : Complex.taylorCoeffZero (clausenKernel a b c) 2 = clausenUnitCoeff a b c 1 :=
    taylorCoeffZero_clausenKernel_succ hc₁ hc₂ 1
  have hfinite : (∑' n : ℕ, Complex.taylorCoeffZero (clausenKernel a b c) n *
        Complex.taylorCoeffZero q n * z ^ n) =
      ∑ n ∈ Finset.range 3, Complex.taylorCoeffZero (clausenKernel a b c) n *
        Complex.taylorCoeffZero q n * z ^ n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    have hn3 : 3 ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    rw [hq_hi k]; simp
  rw [clausenHohlovOp_apply, Complex.hadamardProd_apply, hfinite]
  simp [Finset.sum_range_succ, hk0, hk1, hk2, hq0, hq1, hq2]

/-! ### 4. Elementary Tail Bound Witness for Joint Non-Vacuity -/

/-- Explicit telescoping upper bound on the weighted tail sum of `realClausenUnitCoeff` at
`(a, b, c) = (1 / 10, 1 / 2, 13 / 2)` for joint non-vacuity verification. -/
theorem tsum_mul_cube_realClausenUnitCoeff_witness_le :
    (∑' n : ℕ, ((n : ℝ) + 2) ^ 3 *
        realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) ≤ 1 / 2 := by
  have ha_fac : ∀ m : ℕ, (ascPochhammer ℝ (m + 1)).eval (1 / 10 : ℝ) /
      ((m + 1).factorial : ℝ) ≤ 1 / 10 := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
        show (1 / 10 : ℝ) + ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 11 / 10 by push_cast; ring,
        show ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring]
      have hratio : ((k : ℝ) + 11 / 10) / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
      calc ((ascPochhammer ℝ (k + 1)).eval (1 / 10 : ℝ) * ((k : ℝ) + 11 / 10)) /
            (((k : ℝ) + 2) * ((k + 1).factorial : ℝ))
          = ((ascPochhammer ℝ (k + 1)).eval (1 / 10 : ℝ) / ((k + 1).factorial : ℝ)) *
              (((k : ℝ) + 11 / 10) / ((k : ℝ) + 2)) := by
            field_simp [hfac_ne, hk2_ne]
        _ ≤ (1 / 10 : ℝ) * 1 := mul_le_mul ih hratio (by positivity) (by norm_num)
        _ = 1 / 10 := by norm_num
  have hterm_le : ∀ n : ℕ, ((n : ℝ) + 2) ^ 3 *
        realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1) ≤
      (2079 / 10240 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := fun n ↦ by
    set m : ℕ := n + 1 with hm_def
    have hm_pos : (0 : ℝ) < m := by positivity
    have hpc : (ascPochhammer ℝ (2 * m)).eval (13 / 2 : ℝ) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 13 / 2) (2 * m)).ne'
    have hrat := clausen_pochhammer_ratio (1 / 2 : ℝ) (13 / 2 : ℝ) m hpc
    have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hden_ne : (ascPochhammer ℝ m).eval ((13 / 2 : ℝ) / 2) *
        (ascPochhammer ℝ m).eval (((13 / 2 : ℝ) + 1) / 2) ≠ 0 := by
      intro h0
      have hd := ascPochhammer_two_mul (13 / 2 : ℝ) m
      rw [mul_assoc, h0, mul_zero] at hd
      exact hpc hd
    have hcoeff_eq : realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) m =
        ((ascPochhammer ℝ m).eval (1 / 10 : ℝ) / (m.factorial : ℝ)) *
          ((ascPochhammer ℝ (2 * m)).eval (1 / 2 : ℝ) /
            (ascPochhammer ℝ (2 * m)).eval (13 / 2 : ℝ)) := by
      rw [realClausenUnitCoeff_def, ← hrat]
      field_simp [hm_fac_ne, hden_ne]
    have hshift : (ascPochhammer ℝ (2 * m)).eval (1 / 2 : ℝ) /
          (ascPochhammer ℝ (2 * m)).eval (13 / 2 : ℝ) =
        (ascPochhammer ℝ 6).eval (1 / 2 : ℝ) /
          (ascPochhammer ℝ 6).eval (2 * (m : ℝ) + 1 / 2) := by
      have hleft := ascPochhammer_eval_add_real (1 / 2 : ℝ) (2 * m) 6
      have hright := ascPochhammer_eval_add_real (1 / 2 : ℝ) 6 (2 * m)
      have hadd1 : (1 / 2 : ℝ) + (6 : ℕ) = 13 / 2 := by norm_num
      have hadd2 : (1 / 2 : ℝ) + ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) + 1 / 2 := by push_cast; ring
      rw [hadd1] at hright
      rw [hadd2] at hleft
      rw [Nat.add_comm (2 * m) 6] at hleft
      have h6_pos : 0 < (ascPochhammer ℝ 6).eval (2 * (m : ℝ) + 1 / 2) :=
        ascPochhammer_eval_pos_of_pos (by positivity) 6
      rw [div_eq_div_iff hpc h6_pos.ne']
      linarith
    have hnum6 : (ascPochhammer ℝ 6).eval (1 / 2 : ℝ) = 10395 / 64 := by
      simp only [ascPochhammer_succ_eval, ascPochhammer_zero]
      norm_num
    have hden6_ge : (80 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 4 ≤
        (ascPochhammer ℝ 6).eval (2 * (m : ℝ) + 1 / 2) := by
      have hfac6 : (ascPochhammer ℝ 6).eval (2 * (m : ℝ) + 1 / 2) =
          (2 * (m : ℝ) + 1 / 2) * (2 * (m : ℝ) + 3 / 2) * (2 * (m : ℝ) + 5 / 2) *
            (2 * (m : ℝ) + 7 / 2) * (2 * (m : ℝ) + 9 / 2) * (2 * (m : ℝ) + 11 / 2) := by
        simp only [ascPochhammer_succ_eval, ascPochhammer_zero]
        norm_num
        ring
      rw [hfac6]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hf0 : (5 / 2 : ℝ) ≤ 2 * (m : ℝ) + 1 / 2 := by linarith
      have hf1 : (2 : ℝ) * (m : ℝ) ≤ 2 * (m : ℝ) + 3 / 2 := by linarith
      have hf2 : (2 : ℝ) * ((m : ℝ) + 1) ≤ 2 * (m : ℝ) + 5 / 2 := by linarith
      have hf3 : (2 : ℝ) * ((m : ℝ) + 1) ≤ 2 * (m : ℝ) + 7 / 2 := by linarith
      have hf4 : (2 : ℝ) * ((m : ℝ) + 1) ≤ 2 * (m : ℝ) + 9 / 2 := by linarith
      have hf5 : (2 : ℝ) * ((m : ℝ) + 1) ≤ 2 * (m : ℝ) + 11 / 2 := by linarith
      have hprod : (5 / 2 : ℝ) * (2 * (m : ℝ)) * (2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1)) *
            (2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1)) ≤
          (2 * (m : ℝ) + 1 / 2) * (2 * (m : ℝ) + 3 / 2) * (2 * (m : ℝ) + 5 / 2) *
            (2 * (m : ℝ) + 7 / 2) * (2 * (m : ℝ) + 9 / 2) * (2 * (m : ℝ) + 11 / 2) := by
        gcongr
      calc (80 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 4
          = (5 / 2 : ℝ) * (2 * (m : ℝ)) * (2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1)) *
              (2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1)) := by ring
        _ ≤ _ := hprod
    have hcoeff_le : realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) m ≤
        (2079 / 10240 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) ^ 4) := by
      rw [hcoeff_eq, hshift, hnum6]
      have ha_nn : 0 ≤ (ascPochhammer ℝ m).eval (1 / 10 : ℝ) / (m.factorial : ℝ) :=
        div_nonneg (ascPochhammer_eval_pos_of_pos (by norm_num) m).le (Nat.cast_nonneg _)
      have h6_pos : 0 < (ascPochhammer ℝ 6).eval (2 * (m : ℝ) + 1 / 2) :=
        ascPochhammer_eval_pos_of_pos (by positivity) 6
      have hrat_le : (10395 / 64 : ℝ) / (ascPochhammer ℝ 6).eval (2 * (m : ℝ) + 1 / 2) ≤
          (10395 / 64 : ℝ) / ((80 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden6_ge
      calc ((ascPochhammer ℝ m).eval (1 / 10 : ℝ) / (m.factorial : ℝ)) *
            ((10395 / 64 : ℝ) / (ascPochhammer ℝ 6).eval (2 * (m : ℝ) + 1 / 2))
          ≤ (1 / 10 : ℝ) * ((10395 / 64 : ℝ) / ((80 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 4)) :=
            mul_le_mul (ha_fac n) hrat_le (by positivity) (by norm_num)
        _ = (2079 / 10240 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) ^ 4) := by
            have h1 : (m : ℝ) ≠ 0 := hm_pos.ne'
            have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [h1, h2]; ring
    have hm1_eq : ((m : ℝ) + 1) = ((n : ℝ) + 2) := by simp [hm_def]; ring
    have hm_eq : (m : ℝ) = ((n : ℝ) + 1) := by simp [hm_def]
    calc ((n : ℝ) + 2) ^ 3 *
          realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)
        = ((m : ℝ) + 1) ^ 3 * realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) m := by
          rw [hm1_eq, hm_def]
      _ ≤ ((m : ℝ) + 1) ^ 3 * ((2079 / 10240 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) ^ 4)) :=
          mul_le_mul_of_nonneg_left hcoeff_le (by positivity)
      _ = (2079 / 10240 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
          rw [hm1_eq, hm_eq]
          have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [h1, h2]
          ring
  have htele : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
    have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)))
        atTop (𝓝 1) := by
      have hsum_eq : (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) =
          fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1) := by
        ext N
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_succ]
          ring
      rw [hsum_eq]
      have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    exact hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)) _ |>.mpr hlim
  have hsum_left : Summable (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 3 *
      realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) := by
    have hs := (summable_realClausenUnitCoeff_mul_succ_cube
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 10 : ℝ) + 1 / 2 + 3 < 13 / 2)).comp_injective Nat.succ_injective
    refine hs.congr fun n ↦ ?_
    dsimp [Function.comp_def]
    push_cast; ring
  have hbound_sum : Summable (fun n : ℕ ↦
      (2079 / 10240 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) :=
    htele.summable.mul_left _
  calc (∑' n : ℕ, ((n : ℝ) + 2) ^ 3 *
        realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1))
      ≤ ∑' n : ℕ, (2079 / 10240 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
        Summable.tsum_le_tsum hterm_le hsum_left hbound_sum
    _ = 2079 / 10240 := by rw [tsum_mul_left, htele.tsum_eq, mul_one]
    _ ≤ 1 / 2 := by norm_num

end Papers.arxiv_2205_13389
