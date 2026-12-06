module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Papers.arxiv_2210_02280.ExampleM1
public import Papers.arxiv_2210_02280.MockThetaProp71
public import Papers.arxiv_2210_02280.ZwegersCompletionPoles

/-!
# Counterexamples for Compiled Statement Discrepancies, Part I (`arXiv:2210.02280v1`)

This module proves counterexamples on genuine carriers satisfying all standing paper assumptions
for Items 1--3 of the compiled statement discrepancies documented in
`README.md#formalization-notes` for Minoru Wakimoto, *Mock theta functions and indefinite
modular forms II* (`arXiv:2210.02280v1`, `main.tex`) — see
`Papers/arxiv_2210_02280/Errata2.lean` for Items 4--8:

1. **Lemma 2.3** (`\label{m1:lemma:2022-917c}`, lines 295--332): `errata_lemma_2_3_counterexample`
   (in the `(-)` case at $m = 1, s = 0, p = 1, \tau = i, z_1 = z_2 = \frac14$).
2. **Lemma 4.1** (`\label{m1:lemma:2022-918a}`, line 1172): `errata_lemma_4_1_counterexample`
   (at $m = 1, p = 0, \tau = i, z = \frac12$).
3. **Lemma 4.2** (`\label{m1:lemma:2022-918b}`, lines 1558 and 1564):
   `errata_lemma_4_2_z_arg_counterexample` (at $m = 1, p = 0, \tau = i, z = \frac12$, where
   $+p\tau = -p\tau$ so the $(\tau, 0)$ typo is isolated) and
   `errata_lemma_4_2_sign_counterexample` (at $m = 1, p = -1, \tau = i, z = 0$, where $(\tau, z) =
   (\tau, 0)$ so the $+p\tau$ vs. $-p\tau$ sign on $z_2$ is isolated).

## Source correspondence

Corresponds to `README.md#formalization-notes` and `main.tex`
(`arXiv:2210.02280v1`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Shared positivity and nonvanishing helpers at $\tau = i$ -/

private lemma im_I_pos : 0 < (I : ℂ).im := by simp

private lemma tsum_int_eq_zero_add_pairs {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [T2Space E] {f : ℤ → E} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + ∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ))) := by
  have h1 := tsum_nat_add_neg hf
  rw [hf.nat_add_neg.tsum_eq_zero_add, Nat.cast_zero, neg_zero] at h1
  have hcast : (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) =
      fun k : ℕ ↦ f ((k : ℤ) + 1) + f (-((k : ℤ) + 1)) := by
    ext k; push_cast; rfl
  rw [hcast] at h1
  set S : E := ∑' k : ℕ, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1)))
  exact add_right_cancel (by abel_nf at h1 ⊢; exact h1.symm)

private lemma quarter_notMem_lattice_I :
    (1 / 4 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
  intro h
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp h
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
  have hre := congrArg Complex.re hab
  have hrhs : (1 / 4 : ℂ).re = 1 / 4 := by norm_num
  rw [hrhs] at hre
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero] at hre
  have h4 : (4 : ℝ) * (b : ℝ) = 1 := by linarith
  have h4Z : 4 * b = 1 := by exact_mod_cast h4
  omega

theorem thetaPlus_zero_real_pos {m : ℝ} (hm : 0 < m) (y : ℝ) (hy : 0 < y) :
    0 < (thetaPlus 0 m (y * I) 0).re ∧ (thetaPlus 0 m (y * I) 0).im = 0 := by
  have hτ : 0 < ((y : ℂ) * I).im := by simp [hy]
  have hs := summable_thetaPlus_term 0 hm hτ 0
  have hterm (n : ℤ) : thetaPlusTerm 0 m ((y : ℂ) * I) 0 n =
      ((Real.exp (-2 * π * y * m * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [thetaPlusTerm_def, Complex.ofReal_zero, zero_div, add_zero, mul_zero, add_zero,
      Complex.ofReal_exp]
    congr 1
    push_cast
    calc
      2 * π * I * (y * I) * m * (n : ℂ) ^ 2 = (I * I) * (2 * π * y * m * (n : ℂ) ^ 2) := by ring
      _ = -1 * (2 * π * y * m * (n : ℂ) ^ 2) := by rw [I_mul_I]
      _ = _ := by ring
  have hsumR : Summable fun n : ℤ ↦ Real.exp (-2 * π * y * m * (n : ℝ) ^ 2) := by
    simpa using summable_exp_neg_quad_abs (a := 2 * π * y * m) (by positivity) 0
  have heq : thetaPlus 0 m ((y : ℂ) * I) 0 =
      ((∑' n : ℤ, Real.exp (-2 * π * y * m * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [thetaPlus_def, Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [heq, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have h0 : Real.exp (-2 * π * y * m * ((0 : ℤ) : ℝ) ^ 2) ≤
      ∑' n : ℤ, Real.exp (-2 * π * y * m * (n : ℝ) ^ 2) :=
    hsumR.le_tsum 0 fun k _ ↦ (Real.exp_pos _).le
  have h1 : (0 : ℝ) < Real.exp (-2 * π * y * m * ((0 : ℤ) : ℝ) ^ 2) := Real.exp_pos _
  linarith

theorem thetaPlus_zero_I_ne_zero {m : ℝ} (hm : 0 < m) :
    thetaPlus 0 m I 0 ≠ 0 := by
  have h := (thetaPlus_zero_real_pos hm 1 zero_lt_one).1
  simp only [Complex.ofReal_one, one_mul] at h
  intro h0
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl 0 h

private lemma thetaMinus_zero_real_pos {m y : ℝ} (hm : 0 < m) (hy : 0 < y)
    (h1 : 1 ≤ 2 * y * m) :
    0 < (thetaMinus 0 m ((y : ℂ) * I) 0).re := by
  have hτ : 0 < ((y : ℂ) * I).im := by simp [hy]
  have hs := summable_thetaMinus_term 0 hm hτ 0
  let a : ℝ := 2 * π * y * m
  have ha : π ≤ a := by dsimp [a]; nlinarith [Real.pi_pos]
  have ha_pos : 0 < a := by positivity
  have hterm (n : ℤ) : thetaMinusTerm 0 m ((y : ℂ) * I) 0 n =
      (((-1 : ℝ) ^ n * Real.exp (-a * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [thetaMinusTerm_def, thetaPlusTerm_def, Complex.ofReal_zero, zero_div, add_zero, mul_zero,
      add_zero, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_exp]
    congr 2
    dsimp [a]
    push_cast
    calc
      2 * π * I * (y * I) * m * (n : ℂ) ^ 2 = (I * I) * (2 * π * y * m * (n : ℂ) ^ 2) := by ring
      _ = -1 * (2 * π * y * m * (n : ℂ) ^ 2) := by rw [I_mul_I]
      _ = _ := by ring
  let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.exp (-a * (n : ℝ) ^ 2)
  have hf_abs : Summable fun n : ℤ ↦ |f n| := by
    refine (summable_exp_neg_quad_abs ha_pos 0).congr fun n ↦ ?_
    dsimp [f]
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos (Real.exp_pos _),
      zero_mul, add_zero]
  have hf_sum : Summable f := hf_abs.of_abs
  have heq : thetaMinus 0 m ((y : ℂ) * I) 0 = ((∑' n : ℤ, f n : ℝ) : ℂ) := by
    rw [thetaMinus_def, Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [heq, Complex.ofReal_re, tsum_int_eq_zero_add_pairs hf_sum]
  have hf0 : f 0 = 1 := by simp [f]
  have hneg_eq : ∀ n : ℕ, f (-(n + 1 : ℤ)) = f (n + 1) := fun n ↦ by
    dsimp [f]
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, Int.cast_neg, neg_sq]
  rw [hf0]
  simp_rw [hneg_eq, ← two_mul]
  have hgeom_sum : Summable fun n : ℕ ↦ Real.exp (-a) ^ (n + 1) := by
    have hr : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (Real.exp (-a))
  have hfn_le : ∀ n : ℕ, |2 * f (n + 1)| ≤ 2 * Real.exp (-a) ^ (n + 1) := fun n ↦ by
    dsimp [f]
    rw [abs_mul, abs_of_pos zero_lt_two, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, mul_le_mul_iff_right₀ zero_lt_two,
      Real.exp_le_exp]
    have hcast1 : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    have hn0 : 0 ≤ a * ((n : ℝ) * ((n : ℝ) + 1)) :=
      mul_nonneg ha_pos.le (mul_nonneg (Nat.cast_nonneg n) (by positivity))
    have hdiff : ((n : ℝ) + 1) * -a - -a * ((n : ℝ) + 1) ^ 2 = a * ((n : ℝ) * ((n : ℝ) + 1)) := by
      ring
    linarith
  have hfn_sum : Summable fun n : ℕ ↦ ‖2 * f (n + 1)‖ :=
    (hgeom_sum.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      simpa only [Real.norm_eq_abs] using hfn_le n
  have htsum_abs : |∑' n : ℕ, 2 * f (n + 1)| ≤ 2 * ∑' n : ℕ, Real.exp (-a) ^ (n + 1) := by
    calc
      |∑' n : ℕ, 2 * f (n + 1)| = ‖∑' n : ℕ, 2 * f (n + 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖2 * f (n + 1)‖ := norm_tsum_le_tsum_norm hfn_sum
      _ ≤ ∑' n : ℕ, 2 * Real.exp (-a) ^ (n + 1) :=
          hfn_sum.tsum_le_tsum (fun n ↦ by simpa only [Real.norm_eq_abs] using hfn_le n)
            (hgeom_sum.mul_left 2)
      _ = 2 * ∑' n : ℕ, Real.exp (-a) ^ (n + 1) := tsum_mul_left
  have hexp_le : Real.exp (-a) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ Real.exp a := by
      have h3 : (3 : ℝ) < a := by linarith [Real.pi_gt_three]
      have hsq : 1 + a + a ^ 2 / 2 ≤ Real.exp a := by
        have := Real.sum_le_exp_of_nonneg ha_pos.le 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at this
        norm_num [Nat.factorial] at this
        linarith
      nlinarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hgeom_val : ∑' n : ℕ, Real.exp (-a) ^ (n + 1) ≤ 1 / 3 := by
    have hr : Real.exp (-a) < 1 := by linarith
    have heq_g : (∑' n : ℕ, Real.exp (-a) ^ (n + 1)) =
        Real.exp (-a) * (1 - Real.exp (-a))⁻¹ := by
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
    rw [heq_g, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have habs_lt : |∑' n : ℕ, 2 * f (n + 1)| < 1 := by linarith
  linarith [(abs_lt.mp habs_lt).1]

theorem thetaMinus_zero_I_ne_zero {m : ℝ} (hm : 1 / 2 ≤ m) :
    thetaMinus 0 m I 0 ≠ 0 := by
  have h := thetaMinus_zero_real_pos (m := m) (y := 1) (by linarith) zero_lt_one (by linarith)
  simp only [Complex.ofReal_one, one_mul] at h
  intro h0
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl 0 h

theorem thetaPlus_zero_half_I_half_ne_zero :
    thetaPlus 0 (1 / 2) I (1 / 2) ≠ 0 := by
  have hs := summable_thetaPlus_term 0 (by norm_num : (0 : ℝ) < 1 / 2) im_I_pos (1 / 2)
  let f : ℤ → ℝ := fun n ↦ Real.cos (π / 2 * n) * Real.exp (-π * (n : ℝ) ^ 2)
  have hre_term (n : ℤ) : (thetaPlusTerm 0 (1 / 2) I (1 / 2) n).re = f n := by
    dsimp [f]
    rw [thetaPlusTerm_def, Complex.ofReal_zero, zero_div, add_zero]
    have hexp0 : cexp (2 * π * I * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) =
        ((Real.exp (-π * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      calc
        2 * π * I * I * (1 / 2) * (n : ℂ) ^ 2 = (I * I) * (π * (n : ℂ) ^ 2) := by ring
        _ = -1 * (π * (n : ℂ) ^ 2) := by rw [I_mul_I]
        _ = _ := by ring
    have hexp1 : cexp (2 * π * I * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
        2 * π * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) * (1 / 2)) =
        ((Real.exp (-π * (n : ℝ) ^ 2) : ℝ) : ℂ) *
          cexp (((π / 2 * (n : ℝ) : ℝ) : ℂ) * I) := by
      rw [Complex.exp_add, hexp0]; congr 2; push_cast; ring
    rw [hexp1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, mul_comm]
  have hf_sum : Summable f :=
    (Complex.reCLM.summable hs).congr fun n ↦ by rw [Complex.reCLM_apply, hre_term]
  have hre_eq : (thetaPlus 0 (1 / 2) I (1 / 2)).re = ∑' n : ℤ, f n := by
    have h1 := Complex.reCLM.map_tsum hs
    rw [Complex.reCLM_apply, ← thetaPlus_def] at h1
    exact h1.trans (tsum_congr fun n ↦ by rw [Complex.reCLM_apply, hre_term])
  have hpos : 0 < (thetaPlus 0 (1 / 2) I (1 / 2)).re := by
    rw [hre_eq, tsum_int_eq_zero_add_pairs hf_sum]
    have hf0 : f 0 = 1 := by simp [f]
    have hgeom : Summable fun k : ℕ ↦ (2 * Real.exp (-π)) * Real.exp (-π) ^ k :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _
    have hpair_le : ∀ k : ℕ, ‖f (k + 1) + f (-(k + 1 : ℤ))‖ ≤
        (2 * Real.exp (-π)) * Real.exp (-π) ^ k := fun k ↦ by
      have hb (m : ℤ) (hm : ((k : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2) :
          |f m| ≤ Real.exp (-π) * Real.exp (-π) ^ k := by
        dsimp [f]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hc : |Real.cos (π / 2 * m)| ≤ 1 := Real.abs_cos_le_one _
        have he : Real.exp (-π * (m : ℝ) ^ 2) ≤ Real.exp (-π) * Real.exp (-π) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          have hk_sq : 0 ≤ π * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have h1 : -π + (k : ℝ) * (-π) - (-π * ((k : ℝ) + 1) ^ 2) =
              π * (k : ℝ) + π * (k : ℝ) ^ 2 := by ring
          nlinarith [Real.pi_pos]
        exact (mul_le_of_le_one_left (Real.exp_pos _).le hc).trans he
      have h1 := hb (k + 1) (by push_cast; exact le_rfl)
      have h2 := hb (-(k + 1 : ℤ)) (by push_cast; rw [neg_sq])
      rw [Real.norm_eq_abs]
      linarith [abs_add_le (f (k + 1)) (f (-(k + 1 : ℤ)))]
    have hs_pair : Summable fun k : ℕ ↦ ‖f (k + 1) + f (-(k + 1 : ℤ))‖ :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpair_le
    have htail : |∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ)))| < 1 := by
      have h1 : |∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ)))| ≤
          2 * Real.exp (-π) * ∑' k : ℕ, Real.exp (-π) ^ k := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hs_pair).trans
          ((hs_pair.tsum_le_tsum hpair_le hgeom).trans (by rw [tsum_mul_left]))
      have hep : Real.exp (-π) ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ Real.exp π := by
          linarith [Real.add_one_le_exp π, Real.pi_gt_three]
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h4
      have hg : ∑' k : ℕ, Real.exp (-π) ^ k ≤ 4 / 3 := by
        rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith),
          inv_le_comm₀ (by linarith) (by positivity)]
        linarith
      nlinarith [Real.exp_pos (-π)]
    rw [hf0]
    linarith [(abs_lt.mp htail).1]
  intro h0
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem thetaMinus_zero_half_I_half_ne_zero :
    thetaMinus 0 (1 / 2) I (1 / 2) ≠ 0 := by
  have hs := summable_thetaMinus_term 0 (by norm_num : (0 : ℝ) < 1 / 2) im_I_pos (1 / 2)
  let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.cos (π / 2 * n) * Real.exp (-π * (n : ℝ) ^ 2)
  have hre_term (n : ℤ) : (thetaMinusTerm 0 (1 / 2) I (1 / 2) n).re = f n := by
    dsimp [f]
    rw [thetaMinusTerm_def, thetaPlusTerm_def, Complex.ofReal_zero, zero_div, add_zero]
    have hexp0 : cexp (2 * π * I * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) =
        ((Real.exp (-π * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      calc
        2 * π * I * I * (1 / 2) * (n : ℂ) ^ 2 = (I * I) * (π * (n : ℂ) ^ 2) := by ring
        _ = -1 * (π * (n : ℂ) ^ 2) := by rw [I_mul_I]
        _ = _ := by ring
    have hexp1 : cexp (2 * π * I * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
        2 * π * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) * (1 / 2)) =
        ((Real.exp (-π * (n : ℝ) ^ 2) : ℝ) : ℂ) *
          cexp (((π / 2 * (n : ℝ) : ℝ) : ℂ) * I) := by
      rw [Complex.exp_add, hexp0]; congr 2; push_cast; ring
    have hsign : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp1, hsign, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    ring
  have hf_sum : Summable f :=
    (Complex.reCLM.summable hs).congr fun n ↦ by rw [Complex.reCLM_apply, hre_term]
  have hre_eq : (thetaMinus 0 (1 / 2) I (1 / 2)).re = ∑' n : ℤ, f n := by
    have h1 := Complex.reCLM.map_tsum hs
    rw [Complex.reCLM_apply, ← thetaMinus_def] at h1
    exact h1.trans (tsum_congr fun n ↦ by rw [Complex.reCLM_apply, hre_term])
  have hpos : 0 < (thetaMinus 0 (1 / 2) I (1 / 2)).re := by
    rw [hre_eq, tsum_int_eq_zero_add_pairs hf_sum]
    have hf0 : f 0 = 1 := by simp [f]
    have hgeom : Summable fun k : ℕ ↦ (2 * Real.exp (-π)) * Real.exp (-π) ^ k :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _
    have hpair_le : ∀ k : ℕ, ‖f (k + 1) + f (-(k + 1 : ℤ))‖ ≤
        (2 * Real.exp (-π)) * Real.exp (-π) ^ k := fun k ↦ by
      have hb (m : ℤ) (hm : ((k : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2) :
          |f m| ≤ Real.exp (-π) * Real.exp (-π) ^ k := by
        dsimp [f]
        rw [abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          abs_of_pos (Real.exp_pos _)]
        have hc : |Real.cos (π / 2 * m)| ≤ 1 := Real.abs_cos_le_one _
        have he : Real.exp (-π * (m : ℝ) ^ 2) ≤ Real.exp (-π) * Real.exp (-π) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          have hk_sq : 0 ≤ π * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have h1 : -π + (k : ℝ) * (-π) - (-π * ((k : ℝ) + 1) ^ 2) =
              π * (k : ℝ) + π * (k : ℝ) ^ 2 := by ring
          nlinarith [Real.pi_pos]
        exact (mul_le_of_le_one_left (Real.exp_pos _).le hc).trans he
      have h1 := hb (k + 1) (by push_cast; exact le_rfl)
      have h2 := hb (-(k + 1 : ℤ)) (by push_cast; rw [neg_sq])
      rw [Real.norm_eq_abs]
      linarith [abs_add_le (f (k + 1)) (f (-(k + 1 : ℤ)))]
    have hs_pair : Summable fun k : ℕ ↦ ‖f (k + 1) + f (-(k + 1 : ℤ))‖ :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpair_le
    have htail : |∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ)))| < 1 := by
      have h1 : |∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ)))| ≤
          2 * Real.exp (-π) * ∑' k : ℕ, Real.exp (-π) ^ k := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hs_pair).trans
          ((hs_pair.tsum_le_tsum hpair_le hgeom).trans (by rw [tsum_mul_left]))
      have hep : Real.exp (-π) ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ Real.exp π := by
          linarith [Real.add_one_le_exp π, Real.pi_gt_three]
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h4
      have hg : ∑' k : ℕ, Real.exp (-π) ^ k ≤ 4 / 3 := by
        rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith),
          inv_le_comm₀ (by linarith) (by positivity)]
        linarith
      nlinarith [Real.exp_pos (-π)]
    rw [hf0]
    linarith [(abs_lt.mp htail).1]
  intro h0
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem thetaPlus_zero_three_halves_half_ne_zero :
    thetaPlus 0 (3 / 2) I (1 / 2) - thetaPlus 0 (3 / 2) I 0 ≠ 0 := by
  have hsP1 := summable_thetaPlus_term 0 (by norm_num : (0 : ℝ) < 3 / 2) im_I_pos (1 / 2)
  have hsP0 := summable_thetaPlus_term 0 (by norm_num : (0 : ℝ) < 3 / 2) im_I_pos 0
  intro hsub
  have heq : (∑' n : ℤ, (thetaPlusTerm 0 (3 / 2) I 0 n -
      thetaPlusTerm 0 (3 / 2) I (1 / 2) n)) = 0 := by
    rw [hsP0.tsum_sub hsP1, ← thetaPlus_def, ← thetaPlus_def]
    linear_combination -hsub
  have hre_term (n : ℤ) :
      (thetaPlusTerm 0 (3 / 2) I 0 n - thetaPlusTerm 0 (3 / 2) I (1 / 2) n).re =
        (1 - Real.cos (3 * π / 2 * n)) * Real.exp (-3 * π * (n : ℝ) ^ 2) := by
    rw [thetaPlusTerm_def, thetaPlusTerm_def, Complex.ofReal_zero, zero_div, add_zero, mul_zero,
      add_zero]
    have hexp0 : cexp (2 * π * I * I * ((3 / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) =
        ((Real.exp (-3 * π * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      calc
        2 * π * I * I * (3 / 2) * (n : ℂ) ^ 2 = (I * I) * (3 * π * (n : ℂ) ^ 2) := by ring
        _ = -1 * (3 * π * (n : ℂ) ^ 2) := by rw [I_mul_I]
        _ = _ := by ring
    have hexp1 : cexp (2 * π * I * I * ((3 / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
        2 * π * I * ((3 / 2 : ℝ) : ℂ) * (n : ℂ) * (1 / 2)) =
        ((Real.exp (-3 * π * (n : ℝ) ^ 2) : ℝ) : ℂ) *
          cexp (((3 * π / 2 * (n : ℝ) : ℝ) : ℂ) * I) := by
      rw [Complex.exp_add, hexp0]; congr 2; push_cast; ring
    rw [hexp0, hexp1, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    ring
  have hsR : Summable fun n : ℤ ↦
      (1 - Real.cos (3 * π / 2 * n)) * Real.exp (-3 * π * (n : ℝ) ^ 2) := by
    have h1 := Complex.reCLM.summable (hsP0.sub hsP1)
    exact h1.congr fun n ↦ by rw [Complex.reCLM_apply, hre_term]
  have hre0 : ∑' n : ℤ,
      (1 - Real.cos (3 * π / 2 * n)) * Real.exp (-3 * π * (n : ℝ) ^ 2) = 0 := by
    have h1 := Complex.reCLM.map_tsum (hsP0.sub hsP1)
    rw [heq, map_zero] at h1
    rw [← tsum_congr fun n ↦ (Complex.reCLM_apply _).trans (hre_term n)]
    exact h1.symm
  have hnn : ∀ n : ℤ,
      0 ≤ (1 - Real.cos (3 * π / 2 * n)) * Real.exp (-3 * π * (n : ℝ) ^ 2) := fun n ↦
    mul_nonneg (by linarith [Real.cos_le_one (3 * π / 2 * n)]) (Real.exp_pos _).le
  have hle := hsR.le_tsum 1 fun k _ ↦ hnn k
  rw [hre0] at hle
  have hcos1 : Real.cos (3 * π / 2 * ((1 : ℤ) : ℝ)) = 0 := by
    rw [Int.cast_one, mul_one, show (3 : ℝ) * π / 2 = π + π / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  rw [hcos1, sub_zero, one_mul] at hle
  linarith [Real.exp_pos (-3 * π * ((1 : ℤ) : ℝ) ^ 2)]

theorem thetaMinus_zero_three_halves_half_ne_zero :
    thetaMinus 0 (3 / 2) I (1 / 2) - thetaMinus 0 (3 / 2) I 0 ≠ 0 := by
  have hsM1 := summable_thetaMinus_term 0 (by norm_num : (0 : ℝ) < 3 / 2) im_I_pos (1 / 2)
  have hsM0 := summable_thetaMinus_term 0 (by norm_num : (0 : ℝ) < 3 / 2) im_I_pos 0
  intro hsub
  have heq : (∑' n : ℤ, (thetaMinusTerm 0 (3 / 2) I (1 / 2) n -
      thetaMinusTerm 0 (3 / 2) I 0 n)) = 0 := by
    rw [hsM1.tsum_sub hsM0, ← thetaMinus_def, ← thetaMinus_def, hsub]
  have hre_term (n : ℤ) :
      (thetaMinusTerm 0 (3 / 2) I (1 / 2) n - thetaMinusTerm 0 (3 / 2) I 0 n).re =
        (-1 : ℝ) ^ n * (Real.cos (3 * π / 2 * n) - 1) * Real.exp (-3 * π * (n : ℝ) ^ 2) := by
    rw [thetaMinusTerm_def, thetaMinusTerm_def, thetaPlusTerm_def, thetaPlusTerm_def,
      Complex.ofReal_zero, zero_div, add_zero, mul_zero, add_zero]
    have hexp0 : cexp (2 * π * I * I * ((3 / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) =
        ((Real.exp (-3 * π * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      calc
        2 * π * I * I * (3 / 2) * (n : ℂ) ^ 2 = (I * I) * (3 * π * (n : ℂ) ^ 2) := by ring
        _ = -1 * (3 * π * (n : ℂ) ^ 2) := by rw [I_mul_I]
        _ = _ := by ring
    have hexp1 : cexp (2 * π * I * I * ((3 / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
        2 * π * I * ((3 / 2 : ℝ) : ℂ) * (n : ℂ) * (1 / 2)) =
        ((Real.exp (-3 * π * (n : ℝ) ^ 2) : ℝ) : ℂ) *
          cexp (((3 * π / 2 * (n : ℝ) : ℝ) : ℂ) * I) := by
      rw [Complex.exp_add, hexp0]; congr 2; push_cast; ring
    have hsign : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp0, hexp1, hsign, ← mul_assoc, ← Complex.ofReal_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    ring
  let g : ℤ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * (Real.cos (3 * π / 2 * n) - 1) * Real.exp (-3 * π * (n : ℝ) ^ 2)
  have hg_sum : Summable g := by
    have h1 := Complex.reCLM.summable (hsM1.sub hsM0)
    exact h1.congr fun n ↦ by rw [Complex.reCLM_apply, hre_term]
  have hg_tsum : ∑' n : ℤ, g n = 0 := by
    have h1 := Complex.reCLM.map_tsum (hsM1.sub hsM0)
    rw [heq, map_zero] at h1
    rw [← tsum_congr fun n ↦ (Complex.reCLM_apply _).trans (hre_term n)]
    exact h1.symm
  rw [tsum_int_eq_zero_add_pairs hg_sum] at hg_tsum
  have hg0 : g 0 = 0 := by simp [g]
  have hg_even : ∀ n : ℤ, g (-n) = g n := fun n ↦ by
    dsimp [g]
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, Int.cast_neg, mul_neg, Real.cos_neg, neg_sq]
  rw [hg0, zero_add] at hg_tsum
  simp_rw [hg_even, ← two_mul] at hg_tsum
  have hg_nat_sum : Summable fun k : ℕ ↦ 2 * g ((k : ℤ) + 1) :=
    (hg_sum.comp_injective fun a b h ↦ by omega).mul_left 2
  rw [hg_nat_sum.tsum_eq_zero_add] at hg_tsum
  have hg1 : 2 * g (((0 : ℕ) : ℤ) + 1) = 2 * Real.exp (-3 * π) := by
    dsimp [g]
    rw [zpow_one, Int.cast_one, mul_one,
      show (3 : ℝ) * π / 2 = π + π / 2 by ring, Real.cos_add_pi_div_two, Real.sin_pi]
    simp only [one_pow, mul_one, one_mul, neg_zero, zero_sub, neg_mul, mul_neg, neg_neg]
  have hgeom : Summable fun k : ℕ ↦ (8 * Real.exp (-12 * π)) * Real.exp (-3 * π) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))).mul_left _
  have htail_bound : ∀ k : ℕ, ‖2 * g (((k + 1 : ℕ) : ℤ) + 1)‖ ≤
      (8 * Real.exp (-12 * π)) * Real.exp (-3 * π) ^ k := fun k ↦ by
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [abs_mul, abs_of_pos zero_lt_two, abs_mul, abs_mul, abs_zpow, abs_neg,
      abs_one, one_zpow, one_mul, abs_of_pos (Real.exp_pos _)]
    have hcos_le : |Real.cos (3 * π / 2 * (((k + 1 : ℕ) : ℤ) + 1 : ℤ)) - 1| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [Real.neg_one_le_cos (3 * π / 2 * (((k + 1 : ℕ) : ℤ) + 1 : ℤ))],
        by linarith [Real.cos_le_one (3 * π / 2 * (((k + 1 : ℕ) : ℤ) + 1 : ℤ))]⟩
    have hexp_le : Real.exp (-3 * π * ((((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2) ≤
        Real.exp (-12 * π) * Real.exp (-3 * π) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hcast : ((((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_sq : 0 ≤ π * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
      have hdiff : -12 * π + (k : ℝ) * (-3 * π) - (-3 * π * ((k : ℝ) + 2) ^ 2) =
          9 * π * (k : ℝ) + 3 * (π * (k : ℝ) ^ 2) := by ring
      nlinarith [Real.pi_pos]
    calc
      2 * (|Real.cos (3 * π / 2 * (((k + 1 : ℕ) : ℤ) + 1 : ℤ)) - 1| *
          Real.exp (-3 * π * ((((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2))
        ≤ 2 * (2 * (Real.exp (-12 * π) * Real.exp (-3 * π) ^ k)) := by
            gcongr
      _ ≤ (8 * Real.exp (-12 * π)) * Real.exp (-3 * π) ^ k := by
            have := mul_pos (Real.exp_pos (-12 * π)) (pow_pos (Real.exp_pos (-3 * π)) k)
            linarith
  have hs_tail : Summable fun k : ℕ ↦ ‖2 * g (((k + 1 : ℕ) : ℤ) + 1)‖ :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bound
  have hnorm_tail : ‖∑' k : ℕ, 2 * g (((k + 1 : ℕ) : ℤ) + 1)‖ < 2 * Real.exp (-3 * π) := by
    have h1 : ‖∑' k : ℕ, 2 * g (((k + 1 : ℕ) : ℤ) + 1)‖ ≤
        8 * Real.exp (-12 * π) * ∑' k : ℕ, Real.exp (-3 * π) ^ k :=
      (norm_tsum_le_tsum_norm hs_tail).trans
        ((hs_tail.tsum_le_tsum htail_bound hgeom).trans (by rw [tsum_mul_left]))
    have he3 : Real.exp (-3 * π) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp (3 * π) := by
        linarith [Real.add_one_le_exp (3 * π), Real.two_le_pi]
      rw [show (-3 * π : ℝ) = -(3 * π) by ring, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    have hgeom_le : ∑' k : ℕ, Real.exp (-3 * π) ^ k ≤ 2 := by
      rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith), inv_le_comm₀ (by linarith)
        zero_lt_two]
      linarith
    have h16 : 16 * Real.exp (-12 * π) < 2 * Real.exp (-3 * π) := by
      have h8 : (8 : ℝ) < Real.exp (9 * π) := by
        linarith [Real.add_one_le_exp (9 * π), Real.pi_gt_three]
      have hmul := mul_lt_mul_of_pos_right h8 (Real.exp_pos (-12 * π))
      rw [← Real.exp_add, show 9 * π + -12 * π = -3 * π by ring] at hmul
      linarith
    nlinarith [Real.exp_pos (-12 * π)]
  rw [hg1] at hg_tsum
  have hneg_eq : 2 * Real.exp (-3 * π) = -∑' k : ℕ, 2 * g (((k + 1 : ℕ) : ℤ) + 1) :=
    eq_neg_of_add_eq_zero_left hg_tsum
  have hn := congrArg norm hneg_eq
  rw [norm_neg, Real.norm_of_nonneg (by positivity)] at hn
  linarith

theorem thetaMinus_half_three_halves_I_pos :
    0 < (thetaMinus (1 / 2) (3 / 2) I 0).re := by
  have hs := summable_thetaMinus_term (1 / 2) (by norm_num : (0 : ℝ) < 3 / 2) im_I_pos 0
  let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.exp (-3 * π * ((n : ℝ) + 1 / 6) ^ 2)
  have hterm (n : ℤ) : thetaMinusTerm (1 / 2) (3 / 2) I 0 n = ((f n : ℝ) : ℂ) := by
    dsimp [f]
    rw [thetaMinusTerm_def, thetaPlusTerm_def, mul_zero, add_zero, Complex.ofReal_mul,
      Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_exp]
    congr 2
    push_cast
    calc
      2 * π * I * I * (3 / 2) * ((n : ℂ) + (1 / 2) / (2 * (3 / 2))) ^ 2
        = (I * I) * (3 * π * ((n : ℂ) + 1 / 6) ^ 2) := by ring
      _ = -1 * (3 * π * ((n : ℂ) + 1 / 6) ^ 2) := by rw [I_mul_I]
      _ = _ := by ring
  have hf_sum : Summable f := by
    have h1 := Complex.reCLM.summable (hs.congr hterm)
    exact h1.congr fun n ↦ by rw [Complex.reCLM_apply, Complex.ofReal_re]
  have heq : (thetaMinus (1 / 2) (3 / 2) I 0).re = ∑' n : ℤ, f n := by
    rw [thetaMinus_def, tsum_congr hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [heq, tsum_int_eq_zero_add_pairs hf_sum]
  have hf0 : f 0 = Real.exp (-π / 12) := by
    dsimp [f]; rw [zpow_zero, one_mul]; congr 1; ring
  have hgeom : Summable fun k : ℕ ↦ Real.exp (-2 * π) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hpair_le_f : ∀ k : ℕ, |f (k + 1) + f (-(k + 1 : ℤ))| ≤
      2 * Real.exp (-25 * π / 12) * Real.exp (-2 * π) ^ k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk_sq : 0 ≤ π * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
    have h1 : |f (k + 1)| ≤ Real.exp (-25 * π / 12) * Real.exp (-2 * π) ^ k := by
      dsimp [f]
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos (Real.exp_pos _),
        ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiff : -25 * π / 12 + (k : ℝ) * (-2 * π) - (-3 * π * ((k : ℝ) + 1 + 1 / 6) ^ 2) =
          2 * π + 5 * π * (k : ℝ) + 3 * (π * (k : ℝ) ^ 2) := by ring
      nlinarith [Real.pi_pos]
    have h2 : |f (-(k + 1 : ℤ))| ≤ Real.exp (-25 * π / 12) * Real.exp (-2 * π) ^ k := by
      dsimp [f]
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos (Real.exp_pos _),
        ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hcast : ((-(k + 1 : ℤ) : ℤ) : ℝ) = -(k : ℝ) - 1 := by push_cast; ring
      rw [hcast]
      have hdiff : -25 * π / 12 + (k : ℝ) * (-2 * π) - (-3 * π * (-(k : ℝ) - 1 + 1 / 6) ^ 2) =
          3 * π * (k : ℝ) + 3 * (π * (k : ℝ) ^ 2) := by ring
      nlinarith [Real.pi_pos]
    linarith [abs_add_le (f (k + 1)) (f (-(k + 1 : ℤ)))]
  have hpos_sum : Summable fun k : ℕ ↦ ‖f (k + 1) + f (-(k + 1 : ℤ))‖ :=
    (hgeom.mul_left (2 * Real.exp (-25 * π / 12))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by simpa only [Real.norm_eq_abs] using hpair_le_f k
  have htail_le :
      |∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ)))| ≤
        2 * Real.exp (-25 * π / 12) * ∑' k : ℕ, Real.exp (-2 * π) ^ k := by
    calc
      |∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ)))|
        = ‖∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ)))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (k + 1) + f (-(k + 1 : ℤ))‖ := norm_tsum_le_tsum_norm hpos_sum
      _ ≤ ∑' k : ℕ, 2 * Real.exp (-25 * π / 12) * Real.exp (-2 * π) ^ k :=
          hpos_sum.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hpair_le_f k)
            (hgeom.mul_left _)
      _ = 2 * Real.exp (-25 * π / 12) * ∑' k : ℕ, Real.exp (-2 * π) ^ k := tsum_mul_left
  have hexp2pi : Real.exp (-2 * π) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp (2 * π) := by
      linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]
    rw [show (-2 * π : ℝ) = -(2 * π) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hgeom_le : ∑' k : ℕ, Real.exp (-2 * π) ^ k ≤ 2 := by
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith), inv_le_comm₀ (by linarith)
      zero_lt_two]
    linarith
  have h4exp : 4 * Real.exp (-25 * π / 12) < Real.exp (-π / 12) := by
    have hgt : 4 < Real.exp (2 * π) := by
      have h3 : (6 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
      linarith [Real.add_one_le_exp (2 * π)]
    have hmul := mul_lt_mul_of_pos_right hgt (Real.exp_pos (-25 * π / 12))
    rw [← Real.exp_add, show 2 * π + -25 * π / 12 = -π / 12 by ring] at hmul
    exact hmul
  rw [hf0]
  have habs : |∑' k : ℕ, (f (k + 1) + f (-(k + 1 : ℤ)))| < Real.exp (-π / 12) := by
    nlinarith [Real.exp_pos (-25 * π / 12)]
  linarith [(abs_lt.mp habs).1]

theorem thetaMinus_seven_halves_three_halves_I_ne_zero :
    thetaMinus (7 / 2) (3 / 2) I 0 ≠ 0 := by
  rw [show (7 / 2 : ℝ) = 1 / 2 + 2 * (1 : ℤ) * (3 / 2) by norm_num,
    thetaMinus_shift_index (1 / 2) (by norm_num) 1 I 0, zpow_one, neg_one_mul, neg_ne_zero]
  intro h0
  have h := thetaMinus_half_three_halves_I_pos
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl 0 h

/-! ### Item 1: Lemma 2.3 (`(-)` sign with odd $p$) -/

private lemma phi1_neg_one_one_I_neg_quarter_ne_zero :
    phi1 (-1) 1 1 I (-1 / 4) (-1 / 4) 0 ≠ 0 := by
  have hs := summable_phi1Term (eps := -1) (by norm_num) zero_lt_one 1 im_I_pos (-1 / 4) (-1 / 4) 0
  have hn0 : ‖phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 0‖ = 1 / Real.sqrt 2 := by
    rw [phi1Term_def, zpow_zero, mul_zero, Complex.exp_zero, one_mul, one_mul, Int.cast_zero,
      zero_pow two_ne_zero, mul_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
    rw [show I * (0 : ℂ) + 0 = 0 by ring, zero_add, zero_mul, zero_add]
    have hexp : cexp (2 * π * I * (-1 / 4 : ℂ)) = -I := by
      rw [show (2 : ℂ) * π * I * (-1 / 4 : ℂ) = -(π / 2 * I) by ring, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, inv_I]
    rw [hexp, norm_div, norm_neg, norm_I, show (1 : ℂ) - -I = 1 + I by ring]
    have hnorm : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [hnorm]
  have hs_abs : Summable fun n : ℤ ↦ ‖phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 n‖ := hs.norm
  have hgeom : Summable fun k : ℕ ↦ (2 * Real.exp (-2 * π)) * Real.exp (-2 * π) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))).mul_left _
  have hpair_le (k : ℕ) :
      ‖phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1) +
          phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (-(k + 1 : ℤ))‖ ≤
        4 * Real.exp (-2 * π) * Real.exp (-2 * π) ^ k := by
    have hk_sq : 0 ≤ π * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
    have hb1 : ‖phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1)‖ ≤
        2 * Real.exp (-2 * π) * Real.exp (-2 * π) ^ k := by
      have hden := norm_one_sub_cexp_ge_half (τ := I) (w := -1 / 4) (k + 1 : ℤ) (by
        simp only [Complex.I_im, mul_one, show (-1 / 4 : ℂ).im = 0 by norm_num, add_zero]
        have : (1 : ℝ) ≤ ((k : ℤ) + 1 : ℤ) := by exact_mod_cast Nat.succ_pos k
        exact le_trans this (le_abs_self _))
      have hnum := phi1Term_num_norm (eps := -1) (by norm_num) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1)
      simp only [Complex.zero_im, mul_zero, sub_zero, show (-1 / 4 : ℂ).im = 0 by norm_num,
        add_zero, Real.exp_zero, one_mul, Complex.I_im, mul_one, one_mul] at hnum
      rw [phi1Term_def, norm_div, mul_zero, hnum]
      have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hexp_le : Real.exp (-2 * π * ((k : ℝ) + 1) ^ 2 + -2 * π * ((k : ℝ) + 1)) ≤
          Real.exp (-2 * π) * Real.exp (-2 * π) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hdiff : -2 * π + (k : ℝ) * (-2 * π) -
            (-2 * π * ((k : ℝ) + 1) ^ 2 + -2 * π * ((k : ℝ) + 1)) =
            2 * π + 4 * π * (k : ℝ) + 2 * (π * (k : ℝ) ^ 2) := by ring
        nlinarith [Real.pi_pos]
      calc
        Real.exp (-2 * π * ((k : ℝ) + 1) ^ 2 + -2 * π * ((k : ℝ) + 1)) /
            ‖1 - cexp (2 * π * I * (((k : ℤ) + 1 : ℤ) * I + -1 / 4))‖
          ≤ (Real.exp (-2 * π) * Real.exp (-2 * π) ^ k) / (1 / 2) := by
              exact div_le_div₀ (by positivity) hexp_le (by norm_num) hden
        _ = 2 * Real.exp (-2 * π) * Real.exp (-2 * π) ^ k := by ring
    have hb2 : ‖phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (-(k + 1 : ℤ))‖ ≤
        2 * Real.exp (-2 * π) * Real.exp (-2 * π) ^ k := by
      have hden := norm_one_sub_cexp_ge_half (τ := I) (w := -1 / 4) (-(k + 1 : ℤ)) (by
        simp only [Complex.I_im, mul_one, show (-1 / 4 : ℂ).im = 0 by norm_num, add_zero,
          Int.cast_neg, abs_neg]
        have : (1 : ℝ) ≤ ((k : ℤ) + 1 : ℤ) := by exact_mod_cast Nat.succ_pos k
        exact le_trans this (le_abs_self _))
      have hnum := phi1Term_num_norm (eps := -1) (by norm_num) 1 1 I (-1 / 4) (-1 / 4) 0
        (-(k + 1 : ℤ))
      simp only [Complex.zero_im, mul_zero, sub_zero, show (-1 / 4 : ℂ).im = 0 by norm_num,
        add_zero, Real.exp_zero, one_mul, Complex.I_im, mul_one, one_mul] at hnum
      rw [phi1Term_def, norm_div, mul_zero, hnum]
      have hcast : ((-(k + 1 : ℤ) : ℤ) : ℝ) = -((k : ℝ) + 1) := by push_cast; ring
      rw [hcast]
      rcases k with _ | k'
      · simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
        have he0 : -2 * π * (-(1 : ℝ)) ^ 2 + -2 * π * -(1 : ℝ) = 0 := by ring
        rw [he0, Real.exp_zero]
        have hden0 :
            Real.exp (2 * π) ≤
              ‖1 - cexp (2 * π * I * ((-(0 + 1 : ℤ) : ℤ) * I + -1 / 4))‖ := by
          have hex : cexp (2 * π * I * ((-(0 + 1 : ℤ) : ℤ) * I + -1 / 4)) =
              -I * ((Real.exp (2 * π) : ℝ) : ℂ) := by
            rw [show (2 : ℂ) * π * I * ((-(0 + 1 : ℤ) : ℤ) * I + -1 / 4) =
              -(π / 2 * I) + 2 * π * (-(I * I)) by push_cast; ring, I_mul_I, neg_neg, mul_one,
              Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I,
              Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
          rw [hex, show (1 : ℂ) - -I * ↑(Real.exp (2 * π)) = 1 + ↑(Real.exp (2 * π)) * I by ring]
          have him_le := Complex.abs_im_le_norm (1 + ((Real.exp (2 * π) : ℝ) : ℂ) * I)
          simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
            zero_add, abs_of_pos (Real.exp_pos _)] at him_le
          exact him_le
        calc
          1 / ‖1 - cexp (2 * π * I * ((-(0 + 1 : ℤ) : ℤ) * I + -1 / 4))‖
            ≤ 1 / Real.exp (2 * π) := one_div_le_one_div_of_le (Real.exp_pos _) hden0
          _ = Real.exp (-2 * π) := by rw [one_div, ← Real.exp_neg]; ring_nf
          _ ≤ 2 * Real.exp (-2 * π) := by linarith [Real.exp_pos (-2 * π)]
      · have hexp_le' :
            Real.exp (-2 * π * (-(((k' + 1 : ℕ) : ℝ) + 1)) ^ 2 +
              -2 * π * -(((k' + 1 : ℕ) : ℝ) + 1)) ≤
            Real.exp (-2 * π) * Real.exp (-2 * π) ^ (k' + 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          have hk0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
          have hk_sq' : 0 ≤ π * (k' : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
          have hdiff' : -2 * π + ((k' : ℝ) + 1) * (-2 * π) -
              (-2 * π * (-((k' : ℝ) + 1 + 1)) ^ 2 + -2 * π * -((k' : ℝ) + 1 + 1)) =
              4 * π * (k' : ℝ) + 2 * (π * (k' : ℝ) ^ 2) := by ring
          nlinarith [Real.pi_pos]
        calc
          Real.exp (-2 * π * (-(((k' + 1 : ℕ) : ℝ) + 1)) ^ 2 +
              -2 * π * -(((k' + 1 : ℕ) : ℝ) + 1)) /
              ‖1 - cexp (2 * π * I * ((-(((k' + 1 : ℕ) : ℤ) + 1) : ℤ) * I + -1 / 4))‖
            ≤ (Real.exp (-2 * π) * Real.exp (-2 * π) ^ (k' + 1)) / (1 / 2) :=
                div_le_div₀ (by positivity) hexp_le' (by norm_num) hden
          _ = 2 * Real.exp (-2 * π) * Real.exp (-2 * π) ^ (k' + 1) := by ring
    linarith [norm_add_le (phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1))
      (phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (-(k + 1 : ℤ)))]
  have hs_pair : Summable fun k : ℕ ↦
      ‖phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1) +
        phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (-(k + 1 : ℤ))‖ :=
    (hgeom.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      linarith [hpair_le k]
  have htail_norm :
      ‖∑' k : ℕ, (phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1) +
          phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (-(k + 1 : ℤ)))‖ < 1 / Real.sqrt 2 := by
    have hle1 : ‖∑' k : ℕ, (phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1) +
        phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (-(k + 1 : ℤ)))‖ ≤
        4 * Real.exp (-2 * π) * ∑' k : ℕ, Real.exp (-2 * π) ^ k := by
      calc
        _ ≤ ∑' k : ℕ, ‖phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1) +
              phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (-(k + 1 : ℤ))‖ :=
            norm_tsum_le_tsum_norm hs_pair
        _ ≤ ∑' k : ℕ, (4 * Real.exp (-2 * π)) * Real.exp (-2 * π) ^ k :=
            hs_pair.tsum_le_tsum hpair_le
              ((summable_geometric_of_lt_one (Real.exp_pos _).le
                (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))).mul_left _)
        _ = 4 * Real.exp (-2 * π) * ∑' k : ℕ, Real.exp (-2 * π) ^ k := tsum_mul_left
    have hexp_small : Real.exp (-2 * π) ≤ 1 / 25 := by
      have h25 : (25 : ℝ) ≤ Real.exp (2 * π) := by
        have h6 : (6 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
        have ht := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) 4
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at ht
        norm_num [Nat.factorial] at ht
        nlinarith
      rw [show (-2 * π : ℝ) = -(2 * π) by ring, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h25
    have hgeom_val : ∑' k : ℕ, Real.exp (-2 * π) ^ k ≤ 25 / 24 := by
      rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith),
        inv_le_comm₀ (by linarith) (by positivity)]
      linarith
    have hlt_half : 4 * Real.exp (-2 * π) * ∑' k : ℕ, Real.exp (-2 * π) ^ k ≤ 1 / 6 := by
      nlinarith [Real.exp_pos (-2 * π)]
    have hhalf_lt : (1 / 6 : ℝ) < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)]
      have : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' zero_lt_two]; norm_num
      linarith
    linarith
  intro h0
  rw [phi1_def, tsum_int_eq_zero_add_pairs hs] at h0
  have heq : phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 0 =
      -∑' k : ℕ, (phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (k + 1) +
        phi1Term (-1) 1 1 I (-1 / 4) (-1 / 4) 0 (-(k + 1 : ℤ))) :=
    eq_neg_of_add_eq_zero_left h0
  have hnorm_eq := congrArg norm heq
  rw [norm_neg, hn0] at hnorm_eq
  linarith

/-- **Counterexample for Lemma 2.3** (`\label{m1:lemma:2022-917c}`, `main.tex` lines 295--332):
at $m = 1 \in \frac12\mathbb{N}_+$, $s = 0 \in \frac12\mathbb{Z}$, $p = 1 \in \mathbb{Z}_{\ge 0}$
($mp = 1 \in \mathbb{Z}$), $\tau = i \in \mathbb{H}$, and $z_1 = z_2 = \frac14 \notin
\mathbb{Z}i + \mathbb{Z}$, the printed `(-)`-sign formula fails because $\Phi_2^{(-)}$ acquires
$(-1)^p = -1$. -/
theorem errata_lemma_2_3_counterexample :
    phiAst (-1) 1 0 I (1 / 4) (1 / 4 + (1 : ℤ) * I) 0 ≠
      cexp (-2 * π * I * (1 : ℝ) * (1 : ℤ) * (1 / 4 : ℂ)) *
          phiAst (-1) 1 0 I (1 / 4) (1 / 4) 0 -
        cexp (-2 * π * I * (1 : ℝ) * (1 : ℤ) * (1 / 4 : ℂ)) *
          ∑ k ∈ Finset.range 1,
            cexp (π * I * ((0 : ℝ) + k) * ((1 / 4 : ℂ) - 1 / 4)) *
              cexp (2 * π * I * I * (-(((0 : ℝ) + k : ℂ) ^ 2) / (4 * (1 : ℝ)))) *
              (thetaMinus (0 + k) 1 I ((1 / 4 : ℂ) + 1 / 4) +
                thetaMinus (-(0 + k)) 1 I ((1 / 4 : ℂ) + 1 / 4)) := by
  have hz1 : (1 / 4 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice :=
    quarter_notMem_lattice_I
  have hmpr : ((1 : ℤ) : ℝ) = (1 : ℝ) * (1 : ℤ) := by norm_num
  have h1 := phi1_add_tau_mul (-1) 1 0 1 1 hmpr I (1 / 4) (1 / 4)
  have h2 := phi2_add_tau_mul (by norm_num : (-1 : ℂ) ≠ 0) 1 0 1 1 hmpr I (1 / 4) (1 / 4)
  have hstep := phiAst_neg_sub_one_sub (m := 1) zero_lt_one 1 im_I_pos hz1 hz1
  rw [show (1 : ℝ) - 1 = 0 by norm_num, sub_self, neg_zero] at hstep
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, neg_zero,
    Complex.ofReal_zero, mul_zero, zero_pow two_ne_zero, zero_div, Complex.exp_zero]
  rw [phiAst_def (-1) 1 0 I (1 / 4) (1 / 4 + (1 : ℤ) * I) 0, h1, h2, zpow_one, zero_add,
    Int.cast_one, Complex.ofReal_one]
  intro heq
  have hcancel :
      cexp (-2 * π * I * 1 * 1 * (1 / 4 : ℂ)) *
          (phi1 (-1) 1 1 I (1 / 4) (1 / 4) 0 - phi2 (-1) 1 1 I (1 / 4) (1 / 4) 0) =
        cexp (-2 * π * I * 1 * 1 * (1 / 4 : ℂ)) *
          (phi1 (-1) 1 1 I (1 / 4) (1 / 4) 0 + phi2 (-1) 1 1 I (1 / 4) (1 / 4) 0) := by
    have hrhs :
        phiAst (-1) 1 0 I (1 / 4) (1 / 4) 0 -
            (thetaMinus 0 1 I ((1 / 4 : ℂ) + 1 / 4) +
              thetaMinus 0 1 I ((1 / 4 : ℂ) + 1 / 4)) =
          phiAst (-1) 1 1 I (1 / 4) (1 / 4) 0 := by
      have hs' := hstep
      have hexp0 : cexp (2 * π * I * I * (-(((1 : ℝ) : ℂ) - 1) ^ 2 / (4 * ((1 : ℝ) : ℂ)))) = 1 := by
        rw [Complex.ofReal_one, sub_self, zero_pow two_ne_zero, neg_zero, zero_div, mul_zero,
          Complex.exp_zero]
      rw [mul_zero, Complex.exp_zero, one_mul, hexp0, one_mul] at hs'
      linear_combination hs'
    rw [phiAst_def (-1) 1 1 I (1 / 4) (1 / 4) 0] at hrhs
    rw [sub_self, mul_zero, Complex.exp_zero, one_mul, one_mul] at heq
    have hp1_1 : phi1 (-1) 1 ((1 : ℤ) : ℝ) I (1 / 4) (1 / 4) 0 =
        phi1 (-1) 1 1 I (1 / 4) (1 / 4) 0 := by rw [Int.cast_one]
    have hp2_1 : phi2 (-1) 1 ((1 : ℤ) : ℝ) I (1 / 4) (1 / 4) 0 =
        phi2 (-1) 1 1 I (1 / 4) (1 / 4) 0 := by rw [Int.cast_one]
    rw [hp1_1, hp2_1] at heq
    linear_combination heq + cexp (-2 * π * I * 1 * 1 * (1 / 4 : ℂ)) * hrhs
  have hdiff := mul_left_cancel₀ (Complex.exp_ne_zero _) hcancel
  have hp2 : phi2 (-1) 1 1 I (1 / 4) (1 / 4) 0 = 0 := by
    have : (2 : ℂ) * phi2 (-1) 1 1 I (1 / 4) (1 / 4) 0 = 0 := by linear_combination -hdiff
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [phi2_def, show -(1 / 4 : ℂ) = -1 / 4 by ring] at hp2
  exact phi1_neg_one_one_I_neg_quarter_ne_zero hp2

/-! ### Item 2: Lemma 4.1 (`(\tau, 0)` vs. `(\tau, z)`) -/

/-- **Counterexample for Lemma 4.1** (`\label{m1:lemma:2022-918a}`, `main.tex` line 1172):
at $m = 1$, $p = 0$, $\tau = i$, and $z = \frac12$ (where $\theta_{0, \frac12}(i, \frac12) \neq
0$), replacing $(\tau, z)$ by the printed $(\tau, 0)$ in $[\theta_{p, m+\frac12} +
\theta_{-p, m+\frac12}]$ falsifies the formula. -/
theorem errata_lemma_4_1_counterexample :
    thetaMinus (2 * (1 : ℕ) * (0 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 *
        phiAst 1 (1 : ℕ) 0 I ((1 / 2 : ℂ) / 2 + I / 2 - 1 / 2 + (0 : ℤ) * I)
          ((1 / 2 : ℂ) / 2 - I / 2 + 1 / 2 - (0 : ℤ) * I) 0 ≠
      cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (0 : ℤ) + 1) ^ 2)) *
          (ModularForm.eta I ^ 3 / thetaPlus 0 (1 / 2) I (1 / 2)) *
          (thetaPlus (0 : ℤ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 +
            thetaPlus (-(0 : ℤ) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0) -
        cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (0 : ℤ) + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Ico (0 : ℤ) j,
                ∑ k ∈ Finset.Ioo (0 : ℤ) (1 : ℤ), specBlock2Term (-1) 1 0 I (1 / 2) j r k) -
              ∑ r ∈ Finset.Ico j (0 : ℤ),
                ∑ k ∈ Finset.Ioo (0 : ℤ) (1 : ℤ), specBlock2Term (-1) 1 0 I (1 / 2) j r k)) -
        cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (0 : ℤ) + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Icc (0 : ℤ) j,
                ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), specBlock1Term (-1) 1 0 I (1 / 2) j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), specBlock1Term (-1) 1 0 I (1 / 2) j r k)) +
        thetaMinus (2 * (1 : ℕ) * (0 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 *
          ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (-1 : ℂ) ^ k *
            cexp (2 * π * I * I * (-(k : ℂ) ^ 2 / (4 * (1 : ℕ)) + k / 2 * (2 * (0 : ℤ) + 1))) *
            (thetaPlus k (1 : ℕ) I (1 / 2) + thetaPlus (-k) (1 : ℕ) I (1 / 2)) := by
  have hz : thetaPlus 0 (1 / 2) I (1 / 2) ≠ 0 := thetaPlus_zero_half_I_half_ne_zero
  have htrue := lemma_4_1 one_pos 0 im_I_pos hz
  intro hfalse
  have hdiff :
      cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (0 : ℤ) + 1) ^ 2)) *
        (ModularForm.eta I ^ 3 / thetaPlus 0 (1 / 2) I (1 / 2)) *
        ((thetaPlus (0 : ℤ) (((1 : ℕ) : ℝ) + 1 / 2) I (1 / 2) +
            thetaPlus (-(0 : ℤ) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I (1 / 2)) -
          (thetaPlus (0 : ℤ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 +
            thetaPlus (-(0 : ℤ) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0)) = 0 := by
    linear_combination hfalse - htrue
  have heta : ModularForm.eta I ^ 3 / thetaPlus 0 (1 / 2) I (1 / 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (ModularForm.eta_ne_zero im_I_pos)) hz
  have hth0 := ((mul_eq_zero.mp hdiff).resolve_left
    (mul_ne_zero (Complex.exp_ne_zero _) heta))
  rw [Int.cast_zero, neg_zero, show ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hth0
  exact thetaPlus_zero_three_halves_half_ne_zero (by
    have : (2 : ℂ) * (thetaPlus 0 (3 / 2) I (1 / 2) - thetaPlus 0 (3 / 2) I 0) = 0 := by
      linear_combination hth0
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero)

/-! ### Item 3: Lemma 4.2 (`(\tau, 0)` vs. `(\tau, z)` and `+p\tau` vs. `-p\tau`) -/

/-- **Counterexample for Lemma 4.2 (right-hand side $(\tau, 0)$ typo)**
(`\label{m1:lemma:2022-918b}`, `main.tex` line 1564): at $m = 1, p = 0, \tau = i, z = \frac12$
(where $+p\tau = -p\tau = 0$, so the left-hand side agrees with the repaired statement), replacing
$(\tau, z)$ by $(\tau, 0)$ in $[\theta_{p, m+\frac12}^{(-)} + \theta_{-p, m+\frac12}^{(-)}]$
falsifies the formula. -/
theorem errata_lemma_4_2_z_arg_counterexample :
    thetaMinus (2 * (1 : ℕ) * (0 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 *
        phiAst 1 (1 : ℕ) 0 I ((1 / 2 : ℂ) / 2 + I / 2 + (0 : ℤ) * I)
          ((1 / 2 : ℂ) / 2 - I / 2 + (0 : ℤ) * I) 0 ≠
      (-1 : ℂ) ^ (0 : ℤ) *
          cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (0 : ℤ) + 1) ^ 2)) *
          (ModularForm.eta I ^ 3 / thetaMinus 0 (1 / 2) I (1 / 2)) *
          (thetaMinus (0 : ℤ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 +
            thetaMinus (-(0 : ℤ) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0) -
        cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (0 : ℤ) + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Ico (0 : ℤ) j,
                ∑ k ∈ Finset.Ioo (0 : ℤ) (1 : ℤ), specBlock2Term 1 1 0 I (1 / 2) j r k) -
              ∑ r ∈ Finset.Ico j (0 : ℤ),
                ∑ k ∈ Finset.Ioo (0 : ℤ) (1 : ℤ), specBlock2Term 1 1 0 I (1 / 2) j r k)) -
        cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (0 : ℤ) + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Icc (0 : ℤ) j,
                ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), specBlock1Term 1 1 0 I (1 / 2) j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), specBlock1Term 1 1 0 I (1 / 2) j r k)) +
        thetaMinus (2 * (1 : ℕ) * (0 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 *
          ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ),
            cexp (2 * π * I * I * (-(k : ℂ) ^ 2 / (4 * (1 : ℕ)) + k / 2 * (2 * (0 : ℤ) + 1))) *
            (thetaPlus k (1 : ℕ) I (1 / 2) + thetaPlus (-k) (1 : ℕ) I (1 / 2)) := by
  have hz : thetaMinus 0 (1 / 2) I (1 / 2) ≠ 0 := thetaMinus_zero_half_I_half_ne_zero
  have htrue := lemma_4_2 one_pos 0 im_I_pos hz
  rw [show (1 / 2 : ℂ) / 2 - I / 2 - (0 : ℤ) * I = (1 / 2 : ℂ) / 2 - I / 2 + (0 : ℤ) * I by
    ring] at htrue
  intro hfalse
  have hdiff :
      (-1 : ℂ) ^ (0 : ℤ) *
        cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (0 : ℤ) + 1) ^ 2)) *
        (ModularForm.eta I ^ 3 / thetaMinus 0 (1 / 2) I (1 / 2)) *
        ((thetaMinus (0 : ℤ) (((1 : ℕ) : ℝ) + 1 / 2) I (1 / 2) +
            thetaMinus (-(0 : ℤ) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I (1 / 2)) -
          (thetaMinus (0 : ℤ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 +
            thetaMinus (-(0 : ℤ) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0)) = 0 := by
    linear_combination hfalse - htrue
  have heta : ModularForm.eta I ^ 3 / thetaMinus 0 (1 / 2) I (1 / 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (ModularForm.eta_ne_zero im_I_pos)) hz
  rw [zpow_zero, one_mul] at hdiff
  have hth0 := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (Complex.exp_ne_zero _) heta)
  rw [Int.cast_zero, neg_zero, show ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hth0
  exact thetaMinus_zero_three_halves_half_ne_zero (by
    have : (2 : ℂ) * (thetaMinus 0 (3 / 2) I (1 / 2) - thetaMinus 0 (3 / 2) I 0) = 0 := by
      linear_combination hth0
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero)

theorem neg_half_I_notMem_lattice_I :
    (-I / 2 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro h
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp h
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
    UpperHalfPlane.coe_I] at hab
  have him := congrArg Complex.im hab
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.neg_im, Complex.I_im,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, mul_one, mul_zero,
    add_zero] at him
  have h2 : 2 * a = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * a = -1)
  omega

theorem half_I_notMem_lattice_I :
    (I / 2 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro h
  refine neg_half_I_notMem_lattice_I ?_
  simpa [neg_div] using neg_mem h

private lemma neg_three_halves_I_notMem_lattice_I :
    (-3 * I / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
  intro h
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp h
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
  have him := congrArg Complex.im hab
  have hrhs : (-3 * I / 2 : ℂ).im = -3 / 2 := by norm_num
  rw [hrhs] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
    Complex.intCast_im, mul_one, mul_zero, add_zero] at him
  have h2 : 2 * a = -3 := by exact_mod_cast (by linarith : (2 : ℝ) * a = -3)
  omega

theorem thetaPlus_one_one_I_pos : 0 < (thetaPlus 1 1 I 0).re := by
  have hs := summable_thetaPlus_term 1 zero_lt_one im_I_pos 0
  have hterm (n : ℤ) : thetaPlusTerm 1 1 I 0 n =
      ((Real.exp (-2 * π * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
    rw [thetaPlusTerm_def, mul_zero, add_zero, Complex.ofReal_exp]
    congr 1; push_cast
    calc
      2 * π * I * I * 1 * ((n : ℂ) + 1 / (2 * 1)) ^ 2
        = (I * I) * (2 * π * ((n : ℂ) + 1 / 2) ^ 2) := by ring
      _ = -1 * (2 * π * ((n : ℂ) + 1 / 2) ^ 2) := by rw [I_mul_I]
      _ = _ := by ring
  have hsumR : Summable fun n : ℤ ↦ Real.exp (-2 * π * ((n : ℝ) + 1 / 2) ^ 2) := by
    have h1 := Complex.reCLM.summable (hs.congr hterm)
    exact h1.congr fun n ↦ by rw [Complex.reCLM_apply, Complex.ofReal_re]
  have hth1 : thetaPlus 1 1 I 0 =
      ((∑' n : ℤ, Real.exp (-2 * π * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
    rw [thetaPlus_def, tsum_congr hterm, ← Complex.ofReal_tsum]
  rw [hth1, Complex.ofReal_re]
  have hle := hsumR.le_tsum 0 fun k _ ↦ (Real.exp_pos _).le
  linarith [Real.exp_pos (-2 * π * (((0 : ℤ) : ℝ) + 1 / 2) ^ 2)]

theorem phiAdd_one_I_neg_half_I_half_I_eq :
    phiAdd 1 I (-I / 2) (I / 2) =
      ((Real.exp (-π / 2) : ℝ) : ℂ) * thetaPlus 1 1 I 0 := by
  have hpair := phiAdd_neg_add_self one_pos im_I_pos (I / 2) (-I / 2)
  rw [show -(I / 2 : ℂ) = -I / 2 by ring, show -(-I / 2 : ℂ) = I / 2 by ring,
    show (I / 2 : ℂ) + -I / 2 = 0 by ring, Nat.cast_one] at hpair
  have h53 := lemma_5_3_part2 one_pos im_I_pos 0
  rw [show (0 : ℂ) / 2 + I / 2 = I / 2 by ring,
    show (0 : ℂ) / 2 - I / 2 = -I / 2 by ring] at h53
  have hIcc : Finset.Icc (0 : ℤ) (2 * (1 : ℕ)) = {0, 1, 2} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h53
  have hth2 : thetaPlus 2 1 I 0 = thetaPlus 0 1 I 0 := by
    simpa using thetaPlus_shift_index 0 one_ne_zero 1 I 0
  have hexp0 : cexp (2 * π * I * I * (-(1 : ℂ) / (4 * (1 : ℕ)) * ((0 : ℤ) : ℂ) *
      (((0 : ℤ) : ℂ) - 2 * (1 : ℕ)))) = 1 := by simp
  have hexp1 : cexp (2 * π * I * I * (-(1 : ℂ) / (4 * (1 : ℕ)) * ((1 : ℤ) : ℂ) *
      (((1 : ℤ) : ℂ) - 2 * (1 : ℕ)))) = ((Real.exp (-π / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; push_cast
    calc
      2 * π * I * I * (-1 / (4 * 1) * 1 * (1 - 2 * 1))
        = (I * I) * (π / 2) := by ring
      _ = -π / 2 := by rw [I_mul_I]; ring
  have hexp2 : cexp (2 * π * I * I * (-(1 : ℂ) / (4 * (1 : ℕ)) * ((2 : ℤ) : ℂ) *
      (((2 : ℤ) : ℂ) - 2 * (1 : ℕ)))) = 1 := by
    have h0 : (-(1 : ℂ) / (4 * (1 : ℕ)) * ((2 : ℤ) : ℂ) * (((2 : ℤ) : ℂ) - 2 * (1 : ℕ))) = 0 := by
      push_cast; ring
    rw [h0, mul_zero, Complex.exp_zero]
  rw [hexp0, hexp1, hexp2, one_mul, one_mul] at h53
  simp only [Nat.cast_one, Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h53
  rw [hth2] at h53
  linear_combination hpair - h53

theorem phiAdd_one_I_neg_half_I_half_I_pos :
    0 < (phiAdd 1 I (-I / 2) (I / 2)).re := by
  rw [phiAdd_one_I_neg_half_I_half_I_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_pos (Real.exp_pos _) thetaPlus_one_one_I_pos

theorem phiAst_one_I_neg_half_I_half_I_eq :
    phiAst 1 1 0 I (-I / 2) (I / 2) 0 = -phiAdd 1 I (-I / 2) (I / 2) := by
  have hhalf_not : (1 / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
    intro h
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp h
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
    have hre := congrArg Complex.re hab
    have hrhs : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    rw [hrhs] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero] at hre
    have h2 : 2 * b = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * b = 1)
    omega
  have hneg_half_not : (-1 / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨I, im_I_pos⟩).lattice := by
    intro h
    refine hhalf_not ?_
    simpa [neg_div] using neg_mem h
  have hper : phiTildeAst 1 I (1 / 2) (-1 / 2) = phiTildeAst 1 I (-1 / 2) (1 / 2) := by
    rw [show (1 / 2 : ℂ) = -1 / 2 + 1 by ring, phiTildeAst_add_one_fst one_pos,
      ← phiTildeAst_add_one_snd one_pos I (-1 / 2) (-1 / 2),
      show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring]
  have hanti := phiTildeAst_antisymm one_pos im_I_pos hneg_half_not hhalf_not
  have hzero_real : phiTildeAst 1 I (-1 / 2) (1 / 2) = 0 := by
    have h2 : (2 : ℂ) * phiTildeAst 1 I (-1 / 2) (1 / 2) = 0 := by
      linear_combination hanti - hper
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hS := phiTildeAst_S_transform one_pos im_I_pos neg_half_I_notMem_lattice_I
    half_I_notMem_lattice_I
  rw [show (-1 / I : ℂ) = I by field_simp [I_ne_zero]; rw [I_sq],
    show (-I / 2 : ℂ) / I = -1 / 2 by field_simp [I_ne_zero],
    show (I / 2 : ℂ) / I = 1 / 2 by field_simp [I_ne_zero], hzero_real] at hS
  have hzero : phiTildeAst 1 I (-I / 2) (I / 2) = 0 :=
    (mul_eq_zero.mp hS.symm).resolve_left (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _))
  rw [phiTildeAst_def, Nat.cast_one] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

private lemma phiAst_one_I_neg_half_I_shift_ne :
    phiAst 1 1 0 I (-I / 2) (I / 2) 0 ≠ phiAst 1 1 0 I (-I / 2) (-3 * I / 2) 0 := by
  have hl23 := phiAst_pos_add_tau_mul_nonneg (m := 1) zero_lt_one 0 (p := 2) (by omega) 2
    (by norm_num) im_I_pos neg_half_I_notMem_lattice_I neg_three_halves_I_notMem_lattice_I
  rw [show (-3 * I / 2 : ℂ) + (2 : ℤ) * I = I / 2 by push_cast; ring] at hl23
  have hexp_pre : cexp (-2 * π * I * (1 : ℝ) * (2 : ℤ) * (-I / 2 : ℂ)) =
      ((Real.exp (-2 * π) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    calc
      -2 * π * I * 1 * 2 * (-I / 2 : ℂ) = (I * I) * (2 * π) := by ring
      _ = -2 * π := by rw [I_mul_I]; ring
  have hsum_eq :
      (∑ k ∈ Finset.range (2 : ℤ).toNat,
          cexp (π * I * ((0 : ℝ) + k) * ((-I / 2 : ℂ) - (-3 * I / 2))) *
            cexp (2 * π * I * I * (-(((0 : ℝ) + k : ℂ) ^ 2) / (4 * (1 : ℝ)))) *
            (thetaPlus (0 + k) 1 I ((-I / 2 : ℂ) + (-3 * I / 2)) +
              thetaPlus (-(0 + k)) 1 I ((-I / 2 : ℂ) + (-3 * I / 2)))) =
        ((2 * Real.exp (2 * π) : ℝ) : ℂ) * thetaPlus 0 1 I 0 +
          ((2 * Real.exp (-π / 2) * Real.exp (2 * π) : ℝ) : ℂ) * thetaPlus 1 1 I 0 := by
    have h2 : (2 : ℤ).toNat = 2 := rfl
    rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add, neg_zero, Complex.ofReal_zero,
      Complex.ofReal_one, zero_mul, mul_zero, zero_pow two_ne_zero, zero_div, Complex.exp_zero,
      one_mul, show (-I / 2 : ℂ) + (-3 * I / 2) = ((-2 : ℝ) : ℂ) * I by push_cast; ring,
      show (-I / 2 : ℂ) - (-3 * I / 2) = I by ring]
    have ht0 := thetaPlus_add_real_mul_tau 0 one_ne_zero (-2) I 0
    have ht1 := thetaPlus_add_real_mul_tau 1 one_ne_zero (-2) I 0
    have htn1 := thetaPlus_add_real_mul_tau (-1) one_ne_zero (-2) I 0
    rw [zero_add] at ht0 ht1 htn1
    have hij0 : thetaPlus (0 + 1 * (-2 : ℝ)) 1 I 0 = thetaPlus 0 1 I 0 := by
      rw [show (0 : ℝ) + 1 * (-2 : ℝ) = 0 + 2 * (-1 : ℤ) * 1 by norm_num]
      exact thetaPlus_shift_index 0 one_ne_zero (-1) I 0
    have hij1 : thetaPlus (1 + 1 * (-2 : ℝ)) 1 I 0 = thetaPlus 1 1 I 0 := by
      rw [show (1 : ℝ) + 1 * (-2 : ℝ) = -1 by norm_num, thetaPlus_neg_index, neg_zero]
    have hijn1 : thetaPlus (-1 + 1 * (-2 : ℝ)) 1 I 0 = thetaPlus 1 1 I 0 := by
      rw [show (-1 : ℝ) + 1 * (-2 : ℝ) = -1 + 2 * (-1 : ℤ) * 1 by norm_num,
        thetaPlus_shift_index (-1) one_ne_zero (-1) I 0, thetaPlus_neg_index, neg_zero]
    have he_shift : cexp (-π * I * (1 : ℝ) * ((-2 : ℝ) : ℂ) ^ 2 * I / 2 -
        π * I * (1 : ℝ) * ((-2 : ℝ) : ℂ) * 0) = ((Real.exp (2 * π) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      calc
        -π * I * 1 * (-2) ^ 2 * I / 2 - π * I * 1 * -2 * 0 = -2 * π * (I * I) := by ring
        _ = 2 * π := by rw [I_mul_I]; ring
    have he_k1 : cexp (π * I * I) * cexp (2 * π * I * I * (-(1 : ℂ) ^ 2 / (4 * (1 : ℝ)))) =
        ((Real.exp (-π / 2) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast
      calc
        π * I * I + 2 * π * I * I * (-1 ^ 2 / (4 * 1))
          = (I * I) * (π / 2) := by ring
        _ = -π / 2 := by rw [I_mul_I]; ring
    rw [ht0, ht1, htn1, hij0, hij1, hijn1, he_shift,
      show cexp (π * I * (1 : ℂ) * I) = cexp (π * I * I) by congr 1; ring,
      show (-1 ^ 2 / (4 * (1 : ℂ))) = (-(1 : ℂ) ^ 2 / (4 * (1 : ℝ))) by push_cast; ring, he_k1]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  intro heq
  rw [← heq, hexp_pre, hsum_eq, phiAst_one_I_neg_half_I_half_I_eq,
    phiAdd_one_I_neg_half_I_half_I_eq] at hl23
  have hexp_inv : Real.exp (-2 * π) * Real.exp (2 * π) = 1 := by
    rw [← Real.exp_add, show -2 * π + 2 * π = 0 by ring, Real.exp_zero]
  have hexp_invC : ((Real.exp (-2 * π) : ℝ) : ℂ) * ((Real.exp (2 * π) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hexp_inv
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hl23
  have hcomb :
      ((2 : ℝ) : ℂ) * thetaPlus 0 1 I 0 +
        (((1 + Real.exp (-2 * π)) * Real.exp (-π / 2) : ℝ) : ℂ) * thetaPlus 1 1 I 0 = 0 := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination hl23 - (2 * thetaPlus 0 1 I 0 +
      2 * ((Real.exp (-π / 2) : ℝ) : ℂ) * thetaPlus 1 1 I 0) * hexp_invC
  have hre := congrArg Complex.re hcomb
  rw [Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.zero_re] at hre
  have hre0 := (thetaPlus_zero_real_pos zero_lt_one 1 zero_lt_one).1
  simp only [Complex.ofReal_one, one_mul] at hre0
  have hp1 : 0 < ((1 + Real.exp (-2 * π)) * Real.exp (-π / 2)) * (thetaPlus 1 1 I 0).re :=
    mul_pos (by positivity) thetaPlus_one_one_I_pos
  linarith

/-- **Counterexample for Lemma 4.2 (left-hand side $+p\tau$ vs. $-p\tau$ sign)**
(`\label{m1:lemma:2022-918b}`, `main.tex` line 1558): at $m = 1, p = -1, \tau = i, z = 0$
(where $\theta_{0, \frac12}^{(-)}(i, 0) \neq 0$ and $(\tau, z) = (\tau, 0)$ so the right-hand side
agrees with the repaired statement), replacing $-p\tau$ by the printed $+p\tau$ in $z_2$ falsifies
the formula. -/
theorem errata_lemma_4_2_sign_counterexample :
    thetaMinus (2 * (1 : ℕ) * (-1 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 *
        phiAst 1 (1 : ℕ) 0 I ((0 : ℂ) / 2 + I / 2 + (-1 : ℤ) * I)
          ((0 : ℂ) / 2 - I / 2 + (-1 : ℤ) * I) 0 ≠
      (-1 : ℂ) ^ (-1 : ℤ) *
          cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (-1 : ℤ) + 1) ^ 2)) *
          (ModularForm.eta I ^ 3 / thetaMinus 0 (1 / 2) I 0) *
          (thetaMinus (-1 : ℤ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 +
            thetaMinus (-(-1 : ℤ) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0) -
        cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (-1 : ℤ) + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Ico (0 : ℤ) j,
                ∑ k ∈ Finset.Ioo (0 : ℤ) (1 : ℤ), specBlock2Term 1 1 (-1) I 0 j r k) -
              ∑ r ∈ Finset.Ico j (0 : ℤ),
                ∑ k ∈ Finset.Ioo (0 : ℤ) (1 : ℤ), specBlock2Term 1 1 (-1) I 0 j r k)) -
        cexp (2 * π * I * I * (((1 : ℕ) : ℂ) / 4 * (2 * (-1 : ℤ) + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Icc (0 : ℤ) j,
                ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), specBlock1Term 1 1 (-1) I 0 j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), specBlock1Term 1 1 (-1) I 0 j r k)) +
        thetaMinus (2 * (1 : ℕ) * (-1 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 *
          ∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ),
            cexp (2 * π * I * I * (-(k : ℂ) ^ 2 / (4 * (1 : ℕ)) + k / 2 * (2 * (-1 : ℤ) + 1))) *
            (thetaPlus k (1 : ℕ) I 0 + thetaPlus (-k) (1 : ℕ) I 0) := by
  have hz : thetaMinus 0 (1 / 2) I 0 ≠ 0 := thetaMinus_zero_I_ne_zero le_rfl
  have htrue := lemma_4_2 one_pos (-1) im_I_pos hz
  have hth_ne :
      thetaMinus (2 * (1 : ℕ) * (-1 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 ≠
        0 := by
    rw [show (2 * (1 : ℕ) * (-1 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) = -(1 / 2) by push_cast; norm_num,
      show (((1 : ℕ) : ℝ) + 1 / 2) = 3 / 2 by norm_num, thetaMinus_neg_index, neg_zero]
    intro h0
    have hp := thetaMinus_half_three_halves_I_pos
    rw [h0, Complex.zero_re] at hp
    exact lt_irrefl 0 hp
  intro hfalse
  have hdiff :
      thetaMinus (2 * (1 : ℕ) * (-1 : ℤ) + ((1 : ℕ) + 1 / 2) : ℝ) (((1 : ℕ) : ℝ) + 1 / 2) I 0 *
        (phiAst 1 (1 : ℕ) 0 I ((0 : ℂ) / 2 + I / 2 + (-1 : ℤ) * I)
            ((0 : ℂ) / 2 - I / 2 - (-1 : ℤ) * I) 0 -
          phiAst 1 (1 : ℕ) 0 I ((0 : ℂ) / 2 + I / 2 + (-1 : ℤ) * I)
            ((0 : ℂ) / 2 - I / 2 + (-1 : ℤ) * I) 0) = 0 := by
    linear_combination htrue - hfalse
  have hp_eq := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hth_ne)
  rw [show (0 : ℂ) / 2 + I / 2 + (-1 : ℤ) * I = -I / 2 by push_cast; ring,
    show (0 : ℂ) / 2 - I / 2 - (-1 : ℤ) * I = I / 2 by push_cast; ring,
    show (0 : ℂ) / 2 - I / 2 + (-1 : ℤ) * I = -3 * I / 2 by push_cast; ring,
    Nat.cast_one] at hp_eq
  exact phiAst_one_I_neg_half_I_shift_ne hp_eq

end Papers.arxiv_2210_02280
