module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   involving degenerate Stirling numbers associated with several degenerate polynomials and
   numbers", arXiv:2205.01928, https://arxiv.org/abs/2205.01928, DOI:
   https://doi.org/10.1134/S1061920823010041. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2205_01928.DegenerateStirling

/-!
# Degenerate Harmonic and Hyperharmonic Numbers (Kim--Kim Theorems 1--3)

Formalization of degenerate harmonic numbers $H_{n, \lambda}$, degenerate hyperharmonic numbers
$H_{n, \lambda}^{(r)}$, their generating functions (Theorem 1), and their identities with
degenerate Stirling numbers of the second and first kinds (Theorems 2 and 3) from Sections 1--2
(eqs. (4)--(7), (19)--(26)) of Taekyun Kim and Dae San Kim, *"Some identities involving degenerate
Stirling numbers associated with several degenerate polynomials and numbers"* (`arXiv:2205.01928`).

## Main declarations

- `Papers.arxiv_2205_01928.degHarmonic`,
  `Papers.arxiv_2205_01928.degHarmonic_eq_sum_choose`,
  `Papers.arxiv_2205_01928.degHarmonic_zero_left`,
  `Papers.arxiv_2205_01928.tendsto_degHarmonic_zero`,
  `Papers.arxiv_2205_01928.degHarmonic_generating_function`: degenerate harmonic numbers
  $H_{n, \lambda}$, classical specialization, limit $\lambda \to 0$, and generating function.
- `Papers.arxiv_2205_01928.degHyperharmonic`,
  `Papers.arxiv_2205_01928.degHyperharmonic_zero_left`,
  `Papers.arxiv_2205_01928.degHyperharmonic_generating_function`,
  `Papers.arxiv_2205_01928.hasSum_degHyperharmonic`: degenerate hyperharmonic numbers
  $H_{n, \lambda}^{(r)}$, Conway--Guy specialization at $\lambda = 0$, and Theorem 1.
- `Papers.arxiv_2205_01928.sum_degHyperharmonic_mul_stirlingSecond`,
  `Papers.arxiv_2205_01928.sum_degHarmonic_mul_stirlingSecond`,
  `Papers.arxiv_2205_01928.inv_ascFactorial_mul_sum_degHarmonic_mul_stirlingSecond`: Theorem 2
  and its $r = 1$ specializations.
- `Papers.arxiv_2205_01928.degHyperharmonic_eq_sum_stirlingFirst`,
  `Papers.arxiv_2205_01928.degHyperharmonic_eq_div_factorial_sum_stirlingFirst`,
  `Papers.arxiv_2205_01928.degHarmonic_eq_sum_stirlingFirst`,
  `Papers.arxiv_2205_01928.exists_degHyperharmonic_witness`: Theorem 3, its $r = 1$
  specialization, and non-vacuity/sharpness witness.

## Source correspondence (`main.tex`)

- Eqs. (4)--(5): `degHarmonic`, `degHarmonic_eq_sum_choose`,
  `degHarmonic_zero_left`, `tendsto_degHarmonic_zero`.
- Eqs. (6)--(7): `degHyperharmonic_zero_left`.
- Eqs. (19)--(20) & Theorem 1 (eq. (22), ):
  `degHyperharmonic`, `degHarmonic_generating_function`,
  `degHyperharmonic_generating_function`, `hasSum_degHyperharmonic`.
- Theorem 2 (eqs. (23)--(24), , ):
  `sum_degHyperharmonic_mul_stirlingSecond`, `sum_degHarmonic_mul_stirlingSecond`,
  `inv_ascFactorial_mul_sum_degHarmonic_mul_stirlingSecond`.
- Theorem 3 (eq. (26), ): `degHyperharmonic_eq_sum_stirlingFirst`,
  `degHyperharmonic_eq_div_factorial_sum_stirlingFirst`, `degHarmonic_eq_sum_stirlingFirst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01928

open Finset
open scoped Topology PowerSeries

/-! ### Degenerate harmonic and hyperharmonic numbers and Theorems 1--3 -/

section DegenerateHyperharmonic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_rat_smul_cancel_harm (n : ℕ) (x : R) :
    (n.factorial : R) * ((n.factorial : ℚ)⁻¹ • x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma sum_range_succ_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (hf0 : f 0 = 0) : ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Finset.sum_range_succ', hf0, add_zero]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

/-- Degenerate harmonic numbers
$H_{n, \lambda} = \sum_{k=1}^n \frac{(\lambda - 1)_{k-1} (-1)^{k-1}}{k!}$. -/
def degHarmonic (lam : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℚ)⁻¹ • (degLogCoeff lam k * (-1 : R) ^ (k - 1))

/-- Definitional unfolding of `degHarmonic`. -/
theorem degHarmonic_def (lam : R) (n : ℕ) : degHarmonic lam n =
    ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℚ)⁻¹ • (degLogCoeff lam k * (-1 : R) ^ (k - 1)) := rfl

@[simp, grind =] theorem degHarmonic_zero (lam : R) : degHarmonic lam 0 = 0 := by
  simp [degHarmonic_def]

theorem degHarmonic_succ (lam : R) (n : ℕ) : degHarmonic lam (n + 1) =
    degHarmonic lam n + ((n + 1).factorial : ℚ)⁻¹ • (degLogCoeff lam (n + 1) * (-1 : R) ^ n) := by
  rw [degHarmonic_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), degHarmonic_def,
    Nat.add_sub_cancel]

@[simp, grind =] theorem degHarmonic_one (lam : R) : degHarmonic lam 1 = 1 := by
  simp [degHarmonic_def]

/-- Eq. (5) over a characteristic-zero field $K$ for $\lambda \neq 0$:
$H_{n, \lambda} = \sum_{k=1}^n \frac{1}{\lambda} \binom{\lambda}{k} (-1)^{k - 1}$. -/
theorem degHarmonic_eq_sum_choose {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0)
    (n : ℕ) :
    degHarmonic lam n = ∑ k ∈ Finset.Icc 1 n, lam⁻¹ * Ring.choose lam k * (-1 : K) ^ (k - 1) := by
  rw [degHarmonic_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Algebra.smul_def, eq_ratCast]
  have hdeg : degLogCoeff lam k = lam⁻¹ * ((k.factorial : K) * Ring.choose lam k) := by
    rw [← mul_degLogCoeff_eq_factorial_mul_choose lam hk1, inv_mul_cancel_left₀ hlam]
  rw [hdeg]; push_cast; field_simp [hk0]

/-- Classical specialization `degHarmonic 0 n = algebraMap ℚ R (_root_.harmonic n)`. -/
@[simp] theorem degHarmonic_zero_left (n : ℕ) :
    degHarmonic (0 : R) n = algebraMap ℚ R (_root_.harmonic n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degHarmonic_succ, ih, _root_.harmonic_succ, map_add,
      degLogCoeff_zero_left (Nat.succ_pos n), Nat.succ_eq_add_one, Nat.add_sub_cancel]
    congr 1
    have hneg : (-1 : R) ^ n * (n.factorial : R) * (-1 : R) ^ n = (n.factorial : R) := by
      calc (-1 : R) ^ n * (n.factorial : R) * (-1 : R) ^ n
          = ((-1 : R) * (-1 : R)) ^ n * (n.factorial : R) := by rw [mul_pow]; ring
        _ = (n.factorial : R) := by simp
    rw [hneg, Algebra.smul_def, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul]
    congr 1; have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ]; push_cast; field_simp

/-- Classical limit $\lim_{\lambda \to 0} H_{n, \lambda} = H_n$ in $\mathbb{R}$. -/
theorem tendsto_degHarmonic_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degHarmonic lam n) (𝓝 0) (𝓝 (_root_.harmonic n : ℝ)) := by
  have hc_deg (k : ℕ) : Continuous (fun lam : ℝ ↦ degLogCoeff lam k) := by
    cases k with
    | zero => simpa using continuous_const
    | succ k =>
      simp only [degLogCoeff_succ, degenerateDescFactorial_def]
      exact continuous_finsetProd _ fun _ _ ↦ by fun_prop
  have hc : Continuous (fun lam : ℝ ↦ degHarmonic lam n) := by
    simp only [degHarmonic_def, Algebra.smul_def]
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((hc_deg k).mul continuous_const)
  simpa [degHarmonic_zero_left] using hc.tendsto 0

/-- Eq. (20): $-\frac{\log_\lambda(1 - X)}{1 - X} = \sum_{n=0}^\infty H_{n, \lambda} X^n$. -/
theorem degHarmonic_generating_function (lam : R) :
    -(PowerSeries.rescale (-1 : R) (logOneAddSeries lam)) *
        (PowerSeries.invOneSubPow R 1 : R⟦X⟧) =
      PowerSeries.mk fun n ↦ degHarmonic lam n := by
  have hinv : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) = PowerSeries.mk 1 := by
    ext n; simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  ext n; rw [hinv, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, degHarmonic_def]
  simp only [PowerSeries.coeff_mk, Pi.one_apply, mul_one, map_neg, PowerSeries.coeff_rescale]
  rw [sum_range_succ_eq_sum_Icc_one _ _ (by simp)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  rw [coeff_logOneAddSeries_succ, Nat.add_sub_cancel, mul_smul_comm, ← smul_neg, pow_succ']
  congr 1; ring

/-- Degenerate hyperharmonic numbers $H_{n, \lambda}^{(r)}$ (eq. (19)). -/
def degHyperharmonic (lam : R) : ℕ → ℕ → R
  | 0, _ => 0 | 1, n => degHarmonic lam n
  | r + 2, n => ∑ k ∈ Finset.Icc 1 n, degHyperharmonic lam (r + 1) k

/-- Definitional unfolding of `degHyperharmonic`. -/
theorem degHyperharmonic_def (lam : R) (r n : ℕ) :
    degHyperharmonic lam r n = match r with
      | 0 => 0 | 1 => degHarmonic lam n
      | r + 2 => ∑ k ∈ Finset.Icc 1 n, degHyperharmonic lam (r + 1) k := by
  cases r with | zero => rfl | succ r => cases r <;> rfl

@[simp, grind =] theorem degHyperharmonic_zero (lam : R) (n : ℕ) :
    degHyperharmonic lam 0 n = 0 := rfl

@[simp, grind =] theorem degHyperharmonic_one (lam : R) (n : ℕ) :
    degHyperharmonic lam 1 n = degHarmonic lam n := rfl

theorem degHyperharmonic_succ_of_pos (lam : R) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    degHyperharmonic lam (r + 1) n = ∑ k ∈ Finset.Icc 1 n, degHyperharmonic lam r k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr; rfl

@[simp, grind =] theorem degHyperharmonic_zero_right (lam : R) (r : ℕ) :
    degHyperharmonic lam r 0 = 0 := by rcases r with _ | _ | r <;> simp [degHyperharmonic]

@[simp] theorem map_degHyperharmonic {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (r n : ℕ) : f (degHyperharmonic lam r n) = degHyperharmonic (f lam) r n := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero =>
      simp [degHarmonic_def, map_sum, Algebra.smul_def, RingHom.map_rat_algebraMap, map_degLogCoeff]
    | succ r =>
      rw [degHyperharmonic_succ_of_pos _ (Nat.succ_pos r),
        degHyperharmonic_succ_of_pos _ (Nat.succ_pos r), map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ ih k

private lemma choose_mul_inv_add_eq (n m : ℕ) :
    ((n + m + 1).choose m : ℚ) * ((m : ℚ) + 1)⁻¹ =
      ((n + m + 2).choose (m + 1) : ℚ) * ((n + m + 2 : ℕ) : ℚ)⁻¹ := by
  have h1 : ((n + m + 1).choose m : ℚ) * (m.factorial : ℚ) * ((n + 1).factorial : ℚ) =
      ((n + m + 1).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n + m + 1)
    rw [show n + m + 1 - m = n + 1 by omega] at h; exact_mod_cast h
  have h2 : ((n + m + 2).choose (m + 1) : ℚ) * ((m + 1).factorial : ℚ) *
      ((n + 1).factorial : ℚ) = ((n + m + 2).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ n + m + 2)
    rw [show n + m + 2 - (m + 1) = n + 1 by omega] at h; exact_mod_cast h
  apply mul_right_cancel₀ (by positivity : ((m + 1).factorial : ℚ) * ((n + 1).factorial : ℚ) ≠ 0)
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hnm2 : ((n + m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  calc (((n + m + 1).choose m : ℚ) * ((m : ℚ) + 1)⁻¹) *
        (((m + 1).factorial : ℚ) * ((n + 1).factorial : ℚ))
      = ((n + m + 1).choose m : ℚ) * (m.factorial : ℚ) * ((n + 1).factorial : ℚ) *
          (((m : ℚ) + 1) * ((m : ℚ) + 1)⁻¹) := by rw [Nat.factorial_succ m]; push_cast; ring
    _ = ((n + m + 1).factorial : ℚ) := by rw [h1, mul_inv_cancel₀ hm1, mul_one]
    _ = (((n + m + 2).choose (m + 1) : ℚ) * ((m + 1).factorial : ℚ) * ((n + 1).factorial : ℚ)) *
          ((n + m + 2 : ℕ) : ℚ)⁻¹ := by
        rw [h2, Nat.factorial_succ (n + m + 1)]; push_cast; field_simp [hnm2]; ring
    _ = (((n + m + 2).choose (m + 1) : ℚ) * ((n + m + 2 : ℕ) : ℚ)⁻¹) *
          (((m + 1).factorial : ℚ) * ((n + 1).factorial : ℚ)) := by ring

private lemma degHyperharmonic_zero_left_rat {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    degHyperharmonic (0 : ℚ) r n =
      ((n + r - 1).choose (r - 1) : ℚ) *
        (_root_.harmonic (n + r - 1) - _root_.harmonic (r - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction d generalizing n with | zero => simp | succ m ih =>
    rw [degHyperharmonic_succ_of_pos (0 : ℚ) (Nat.succ_pos m)]
    induction n with | zero => simp | succ n ihn =>
      have ih' := ih (n + 1)
      have h1 : n + (m + 1 + 1) - 1 = n + m + 1 := by omega
      have h2 : m + 1 + 1 - 1 = m + 1 := by omega
      have h3 : n + 1 + (m + 1) - 1 = n + m + 1 := by omega
      have h4 : m + 1 - 1 = m := by omega
      have h5 : n + 1 + (m + 1 + 1) - 1 = n + m + 2 := by omega
      rw [h1, h2] at ihn; rw [h3, h4] at ih'
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ihn, ih', h5, h2]
      have hharm1 : _root_.harmonic (m + 1) = _root_.harmonic m + ((m : ℚ) + 1)⁻¹ := by
        rw [_root_.harmonic_succ]; push_cast; rfl
      have hharm2 : _root_.harmonic (n + m + 2) =
          _root_.harmonic (n + m + 1) + ((n + m + 2 : ℕ) : ℚ)⁻¹ := by
        rw [show n + m + 2 = (n + m + 1) + 1 by omega, _root_.harmonic_succ]
      have hpas : ((n + m + 1).choose (m + 1) : ℚ) + ((n + m + 1).choose m : ℚ) =
          ((n + m + 2).choose (m + 1) : ℚ) := by
        exact_mod_cast (add_comm _ _).trans (Nat.choose_succ_succ (n + m + 1) m).symm
      rw [hharm1, hharm2]
      linear_combination (_root_.harmonic (n + m + 1) - _root_.harmonic m - ((m : ℚ) + 1)⁻¹) *
        hpas + choose_mul_inv_add_eq n m

/-- Classical hyperharmonic formula (eq. (7)) at $\lambda = 0$: for $r \ge 1$,
$H_n^{(r)} = \binom{n + r - 1}{r - 1} (H_{n + r - 1} - H_{r - 1})$. -/
theorem degHyperharmonic_zero_left {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    degHyperharmonic (0 : R) r n =
      ((n + r - 1).choose (r - 1) : R) *
        (algebraMap ℚ R (_root_.harmonic (n + r - 1)) -
          algebraMap ℚ R (_root_.harmonic (r - 1))) := by
  have h := congrArg (algebraMap ℚ R) (degHyperharmonic_zero_left_rat hr n)
  rwa [map_degHyperharmonic, map_zero, map_mul, map_natCast, map_sub] at h

/-- **Theorem 1** (eq. (22)): for $r \ge 1$,
$-\frac{\log_\lambda(1 - X)}{(1 - X)^r} = \sum_{n=0}^\infty H_{n, \lambda}^{(r)} X^n$. -/
theorem degHyperharmonic_generating_function (lam : R) {r : ℕ} (hr : 1 ≤ r) :
    -(PowerSeries.rescale (-1 : R) (logOneAddSeries lam)) *
        (PowerSeries.invOneSubPow R r : R⟦X⟧) =
      PowerSeries.mk fun n ↦ degHyperharmonic lam r n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction d with
  | zero => simpa [degHyperharmonic_one] using degHarmonic_generating_function lam
  | succ d ih =>
    have hadd : (PowerSeries.invOneSubPow R (d + 1 + 1) : R⟦X⟧) =
        (PowerSeries.invOneSubPow R (d + 1) : R⟦X⟧) *
          (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
      rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add R (d + 1) 1]
    have hinv1 : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) = PowerSeries.mk 1 := by
      ext n; simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    rw [hadd, ← mul_assoc, ih, hinv1]
    ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk, degHyperharmonic_succ_of_pos lam (Nat.succ_pos d)]
    simp only [PowerSeries.coeff_mk, Pi.one_apply, mul_one]
    exact sum_range_succ_eq_sum_Icc_one n (degHyperharmonic lam (d + 1))
      (degHyperharmonic_zero_right lam (d + 1))

private lemma hasSum_cauchy_mul_geom {a b : ℕ → ℝ} {S t : ℝ} (ht : |t| < 1)
    (ha_sum : HasSum a S) (ha_norm : Summable (fun k ↦ ‖a k‖))
    (hb : ∀ n, ∑ kl ∈ Finset.antidiagonal n, a kl.1 * t ^ kl.2 = b n) :
    HasSum b (S / (1 - t)) ∧ Summable (fun n ↦ ‖b n‖) := by
  have hg_sum : HasSum (fun m : ℕ ↦ t ^ m) (1 - t)⁻¹ := hasSum_geometric_of_abs_lt_one ht
  have hg_norm : Summable (fun m : ℕ ↦ ‖t ^ m‖) := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg t) ht
  have hprod := (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hg_norm).symm
  have hnorm := summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm hg_norm
  rw [ha_sum.tsum_eq, hg_sum.tsum_eq, ← div_eq_mul_inv] at hprod
  simp_rw [hb] at hprod hnorm; exact ⟨hprod ▸ hnorm.of_norm.hasSum, hnorm⟩

/-- **Theorem 1** (convergent real series): for $|t| < 1$ and $r \ge 1$,
$\sum_{n=0}^\infty H_{n, \lambda}^{(r)} t^n = -\frac{\log_\lambda(1 - t)}{(1 - t)^r}$. -/
theorem hasSum_degHyperharmonic {lam t : ℝ} (ht : |t| < 1) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun n : ℕ ↦ degHyperharmonic lam r n * t ^ n)
      (-realDegLog lam (1 - t) / (1 - t) ^ r) := by
  set f_seq : ℕ → ℝ := fun k ↦ -(degLogCoeff lam k * ((k.factorial : ℝ)⁻¹ * (-t) ^ k))
  have hf_sum : HasSum f_seq (-realDegLog lam (1 - t)) :=
    (hasSum_realDegLog_one_add (lam := lam) (t := -t) (by simpa using ht)).neg.congr_fun
      fun k ↦ by dsimp only [f_seq]; rw [div_eq_mul_inv, mul_comm ((-t) ^ k)]
  have hf_norm : Summable (fun k : ℕ ↦ ‖f_seq k‖) := by
    set s : ℝ := (1 + |t|) / 2; have hs_pos : 0 < s := by positivity
    have hts : |t| < s := by dsimp [s]; linarith
    have hs1 : |s| < 1 := by rw [abs_of_pos hs_pos]; dsimp [s]; linarith
    obtain ⟨C, hC⟩ := (hasSum_realDegLog_one_add (lam := lam) hs1).summable.tendsto_atTop_zero
      |>.norm.bddAbove_range
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg (abs_nonneg t) hs_pos.le)
        ((div_lt_one hs_pos).mpr hts)).mul_left C)
    have hbd : ‖degLogCoeff lam k * (s ^ k / (k.factorial : ℝ))‖ ≤ C := hC ⟨k, rfl⟩
    have hnorm_eq :
        ‖f_seq k‖ = ‖degLogCoeff lam k * (s ^ k / (k.factorial : ℝ))‖ * (|t| / s) ^ k := by
      dsimp only [f_seq]; have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
      simp_rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_inv, abs_div, abs_pow, abs_neg,
        abs_of_pos hs_pos, div_pow]; field_simp [hs_pos.ne', hk0]
    rw [hnorm_eq]
    exact mul_le_mul_of_nonneg_right hbd (pow_nonneg (div_nonneg (abs_nonneg t) hs_pos.le) k)
  have h1 : HasSum (fun n : ℕ ↦ degHyperharmonic lam 1 n * t ^ n)
      (-realDegLog lam (1 - t) / (1 - t) ^ 1) ∧
      Summable (fun n ↦ ‖degHyperharmonic lam 1 n * t ^ n‖) := by
    rw [pow_one]; refine hasSum_cauchy_mul_geom ht hf_sum hf_norm fun n ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, degHyperharmonic_one, degHarmonic_def,
      sum_range_succ_eq_sum_Icc_one _ _ (by simp [f_seq]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    have hkn : m + 1 ≤ n := (Finset.mem_Icc.mp hk).2
    have hpow : (-t) ^ (m + 1) * t ^ (n - (m + 1)) = -((-1 : ℝ) ^ m * t ^ n) := by
      calc (-t) ^ (m + 1) * t ^ (n - (m + 1))
          = -((-1 : ℝ) ^ m * (t ^ (m + 1) * t ^ (n - (m + 1)))) := by
            rw [neg_pow, pow_succ (-1 : ℝ) m]; ring
        _ = -((-1 : ℝ) ^ m * t ^ n) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    dsimp only [f_seq]; simp only [Algebra.smul_def, eq_ratCast, Nat.add_sub_cancel]; push_cast
    rw [neg_mul, mul_assoc (degLogCoeff lam (m + 1)), mul_assoc, hpow]; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  suffices h : HasSum (fun n : ℕ ↦ degHyperharmonic lam (d + 1) n * t ^ n)
      (-realDegLog lam (1 - t) / (1 - t) ^ (d + 1)) ∧
      Summable (fun n ↦ ‖degHyperharmonic lam (d + 1) n * t ^ n‖) from h.1
  induction d with
  | zero => exact h1
  | succ d ih =>
    have hstep := hasSum_cauchy_mul_geom ht ih.1 ih.2 (b := fun n ↦
        degHyperharmonic lam (d + 2) n * t ^ n) fun n ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; dsimp only
      have hterm : ∑ k ∈ Finset.range (n + 1), degHyperharmonic lam (d + 1) k * t ^ k *
          t ^ (n - k) = (∑ k ∈ Finset.range (n + 1), degHyperharmonic lam (d + 1) k) * t ^ n := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [hterm, sum_range_succ_eq_sum_Icc_one n _ (degHyperharmonic_zero_right lam (d + 1)),
        degHyperharmonic_succ_of_pos lam (Nat.succ_pos d)]
    rwa [div_div, ← pow_succ] at hstep

private lemma one_sub_degExp_subst_comp_helper (lam : R) (r : ℕ) :
    (-(PowerSeries.rescale (-1 : R) (logOneAddSeries lam)) *
        (PowerSeries.invOneSubPow R r : R⟦X⟧)).subst (1 - PowerSeries.degExp lam 1) =
      -PowerSeries.X * PowerSeries.degExp lam (-(r : R)) := by
  have hE : PowerSeries.HasSubst (1 - PowerSeries.degExp lam 1 : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hres : (PowerSeries.rescale (-1 : R) (logOneAddSeries lam)).subst
      (1 - PowerSeries.degExp lam 1) = PowerSeries.X := by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' (-1 : R)) hE,
      PowerSeries.subst_smul hE, PowerSeries.subst_X hE, neg_one_smul, neg_sub,
      logOneAddSeries_subst_degExp_sub_one]
  have hinv : (PowerSeries.invOneSubPow R r : R⟦X⟧).subst (1 - PowerSeries.degExp lam 1) =
      PowerSeries.degExp lam (-(r : R)) := by
    rw [invOneSubPow_eq_oneAddPow_neg, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' (-1 : R)) hE,
      PowerSeries.subst_smul hE, PowerSeries.subst_X hE, neg_one_smul, neg_sub,
      oneAddPow_subst_degExp_sub_one]
  rw [PowerSeries.subst_mul hE, ← PowerSeries.coe_substAlgHom hE, map_neg,
    PowerSeries.coe_substAlgHom, hres, hinv, neg_mul]

private lemma factorial_mul_coeff_neg_X_mul_degExp (lam : R) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : R) * PowerSeries.coeff n (-PowerSeries.X * PowerSeries.degExp lam (-(r : R))) =
      (-1 : R) ^ n * ascFactorial lam (r : R) (n - 1) * (n : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degExp,
    degenerateDescFactorial_neg_eq_ascFactorial, Nat.add_sub_cancel, Nat.factorial_succ m,
    Nat.cast_mul, mul_neg]
  calc -(((m + 1 : ℕ) : R) * (m.factorial : R) *
        ((m.factorial : ℚ)⁻¹ • ((-1 : R) ^ m * ascFactorial lam (r : R) m)))
      = -(((m + 1 : ℕ) : R) * ((m.factorial : R) *
          ((m.factorial : ℚ)⁻¹ • ((-1 : R) ^ m * ascFactorial lam (r : R) m)))) := by ring
    _ = -(((m + 1 : ℕ) : R) * ((-1 : R) ^ m * ascFactorial lam (r : R) m)) := by
        rw [inv_factorial_rat_smul_cancel_harm]
    _ = (-1 : R) ^ (m + 1) * ascFactorial lam (r : R) m * ((m + 1 : ℕ) : R) := by
        rw [pow_succ']; ring

/-- **Theorem 2**: for all $n \ge 1$ and $r \ge 1$,
$\sum_{k=1}^n (-1)^k H_{k, \lambda}^{(r)}\, k!\, S_{2, \lambda}(n, k) =
(-1)^n \langle r \rangle_{n - 1, \lambda}\, n$. -/
theorem sum_degHyperharmonic_mul_stirlingSecond (lam : R) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ k * degHyperharmonic lam r k * (k.factorial : R) * stirlingSecond lam n k =
      (-1 : R) ^ n * ascFactorial lam (r : R) (n - 1) * (n : R) := by
  have h1 := congrArg (fun f : R⟦X⟧ ↦
    (n.factorial : R) * PowerSeries.coeff n (f.subst (1 - PowerSeries.degExp lam 1)))
    (degHyperharmonic_generating_function lam hr)
  rw [one_sub_degExp_subst_comp_helper, factorial_mul_coeff_neg_X_mul_degExp lam r hn,
    factorial_mul_coeff_subst_one_sub_degExp] at h1
  simp only [PowerSeries.coeff_mk] at h1
  calc ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ k * degHyperharmonic lam r k * (k.factorial : R) * stirlingSecond lam n k
      = ∑ k ∈ Finset.Icc 1 n,
          (-1 : R) ^ k * (k.factorial : R) * degHyperharmonic lam r k * stirlingSecond lam n k :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * (k.factorial : R) * degHyperharmonic lam r k * stirlingSecond lam n k :=
        (sum_range_succ_eq_sum_Icc_one n _ (by simp)).symm
    _ = (-1 : R) ^ n * ascFactorial lam (r : R) (n - 1) * (n : R) := h1.symm

omit [Algebra ℚ R] in
private lemma neg_one_pow_mul_neg_one_pow_eq_sub {n k : ℕ} (hk : k ≤ n) :
    (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
  have h1 : n + k = n - k + 2 * k := by omega
  rw [← pow_add, h1, pow_add, pow_mul]; simp

/-- **Theorem 2** ($r = 1$, product form):
$\sum_{k=1}^n (-1)^{n - k} H_{k, \lambda}\, k!\, S_{2, \lambda}(n, k) =
\langle 1 \rangle_{n - 1, \lambda}\, n$ for $n \ge 1$. -/
theorem sum_degHarmonic_mul_stirlingSecond (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (n - k) * degHarmonic lam k * (k.factorial : R) * stirlingSecond lam n k =
      ascFactorial lam 1 (n - 1) * (n : R) := by
  have h := congrArg ((-1 : R) ^ n * ·)
    (sum_degHyperharmonic_mul_stirlingSecond lam hn (le_refl 1))
  simp only [degHyperharmonic_one, Nat.cast_one, Finset.mul_sum] at h
  have hsq : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [← mul_assoc ((-1 : R) ^ n), ← mul_assoc ((-1 : R) ^ n), hsq, one_mul] at h; rw [← h]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [← neg_one_pow_mul_neg_one_pow_eq_sub (Finset.mem_Icc.mp hk).2]; ring

/-- **Theorem 2** ($r = 1$, divided form over a characteristic-zero field $K$):
$\frac{1}{\langle 1 \rangle_{n - 1, \lambda}} \sum_{k=1}^n (-1)^{n - k} H_{k, \lambda}\, k!\,
S_{2, \lambda}(n, k) = n$ whenever $\langle 1 \rangle_{n - 1, \lambda} \neq 0$. -/
theorem inv_ascFactorial_mul_sum_degHarmonic_mul_stirlingSecond {K : Type*} [Field K] [CharZero K]
    {lam : K} {n : ℕ} (hn : 1 ≤ n) (hlam : ascFactorial lam (1 : K) (n - 1) ≠ 0) :
    (ascFactorial lam (1 : K) (n - 1))⁻¹ *
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : K) ^ (n - k) * degHarmonic lam k * (k.factorial : K) * stirlingSecond lam n k =
      (n : K) := by
  rw [sum_degHarmonic_mul_stirlingSecond lam hn, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]

/-- **Theorem 3**: for all $n \ge 1$ and $r \ge 1$,
$H_{n, \lambda}^{(r)} = \frac{1}{n!} \sum_{k=1}^n (-1)^{n - k} \langle r \rangle_{k - 1, \lambda}\,
k\, S_{1, \lambda}(n, k)$. -/
theorem degHyperharmonic_eq_sum_stirlingFirst (lam : R) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    degHyperharmonic lam r n =
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : R) ^ (n - k) * ascFactorial lam (r : R) (k - 1) * (k : R) *
            stirlingFirst lam n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set L : R⟦X⟧ := PowerSeries.rescale (-1 : R) (logOneAddSeries lam)
  have hL : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp)
  have hinv : (PowerSeries.invOneSubPow R r : R⟦X⟧) =
      (PowerSeries.degExp lam (-(r : R))).subst L := by
    rw [invOneSubPow_eq_oneAddPow_neg, ← degExp_subst_logOneAddSeries lam (-(r : R)),
      PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply
        (hasSubst_logOneAddSeries lam) (PowerSeries.HasSubst.smul_X' (-1 : R))]
    congr 1; rw [← PowerSeries.rescale_eq_subst]
  have hgen := degHyperharmonic_generating_function lam hr
  rw [hinv, show -L * (PowerSeries.degExp lam (-(r : R))).subst L =
      (-PowerSeries.X * PowerSeries.degExp lam (-(r : R))).subst L by
    rw [PowerSeries.subst_mul hL, ← PowerSeries.coe_substAlgHom hL, map_neg,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hL]] at hgen
  have hcoef := congrArg (fun f : R⟦X⟧ ↦ ((m + 1).factorial : R) * PowerSeries.coeff (m + 1) f)
    hgen
  rw [factorial_mul_coeff_subst_logOneSubSeries, PowerSeries.coeff_mk] at hcoef
  have hsum :
      ((m + 1).factorial : R) * degHyperharmonic lam r (m + 1) =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : R) ^ ((m + 1) - k) * ascFactorial lam (r : R) (k - 1) * (k : R) *
            stirlingFirst lam (m + 1) k := by
    rw [← hcoef, Finset.mul_sum, sum_range_succ_eq_sum_Icc_one (m + 1) _ (by simp)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [factorial_mul_coeff_neg_X_mul_degExp lam r (Finset.mem_Icc.mp hk).1,
      ← neg_one_pow_mul_neg_one_pow_eq_sub (Finset.mem_Icc.mp hk).2]; ring
  rw [← hsum, Algebra.smul_def, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) (m + 1).factorial, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), map_one, one_mul]

/-- **Theorem 3** (field form): for all $n \ge 1$ and $r \ge 1$ over a characteristic-zero field
$K$, $H_{n, \lambda}^{(r)} = \frac{1}{n!} \sum_{k=1}^n (-1)^{n - k} \langle r \rangle_{k - 1,
\lambda}\, k\, S_{1, \lambda}(n, k)$. -/
theorem degHyperharmonic_eq_div_factorial_sum_stirlingFirst {K : Type*} [Field K] [CharZero K]
    (lam : K) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    degHyperharmonic lam r n =
      1 / (n.factorial : K) *
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : K) ^ (n - k) * ascFactorial lam (r : K) (k - 1) * (k : K) *
            stirlingFirst lam n k := by
  rw [degHyperharmonic_eq_sum_stirlingFirst lam hn hr, Algebra.smul_def, eq_ratCast]
  push_cast; simp [one_div]

/-- **Theorem 3** ($r = 1$ specialization): for $n \ge 1$,
$H_{n, \lambda} = \frac{1}{n!} \sum_{k=1}^n (-1)^{n - k} k \langle 1 \rangle_{k - 1, \lambda}
S_{1, \lambda}(n, k)$. -/
theorem degHarmonic_eq_sum_stirlingFirst (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degHarmonic lam n =
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : R) ^ (n - k) * (k : R) * ascFactorial lam 1 (k - 1) * stirlingFirst lam n k := by
  have h := degHyperharmonic_eq_sum_stirlingFirst lam hn (le_refl 1)
  rw [degHyperharmonic_one, Nat.cast_one] at h
  rw [h]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

end DegenerateHyperharmonic

/-! ### Non-vacuity and sharpness witness -/

/-- Concrete non-vacuity and guard-sharpness witness on $\mathbb{Q}$ and $\mathbb{R}$ at
$\lambda = 1/3$, $r = 2$, $n = 3$, $t = 1/2$, and denominator vanishing at $\lambda = -1, n = 3$. -/
theorem exists_degHyperharmonic_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degHarmonic (1 / 3 : ℚ) 3 = 41 / 27 ∧ degHyperharmonic (1 / 3 : ℚ) 2 3 = 104 / 27 ∧
      ∑ k ∈ Finset.Icc 1 3,
          (-1 : ℚ) ^ k * degHyperharmonic (1 / 3 : ℚ) 2 k * (k.factorial : ℚ) *
            stirlingSecond (1 / 3 : ℚ) 3 k = -14 ∧
      ((3 : ℕ).factorial : ℚ)⁻¹ *
          ∑ k ∈ Finset.Icc 1 3,
            (-1 : ℚ) ^ (3 - k) * ascFactorial (1 / 3 : ℚ) 2 (k - 1) * (k : ℚ) *
              stirlingFirst (1 / 3 : ℚ) 3 k = 104 / 27 ∧
      HasSum (fun n : ℕ ↦ degHyperharmonic (1 / 3 : ℝ) 2 n * (1 / 2 : ℝ) ^ n)
        (-realDegLog (1 / 3) (1 - 1 / 2) / (1 - 1 / 2) ^ 2) ∧
      ascFactorial (-1 : ℚ) 1 (3 - 1) = 0 := by
  have hh3 : degHarmonic (1 / 3 : ℚ) 3 = 41 / 27 := by
    simp [degHarmonic_succ, degLogCoeff_succ, degenerateDescFactorial_def, Finset.prod_range_succ,
      Nat.factorial]; norm_num
  have hhy3 : degHyperharmonic (1 / 3 : ℚ) 2 3 = 104 / 27 := by
    rw [degHyperharmonic_succ_of_pos _ (le_refl 1), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_add]
    simp only [degHyperharmonic_one]; rw [hh3, degHarmonic_succ (1 / 3 : ℚ) 1, degHarmonic_one]
    simp [degLogCoeff_succ, degenerateDescFactorial_def, Nat.factorial]; norm_num
  have hthm2 : ∑ k ∈ Finset.Icc 1 3,
      (-1 : ℚ) ^ k * degHyperharmonic (1 / 3 : ℚ) 2 k * (k.factorial : ℚ) *
        stirlingSecond (1 / 3 : ℚ) 3 k = -14 := by
    rw [sum_degHyperharmonic_mul_stirlingSecond (1 / 3 : ℚ) (by omega) (by omega)]
    norm_num [ascFactorial_def, Finset.prod_range_succ]
  have hthm3 : ((3 : ℕ).factorial : ℚ)⁻¹ *
      ∑ k ∈ Finset.Icc 1 3,
        (-1 : ℚ) ^ (3 - k) * ascFactorial (1 / 3 : ℚ) 2 (k - 1) * (k : ℚ) *
          stirlingFirst (1 / 3 : ℚ) 3 k = 104 / 27 := by
    have h := degHyperharmonic_eq_sum_stirlingFirst (1 / 3 : ℚ) (by omega : 1 ≤ 3)
      (by omega : 1 ≤ 2)
    rw [hhy3, smul_eq_mul] at h; exact h.symm
  exact ⟨inferInstance, inferInstance, hh3, hhy3, hthm2, hthm3,
    hasSum_degHyperharmonic (by norm_num) (by omega),
    by norm_num [ascFactorial_def, Finset.prod_range_succ]⟩

end Papers.arxiv_2205_01928
