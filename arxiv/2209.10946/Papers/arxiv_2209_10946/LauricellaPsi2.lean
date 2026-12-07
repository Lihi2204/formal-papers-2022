module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, Su Pan, "Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over
   Time-Correlated Nakagami Fading Channels", arXiv:2209.10946 (v2),
   https://arxiv.org/abs/2209.10946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HumbertConfluent

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Lauricella Confluent Hypergeometric Function $\Psi_2^{(n)}$ and ${}_0F_1$ Product Integral

Provides the paper-local `n`-variable Lauricella confluent hypergeometric series
$\Psi_2^{(n)}(a; c_1, \dots, c_n; z_1, \dots, z_n)$ (`lauricellaPsi2`), its bivariate reduction
to `Hypergeometric.humbertPsi2` (`lauricellaPsi2_finTwo_eq_humbertPsi2`), global absolute
summability (`summable_norm_lauricellaPsi2`), and the general Gamma-weighted product integral of
`Complex.hypergeometric0F1` (`integral_rpow_exp_prod_hypergeometric0F1`) used in §III-A and
Appendices B and F of `arXiv:2209.10946v2`, under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2209_10946

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology ENNReal NNReal

private lemma abs_ascPochhammer_eval_le (u : ℝ) {v : ℝ} (huv : |u| ≤ v) (m : ℕ) :
    |(ascPochhammer ℝ m).eval u| ≤ (ascPochhammer ℝ m).eval v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    refine mul_le_mul ih ((abs_add_le u m).trans ?_) (abs_nonneg _) ((abs_nonneg _).trans ih)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]; linarith

private lemma factorial_mul_ascPochhammer_natCast_add_one (N m : ℕ) :
    (N ! : ℝ) * (ascPochhammer ℝ m).eval ((N : ℝ) + 1) = ((N + m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast; ring

private lemma abs_ascPochhammer_div_factorial_le (a : ℝ) (m : ℕ) :
    |(ascPochhammer ℝ m).eval a| / (m ! : ℝ) ≤ (2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ m := by
  let N : ℕ := ⌈|a|⌉₊
  have h1 := abs_ascPochhammer_eval_le a (show |a| ≤ (N : ℝ) + 1 by linarith [Nat.le_ceil |a|]) m
  have hnat : ((N + m).choose m * m ! * N ! : ℕ) = (N + m)! := by
    simpa only [Nat.add_sub_cancel_right] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m N)
  have hcast : (((N + m).choose m : ℝ) * (m ! : ℝ)) * (N ! : ℝ) = ((N + m)! : ℝ) := by
    exact_mod_cast hnat
  have hchoose : (ascPochhammer ℝ m).eval ((N : ℝ) + 1) / (m ! : ℝ) = ((N + m).choose m : ℝ) := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
    refine mul_right_cancel₀ (Nat.cast_ne_zero.mpr N.factorial_ne_zero) ?_
    rw [hcast, mul_comm _ (N ! : ℝ), factorial_mul_ascPochhammer_natCast_add_one]
  have h2pow : ((N + m).choose m : ℝ) ≤ (2 : ℝ) ^ (N + m) := by
    exact_mod_cast Nat.choose_le_two_pow (N + m) m
  exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans
    (by rw [hchoose]; exact h2pow.trans_eq (pow_add 2 N m))

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K}
    (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, h⟩; exact hc k (by linear_combination h)

private lemma exists_factorial_div_abs_ascPochhammer_le (d : ℝ) :
    ∃ C > 0, ∀ N : ℕ, (N ! : ℝ) / |(ascPochhammer ℝ N).eval d| ≤ C * (2 : ℝ) ^ N := by
  let s : ℕ → ℝ := fun N ↦ (N ! : ℝ) / |(ascPochhammer ℝ N).eval d|
  have hs_nn (k : ℕ) : 0 ≤ s k := by dsimp [s]; positivity
  have hCpos (M : ℕ) : 0 < 1 + ∑ j ∈ range M, s j :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ ↦ hs_nn j)
  have hlow (M N : ℕ) (hN : N ≤ M) : s N ≤ (1 + ∑ k ∈ range (M + 1), s k) * (2 : ℝ) ^ N := by
    have hle := single_le_sum (fun j _ ↦ hs_nn j) (mem_range.mpr (Nat.lt_succ_of_le hN))
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    nlinarith [hCpos (M + 1)]
  by_cases hd : ∃ k : ℕ, d + k = 0
  · obtain ⟨k, hk⟩ := hd; refine ⟨1 + ∑ j ∈ range (k + 1), s j, hCpos (k + 1), fun N ↦ ?_⟩
    by_cases hNk : N ≤ k
    · exact hlow k N hNk
    · have h0 : (ascPochhammer ℝ N).eval d = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨k, by omega, by linarith⟩
      change s N ≤ _; simp only [s, h0, abs_zero, div_zero]
      exact mul_nonneg (hCpos (k + 1)).le (by positivity)
  · push Not at hd; let K : ℕ := 2 * ⌈|d|⌉₊ + 1; let C : ℝ := 1 + ∑ k ∈ range (K + 1), s k
    refine ⟨C, hCpos (K + 1), fun N ↦ ?_⟩; change s N ≤ C * (2 : ℝ) ^ N; induction N with
    | zero => exact hlow K 0 (Nat.zero_le K)
    | succ N ih =>
      by_cases hNK : N + 1 ≤ K
      · exact hlow K (N + 1) hNK
      · have hKN : K ≤ N := by omega
        have hpoch_ne := abs_ne_zero.mpr (ascPochhammer_eval_ne_zero hd N)
        have hdn_pos : 0 < |d + (N : ℝ)| := abs_pos.mpr (hd N)
        have hrec : s (N + 1) = (((N : ℝ) + 1) / |d + (N : ℝ)|) * s N := by
          dsimp only [s]; rw [ascPochhammer_succ_eval, abs_mul, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add_one]; field_simp [hpoch_ne, hdn_pos.ne']
        have hstep : ((N : ℝ) + 1) / |d + (N : ℝ)| ≤ 2 := by
          rw [div_le_iff₀ hdn_pos]
          have h1 : |d| ≤ (⌈|d|⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (2 * ⌈|d|⌉₊ + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
          have hN : (N : ℝ) = |(d + (N : ℝ)) + (-d)| := by
            rw [show (d + (N : ℝ)) + (-d) = (N : ℝ) by ring]
            exact (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)).symm
          linarith [hN.trans_le (by simpa only [abs_neg] using abs_add_le (d + (N : ℝ)) (-d))]
        exact (hrec ▸ mul_le_mul hstep ih (hs_nn N) (by norm_num)).trans_eq (by rw [pow_succ]; ring)

private lemma factorial_sum_le_pow_mul_prod_factorial {n : ℕ} (m : Fin n → ℕ) :
    ((∑ i, m i)! : ℝ) ≤ (n : ℝ) ^ (∑ i, m i) * ∏ i, ((m i)! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]; set S : ℕ := ∑ i : Fin n, m i.succ
    have hnat : ((m 0 + S).choose (m 0) * (m 0)! * S ! : ℕ) = (m 0 + S)! := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (m 0) S)
    have hcast : ((m 0 + S)! : ℝ) =
        ((m 0 + S).choose (m 0) : ℝ) * ((m 0)! : ℝ) * (S ! : ℝ) := by exact_mod_cast hnat.symm
    have hbin : ((m 0 + S).choose (m 0) : ℝ) * (n : ℝ) ^ S ≤ ((n + 1 : ℕ) : ℝ) ^ (m 0 + S) := by
      have hterm := single_le_sum (s := range (m 0 + S + 1))
        (f := fun k ↦ (1 : ℝ) ^ k * (n : ℝ) ^ (m 0 + S - k) * ((m 0 + S).choose k : ℝ))
        (fun k _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right (m 0) S)))
      rw [one_pow, one_mul, Nat.add_sub_cancel_left, mul_comm ((n : ℝ) ^ S), ← add_pow] at hterm
      simpa [Nat.cast_add_one, add_comm (1 : ℝ)] using hterm
    have ih' := ih (fun i : Fin n ↦ m i.succ)
    calc ((m 0 + S)! : ℝ) = ((m 0 + S).choose (m 0) : ℝ) * ((m 0)! : ℝ) * (S ! : ℝ) := hcast
      _ ≤ ((m 0 + S).choose (m 0) : ℝ) * ((m 0)! : ℝ) *
            ((n : ℝ) ^ S * ∏ i : Fin n, ((m i.succ)! : ℝ)) := by gcongr
      _ = (((m 0 + S).choose (m 0) : ℝ) * (n : ℝ) ^ S) *
            (((m 0)! : ℝ) * ∏ i : Fin n, ((m i.succ)! : ℝ)) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (m 0 + S) * (((m 0)! : ℝ) * ∏ i : Fin n, ((m i.succ)! : ℝ)) := by
          gcongr

private lemma tsum_prod_pi_fin {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i, Summable (fun k ↦ ‖f i k‖)) :
    Summable (fun m : Fin n → ℕ ↦ ‖∏ i : Fin n, f i (m i)‖) ∧
      (∑' m : Fin n → ℕ, ∏ i : Fin n, f i (m i)) = ∏ i : Fin n, ∑' k : ℕ, f i k := by
  induction n with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦
      False.elim (hm (Finset.mem_singleton.mpr (Subsingleton.elim m 0))), ?_⟩
    rw [tsum_eq_single 0 fun m hm ↦ False.elim (hm (Subsingleton.elim m 0))]
    simp
  | succ n ih =>
    have ih' := ih (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    have hprod_eq (p : ℕ × (Fin n → ℕ)) :
        (∏ i : Fin (n + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      dsimp [e]; rw [Fin.prod_univ_succ]; rfl
    have hnorm_sum := ((hf 0).mul_of_nonneg ih'.1 (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm
    refine ⟨e.summable_iff.mp (hnorm_sum.congr fun p ↦ by dsimp; rw [hprod_eq p]), ?_⟩
    rw [← e.tsum_eq]; have hval_sum := hnorm_sum.of_norm
    rw [tsum_congr hprod_eq,
      hval_sum.tsum_prod' (fun _ ↦ hval_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    simp_rw [tsum_mul_left, tsum_mul_right, ih'.2, Fin.prod_univ_succ]

private lemma gamma_add_nat_eq_ascPochhammer_mul {c : ℝ} (hc : 0 < c) (M : ℕ) :
    Real.Gamma (c + (M : ℝ)) = (ascPochhammer ℝ M).eval c * Real.Gamma c := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]; ring

/-- Multi-index coefficient `(a)_{∑ i, m i} / ((∏ i, (c i)_{m i}) * ∏ i, (m i)!)` of Lauricella's
`n`-variable confluent hypergeometric series `Ψ₂^(n)` over a field `K`. -/
def lauricellaPsi2Coeff {K : Type*} [Field K] {n : ℕ} (a : K) (c : Fin n → K)
    (m : Fin n → ℕ) : K :=
  (ascPochhammer K (∑ i, m i)).eval a /
    ((∏ i, (ascPochhammer K (m i)).eval (c i)) * ∏ i, ((m i)! : K))

/-- Definitional expansion of `lauricellaPsi2Coeff`. -/
theorem lauricellaPsi2Coeff_def {K : Type*} [Field K] {n : ℕ} (a : K) (c : Fin n → K)
    (m : Fin n → ℕ) :
    lauricellaPsi2Coeff a c m = (ascPochhammer K (∑ i, m i)).eval a /
      ((∏ i, (ascPochhammer K (m i)).eval (c i)) * ∏ i, ((m i)! : K)) := by
  unfold lauricellaPsi2Coeff; rfl

/-- Constant-term normalization `lauricellaPsi2Coeff a c 0 = 1`. -/
@[simp, grind =] theorem lauricellaPsi2Coeff_zero {K : Type*} [Field K] {n : ℕ} (a : K)
    (c : Fin n → K) : lauricellaPsi2Coeff a c 0 = 1 := by simp [lauricellaPsi2Coeff_def]

/-- Lauricella's `n`-variable confluent hypergeometric function `Ψ₂^(n)(a; c; z)`. -/
def lauricellaPsi2 {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑' m : Fin n → ℕ, lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i

/-- Definitional expansion of `lauricellaPsi2`. -/
theorem lauricellaPsi2_def {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (z : Fin n → ℝ) :
    lauricellaPsi2 a c z = ∑' m : Fin n → ℕ, lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i := by
  unfold lauricellaPsi2; rfl

/-- Origin evaluation `lauricellaPsi2 a c 0 = 1`. -/
@[simp, grind =] theorem lauricellaPsi2_zero {n : ℕ} (a : ℝ) (c : Fin n → ℝ) :
    lauricellaPsi2 a c 0 = 1 := by
  rw [lauricellaPsi2_def, tsum_eq_single 0]; · simp
  intro m hm; obtain ⟨i, hi⟩ := Function.ne_iff.mp hm; have hi' : m i ≠ 0 := hi
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi'))

private lemma summable_majorant {n : ℕ} (M : ℝ) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Summable fun m : Fin n → ℕ ↦ M * ∏ i : Fin n, (r i ^ m i / ((m i)! : ℝ)) := by
  have hpi := (tsum_prod_pi_fin (fun i k ↦ r i ^ k / (k ! : ℝ)) fun i ↦
    (Real.summable_pow_div_factorial (r i)).congr fun k ↦ by
      have := hr i; rw [Real.norm_of_nonneg (by positivity)]).1
  exact (hpi.mul_left M).congr fun m ↦ by
    congr 1; exact Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ by have := hr i; positivity)

private lemma exists_psi2_bound_factor {n : ℕ} (a : ℝ) (c : Fin n → ℝ) :
    ∃ M > 0, ∀ (z : Fin n → ℝ) (m : Fin n → ℕ),
      ‖lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i‖ ≤
        M * ∏ i : Fin n, ((4 * (n : ℝ) * |z i|) ^ m i / ((m i)! : ℝ)) := by
  choose C hC_pos hC using fun i : Fin n ↦ exists_factorial_div_abs_ascPochhammer_le (c i)
  refine ⟨(2 : ℝ) ^ ⌈|a|⌉₊ * ∏ i, C i,
    mul_pos (pow_pos (by norm_num) _) (Finset.prod_pos fun i _ ↦ hC_pos i), fun z m ↦ ?_⟩
  rw [Real.norm_eq_abs, lauricellaPsi2Coeff_def, abs_mul, abs_div, abs_mul]
  by_cases hzero : ∏ i, |(ascPochhammer ℝ (m i)).eval (c i)| = 0
  · rw [show |∏ i, (ascPochhammer ℝ (m i)).eval (c i)| = 0 by simpa only [abs_prod],
      zero_mul, div_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ (hC_pos i).le))
      (Finset.prod_nonneg fun i _ ↦ by positivity)
  · have hfac_pos : 0 < ∏ i : Fin n, ((m i)! : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (m i).factorial_pos
    have hS_pos : 0 < ((∑ i, m i)! : ℝ) := Nat.cast_pos.mpr (∑ i, m i).factorial_pos
    have hrewrite : |(ascPochhammer ℝ (∑ i, m i)).eval a| /
          (|∏ i, (ascPochhammer ℝ (m i)).eval (c i)| * |∏ i, ((m i)! : ℝ)|) * |∏ i, z i ^ m i| =
        (|(ascPochhammer ℝ (∑ i, m i)).eval a| / ((∑ i, m i)! : ℝ)) *
          (((∑ i, m i)! : ℝ) / ∏ i, ((m i)! : ℝ)) *
          (∏ i, (((m i)! : ℝ) / |(ascPochhammer ℝ (m i)).eval (c i)|)) *
          (∏ i, (|z i| ^ m i / ((m i)! : ℝ))) := by
      rw [abs_of_pos hfac_pos, abs_prod, abs_prod, Finset.prod_div_distrib, Finset.prod_div_distrib]
      simp_rw [abs_pow]; field_simp [hS_pos.ne', hfac_pos.ne', hzero]
    have h1 := abs_ascPochhammer_div_factorial_le a (∑ i, m i)
    have h2 := (div_le_iff₀ hfac_pos).mpr (factorial_sum_le_pow_mul_prod_factorial m)
    have h3 : ∏ i, (((m i)! : ℝ) / |(ascPochhammer ℝ (m i)).eval (c i)|) ≤
        (∏ i, C i) * (2 : ℝ) ^ (∑ i, m i) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hC i (m i)).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])
    rw [hrewrite]
    calc (|(ascPochhammer ℝ (∑ i, m i)).eval a| / ((∑ i, m i)! : ℝ)) *
          (((∑ i, m i)! : ℝ) / ∏ i, ((m i)! : ℝ)) *
          (∏ i, (((m i)! : ℝ) / |(ascPochhammer ℝ (m i)).eval (c i)|)) *
          (∏ i, (|z i| ^ m i / ((m i)! : ℝ)))
        ≤ ((2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ (∑ i, m i)) * (n : ℝ) ^ (∑ i, m i) *
            ((∏ i, C i) * (2 : ℝ) ^ (∑ i, m i)) * (∏ i, (|z i| ^ m i / ((m i)! : ℝ))) := by gcongr
      _ = ((2 : ℝ) ^ ⌈|a|⌉₊ * ∏ i, C i) *
            ((∏ i, (4 * (n : ℝ)) ^ m i) * ∏ i, (|z i| ^ m i / ((m i)! : ℝ))) := by
          simp_rw [Finset.prod_pow_eq_pow_sum, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      _ = ((2 : ℝ) ^ ⌈|a|⌉₊ * ∏ i, C i) * ∏ i, ((4 * (n : ℝ) * |z i|) ^ m i / ((m i)! : ℝ)) := by
          rw [← Finset.prod_mul_distrib]; congr 1
          exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow]; ring

/-- Global absolute summability of `lauricellaPsi2 a c z` for all `a`, `c`, `z`. -/
theorem summable_norm_lauricellaPsi2 {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (z : Fin n → ℝ) :
    Summable (fun m : Fin n → ℕ ↦ ‖lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i‖) := by
  obtain ⟨M, _, hM⟩ := exists_psi2_bound_factor a c
  exact (summable_majorant M (fun i ↦ 4 * (n : ℝ) * |z i|) fun i ↦ by positivity).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (hM z)

/-- Specialization of `lauricellaPsi2` at `n = 2` to Humbert's bivariate function
`Hypergeometric.humbertPsi2`. -/
theorem lauricellaPsi2_finTwo_eq_humbertPsi2 (a c₁ c₂ x y : ℝ) :
    lauricellaPsi2 a ![c₁, c₂] ![x, y] = Hypergeometric.humbertPsi2 a c₁ c₂ x y := by
  rw [lauricellaPsi2_def, Hypergeometric.humbertPsi2_def, ← (finTwoArrowEquiv ℕ).symm.tsum_eq]
  have hsum : Summable fun p : ℕ × ℕ ↦ lauricellaPsi2Coeff a ![c₁, c₂]
      ((finTwoArrowEquiv ℕ).symm p) * ∏ i : Fin 2, (![x, y] i) ^ ((finTwoArrowEquiv ℕ).symm p i) :=
    ((finTwoArrowEquiv ℕ).symm.summable_iff).mpr
      (summable_norm_lauricellaPsi2 a ![c₁, c₂] ![x, y]).of_norm
  rw [hsum.tsum_prod' (fun _ ↦ hsum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
  refine tsum_congr fun m ↦ tsum_congr fun n ↦ ?_
  simp only [finTwoArrowEquiv_symm_apply, lauricellaPsi2Coeff_def,
    Hypergeometric.humbertPsi2Coeff_def, Fin.sum_univ_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma prod_mul_pow_eq {n : ℕ} (d : Fin n → ℝ) (t : ℝ) (m : Fin n → ℕ) :
    ∏ i : Fin n, (d i * t) ^ m i = (∏ i, d i ^ m i) * t ^ (∑ i, m i) := by
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma rpow_sub_one_mul_pow {t : ℝ} (ht : 0 < t) (a : ℝ) (M : ℕ) :
    t ^ (a - 1) * t ^ M = t ^ (a + (M : ℝ) - 1) := by
  rw [← Real.rpow_natCast t M, ← Real.rpow_add ht]; congr 1; ring

private lemma integral_rpow_exp_mul_const {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (M : ℕ) (K : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), K * (t ^ (a + (M : ℝ) - 1) * Real.exp (-(s * t))) =
      K * ((ascPochhammer ℝ M).eval a * Real.Gamma a * (1 / s) ^ (a + (M : ℝ))) := by
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hs,
    gamma_add_nat_eq_ascPochhammer_mul ha M]; ring

private lemma integral_norm_rpow_exp_mul_const {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (M : ℕ)
    (K : ℝ) {F : ℝ → ℝ} (hF : ∀ {t : ℝ}, 0 < t → F t = K * (t ^ (a + (M : ℝ) - 1) *
      Real.exp (-(s * t)))) : ∫ t in Set.Ioi (0 : ℝ), ‖F t‖ =
      |K| * ((ascPochhammer ℝ M).eval a * Real.Gamma a * (1 / s) ^ (a + (M : ℝ))) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [hF ht, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)],
    integral_rpow_exp_mul_const ha hs M |K|]

/-- **Gamma-weighted product integral of `{}_0F_1`**: for `0 < a` and non-pole `c : Fin n → ℝ`,
`∫ t in Ioi 0, t ^ (a - 1) * exp (-t) * ∏ i, (₀F₁(; c i; w i * t)).re = Γ(a) * Ψ₂^(n)(a; c; w)`. -/
theorem integral_rpow_exp_prod_hypergeometric0F1 {n : ℕ} {a : ℝ} (ha : 0 < a)
    {c : Fin n → ℝ} (hc : ∀ (i : Fin n) (k : ℕ), c i + k ≠ 0) (w : Fin n → ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t) *
        ∏ i : Fin n, (Complex.hypergeometric0F1 (c i) (w i * t)).re =
      Real.Gamma a * lauricellaPsi2 a c w := by
  let K : (Fin n → ℕ) → ℝ := fun m ↦
    (∏ i, w i ^ m i) / ((∏ i, (ascPochhammer ℝ (m i)).eval (c i)) * ∏ i, ((m i)! : ℝ))
  let F : (Fin n → ℕ) → ℝ → ℝ := fun m t ↦ t ^ (a - 1) * Real.exp (-t) *
    ∏ i : Fin n, (w i * t) ^ m i / ((ascPochhammer ℝ (m i)).eval (c i) * ((m i)! : ℝ))
  have hF_eq (m : Fin n → ℕ) {t : ℝ} (ht : 0 < t) :
      F m t = K m * (t ^ (a + (∑ i, m i : ℕ) - 1) * Real.exp (-(1 * t))) := by
    dsimp only [F, K]; rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_mul_pow_eq,
      one_mul, ← rpow_sub_one_mul_pow ht]; ring
  have hK_mul (m : Fin n → ℕ) :
      K m * (ascPochhammer ℝ (∑ i, m i)).eval a = lauricellaPsi2Coeff a c m * ∏ i, w i ^ m i := by
    dsimp only [K]; rw [lauricellaPsi2Coeff_def]; ring
  have hF_int (m : Fin n → ℕ) : IntegrableOn (F m) (Set.Ioi 0) := IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < a + (∑ i, m i : ℕ))
      zero_lt_one).const_mul (K m)) (fun t ht ↦ (hF_eq m ht).symm) measurableSet_Ioi
  have hF_val (m : Fin n → ℕ) : ∫ t in Set.Ioi (0 : ℝ), F m t =
      Real.Gamma a * (lauricellaPsi2Coeff a c m * ∏ i, w i ^ m i) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hF_eq m ht),
      integral_rpow_exp_mul_const ha zero_lt_one, div_one, Real.one_rpow, mul_one,
      show K m * ((ascPochhammer ℝ (∑ i, m i)).eval a * Real.Gamma a) =
        Real.Gamma a * (K m * (ascPochhammer ℝ (∑ i, m i)).eval a) by ring, hK_mul m]
  have hsum_norm : Summable (fun m : Fin n → ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F m t‖) := by
    refine ((summable_norm_lauricellaPsi2 a c w).mul_left (Real.Gamma a)).congr fun m ↦ ?_
    rw [integral_norm_rpow_exp_mul_const ha zero_lt_one (∑ i, m i) (K m) (hF_eq m), div_one,
      Real.one_rpow, mul_one, Real.norm_eq_abs, ← hK_mul m, abs_mul,
      abs_of_pos (ascPochhammer_pos (∑ i, m i) a ha)]; ring
  have hcongr_int : ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t) *
        ∏ i : Fin n, (Complex.hypergeometric0F1 (c i) (w i * t)).re =
      ∫ t in Set.Ioi (0 : ℝ), ∑' m : Fin n → ℕ, F m t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h0F1 (i : Fin n) : (Complex.hypergeometric0F1 (c i) (w i * t)).re =
        ∑' k : ℕ, (w i * t) ^ k / ((ascPochhammer ℝ k).eval (c i) * (k ! : ℝ)) := by
      simpa only [Complex.ofReal_mul] using
        (Complex.hasSum_hypergeometric0F1_ofReal (hc i) (w i * t)).tsum_eq.symm
    have h0F1_sum (i : Fin n) : Summable fun k : ℕ ↦
        ‖(w i * t) ^ k / ((ascPochhammer ℝ k).eval (c i) * (k ! : ℝ))‖ := by
      obtain ⟨C, _, hC⟩ := exists_factorial_div_abs_ascPochhammer_le (c i)
      refine ((Real.summable_pow_div_factorial (2 * |w i * t|)).mul_left C).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hk_ge : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast k.factorial_pos
      have hk_pos : 0 < (k ! : ℝ) := by linarith
      have hpoch_ne := abs_ne_zero.mpr (ascPochhammer_eval_ne_zero (hc i) k)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hk_pos,
        show |w i * t| ^ k / (|(ascPochhammer ℝ k).eval (c i)| * (k ! : ℝ)) =
          ((k ! : ℝ) / |(ascPochhammer ℝ k).eval (c i)|) * (1 / (k ! : ℝ)) *
            (|w i * t| ^ k / (k ! : ℝ)) by field_simp [hpoch_ne, hk_pos.ne']]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (hC k) (div_le_one_of_le₀ hk_ge hk_pos.le)
        (by positivity) (by positivity)) (by positivity)).trans_eq (by rw [mul_pow]; ring)
    simp_rw [h0F1]; rw [← (tsum_prod_pi_fin _ h0F1_sum).2, ← tsum_mul_left]
  rw [hcongr_int, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  simp_rw [hF_val, tsum_mul_left, lauricellaPsi2_def]

end Papers.arxiv_2209_10946
