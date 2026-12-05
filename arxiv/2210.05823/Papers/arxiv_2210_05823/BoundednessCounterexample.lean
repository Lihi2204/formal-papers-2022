module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.AnalyticLp

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Shell-Packet Counterexample to Theorem 3.13 for $1 < p < 2$ ($q > 2$)

For every $q > 2$ (corresponding to $1 < p < 2$ under Hölder conjugacy), we construct an explicit
sequence $z : \mathbb{N} \to B(0, 1)$ of distinct points arranged in concentric root-of-unity shells
whose point-evaluation kernels in $\ell^q_A$ satisfy the lower kernel bound `(LB)` while violating
the upper kernel bound `(UB)` and hence failing to form a Riesz system. Combined with
`LpAnalytic.isUniversalInterpSeq_iff_isLowerKernelBounded`, this yields universal interpolation
sequences for $\ell^p_A$ ($1 < p < 2$) whose normalized evaluation kernels are not Riesz systems in
$\ell^q_A$, establishing the source erratum for Theorem 3.13 of Raymond
Cheng and Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`).

## Main declarations

* `LpAnalytic.exists_isLowerKernelBounded_not_isUpperKernelBounded_of_two_lt`: for every $q > 2$,
  there exists $z : \mathbb{N} \to B(0, 1)$ satisfying `IsLowerKernelBounded q z hz`,
  `¬ IsUpperKernelBounded q z hz`, and `¬ IsRieszSequence q z hz`.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{interprieszbas}`, Theorem 3.13, lines
  537--570): counterexample to the forward implication in the regime $1 < p < 2$ ($q > 2$).

## Formalization Notes

* **Theorem 3.13 (`\label{interprieszbas}`, `arXiv:2210.05823v1`, lines 537--570)**: Demonstrates on
  genuine `LpAnalytic` carriers that `(LB)` (and hence `IsUniversalInterpSeq p q z`) does not imply
  `(UB)` or `IsRieszSequence q z hz` for any $1 < p < 2$ ($q > 2$).
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace LpAnalytic

/-! ### Roots of Unity and Discrete Fourier Norm Bounds -/

section RootOfUnityAndDFT

private noncomputable def primRoot (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

private lemma norm_primRoot (N : ℕ) : ‖primRoot N‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I / (N : ℂ) = (((2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I :=
    by push_cast; ring
  rw [primRoot, heq, Complex.norm_exp_ofReal_mul_I]

private lemma primRoot_ne_zero (N : ℕ) : primRoot N ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_primRoot]; exact one_ne_zero)

private lemma primRoot_pow_self {N : ℕ} (hN : N ≠ 0) : primRoot N ^ N = 1 := by
  rw [primRoot, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN),
    Complex.exp_two_pi_mul_I]

private lemma primRoot_pow_period {N : ℕ} (hN : N ≠ 0) (j s t : ℕ) :
    primRoot N ^ (j * (s * N + t)) = primRoot N ^ (j * t) := by
  rw [show j * (s * N + t) = N * (j * s) + j * t by ring, pow_add, pow_mul, primRoot_pow_self hN,
    one_pow, one_mul]

private lemma primRoot_pow_injOn {N : ℕ} (hN : N ≠ 0) :
    Set.InjOn (fun j : ℕ ↦ primRoot N ^ j) (Set.Iio N) := by
  have key {a b : ℕ} (hab : a ≤ b) (hb : b < N)
      (heq : primRoot N ^ a = primRoot N ^ b) : a = b := by
    have hpow : primRoot N ^ (b - a) = 1 := mul_left_cancel₀ (pow_ne_zero a (primRoot_ne_zero N))
      (by rw [← pow_add, Nat.add_sub_of_le hab, mul_one, heq])
    rw [primRoot, ← Complex.exp_nat_mul, show ((b - a : ℕ) : ℂ) * (2 * Real.pi * Complex.I / N) =
      2 * Real.pi * Complex.I * ((b - a : ℕ) : ℂ) / N by ring] at hpow
    have := Nat.eq_zero_of_dvd_of_lt ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN).mp hpow)
      (by omega)
    omega
  intro j₁ hj₁ j₂ hj₂ heq
  rcases le_total j₁ j₂ with h | h; · exact key h hj₂ heq
  · exact (key h hj₁ heq.symm).symm

private lemma sum_primRoot_mul_conj_pow {N : ℕ} (hN : N ≠ 0) {j₁ j₂ : ℕ} (hj₁ : j₁ < N)
    (hj₂ : j₂ < N) :
    (∑ t ∈ Finset.range N, (primRoot N ^ j₁ * starRingEnd ℂ (primRoot N ^ j₂)) ^ t) =
      if j₁ = j₂ then (N : ℂ) else 0 := by
  let ζ : ℂ := primRoot N ^ j₁ * starRingEnd ℂ (primRoot N ^ j₂)
  have hunit (k : ℕ) : primRoot N ^ k * starRingEnd ℂ (primRoot N ^ k) = 1 := by
    rw [Complex.mul_conj', norm_pow, norm_primRoot, one_pow]; norm_num
  by_cases hjj : j₁ = j₂
  · subst hjj; simp only [↓reduceIte]; rw [hunit j₁]; simp
  · rw [ite_eq_right_iff.mpr (absurd · hjj)]
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]; rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm j₁ N, mul_comm j₂ N,
        pow_mul, pow_mul, primRoot_pow_self hN, one_pow, one_pow, map_one, mul_one]
    have hζ1 : ζ ≠ 1 := fun h1 ↦ hjj <| primRoot_pow_injOn hN hj₁ hj₂ <| by
      calc primRoot N ^ j₁
          = primRoot N ^ j₁ * (starRingEnd ℂ (primRoot N ^ j₂) * primRoot N ^ j₂) := by
            rw [mul_comm (starRingEnd ℂ _), hunit j₂, mul_one]
        _ = ζ * primRoot N ^ j₂ := by dsimp [ζ]; ring
        _ = primRoot N ^ j₂ := by rw [h1, one_mul]
    have hgeom := geom_sum_mul ζ N; rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ1)

private noncomputable def shellDFT (N : ℕ) (b : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, b j * primRoot N ^ (j * t)

private lemma shellDFT_parseval {N : ℕ} (hN : N ≠ 0) (b : ℕ → ℂ) :
    ∑ t ∈ Finset.range N, ‖shellDFT N b t‖ ^ 2 = (N : ℝ) * ∑ j ∈ Finset.range N, ‖b j‖ ^ 2 := by
  apply Complex.ofReal_injective; push_cast; simp_rw [← Complex.mul_conj']
  have hlhs (t : ℕ) : shellDFT N b t * starRingEnd ℂ (shellDFT N b t) =
      ∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
        b j₁ * starRingEnd ℂ (b j₂) * (primRoot N ^ j₁ * starRingEnd ℂ (primRoot N ^ j₂)) ^ t := by
    dsimp [shellDFT]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun j₂ _ ↦ ?_)
    rw [map_mul, mul_pow, ← pow_mul, ← map_pow, ← pow_mul]; ring
  simp_rw [hlhs]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]; arg 2; ext j₂; rw [← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_eq_single j₁]
  · rw [sum_primRoot_mul_conj_pow hN (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₁)]
    simp [mul_comm]
  · intro j₂ hj₂ hne
    rw [sum_primRoot_mul_conj_pow hN (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂),
      ite_eq_right_iff.mpr (absurd · hne.symm), mul_zero]
  · intro hnot; exact absurd hj₁ hnot

private lemma sum_rpow_le_rpow_sum_sq {q : ℝ} (hq : 2 < q) {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) :
    ∑ i ∈ s, u i ^ q ≤ (∑ i ∈ s, u i ^ 2) ^ (q / 2) := by
  let S₂ : ℝ := ∑ i ∈ s, u i ^ 2
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
  change ∑ i ∈ s, u i ^ q ≤ S₂ ^ (q / 2)
  rcases eq_or_lt_of_le hS₂_nn with h0 | hpos
  · have hu0 (i : ι) (hi : i ∈ s) : u i = 0 := sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) hi).trans_eq h0.symm) (sq_nonneg _)
    rw [← h0, Real.zero_rpow (by positivity), Finset.sum_eq_zero fun i hi ↦ by
      rw [hu0 i hi, Real.zero_rpow (by positivity)]]
  · have hterm (i : ι) (hi : i ∈ s) : u i ^ q ≤ u i ^ 2 * S₂ ^ ((q - 2) / 2) := by
      have hui := hu i hi
      have hui_eq : (u i ^ 2) ^ ((1 : ℝ) / 2) = u i := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hui]; push_cast; norm_num
      have hui_le : u i ≤ S₂ ^ ((1 : ℝ) / 2) := hui_eq ▸ Real.rpow_le_rpow (sq_nonneg _)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) hi) (by positivity)
      have hrpow : u i ^ (q - 2) ≤ S₂ ^ ((q - 2) / 2) :=
        (Real.rpow_le_rpow hui hui_le (by linarith)).trans_eq <| by
          rw [← Real.rpow_mul hS₂_nn, show (1 : ℝ) / 2 * (q - 2) = (q - 2) / 2 by ring]
      have hsplit : u i ^ q = u i ^ 2 * u i ^ (q - 2) := by
        rw [← Real.rpow_natCast (u i) 2, ← Real.rpow_add' hui (by linarith)]
        congr 1; push_cast; ring
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
    refine (Finset.sum_le_sum hterm).trans_eq <| (Finset.sum_mul _ _ _).symm.trans ?_
    change S₂ * S₂ ^ ((q - 2) / 2) = S₂ ^ (q / 2)
    conv_lhs => arg 1; rw [← Real.rpow_one S₂]
    rw [← Real.rpow_add hpos, show 1 + (q - 2) / 2 = q / 2 by ring]

private lemma rpow_sum_sq_le_mul_sum_rpow {q : ℝ} (hq : 2 < q) {N : ℕ} (_hN : 0 < N)
    (u : ℕ → ℝ) (hu : ∀ t, 0 ≤ u t) :
    (∑ t ∈ Finset.range N, u t ^ 2) ^ (q / 2) ≤
      (N : ℝ) ^ (q / 2 - 1) * ∑ t ∈ Finset.range N, u t ^ q := by
  let r : ℝ := q / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hconj : r.HolderConjugate r.conjExponent := Real.HolderConjugate.conjExponent hr1
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range N) hconj
    (fun t _ ↦ sq_nonneg (u t)) (fun _ _ ↦ zero_le_one)
  have h1 : (∑ t ∈ Finset.range N, (u t ^ 2) ^ r) = ∑ t ∈ Finset.range N, u t ^ q :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [← Real.rpow_natCast (u t) 2, ← Real.rpow_mul (hu t)]; congr 1; dsimp [r]; ring
  simp only [mul_one, h1, Real.one_rpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hhold
  have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun t _ ↦ sq_nonneg (u t)) hhold
    (by positivity : 0 ≤ r)
  rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (hu t) q) _)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (hu t) q),
    one_div_mul_cancel (by positivity : r ≠ 0), Real.rpow_one,
    ← Real.rpow_mul (Nat.cast_nonneg N)] at hrpow
  have hexp : 1 / r.conjExponent * r = q / 2 - 1 := by
    have hmul : 1 + (r.conjExponent)⁻¹ * r = r := by
      calc 1 + (r.conjExponent)⁻¹ * r = (r⁻¹ + (r.conjExponent)⁻¹) * r := by
            rw [add_mul, inv_mul_cancel₀ (by positivity : r ≠ 0)]
        _ = r := by rw [hconj.inv_add_inv_eq_one, one_mul]
    dsimp [r] at hmul ⊢; rw [one_div]; linarith
  rwa [hexp, mul_comm] at hrpow

private lemma shellDFT_rpow_sum_ge {q : ℝ} (hq : 2 < q) {N : ℕ} (hN : 0 < N) (b : ℕ → ℂ) :
    (N : ℝ) * ∑ j ∈ Finset.range N, ‖b j‖ ^ q ≤ ∑ t ∈ Finset.range N, ‖shellDFT N b t‖ ^ q := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hN_pos (q / 2 - 1))
  calc (N : ℝ) ^ (q / 2 - 1) * ((N : ℝ) * ∑ j ∈ Finset.range N, ‖b j‖ ^ q)
      = (N : ℝ) ^ (q / 2) * ∑ j ∈ Finset.range N, ‖b j‖ ^ q := by
        rw [← mul_assoc]; congr 1
        conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos, sub_add_cancel]
    _ ≤ (N : ℝ) ^ (q / 2) * (∑ j ∈ Finset.range N, ‖b j‖ ^ 2) ^ (q / 2) :=
        mul_le_mul_of_nonneg_left
          (sum_rpow_le_rpow_sum_sq hq _ (fun j ↦ ‖b j‖) fun _ _ ↦ norm_nonneg _)
          (Real.rpow_nonneg hN_pos.le _)
    _ = (∑ t ∈ Finset.range N, ‖shellDFT N b t‖ ^ 2) ^ (q / 2) := by
        rw [← Real.mul_rpow hN_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          shellDFT_parseval hN.ne' b]
    _ ≤ (N : ℝ) ^ (q / 2 - 1) * ∑ t ∈ Finset.range N, ‖shellDFT N b t‖ ^ q :=
        rpow_sum_sq_le_mul_sum_rpow hq hN (fun t ↦ ‖shellDFT N b t‖) (fun _ ↦ norm_nonneg _)

end RootOfUnityAndDFT

/-! ### Elementary Real and Power Estimates -/

section ElementaryEstimates

private lemma bernoulli_one_sub_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * t ≤ (1 - t) ^ n
  | 0 => by simp
  | n + 1 => by
    have hstep : (1 - (n : ℝ) * t) * (1 - t) ≤ (1 - t) ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (bernoulli_one_sub_pow ht0 ht1 n) (sub_nonneg.mpr ht1)
    push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg t)]

private lemma one_sub_inv_pow_mul_three_le {D : ℕ} (hD : 1 ≤ D) (s : ℕ) :
    (1 - (D : ℝ)⁻¹) ^ (D * (3 * s)) ≤ (8 : ℝ)⁻¹ ^ s := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h1 : 0 ≤ 1 - (D : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hD))
  have hexp_le : 1 - (D : ℝ)⁻¹ ≤ Real.exp (-(D : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp (-(D : ℝ)⁻¹)]
  have hinv_exp : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc (1 - (D : ℝ)⁻¹) ^ (D * (3 * s))
      ≤ (Real.exp (-(D : ℝ)⁻¹)) ^ (D * (3 * s)) := pow_le_pow_left₀ h1 hexp_le _
    _ = Real.exp (-(3 * s : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    _ = ((Real.exp 1)⁻¹) ^ (3 * s) := by
        rw [Real.exp_neg, inv_pow]; congr 1; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ (2 : ℝ)⁻¹ ^ (3 * s) := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg 1)) hinv_exp _
    _ = (8 : ℝ)⁻¹ ^ s := by rw [pow_mul]; norm_num

private lemma add_rpow_le_two_rpow_mul {q x y : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  have hxy : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  refine (Real.rpow_le_rpow (add_nonneg hx hy) hxy hq.le).trans ?_
  rw [Real.mul_rpow zero_le_two (hx.trans (le_max_left x y))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q)
  rcases max_cases x y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hy q)
  · rw [h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx q)

private lemma rpow_sum_norm_le {q : ℝ} (hq : 1 < q) {N : ℕ} (b : ℕ → ℂ) :
    (∑ j ∈ Finset.range N, ‖b j‖) ^ q ≤ (N : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range N, ‖b j‖ ^ q := by
  simpa using Real.rpow_sum_le_const_mul_sum_rpow (Finset.range N) (fun j ↦ ‖b j‖) hq.le

private lemma nat_le_eight_pow (n : ℕ) : n ≤ 8 ^ n :=
  n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) n)

private lemma sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : Finset ℕ) :
    ∑ k ∈ s, r ^ k ≤ (1 - r)⁻¹ :=
  ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum s fun _ _ ↦ pow_nonneg hr0 _).trans_eq
    (tsum_geometric_of_lt_one hr0 hr1)

end ElementaryEstimates

/-! ### Recursive Shell Parameters and Enumeration -/

section ShellParametersAndIndexing

private def shellM (K m Nm : ℕ) : ℕ := (8 ^ K) ^ (2 * m + 6) * Nm ^ K

private def shellL (K m Nm : ℕ) : ℕ := 2 * shellM K m Nm

private def shellN (K : ℕ) : ℕ → ℕ
  | 0 => 4
  | m + 1 =>
    let Nm := shellN K m
    shellL K m Nm * Nm * (3 * (K * (2 * m + 8 + Nm)))

private def shellD (K m : ℕ) : ℕ := shellL K m (shellN K m) * shellN K m

private lemma four_le_shellN {K : ℕ} (hK : 1 ≤ K) : ∀ m : ℕ, 4 ≤ shellN K m
  | 0 => le_rfl
  | m + 1 => by
    have ih := four_le_shellN hK m
    have hM : 1 ≤ shellM K m (shellN K m) :=
      Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by omega))
    have hL : 2 ≤ shellL K m (shellN K m) := by dsimp [shellL]; omega
    have h1 : 8 ≤ shellL K m (shellN K m) * shellN K m := Nat.mul_le_mul hL ih
    have h3 : 3 ≤ 3 * (K * (2 * m + 8 + shellN K m)) := by nlinarith
    dsimp [shellN]; exact (by norm_num : 4 ≤ 24).trans (Nat.mul_le_mul h1 h3)

private lemma shellN_pos {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : 0 < shellN K m :=
  lt_of_lt_of_le (by norm_num : 0 < 4) (four_le_shellN hK m)

private lemma two_le_shellM {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : 2 ≤ shellM K m (shellN K m) := by
  have h8 : 8 ≤ 8 ^ K := (pow_one 8).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hK)
  have h1 : 8 ≤ (8 ^ K) ^ (2 * m + 6) :=
    (by simpa using h8 : 8 ≤ (8 ^ K) ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 1 ≤ (shellN K m) ^ K := Nat.pow_pos (shellN_pos hK m)
  dsimp [shellM]; nlinarith

private lemma sixteen_le_shellD {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : 16 ≤ shellD K m := by
  have := four_le_shellN hK m; have := two_le_shellM hK m; dsimp [shellD, shellL]; nlinarith

private lemma one_le_shellD {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : 1 ≤ shellD K m :=
  (by norm_num : 1 ≤ 16).trans (sixteen_le_shellD hK m)

private lemma shellD_cast_pos {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : (0 : ℝ) < shellD K m :=
  Nat.cast_pos.mpr (one_le_shellD hK m)

private lemma window_end_lt_shellN_succ {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    (1 + shellL K m (shellN K m)) * shellN K m < shellN K (m + 1) := by
  have hN := four_le_shellN hK m
  have hL : 4 ≤ shellL K m (shellN K m) := by have := two_le_shellM hK m; dsimp [shellL]; omega
  dsimp [shellN]
  calc (1 + shellL K m (shellN K m)) * shellN K m
      < shellL K m (shellN K m) * shellN K m * 3 := by nlinarith
    _ ≤ shellL K m (shellN K m) * shellN K m * (3 * (K * (2 * m + 8 + shellN K m))) :=
        Nat.mul_le_mul_left _ (by nlinarith)

private lemma strictMono_shellN {K : ℕ} (hK : 1 ≤ K) : StrictMono (shellN K) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have := window_end_lt_shellN_succ hK m; have := four_le_shellN hK m; nlinarith

private lemma strictMono_shellD {K : ℕ} (hK : 1 ≤ K) : StrictMono (shellD K) := fun m₁ m₂ hm ↦ by
  have hNlt := strictMono_shellN hK hm
  have hMle : shellM K m₁ (shellN K m₁) ≤ shellM K m₂ (shellN K m₂) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by norm_num)) (by omega))
      (Nat.pow_le_pow_left hNlt.le K)
  have hLpos : 0 < shellL K m₂ (shellN K m₂) := by
    have := two_le_shellM hK m₂; dsimp [shellL]; omega
  dsimp [shellD, shellL] at *
  exact (Nat.mul_le_mul_right _ (by omega)).trans_lt (Nat.mul_lt_mul_of_pos_left hNlt hLpos)

private noncomputable def shellRq (K m : ℕ) : ℝ := 1 - ((shellD K m : ℕ) : ℝ)⁻¹

private noncomputable def shellRad (q : ℝ) (K m : ℕ) : ℝ := (shellRq K m) ^ (1 / q)

private lemma shellRq_pos {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : 0 < shellRq K m := by
  have hD : (1 : ℝ) < shellD K m := by
    exact_mod_cast (by norm_num : 1 < 16).trans_le (sixteen_le_shellD hK m)
  dsimp [shellRq]; linarith [inv_lt_one_of_one_lt₀ hD]

private lemma shellRq_lt_one {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : shellRq K m < 1 := by
  dsimp [shellRq]; linarith [inv_pos.mpr (shellD_cast_pos hK m)]

private lemma strictMono_shellRq {K : ℕ} (hK : 1 ≤ K) : StrictMono (shellRq K) := fun m₁ m₂ hm ↦ by
  have hDlt : (shellD K m₁ : ℝ) < shellD K m₂ := by exact_mod_cast strictMono_shellD hK hm
  dsimp [shellRq]; linarith [inv_strictAnti₀ (shellD_cast_pos hK m₁) hDlt]

private lemma shellRad_pos {q : ℝ} {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : 0 < shellRad q K m :=
  Real.rpow_pos_of_pos (shellRq_pos hK m) _

private lemma shellRad_lt_one {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    shellRad q K m < 1 :=
  Real.rpow_lt_one (shellRq_pos hK m).le (shellRq_lt_one hK m) (one_div_pos.mpr hq)

private lemma strictMono_shellRad {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K) :
    StrictMono (shellRad q K) := fun m₁ _ hm ↦
  Real.rpow_lt_rpow (shellRq_pos hK m₁).le (strictMono_shellRq hK hm) (one_div_pos.mpr hq)

private lemma shellRad_rpow_q {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    (shellRad q K m) ^ q = shellRq K m := by
  dsimp [shellRad]
  rw [← Real.rpow_mul (shellRq_pos hK m).le, one_div_mul_cancel hq.ne', Real.rpow_one]

private lemma shellRad_pow_rpow_q {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K) (m n : ℕ) :
    (shellRad q K m ^ n) ^ q = (shellRq K m) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (shellRad_pos hK m).le, mul_comm,
    Real.rpow_mul (shellRad_pos hK m).le, shellRad_rpow_q hq hK m, Real.rpow_natCast]

private lemma earlier_shell_tail_bound {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K)
    (hqK : q ≤ (K : ℝ)) {k m : ℕ} (hkm : k < m) :
    ((shellN K k ^ K : ℕ) : ℝ) * (shellRq K k) ^ (shellN K m) ≤
      ((8 : ℝ)⁻¹ ^ (k + m + 5)) ^ q := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
  have hkm₀ : k ≤ m₀ := by omega
  have hN_le := (strictMono_shellN hK).monotone hkm₀
  have hRq_le := (strictMono_shellRq hK).monotone hkm₀
  let S := K * (2 * m₀ + 8 + shellN K m₀)
  have hpow_le := one_sub_inv_pow_mul_three_le (one_le_shellD hK m₀) S
  have hNK_le : ((shellN K m₀ ^ K : ℕ) : ℝ) ≤ (8 : ℝ) ^ (K * shellN K m₀) := by
    exact_mod_cast (show shellN K m₀ ^ K ≤ 8 ^ (K * shellN K m₀) by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (nat_le_eight_pow _) K)
  have hS_split : S = K * shellN K m₀ + K * (2 * m₀ + 8) := by dsimp [S]; ring
  calc ((shellN K k ^ K : ℕ) : ℝ) * (shellRq K k) ^ (shellN K (m₀ + 1))
      ≤ ((shellN K m₀ ^ K : ℕ) : ℝ) * (shellRq K m₀) ^ (shellN K (m₀ + 1)) :=
        mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left hN_le K)
          (pow_le_pow_left₀ (shellRq_pos hK k).le hRq_le _)
          (pow_nonneg (shellRq_pos hK k).le _) (Nat.cast_nonneg _)
    _ ≤ (8 : ℝ) ^ (K * shellN K m₀) * (8 : ℝ)⁻¹ ^ S :=
        mul_le_mul hNK_le hpow_le (pow_nonneg (shellRq_pos hK m₀).le _) (by positivity)
    _ = (((8 : ℝ)⁻¹ ^ (2 * m₀ + 8)) ^ (K : ℝ)) := by
        rw [hS_split, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow,
          one_mul, mul_comm K, pow_mul, Real.rpow_natCast]
    _ ≤ ((8 : ℝ)⁻¹ ^ (2 * m₀ + 8)) ^ q := Real.rpow_le_rpow_of_exponent_ge (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) hqK
    _ ≤ ((8 : ℝ)⁻¹ ^ (k + (m₀ + 1) + 5)) ^ q := Real.rpow_le_rpow (by positivity)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hq.le

private lemma later_shell_card_bound {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K)
    (hqK : q ≤ (K : ℝ)) {m k : ℕ} (hmk : m < k) :
    ((shellN K k ^ K : ℕ) : ℝ) ≤ ((8 : ℝ)⁻¹ ^ (k + m + 5)) ^ q * ((shellD K k : ℕ) : ℝ) := by
  have hM_le_D : ((shellM K k (shellN K k) : ℕ) : ℝ) ≤ ((shellD K k : ℕ) : ℝ) := by
    have := four_le_shellN hK k
    exact_mod_cast (show shellM K k (shellN K k) ≤ shellD K k by dsimp [shellD, shellL]; nlinarith)
  calc ((shellN K k ^ K : ℕ) : ℝ)
      = (8 : ℝ)⁻¹ ^ (K * (2 * k + 6)) * ((shellM K k (shellN K k) : ℕ) : ℝ) := by
        dsimp [shellM]; push_cast
        rw [← pow_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
    _ ≤ (((8 : ℝ)⁻¹ ^ (2 * k + 6)) ^ (K : ℝ)) * ((shellD K k : ℕ) : ℝ) := by
        rw [mul_comm K, pow_mul, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left hM_le_D (by positivity)
    _ ≤ ((8 : ℝ)⁻¹ ^ (2 * k + 6)) ^ q * ((shellD K k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num)) hqK) (Nat.cast_nonneg _)
    _ ≤ ((8 : ℝ)⁻¹ ^ (k + m + 5)) ^ q * ((shellD K k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hq.le) (Nat.cast_nonneg _)

private def shellOffset (N : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, N i

private lemma strictMono_shellOffset {N : ℕ → ℕ} (hN : ∀ m, 0 < N m) :
    StrictMono (shellOffset N) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    dsimp [shellOffset]; rw [Finset.sum_range_succ]; exact Nat.lt_add_of_pos_right (hN m)

private def shellEncode (N : ℕ → ℕ) (p : Σ m : ℕ, Fin (N m)) : ℕ := shellOffset N p.1 + p.2.1

private lemma bijective_shellEncode {N : ℕ → ℕ} (hN : ∀ m, 0 < N m) :
    Function.Bijective (shellEncode N) := by
  refine ⟨fun ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq ↦ ?_, fun k ↦ ?_⟩
  · change shellOffset N m₁ + j₁.1 = shellOffset N m₂ + j₂.1 at heq
    have hm_eq : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · have hle : shellOffset N (m₁ + 1) ≤ shellOffset N m₂ :=
          (strictMono_shellOffset hN).monotone hlt
        have hstep : shellOffset N (m₁ + 1) = shellOffset N m₁ + N m₁ := Finset.sum_range_succ N m₁
        omega
      · rfl
      · have hle : shellOffset N (m₂ + 1) ≤ shellOffset N m₁ :=
          (strictMono_shellOffset hN).monotone hgt
        have hstep : shellOffset N (m₂ + 1) = shellOffset N m₂ + N m₂ := Finset.sum_range_succ N m₂
        omega
    subst hm_eq; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel heq)))
  · induction k with
    | zero => exact ⟨⟨0, ⟨0, hN 0⟩⟩, rfl⟩
    | succ k ih =>
      obtain ⟨⟨m, ⟨j, hj⟩⟩, hk⟩ := ih; change shellOffset N m + j = k at hk
      by_cases hj1 : j + 1 < N m
      · exact ⟨⟨m, ⟨j + 1, hj1⟩⟩, by change shellOffset N m + (j + 1) = k + 1; omega⟩
      · refine ⟨⟨m + 1, ⟨0, hN (m + 1)⟩⟩, ?_⟩
        dsimp [shellEncode, shellOffset]; rw [Finset.sum_range_succ]
        change shellOffset N m + N m + 0 = k + 1; omega

private noncomputable def shellEquiv (K : ℕ) (hK : 1 ≤ K) : (Σ m : ℕ, Fin (shellN K m)) ≃ ℕ :=
  Equiv.ofBijective (shellEncode (shellN K)) (bijective_shellEncode (shellN_pos hK))

private lemma sum_range_shellOffset {M_type : Type*} [AddCommMonoid M_type] {K : ℕ} (hK : 1 ≤ K)
    (F : ℕ → M_type) :
    ∀ M_top : ℕ, ∑ k ∈ Finset.range (shellOffset (shellN K) M_top), F k =
      ∑ m ∈ Finset.range M_top, ∑ j : Fin (shellN K m), F (shellEquiv K hK ⟨m, j⟩)
  | 0 => by simp [shellOffset]
  | M_top + 1 => by
    rw [show shellOffset (shellN K) (M_top + 1) = shellOffset (shellN K) M_top + shellN K M_top
      from Finset.sum_range_succ (shellN K) M_top, Finset.sum_range_add,
      sum_range_shellOffset hK F M_top, Finset.sum_range_succ]; congr 1
    exact (Fin.sum_univ_eq_sum_range
      (fun j ↦ F (shellOffset (shellN K) M_top + j)) (shellN K M_top)).symm

private noncomputable def shellSeq (q : ℝ) (K : ℕ) (hK : 1 ≤ K) (k : ℕ) : ℂ :=
  let p := (shellEquiv K hK).symm k
  (shellRad q K p.1 : ℂ) * primRoot (shellN K p.1) ^ p.2.1

private lemma shellSeq_apply_equiv (q : ℝ) {K : ℕ} (hK : 1 ≤ K) (m : ℕ) (j : Fin (shellN K m)) :
    shellSeq q K hK (shellEquiv K hK ⟨m, j⟩) = (shellRad q K m : ℂ) * primRoot (shellN K m) ^ j.1 :=
  by dsimp [shellSeq]; rw [Equiv.symm_apply_apply]

private lemma norm_shellSeq (q : ℝ) {K : ℕ} (hK : 1 ≤ K) (k : ℕ) :
    ‖shellSeq q K hK k‖ = shellRad q K ((shellEquiv K hK).symm k).1 := by
  dsimp [shellSeq]
  rw [norm_mul, Complex.norm_of_nonneg (shellRad_pos hK _).le, norm_pow, norm_primRoot, one_pow,
    mul_one]

private lemma shellSeq_mem_ball {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K) (k : ℕ) :
    shellSeq q K hK k ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_shellSeq]; exact shellRad_lt_one hq hK _

private lemma injective_shellSeq {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K) :
    Function.Injective (shellSeq q K hK) := by
  intro k₁ k₂ heq
  have hnorm : ‖shellSeq q K hK k₁‖ = ‖shellSeq q K hK k₂‖ := congrArg norm heq
  rw [norm_shellSeq, norm_shellSeq] at hnorm
  have hm_eq := (strictMono_shellRad hq hK).injective hnorm
  have hp_eq : (shellEquiv K hK).symm k₁ = (shellEquiv K hK).symm k₂ := by
    rcases hp₁ : (shellEquiv K hK).symm k₁ with ⟨m₁, j₁⟩
    rcases hp₂ : (shellEquiv K hK).symm k₂ with ⟨m₂, j₂⟩
    rw [hp₁, hp₂] at hm_eq; dsimp at hm_eq; subst hm_eq
    dsimp only [shellSeq] at heq; rw [hp₁, hp₂] at heq; dsimp only at heq
    have hpow := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (shellRad_pos hK m₁).ne') heq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext
      (primRoot_pow_injOn (shellN_pos hK m₁).ne' j₁.isLt j₂.isLt hpow)))
  exact (shellEquiv K hK).symm.injective hp_eq

private lemma norm_evalKernel_shellSeq_rpow {q : ℝ} [Fact (1 ≤ q)] (hq : 0 < q) {K : ℕ}
    (hK : 1 ≤ K) (m : ℕ) (j : Fin (shellN K m)) :
    ‖evalKernel q (shellSeq q K hK (shellEquiv K hK ⟨m, j⟩)) (shellSeq_mem_ball hq hK _)‖ ^ q =
      ((shellD K m : ℕ) : ℝ) := by
  have hD_pos := shellD_cast_pos hK m
  have hnorm_z : ‖shellSeq q K hK (shellEquiv K hK ⟨m, j⟩)‖ = shellRad q K m := by
    rw [norm_shellSeq, Equiv.symm_apply_apply]
  have hsub : 1 - (shellRad q K m) ^ q = ((shellD K m : ℕ) : ℝ)⁻¹ := by
    rw [shellRad_rpow_q hq hK m]; dsimp [shellRq]; ring
  rw [norm_evalKernel, hnorm_z, hsub, one_div, ← Real.inv_rpow (inv_nonneg.mpr hD_pos.le), inv_inv,
    ← Real.rpow_mul hD_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]

end ShellParametersAndIndexing

/-! ### Frequency-Window Decoupling and Main Counterexample -/

section WindowEstimatesAndMainTheorem

private def shellWin (K m : ℕ) : Finset ℕ :=
  Finset.Ico (shellN K m) ((1 + shellM K m (shellN K m)) * shellN K m)

private lemma disjoint_shellWin {K : ℕ} (hK : 1 ≤ K) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (shellWin K m₁) (shellWin K m₂) := by
  have key {a b : ℕ} (hab : a < b) : Disjoint (shellWin K a) (shellWin K b) := by
    rw [Finset.disjoint_left]; intro n hna hnb; rw [shellWin, Finset.mem_Ico] at hna hnb
    have hM_le_L : shellM K a (shellN K a) ≤ shellL K a (shellN K a) := by dsimp [shellL]; omega
    have hend := Nat.mul_le_mul_right (shellN K a) (show 1 + shellM K a (shellN K a) ≤
      1 + shellL K a (shellN K a) by omega)
    have hsucc := window_end_lt_shellN_succ hK a
    have hNb : shellN K (a + 1) ≤ shellN K b := (strictMono_shellN hK).monotone hab
    omega
  rcases lt_or_gt_of_ne hne with h | h; · exact key h
  · exact (key h).symm

private lemma sum_Ico_periods {M_type : Type*} [AddCommMonoid M_type] (N : ℕ) (F : ℕ → M_type) :
    ∀ M_val : ℕ, ∑ n ∈ Finset.Ico N ((1 + M_val) * N), F n =
      ∑ s ∈ Finset.range M_val, ∑ t ∈ Finset.range N, F ((s + 1) * N + t)
  | 0 => by simp
  | M_val + 1 => by
    rw [← Finset.sum_Ico_consecutive F (m := N) (n := (1 + M_val) * N)
      (k := (1 + (M_val + 1)) * N) (by nlinarith) (by nlinarith),
      sum_Ico_periods N F M_val, Finset.sum_range_succ]; congr 1
    rw [show (1 + (M_val + 1)) * N = (1 + M_val) * N + N by ring, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [show (1 + M_val) * N + t = (M_val + 1) * N + t by ring]

private noncomputable def winNorm (q : ℝ) (W : Finset ℕ) (f : LpAnalytic q) : ℝ :=
  (∑ n ∈ W, ‖f.coeff n‖ ^ q) ^ (1 / q)

private lemma winNorm_nonneg (q : ℝ) (W : Finset ℕ) (f : LpAnalytic q) : 0 ≤ winNorm q W f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _

private lemma winNorm_rpow {q : ℝ} (hq : 0 < q) (W : Finset ℕ) (f : LpAnalytic q) :
    (winNorm q W f) ^ q = ∑ n ∈ W, ‖f.coeff n‖ ^ q := by
  dsimp [winNorm]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q),
    one_div_mul_cancel hq.ne', Real.rpow_one]

private lemma winNorm_add_le {q : ℝ} [Fact (1 ≤ q)] (W : Finset ℕ) (f g : LpAnalytic q) :
    winNorm q W (f + g) ≤ winNorm q W f + winNorm q W g := by
  have hq1 : 1 ≤ q := Fact.out
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    (Finset.sum_le_sum fun n _ ↦ ?_) (one_div_nonneg.mpr hq0.le)).trans
    (Real.Lp_add_le_of_nonneg W hq1 (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _))
  rw [coeff_add]; exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0.le

private lemma winNorm_sub_le {q : ℝ} [Fact (1 ≤ q)] (W : Finset ℕ) (f g : LpAnalytic q) :
    winNorm q W (f - g) ≤ winNorm q W f + winNorm q W g := by
  have hneg : winNorm q W (-g) = winNorm q W g := by
    dsimp [winNorm]; simp_rw [coeff_neg, norm_neg]
  rw [sub_eq_add_neg, ← hneg]; exact winNorm_add_le W f (-g)

private lemma winNorm_sum_le {ι : Type*} {q : ℝ} [Fact (1 ≤ q)] (W : Finset ℕ) (s : Finset ι)
    (F : ι → LpAnalytic q) : winNorm q W (∑ i ∈ s, F i) ≤ ∑ i ∈ s, winNorm q W (F i) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  induction s using Finset.induction_on with
  | empty => simp [winNorm, Real.zero_rpow hq0.ne', Real.zero_rpow (inv_ne_zero hq0.ne')]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (winNorm_add_le W _ _).trans (add_le_add_right ih _)

private lemma sum_winNorm_rpow_le {q : ℝ} [Fact (1 ≤ q)] (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K)
    (M_top : ℕ) (f : LpAnalytic q) :
    ∑ m ∈ Finset.range M_top, (winNorm q (shellWin K m) f) ^ q ≤ ‖f‖ ^ q := by
  simp_rw [winNorm_rpow hq]
  rw [← Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ disjoint_shellWin hK hne, f.norm_rpow_eq_tsum]
  exact f.summable_norm_coeff_rpow.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q

private noncomputable def shellPiece (q : ℝ) [Fact (1 ≤ q)] (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K)
    (m : ℕ) (b : ℕ → ℂ) : LpAnalytic q :=
  ∑ j : Fin (shellN K m),
    b j.1 • evalKernel q (shellSeq q K hK (shellEquiv K hK ⟨m, j⟩)) (shellSeq_mem_ball hq hK _)

private lemma coeff_sum_lpAnalytic {q : ℝ} {ι : Type*} (s : Finset ι) (F : ι → LpAnalytic q)
    (n : ℕ) : (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => rw [Finset.sum_insert his, coeff_add, ih, Finset.sum_insert his]

private lemma coeff_shellPiece {q : ℝ} [Fact (1 ≤ q)] (hq : 0 < q) {K : ℕ} (hK : 1 ≤ K) (m : ℕ)
    (b : ℕ → ℂ) (n : ℕ) :
    (shellPiece q hq hK m b).coeff n = (shellRad q K m : ℂ) ^ n *
      ∑ j ∈ Finset.range (shellN K m), b j * primRoot (shellN K m) ^ (j * n) := by
  dsimp [shellPiece]; rw [coeff_sum_lpAnalytic]
  have h1 : (∑ j : Fin (shellN K m),
      (b j.1 • evalKernel q (shellSeq q K hK (shellEquiv K hK ⟨m, j⟩))
        (shellSeq_mem_ball hq hK _)).coeff n) =
      ∑ j ∈ Finset.range (shellN K m),
        b j * ((shellRad q K m : ℂ) * primRoot (shellN K m) ^ j) ^ n := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_smul, evalKernel_coeff, shellSeq_apply_equiv]
  rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, ← pow_mul]; ring

private noncomputable def shellWeightNorm (q : ℝ) (K m : ℕ) (b : ℕ → ℂ) : ℝ :=
  (((shellD K m : ℕ) : ℝ) * ∑ j ∈ Finset.range (shellN K m), ‖b j‖ ^ q) ^ (1 / q)

private lemma shellWeightNorm_nonneg (q : ℝ) (K m : ℕ) (b : ℕ → ℂ) :
    0 ≤ shellWeightNorm q K m b :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)) _

private lemma shellWeightNorm_rpow {q : ℝ} (hq : 0 < q) (K m : ℕ) (b : ℕ → ℂ) :
    (shellWeightNorm q K m b) ^ q =
      ((shellD K m : ℕ) : ℝ) * ∑ j ∈ Finset.range (shellN K m), ‖b j‖ ^ q := by
  dsimp [shellWeightNorm]
  rw [← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)),
    one_div_mul_cancel hq.ne', Real.rpow_one]

private lemma own_shell_window_le {q : ℝ} [Fact (1 ≤ q)] (hq : 2 < q) {K : ℕ} (hK : 1 ≤ K)
    (m : ℕ) (b : ℕ → ℂ) :
    (8 : ℝ)⁻¹ * shellWeightNorm q K m b ≤
      winNorm q (shellWin K m) (shellPiece q (by positivity) hK m b) := by
  have hq0 : 0 < q := by positivity
  have hq1 : 1 ≤ q := Fact.out
  have hN_pos := shellN_pos hK m
  have hM2 := two_le_shellM hK m
  have hD_pos := shellD_cast_pos hK m
  have hRq_ge (n : ℕ) (hn : n < (1 + shellM K m (shellN K m)) * shellN K m) :
      (4 : ℝ)⁻¹ ≤ (shellRq K m) ^ n := by
    have hn_le : 4 * n ≤ 3 * shellD K m := by dsimp [shellD, shellL]; nlinarith
    have hn_real : (n : ℝ) * ((shellD K m : ℕ) : ℝ)⁻¹ ≤ 3 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]
      have : (4 : ℝ) * (n : ℝ) ≤ 3 * (shellD K m : ℝ) := by exact_mod_cast hn_le
      linarith
    have hbern := bernoulli_one_sub_pow (inv_nonneg.mpr hD_pos.le)
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (one_le_shellD hK m))) n
    dsimp [shellRq]; linarith
  have hrpow_ge : (8 : ℝ)⁻¹ * (shellWeightNorm q K m b) ^ q ≤
      (winNorm q (shellWin K m) (shellPiece q hq0 hK m b)) ^ q := by
    rw [winNorm_rpow hq0, shellWin, sum_Ico_periods]
    have hperiod (s : ℕ) (hs : s ∈ Finset.range (shellM K m (shellN K m))) :
        (4 : ℝ)⁻¹ * ((shellN K m : ℝ) * ∑ j ∈ Finset.range (shellN K m), ‖b j‖ ^ q) ≤
          ∑ t ∈ Finset.range (shellN K m),
            ‖(shellPiece q hq0 hK m b).coeff ((s + 1) * shellN K m + t)‖ ^ q := by
      have hs_lt := Finset.mem_range.mp hs
      have hterm (t : ℕ) (ht : t ∈ Finset.range (shellN K m)) :
          (4 : ℝ)⁻¹ * ‖shellDFT (shellN K m) b t‖ ^ q ≤
            ‖(shellPiece q hq0 hK m b).coeff ((s + 1) * shellN K m + t)‖ ^ q := by
        have ht_lt := Finset.mem_range.mp ht
        let n := (s + 1) * shellN K m + t
        have hc : ‖(shellPiece q hq0 hK m b).coeff n‖ =
            shellRad q K m ^ n * ‖shellDFT (shellN K m) b t‖ := by
          rw [coeff_shellPiece, norm_mul, norm_pow, Complex.norm_of_nonneg (shellRad_pos hK m).le]
          congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
            dsimp [n]; rw [primRoot_pow_period hN_pos.ne' j (s + 1) t]
        rw [hc, Real.mul_rpow (pow_nonneg (shellRad_pos hK m).le n) (norm_nonneg _),
          shellRad_pow_rpow_q hq0 hK m n]
        exact mul_le_mul_of_nonneg_right (hRq_ge n (by dsimp [n]; nlinarith))
          (Real.rpow_nonneg (norm_nonneg _) q)
      refine (mul_le_mul_of_nonneg_left (shellDFT_rpow_sum_ge hq hN_pos b) (by norm_num)).trans ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    calc (8 : ℝ)⁻¹ * (shellWeightNorm q K m b) ^ q
        = ∑ _s ∈ Finset.range (shellM K m (shellN K m)),
            (4 : ℝ)⁻¹ * ((shellN K m : ℝ) * ∑ j ∈ Finset.range (shellN K m), ‖b j‖ ^ q) := by
          rw [shellWeightNorm_rpow hq0]; dsimp [shellD, shellL]; simp; ring
      _ ≤ ∑ s ∈ Finset.range (shellM K m (shellN K m)), ∑ t ∈ Finset.range (shellN K m),
            ‖(shellPiece q hq0 hK m b).coeff ((s + 1) * shellN K m + t)‖ ^ q :=
          Finset.sum_le_sum hperiod
  rw [← Real.rpow_le_rpow_iff (mul_nonneg (by positivity) (shellWeightNorm_nonneg q K m b))
    (winNorm_nonneg q _ _) hq0, Real.mul_rpow (by positivity) (shellWeightNorm_nonneg q K m b)]
  refine (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (shellWeightNorm_nonneg q K m b) q)).trans hrpow_ge
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq1).trans_eq
    (Real.rpow_one _)

private lemma norm_coeff_shellPiece_rpow_le {q : ℝ} [Fact (1 ≤ q)] (hq : 2 < q) {K : ℕ}
    (hK : 1 ≤ K) (k : ℕ) (b : ℕ → ℂ) (n : ℕ) :
    ‖(shellPiece q (by positivity) hK k b).coeff n‖ ^ q ≤ (shellRq K k) ^ n *
      ((shellN K k : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q) := by
  have hq0 : 0 < q := by positivity
  have hc_le : ‖(shellPiece q hq0 hK k b).coeff n‖ ≤
      (shellRad q K k) ^ n * ∑ j ∈ Finset.range (shellN K k), ‖b j‖ := by
    rw [coeff_shellPiece, norm_mul, norm_pow, Complex.norm_of_nonneg (shellRad_pos hK k).le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      (pow_nonneg (shellRad_pos hK k).le n)
    rw [norm_mul, norm_pow, norm_primRoot, one_pow, mul_one]
  refine (Real.rpow_le_rpow (norm_nonneg _) hc_le hq0.le).trans ?_
  rw [Real.mul_rpow (pow_nonneg (shellRad_pos hK k).le n)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), shellRad_pow_rpow_q hq0 hK k n]
  exact mul_le_mul_of_nonneg_left (rpow_sum_norm_le (by linarith) b)
    (pow_nonneg (shellRq_pos hK k).le n)

private lemma cross_shell_window_le {q : ℝ} [Fact (1 ≤ q)] (hq : 2 < q) {K : ℕ} (hK : 1 ≤ K)
    (hqK : q ≤ (K : ℝ)) {k m : ℕ} (hkm : k ≠ m) (b : ℕ → ℂ) :
    winNorm q (shellWin K m) (shellPiece q (by positivity) hK k b) ≤
      (8 : ℝ)⁻¹ ^ (k + m + 5) * shellWeightNorm q K k b := by
  have hq0 : 0 < q := by positivity
  rw [← Real.rpow_le_rpow_iff (winNorm_nonneg q _ _)
    (mul_nonneg (by positivity) (shellWeightNorm_nonneg q K k b)) hq0, winNorm_rpow hq0,
    Real.mul_rpow (by positivity) (shellWeightNorm_nonneg q K k b), shellWeightNorm_rpow hq0]
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · rw [shellWin, show (1 + shellM K m (shellN K m)) * shellN K m =
      shellN K m + shellM K m (shellN K m) * shellN K m by ring, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left]
    have hgeom_sum : ∑ d ∈ Finset.range (shellM K m (shellN K m) * shellN K m), (shellRq K k) ^ d ≤
        ((shellD K k : ℕ) : ℝ) :=
      (sum_geom_le_inv_one_sub (shellRq_pos hK k).le (shellRq_lt_one hK k) _).trans_eq
        (by dsimp [shellRq]; rw [sub_sub_cancel, inv_inv])
    have hNk_le : (shellN K k : ℝ) ^ (q - 1) ≤ ((shellN K k ^ K : ℕ) : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (shellN_pos hK k))
        (by linarith : q - 1 ≤ (K : ℝ))).trans_eq (by rw [Real.rpow_natCast]; norm_cast)
    calc ∑ d ∈ Finset.range (shellM K m (shellN K m) * shellN K m),
            ‖(shellPiece q hq0 hK k b).coeff (shellN K m + d)‖ ^ q
        ≤ ∑ d ∈ Finset.range (shellM K m (shellN K m) * shellN K m),
            (shellRq K k) ^ (shellN K m + d) * ((shellN K k : ℝ) ^ (q - 1) *
              ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q) :=
          Finset.sum_le_sum fun d _ ↦ norm_coeff_shellPiece_rpow_le hq hK k b (shellN K m + d)
      _ = ((shellN K k : ℝ) ^ (q - 1) * (shellRq K k) ^ (shellN K m)) *
            ((∑ d ∈ Finset.range (shellM K m (shellN K m) * shellN K m), (shellRq K k) ^ d) *
              ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q) := by
          simp_rw [pow_add, mul_assoc]; rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ (((shellN K k ^ K : ℕ) : ℝ) * (shellRq K k) ^ (shellN K m)) *
            (((shellD K k : ℕ) : ℝ) * ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNk_le (pow_nonneg (shellRq_pos hK k).le _))
            (mul_le_mul_of_nonneg_right hgeom_sum
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (shellRq_pos hK k).le _)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (shellRq_pos hK k).le _))
      _ ≤ ((8 : ℝ)⁻¹ ^ (k + m + 5)) ^ q *
            (((shellD K k : ℕ) : ℝ) * ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q) :=
          mul_le_mul_of_nonneg_right (earlier_shell_tail_bound hq0 hK hqK hlt)
            (mul_nonneg (Nat.cast_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
  · have hcard_le : ((shellWin K m).card : ℝ) ≤ (shellN K k : ℝ) := by
      have hcard_eq : (shellWin K m).card = shellM K m (shellN K m) * shellN K m := by
        rw [shellWin, Nat.card_Ico, show (1 + shellM K m (shellN K m)) * shellN K m =
          shellN K m + shellM K m (shellN K m) * shellN K m by ring, Nat.add_sub_cancel_left]
      have hM_le_L : shellM K m (shellN K m) ≤ shellL K m (shellN K m) := by dsimp [shellL]; omega
      have h1 := Nat.mul_le_mul_right (shellN K m)
        (show shellM K m (shellN K m) ≤ 1 + shellL K m (shellN K m) by omega)
      exact_mod_cast hcard_eq ▸ h1.trans
        ((window_end_lt_shellN_succ hK m).le.trans ((strictMono_shellN hK).monotone hgt))
    have hNk_pos : (0 : ℝ) < shellN K k := Nat.cast_pos.mpr (shellN_pos hK k)
    have hNk_rpow : (shellN K k : ℝ) * (shellN K k : ℝ) ^ (q - 1) ≤ ((shellN K k ^ K : ℕ) : ℝ) := by
      calc (shellN K k : ℝ) * (shellN K k : ℝ) ^ (q - 1) = (shellN K k : ℝ) ^ q := by
            conv_lhs => arg 1; rw [← Real.rpow_one (shellN K k : ℝ)]
            rw [← Real.rpow_add hNk_pos, add_sub_cancel]
        _ ≤ (shellN K k : ℝ) ^ (K : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (shellN_pos hK k)) hqK
        _ = ((shellN K k ^ K : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    calc ∑ n ∈ shellWin K m, ‖(shellPiece q hq0 hK k b).coeff n‖ ^ q
        ≤ ∑ _n ∈ shellWin K m,
            ((shellN K k : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q) :=
          Finset.sum_le_sum fun n _ ↦ (norm_coeff_shellPiece_rpow_le hq hK k b n).trans <|
            mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hNk_pos.le _)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
              (pow_le_one₀ (shellRq_pos hK k).le (shellRq_lt_one hK k).le)
      _ = (((shellWin K m).card : ℝ) * (shellN K k : ℝ) ^ (q - 1)) *
            ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q := by simp [mul_assoc]
      _ ≤ ((shellN K k ^ K : ℕ) : ℝ) * ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hNk_pos.le _)).trans hNk_rpow)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
      _ ≤ ((8 : ℝ)⁻¹ ^ (k + m + 5)) ^ q *
            (((shellD K k : ℕ) : ℝ) * ∑ j ∈ Finset.range (shellN K k), ‖b j‖ ^ q) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (later_shell_card_bound hq0 hK hqK hgt)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)

private lemma shellWeightNorm_rpow_le_winNorm {q : ℝ} [Fact (1 ≤ q)] (hq : 2 < q) {K : ℕ}
    (hK : 1 ≤ K) (hqK : q ≤ (K : ℝ)) {M_top : ℕ} (b : ℕ → ℕ → ℂ) {G : LpAnalytic q}
    (hG_eq : G = ∑ m ∈ Finset.range M_top, shellPiece q (by positivity) hK m (b m))
    {A : ℝ} (hA_pos : 0 < A)
    (hSm_le_A : ∀ m ∈ Finset.range M_top, shellWeightNorm q K m (b m) ≤ A)
    {m : ℕ} (hm : m ∈ Finset.range M_top) :
    (shellWeightNorm q K m (b m)) ^ q ≤
      (16 : ℝ) ^ q * (winNorm q (shellWin K m) G) ^ q + (4 : ℝ)⁻¹ ^ (m + 2) * A ^ q := by
  have hq0 : 0 < q := by positivity
  have hq1 : 1 ≤ q := Fact.out
  have hsub_eq : shellPiece q hq0 hK m (b m) =
      G - ∑ k ∈ (Finset.range M_top).erase m, shellPiece q hq0 hK k (b k) := by
    rw [hG_eq, ← Finset.add_sum_erase _ _ hm, add_sub_cancel_right]
  have htri : winNorm q (shellWin K m) (shellPiece q hq0 hK m (b m)) ≤
      winNorm q (shellWin K m) G + ∑ k ∈ (Finset.range M_top).erase m,
        winNorm q (shellWin K m) (shellPiece q hq0 hK k (b k)) :=
    (congrArg (winNorm q (shellWin K m)) hsub_eq).trans_le <|
      (winNorm_sub_le _ _ _).trans (add_le_add_right (winNorm_sum_le _ _ _) _)
  have herr : ∑ k ∈ (Finset.range M_top).erase m,
      winNorm q (shellWin K m) (shellPiece q hq0 hK k (b k)) ≤ (8 : ℝ)⁻¹ ^ (m + 4) * A := by
    have hgeom8 : ∑ k ∈ Finset.range M_top, (8 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := by
      calc ∑ k ∈ Finset.range M_top, (8 : ℝ)⁻¹ ^ (k + 1)
          = (8 : ℝ)⁻¹ * ∑ k ∈ Finset.range M_top, (8 : ℝ)⁻¹ ^ k := by
            simp_rw [pow_succ']; exact (Finset.mul_sum _ _ _).symm
        _ ≤ (8 : ℝ)⁻¹ * (1 - (8 : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_left
            (sum_geom_le_inv_one_sub (by norm_num) (by norm_num) _) (by norm_num)
        _ ≤ 1 := by norm_num
    calc ∑ k ∈ (Finset.range M_top).erase m, winNorm q (shellWin K m) (shellPiece q hq0 hK k (b k))
        ≤ ∑ k ∈ (Finset.range M_top).erase m, (8 : ℝ)⁻¹ ^ (k + m + 5) * A :=
          Finset.sum_le_sum fun k hk ↦
            (cross_shell_window_le hq hK hqK (Finset.ne_of_mem_erase hk) _).trans
              (mul_le_mul_of_nonneg_left (hSm_le_A k (Finset.mem_of_mem_erase hk)) (by positivity))
      _ ≤ ∑ k ∈ Finset.range M_top, (8 : ℝ)⁻¹ ^ (k + m + 5) * A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset m _) fun _ _ _ ↦ by positivity
      _ = (8 : ℝ)⁻¹ ^ (m + 4) * A * ∑ k ∈ Finset.range M_top, (8 : ℝ)⁻¹ ^ (k + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show k + m + 5 = (m + 4) + (k + 1) by omega, pow_add]; ring
      _ ≤ (8 : ℝ)⁻¹ ^ (m + 4) * A := by
          nlinarith [mul_le_mul_of_nonneg_left hgeom8
            (show 0 ≤ (8 : ℝ)⁻¹ ^ (m + 4) * A by positivity)]
  have hSm_le : shellWeightNorm q K m (b m) ≤
      8 * winNorm q (shellWin K m) G + (8 : ℝ)⁻¹ ^ (m + 3) * A := by
    have hown := own_shell_window_le hq hK m (b m)
    have hpow_eq : (8 : ℝ) * (8 : ℝ)⁻¹ ^ (m + 4) = (8 : ℝ)⁻¹ ^ (m + 3) := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    nlinarith
  have hrpow1 := (Real.rpow_le_rpow (shellWeightNorm_nonneg q K m (b m)) hSm_le hq0.le).trans
    (add_rpow_le_two_rpow_mul hq0 (mul_nonneg (by norm_num) (winNorm_nonneg q _ _)) (by positivity))
  have ht1 : 2 ^ q * (8 * winNorm q (shellWin K m) G) ^ q =
      (16 : ℝ) ^ q * (winNorm q (shellWin K m) G) ^ q := by
    rw [Real.mul_rpow (by norm_num) (winNorm_nonneg q _ _), ← mul_assoc,
      ← Real.mul_rpow zero_le_two (by norm_num), show (2 : ℝ) * 8 = 16 by norm_num]
  have ht2 : 2 ^ q * ((8 : ℝ)⁻¹ ^ (m + 3) * A) ^ q ≤ (4 : ℝ)⁻¹ ^ (m + 2) * A ^ q := by
    rw [Real.mul_rpow (by positivity) hA_pos.le, ← mul_assoc,
      ← Real.mul_rpow zero_le_two (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hA_pos.le q)
    have hbase : 2 * (8 : ℝ)⁻¹ ^ (m + 3) ≤ (4 : ℝ)⁻¹ ^ (m + 2) := by
      calc 2 * (8 : ℝ)⁻¹ ^ (m + 3) = (4 : ℝ)⁻¹ * (8 : ℝ)⁻¹ ^ (m + 2) := by rw [pow_succ']; ring
        _ ≤ (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ (m + 2) := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
        _ ≤ (4 : ℝ)⁻¹ ^ (m + 2) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) (m + 2)]
    exact (Real.rpow_le_rpow (by positivity) hbase hq0.le).trans
      ((Real.rpow_le_rpow_of_exponent_ge (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) hq1).trans_eq (Real.rpow_one _))
  linarith [mul_add (2 ^ q) ((8 * winNorm q (shellWin K m) G) ^ q)
    (((8 : ℝ)⁻¹ ^ (m + 3) * A) ^ q)]

private lemma isLowerKernelBounded_shellSeq {q : ℝ} [Fact (1 ≤ q)] (hq : 2 < q) {K : ℕ}
    (hK : 1 ≤ K) (hqK : q ≤ (K : ℝ)) :
    IsLowerKernelBounded q (shellSeq q K hK) (shellSeq_mem_ball (by positivity) hK) := by
  have hq0 : 0 < q := by positivity
  have hq1 : 1 ≤ q := Fact.out
  refine isLowerKernelBounded_iff.mpr ⟨injective_shellSeq hq0 hK, (32 : ℝ)⁻¹, by positivity,
    fun c hc ↦ ?_⟩
  obtain ⟨k₀, hk₀_mem⟩ := Finsupp.support_nonempty_iff.mpr hc
  obtain ⟨M_top, hM_top⟩ : ∃ M_top : ℕ,
      M_top = (c.support.sup fun k ↦ ((shellEquiv K hK).symm k).1) + 1 := ⟨_, rfl⟩
  have hsupp_sub : c.support ⊆ Finset.range (shellOffset (shellN K) M_top) := fun k hk ↦ by
    rw [Finset.mem_range]
    let p := (shellEquiv K hK).symm k
    have hp_lt : p.1 < M_top := by
      rw [hM_top]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun k ↦ ((shellEquiv K hK).symm k).1) hk)
    have hkeq : k = shellOffset (shellN K) p.1 + p.2.1 :=
      ((shellEquiv K hK).apply_symm_apply k).symm
    have hstep : shellOffset (shellN K) (p.1 + 1) = shellOffset (shellN K) p.1 + shellN K p.1 :=
      Finset.sum_range_succ (shellN K) p.1
    have hmono : shellOffset (shellN K) (p.1 + 1) ≤ shellOffset (shellN K) M_top :=
      (strictMono_shellOffset (shellN_pos hK)).monotone hp_lt
    have hj_lt := p.2.isLt; omega
  obtain ⟨b, hb_def⟩ : ∃ b : ℕ → ℕ → ℂ, ∀ m j,
      b m j = if hj : j < shellN K m then c (shellEquiv K hK ⟨m, ⟨j, hj⟩⟩) else 0 :=
    ⟨fun m j ↦ if hj : j < shellN K m then c (shellEquiv K hK ⟨m, ⟨j, hj⟩⟩) else 0, fun _ _ ↦ rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ G : LpAnalytic q, G = c.sum fun k ck ↦
      ck • evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k) := ⟨_, rfl⟩
  have hG_eq : G = ∑ m ∈ Finset.range M_top, shellPiece q hq0 hK m (b m) := by
    rw [hG_def]
    change (∑ k ∈ c.support, c k • evalKernel q (shellSeq q K hK k)
      (shellSeq_mem_ball hq0 hK k)) = _
    rw [Finset.sum_subset hsupp_sub fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, zero_smul], sum_range_shellOffset hK]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [shellPiece]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb_def, dite_eq_left_of_eq_true (eq_true j.isLt)]
  obtain ⟨S_tot_q, hS_def⟩ : ∃ S_tot_q : ℝ, S_tot_q = c.sum fun k ck ↦
      ‖ck‖ ^ q * ‖evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k)‖ ^ q := ⟨_, rfl⟩
  have hS_tot_eq : S_tot_q = ∑ m ∈ Finset.range M_top, (shellWeightNorm q K m (b m)) ^ q := by
    rw [hS_def]
    change (∑ k ∈ c.support,
      ‖c k‖ ^ q * ‖evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k)‖ ^ q) = _
    rw [Finset.sum_subset hsupp_sub fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, norm_zero, Real.zero_rpow hq0.ne', zero_mul],
      sum_range_shellOffset hK]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [shellWeightNorm_rpow hq0, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_evalKernel_shellSeq_rpow hq0 hK m j, mul_comm]; congr 2
    rw [hb_def, dite_eq_left_of_eq_true (eq_true j.isLt)]
  have hS_pos : 0 < S_tot_q := by
    rw [hS_def, Finsupp.sum]
    exact lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hk₀_mem)) q)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (evalKernel_ne_zero q _ _)) q))
      (Finset.single_le_sum
        (f := fun k ↦ ‖c k‖ ^ q *
          ‖evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k)‖ ^ q)
        (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
          (Real.rpow_nonneg (norm_nonneg _) q)) hk₀_mem)
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = S_tot_q ^ (1 / q) := ⟨_, rfl⟩
  have hA_pos : 0 < A := hA_def ▸ Real.rpow_pos_of_pos hS_pos _
  have hAq : A ^ q = S_tot_q := by
    rw [hA_def, ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hSm_le_A (m : ℕ) (hm : m ∈ Finset.range M_top) : shellWeightNorm q K m (b m) ≤ A := by
    rw [← Real.rpow_le_rpow_iff (shellWeightNorm_nonneg q K m (b m)) hA_pos.le hq0, hAq, hS_tot_eq]
    exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (shellWeightNorm_nonneg q K i _) q) hm
  have hgeom4 : ∑ m ∈ Finset.range M_top, (4 : ℝ)⁻¹ ^ (m + 2) ≤ (2 : ℝ)⁻¹ := by
    calc ∑ m ∈ Finset.range M_top, (4 : ℝ)⁻¹ ^ (m + 2)
        = (16 : ℝ)⁻¹ * ∑ m ∈ Finset.range M_top, (4 : ℝ)⁻¹ ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
      _ ≤ (16 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_left
          (sum_geom_le_inv_one_sub (by norm_num) (by norm_num) _) (by norm_num)
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  have hAq_le : A ^ q ≤ (16 : ℝ) ^ q * ‖G‖ ^ q + (2 : ℝ)⁻¹ * A ^ q := by
    calc A ^ q = ∑ m ∈ Finset.range M_top, (shellWeightNorm q K m (b m)) ^ q := hAq.trans hS_tot_eq
      _ ≤ ∑ m ∈ Finset.range M_top, ((16 : ℝ) ^ q * (winNorm q (shellWin K m) G) ^ q +
            (4 : ℝ)⁻¹ ^ (m + 2) * A ^ q) :=
          Finset.sum_le_sum fun m hm ↦
            shellWeightNorm_rpow_le_winNorm hq hK hqK b hG_eq hA_pos hSm_le_A hm
      _ = (16 : ℝ) ^ q * (∑ m ∈ Finset.range M_top, (winNorm q (shellWin K m) G) ^ q) +
            (∑ m ∈ Finset.range M_top, (4 : ℝ)⁻¹ ^ (m + 2)) * A ^ q := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (16 : ℝ) ^ q * ‖G‖ ^ q + (2 : ℝ)⁻¹ * A ^ q :=
          add_le_add
            (mul_le_mul_of_nonneg_left (sum_winNorm_rpow_le hq0 hK M_top G) (by positivity))
            (mul_le_mul_of_nonneg_right hgeom4 (Real.rpow_nonneg hA_pos.le q))
  have hAq_le32 : A ^ q ≤ (32 * ‖G‖) ^ q := by
    have h2le : (2 : ℝ) ≤ 2 ^ q :=
      (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hq1)
    calc A ^ q ≤ 2 * ((16 : ℝ) ^ q * ‖G‖ ^ q) := by linarith
      _ ≤ 2 ^ q * ((16 : ℝ) ^ q * ‖G‖ ^ q) := mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = (32 * ‖G‖) ^ q := by
          rw [← mul_assoc, ← Real.mul_rpow zero_le_two (by norm_num),
            show (2 : ℝ) * 16 = 32 by norm_num, Real.mul_rpow (by norm_num) (norm_nonneg G)]
  have hA_le := (Real.rpow_le_rpow_iff hA_pos.le (mul_nonneg (by norm_num) (norm_nonneg G)) hq0).mp
    hAq_le32
  rw [← hG_def, ← hS_def, ← hA_def, le_div_iff₀ hA_pos]
  linarith

private lemma not_isUpperKernelBounded_shellSeq {q : ℝ} [Fact (1 ≤ q)] (hq : 2 < q) {K : ℕ}
    (hK : 1 ≤ K) :
    ¬ IsUpperKernelBounded q (shellSeq q K hK) (shellSeq_mem_ball (by positivity) hK) := by
  intro hUB; rcases isUpperKernelBounded_iff.mp hUB with ⟨_, C₂, hC₂, hC₂_le⟩
  have hq0 : 0 < q := by positivity
  have hshell_blowup (m : ℕ) : (shellN K m : ℝ) ^ (q - 2) ≤ 4 * C₂ ^ q := by
    let F_m : Finset ℕ := Finset.Ico (shellOffset (shellN K) m) (shellOffset (shellN K) (m + 1))
    let c : ℕ →₀ ℂ := Finsupp.onFinset F_m (fun k ↦ if k ∈ F_m then 1 else 0)
      (fun k hk ↦ by by_contra hnot; exact hk (ite_eq_right_iff.mpr (absurd · hnot)))
    have hc_supp : c.support = F_m := by ext k; simp [c]
    have hstep : shellOffset (shellN K) (m + 1) = shellOffset (shellN K) m + shellN K m :=
      Finset.sum_range_succ (shellN K) m
    have hc_ne : c ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨shellOffset (shellN K) m, by
      rw [hc_supp, Finset.mem_Ico, hstep]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right (shellN_pos hK m)⟩⟩
    let G_m : LpAnalytic q := c.sum fun k ck ↦
      ck • evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k)
    have hG_eq : G_m = shellPiece q hq0 hK m (fun _ ↦ 1) := by
      have h1 : (∑ k ∈ c.support,
          c k • evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k)) =
          ∑ k ∈ F_m, evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k) :=
        Finset.sum_congr hc_supp fun k hk ↦ by simp [c, hk]
      change (∑ k ∈ c.support, _) = _; rw [h1]; dsimp [F_m, shellPiece]; simp_rw [one_smul]
      rw [hstep, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact (Fin.sum_univ_eq_sum_range (fun j ↦ evalKernel q
        (shellSeq q K hK (shellOffset (shellN K) m + j)) (shellSeq_mem_ball hq0 hK _))
        (shellN K m)).symm
    let S_m_q : ℝ := c.sum fun k ck ↦
      ‖ck‖ ^ q * ‖evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k)‖ ^ q
    have hS_eq : S_m_q = 2 * (shellM K m (shellN K m) : ℝ) * (shellN K m : ℝ) ^ 2 := by
      have h1 : (∑ k ∈ c.support,
          ‖c k‖ ^ q * ‖evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k)‖ ^ q) =
          ∑ k ∈ F_m, ‖evalKernel q (shellSeq q K hK k) (shellSeq_mem_ball hq0 hK k)‖ ^ q :=
        Finset.sum_congr hc_supp fun k hk ↦ by simp [c, hk, Real.one_rpow]
      change (∑ k ∈ c.support, _) = _; rw [h1]; dsimp [F_m]
      rw [hstep, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ ‖evalKernel q
          (shellSeq q K hK (shellOffset (shellN K) m + j))
          (shellSeq_mem_ball hq0 hK _)‖ ^ q) (shellN K m)]
      simp_rw [show ∀ j : Fin (shellN K m), ‖evalKernel q
        (shellSeq q K hK (shellOffset (shellN K) m + j.1)) (shellSeq_mem_ball hq0 hK _)‖ ^ q =
          ((shellD K m : ℕ) : ℝ) from fun j ↦ norm_evalKernel_shellSeq_rpow hq0 hK m j]
      simp [shellD, shellL]; ring
    have hG_ge : (2 : ℝ)⁻¹ * (shellM K m (shellN K m) : ℝ) * (shellN K m : ℝ) ^ q ≤ ‖G_m‖ ^ q := by
      let multSet : Finset ℕ := (Finset.range (shellM K m (shellN K m))).image (· * shellN K m)
      have hinj_mul : Function.Injective (fun s : ℕ ↦ s * shellN K m) := fun s₁ s₂ heq ↦
        Nat.eq_of_mul_eq_mul_right (shellN_pos hK m) heq
      have himg : ∑ n ∈ multSet, ‖G_m.coeff n‖ ^ q =
          ∑ s ∈ Finset.range (shellM K m (shellN K m)), ‖G_m.coeff (s * shellN K m)‖ ^ q :=
        Finset.sum_image fun s₁ _ s₂ _ h ↦ hinj_mul h
      have hsum_le : ∑ s ∈ Finset.range (shellM K m (shellN K m)),
          ‖G_m.coeff (s * shellN K m)‖ ^ q ≤ ‖G_m‖ ^ q := by
        rw [G_m.norm_rpow_eq_tsum, ← himg]
        exact G_m.summable_norm_coeff_rpow.sum_le_tsum multSet fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) q
      have hterm (s : ℕ) (hs : s ∈ Finset.range (shellM K m (shellN K m))) :
          (2 : ℝ)⁻¹ * (shellN K m : ℝ) ^ q ≤ ‖G_m.coeff (s * shellN K m)‖ ^ q := by
        have hs_lt := Finset.mem_range.mp hs
        have hcoeff : G_m.coeff (s * shellN K m) =
            (shellRad q K m : ℂ) ^ (s * shellN K m) * (shellN K m : ℂ) := by
          rw [hG_eq, coeff_shellPiece]; congr 1
          rw [Finset.sum_congr rfl fun j _ ↦ show (1 : ℂ) *
            primRoot (shellN K m) ^ (j * (s * shellN K m)) = 1 by
              simpa using primRoot_pow_period (shellN_pos hK m).ne' j s 0]; simp
        have hRq_ge : (2 : ℝ)⁻¹ ≤ (shellRq K m) ^ (s * shellN K m) := by
          have hD_pos := shellD_cast_pos hK m
          have hle_nat : 2 * (s * shellN K m) ≤ shellD K m := by dsimp [shellD, shellL]; nlinarith
          have hle_real : ((s * shellN K m : ℕ) : ℝ) * ((shellD K m : ℕ) : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]
            have : (2 : ℝ) * ((s * shellN K m : ℕ) : ℝ) ≤ (shellD K m : ℝ) := by
              exact_mod_cast hle_nat
            linarith
          have hbern := bernoulli_one_sub_pow (inv_nonneg.mpr hD_pos.le)
            (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (one_le_shellD hK m))) (s * shellN K m)
          dsimp [shellRq]; linarith
        rw [hcoeff, norm_mul, norm_pow, Complex.norm_of_nonneg (shellRad_pos hK m).le,
          Complex.norm_natCast, Real.mul_rpow (pow_nonneg (shellRad_pos hK m).le _)
            (Nat.cast_nonneg _), shellRad_pow_rpow_q hq0 hK m]
        exact mul_le_mul_of_nonneg_right hRq_ge (Real.rpow_nonneg (Nat.cast_nonneg _) q)
      refine (le_trans ?_ (Finset.sum_le_sum hterm)).trans hsum_le
      simp; linarith
    have hM_pos : (0 : ℝ) < shellM K m (shellN K m) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_shellM hK m))
    have hN_pos : (0 : ℝ) < shellN K m := Nat.cast_pos.mpr (shellN_pos hK m)
    have hS_pos : 0 < S_m_q := by rw [hS_eq]; positivity
    have hUB_q : ‖G_m‖ ^ q ≤ C₂ ^ q * S_m_q := by
      refine (Real.rpow_le_rpow (norm_nonneg G_m)
        ((div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)).mp (hC₂_le c hc_ne)) hq0.le).trans_eq ?_
      rw [Real.mul_rpow hC₂.le (Real.rpow_nonneg hS_pos.le _),
        ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hcomb := hG_ge.trans (hUB_q.trans_eq (by rw [hS_eq]))
    have hsplit_Nq : (shellN K m : ℝ) ^ q = (shellN K m : ℝ) ^ (q - 2) * (shellN K m : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (shellN K m : ℝ) 2, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
    rw [hsplit_Nq] at hcomb
    have : 0 < (shellM K m (shellN K m) : ℝ) * (shellN K m : ℝ) ^ 2 := by positivity
    nlinarith
  let B : ℝ := 4 * C₂ ^ q + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let m_big : ℕ := Nat.ceil (B ^ (1 / (q - 2))) + 1
  have hm_gt1 : B ^ (1 / (q - 2)) < (m_big : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  have hm_gt2 : (m_big : ℝ) ≤ (shellN K m_big : ℝ) :=
    Nat.cast_le.mpr ((strictMono_shellN hK).id_le m_big)
  have hB_lt : B < (shellN K m_big : ℝ) ^ (q - 2) := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _) (hm_gt1.trans_le hm_gt2)
      (sub_pos.mpr hq)
    rwa [← Real.rpow_mul hB_pos.le, one_div_mul_cancel (sub_pos.mpr hq).ne', Real.rpow_one] at h1
  linarith [hshell_blowup m_big]

/-- **Shell-packet counterexample for $q > 2$**: for every $q > 2$, there exists a sequence
$z : \mathbb{N} \to B(0, 1)$ of distinct points satisfying the lower kernel bound `(LB)` at
exponent $q$ while violating the upper kernel bound `(UB)` and hence failing to form a Riesz system
in $\ell^q_A$. -/
theorem exists_isLowerKernelBounded_not_isUpperKernelBounded_of_two_lt {q : ℝ} [Fact (1 ≤ q)]
    (hq : 2 < q) :
    ∃ (z : ℕ → ℂ) (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1),
      IsLowerKernelBounded q z hz ∧ ¬ IsUpperKernelBounded q z hz ∧
        ¬ IsRieszSequence q z hz := by
  let K : ℕ := Nat.ceil q + 1
  have hK : 1 ≤ K := Nat.succ_pos _
  have hqK : q ≤ (K : ℝ) := (Nat.le_ceil q).trans (by exact_mod_cast Nat.le_succ (Nat.ceil q))
  exact ⟨shellSeq q K hK, shellSeq_mem_ball (by positivity) hK,
    isLowerKernelBounded_shellSeq hq hK hqK, not_isUpperKernelBounded_shellSeq hq hK,
    fun hR ↦ not_isUpperKernelBounded_shellSeq hq hK (isRieszSequence_iff.mp hR).2⟩

end WindowEstimatesAndMainTheorem

end LpAnalytic

end Papers.arxiv_2210_05823

end
