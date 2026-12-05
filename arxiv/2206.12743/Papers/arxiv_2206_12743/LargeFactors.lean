module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12743.EulerCofactor
public import Papers.arxiv_2206_12743.RootFreeEstimates

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Nat.Choose.Bounds
import Papers.arxiv_2206_12743.SelbergDelange

/-!
# Large-Factor Asymptotic for Polynomial Irreducible-Factor Counts (`arxiv-2206.12743`)

Asymptotic evaluation (proved under standard Lean axioms) of `monicOmegaCount` ($N(n, k)$) in the
large-$k$ regime $\xi(n) \log n \le k \le n / B$ ($B \ge 2$, $\xi(n) \to \infty$, $q > 2$), with
leading constant `largeFactorConst` ($C(q) = q h(q) / (q - 1)!$), untwisted and twisted `polyQ`
sum asymptotics, and a `ZMod 3` witness (`arXiv:2206.12743`, `main-6.tex`).

## Main declarations
* `largeFactorConst`, `largeFactorConst_def`, `largeFactorConst_eq_mul_realRootFreeEulerH`,
  `largeFactorConst_pos`: $C(q)$, the identity $C(q) = q h(q) / (q - 1)!$, and positivity.
* `exists_sum_pow_mul_abs_polyQ_le`, `sum_pow_mul_polyQ_asymptotic`, `twisted_polyQ_sum_asymptotic`:
  exponential bound and untwisted/twisted `polyQ` sum asymptotics.
* `monicOmegaCount_asymptotic_large`, `monicOmegaCount_asymptotic_large_zmod_three`: main asymptotic
  $N(n, k) \sim C(q) q^n k^{q - 1} (n - k)^{q - 1} / q^k$ and concrete `ZMod 3` witness.

## Source correspondence
* `main-6.tex`: `\label{l14}` (lines 514–573) →
  `exists_sum_pow_mul_abs_polyQ_le`, `sum_pow_mul_polyQ_asymptotic`, `twisted_polyQ_sum_asymptotic`;
  `\label{l10}` (lines 168–172 & 577–604) → `largeFactorConst`,
  `largeFactorConst_eq_mul_realRootFreeEulerH`, `largeFactorConst_pos`,
  `monicOmegaCount_asymptotic_large`, `monicOmegaCount_asymptotic_large_zmod_three`.

## Formalization Notes
* **Regime assumptions in `\label{l14}` (`arXiv:2206.12743`)**: The standalone statement of
  `\label{l14}` sets $Y = \log(n - k)$ without repeating $B \ge 2$, $\xi(n) \to \infty$, and
  $\xi(n) \log n \le k \le n / B$ from `\label{l10}` (used on line 519 of its proof). A
  counterexample when omitted is proved in `ErrataCounterexamples.lean` and noted in
  `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_12743

open Polynomial

/-! ### 1. Leading Constant `largeFactorConst` ($C(q)$) -/

/-- Leading constant $C(q)$ in the large-factor asymptotic for `monicOmegaCount`. -/
noncomputable def largeFactorConst (F : Type*) [Semiring F] : ℝ :=
  (1 / (((Nat.card F - 1).factorial : ℝ) ^ 2)) *
    (1 - 1 / (Nat.card F : ℝ)) ^ ((Nat.card F : ℝ) ^ 2) *
    ∏' p : monicIrreduciblesDegGe F 2,
      (1 - 1 / (Nat.card F : ℝ) ^ (p.1.natDegree - 1))⁻¹ *
        (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ (Nat.card F : ℝ)

/-- Definitional unfolding of `largeFactorConst`. -/
theorem largeFactorConst_def (F : Type*) [Semiring F] :
    largeFactorConst F = (1 / (((Nat.card F - 1).factorial : ℝ) ^ 2)) *
      (1 - 1 / (Nat.card F : ℝ)) ^ ((Nat.card F : ℝ) ^ 2) *
      ∏' p : monicIrreduciblesDegGe F 2, (1 - 1 / (Nat.card F : ℝ) ^ (p.1.natDegree - 1))⁻¹ *
        (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ (Nat.card F : ℝ) := by rfl

/-- Identity $C(q) = q h(q) / (q - 1)!$ over any finite field `F`. -/
theorem largeFactorConst_eq_mul_realRootFreeEulerH (F : Type*) [Field F] [Finite F] :
    largeFactorConst F = (Nat.card F : ℝ) * realRootFreeEulerH F (Nat.card F : ℝ) /
      ((Nat.card F - 1).factorial : ℝ) := by
  have hq_pos : 0 < Nat.card F := Nat.card_pos
  have hq_ne : (Nat.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hfac_ne : ((Nat.card F - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card F - 1).factorial_ne_zero
  have hgam : Real.Gamma ((Nat.card F : ℝ) + 1) =
      (Nat.card F : ℝ) * ((Nat.card F - 1).factorial : ℝ) := by
    rw [Real.Gamma_nat_eq_factorial (Nat.card F), ← Nat.mul_factorial_pred hq_pos.ne', Nat.cast_mul]
  have hprod : (∏' p : monicIrreduciblesDegGe F 2,
        (1 - 1 / (Nat.card F : ℝ) ^ (p.1.natDegree - 1))⁻¹ *
          (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ (Nat.card F : ℝ)) =
      ∏' p : monicIrreduciblesDegGe F 2,
        (1 - (Nat.card F : ℝ) / (Nat.card F : ℝ) ^ p.1.natDegree)⁻¹ *
          (1 - 1 / (Nat.card F : ℝ) ^ p.1.natDegree) ^ (Nat.card F : ℝ) := tprod_congr fun p ↦ by
    have hd2 : 2 ≤ p.1.natDegree := (mem_monicIrreduciblesDegGe.mp p.2).2.2
    congr 2; rw [show p.1.natDegree = (p.1.natDegree - 1) + 1 by omega, pow_succ',
      Nat.add_sub_cancel, div_mul_eq_div_div, div_self hq_ne]
  rw [largeFactorConst_def, realRootFreeEulerH_def, hgam, hprod, ← sq]; field_simp [hq_ne, hfac_ne]

private lemma realRootFreeEulerH_card_pos (F : Type*) [Field F] [Finite F] :
    0 < realRootFreeEulerH F (Nat.card F : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  exact realRootFreeEulerH_pos (by linarith) (by rw [abs_of_pos (by linarith)]; nlinarith)

/-- Strict positivity `0 < largeFactorConst F` over any finite field `F`. -/
theorem largeFactorConst_pos (F : Type*) [Field F] [Finite F] : 0 < largeFactorConst F := by
  rw [largeFactorConst_eq_mul_realRootFreeEulerH]
  exact div_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (realRootFreeEulerH_card_pos F))
    (Nat.cast_pos.mpr (Nat.card F - 1).factorial_pos)

/-! ### 2. Untwisted `polyQ` Sum Bound and Asymptotic -/

private noncomputable def eulerCoeff (F : Type*) [Semiring F] (m : ℕ) : ℝ :=
  (iteratedDeriv m (rootFreeEulerH F) 0).re / (m.factorial : ℝ)

private lemma hasSum_exp_div (x : ℝ) :
    HasSum (fun l : ℕ ↦ x ^ l / (l.factorial : ℝ)) (Real.exp x) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x

private lemma sum_exp_div_le (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ l ∈ s, x ^ l / (l.factorial : ℝ)) ≤ Real.exp x :=
  ((hasSum_exp_div x).summable.sum_le_tsum s fun _ _ ↦ by positivity).trans_eq
    (hasSum_exp_div x).tsum_eq

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨max b 0 ^ 2, fun _ hx ↦
    ((le_max_left b 0).trans_eq (Real.sqrt_sq (le_max_right b 0)).symm).trans
      (Real.sqrt_le_sqrt hx)⟩

private lemma exists_pow_mul_abs_eulerCoeff_le (F : Type*) [Field F] [Finite F] :
    ∃ C₀ > 0, ∀ m : ℕ, (Nat.card F : ℝ) ^ m * |eulerCoeff F m| ≤ C₀ * (2 / 3 : ℝ) ^ m := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  set q : ℝ := (Nat.card F : ℝ); set R : ℝ := (3 / 2 : ℝ) * q
  have hq_pos : 0 < q := by linarith
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 (q ^ 2) :=
    Metric.closedBall_subset_ball (by dsimp [R]; nlinarith)
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hR_pos.le) ((differentiableOn_rootFreeEulerH F).continuousOn
      |>.mono (Metric.sphere_subset_closedBall.trans hsub)).norm
  set C₀ : ℝ := max ‖rootFreeEulerH F z₀‖ 1
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun m ↦ ?_⟩
  have hder : ‖iteratedDeriv m (rootFreeEulerH F) 0‖ ≤ (m.factorial : ℝ) * C₀ / R ^ m :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR_pos
      ((differentiableOn_rootFreeEulerH F).diffContOnCl_ball hsub)
      fun z hz ↦ (hz₀_max hz).trans (le_max_left _ 1)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have habs : |eulerCoeff F m| ≤ C₀ / R ^ m := by
    dsimp only [eulerCoeff]; rw [abs_div, abs_of_pos hfac_pos]
    exact (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hder) hfac_pos.le).trans_eq
      (by field_simp [hfac_pos.ne', hR_pos.ne'])
  refine (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq ?_
  rw [mul_div_left_comm, ← div_pow]; congr 2; dsimp [R]; field_simp [hq_pos.ne']

private lemma summable_geom_two_thirds : Summable (fun r : ℕ ↦ (2 / 3 : ℝ) ^ r) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma sum_Icc_antidiagonal_eq_sum_range_sub {M : ℕ} (g : ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 M, ∑ ml ∈ Finset.antidiagonal (j - 1), g ml.1 ml.2) =
      ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range (M - l), g m l := by
  rw [← Finset.sum_sigma (Finset.Icc 1 M) (fun j ↦ Finset.antidiagonal (j - 1))
      (fun x ↦ g x.2.1 x.2.2),
    ← Finset.sum_sigma (Finset.range M) (fun l ↦ Finset.range (M - l)) (fun y ↦ g y.2 y.1)]
  refine Finset.sum_bij' (fun ⟨_, m, l⟩ _ ↦ ⟨l, m⟩) (fun ⟨l, m⟩ _ ↦ ⟨m + l + 1, (m, l)⟩)
    (fun ⟨j, m, l⟩ hx ↦ ?_) (fun ⟨l, m⟩ hy ↦ ?_) (fun ⟨j, m, l⟩ hx ↦ ?_)
    (fun ⟨_, _⟩ _ ↦ rfl) (fun ⟨_, _, _⟩ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_antidiagonal, Finset.mem_range] at hx ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_antidiagonal, Finset.mem_range] at hy ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_antidiagonal] at hx
    exact congrArg (fun k ↦ (⟨k, (m, l)⟩ : (_ : ℕ) × ℕ × ℕ)) (by omega)

private lemma pow_mul_polyQ_eq_sum_antidiagonal {F : Type*} [Semiring F] {j : ℕ} (hj : 1 ≤ j)
    (Y : ℝ) : (Nat.card F : ℝ) ^ j * polyQ F j Y = (Nat.card F : ℝ) *
      ∑ ml ∈ Finset.antidiagonal (j - 1), ((Nat.card F : ℝ) ^ ml.1 * eulerCoeff F ml.1) *
        (((Nat.card F : ℝ) * Y) ^ ml.2 / (ml.2.factorial : ℝ)) := by
  rw [polyQ_eq_sum_antidiagonal hj Y, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ml hml ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hml; dsimp only [eulerCoeff]
  rw [show j = 1 + ml.1 + ml.2 by omega, pow_add, pow_add, pow_one, mul_pow]; ring

/-- Uniform exponential upper bound $\sum_{1 \le j \le N} q^j |Q_j(Y)| \le C e^{q Y}$ for $Y \ge 0$
over any finite field $F$. -/
theorem exists_sum_pow_mul_abs_polyQ_le (F : Type*) [Field F] [Finite F] :
    ∃ C > 0, ∀ Y : ℝ, 0 ≤ Y → ∀ N : ℕ,
      (∑ j ∈ Finset.Icc 1 N, (Nat.card F : ℝ) ^ j * |polyQ F j Y|) ≤
        C * Real.exp ((Nat.card F : ℝ) * Y) := by
  set q : ℝ := (Nat.card F : ℝ); have hq_pos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pow_mul_abs_eulerCoeff_le F
  refine ⟨3 * C₀ * q, by positivity, fun Y hY N ↦ ?_⟩
  let u : ℕ → ℝ := fun m ↦ q ^ m * |eulerCoeff F m|
  let v : ℕ → ℝ := fun l ↦ (q * Y) ^ l / (l.factorial : ℝ)
  have hv_nn : ∀ l : ℕ, 0 ≤ v l := fun l ↦ div_nonneg (pow_nonneg (by positivity) l)
    (Nat.cast_nonneg _)
  have hstep1 : (∑ j ∈ Finset.Icc 1 N, q ^ j * |polyQ F j Y|) ≤
      q * ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (N - l), u m * v l := by
    rw [← sum_Icc_antidiagonal_eq_sum_range_sub fun m l ↦ u m * v l, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← abs_of_pos (pow_pos hq_pos j), ← abs_mul,
      pow_mul_polyQ_eq_sum_antidiagonal (Finset.mem_Icc.mp hj).1 Y, abs_mul, abs_of_pos hq_pos]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ml _ ↦ le_of_eq ?_)) hq_pos.le
    dsimp only [u, v]
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hq_pos ml.1), abs_of_nonneg (hv_nn ml.2)]
  have hstep2 : (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (N - l), u m * v l) ≤
      (∑ m ∈ Finset.range N, u m) * (∑ l ∈ Finset.range N, v l) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N l))
        fun _ _ _ ↦ by dsimp [u]; positivity) (hv_nn l)
  have hu_sum : ∑ m ∈ Finset.range N, u m ≤ 3 * C₀ :=
    (((Finset.sum_le_sum fun m _ ↦ hC₀ m).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (summable_geom_two_thirds.sum_le_tsum _ fun _ _ ↦ by positivity)
        hC₀_pos.le)).trans_eq (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring)
  exact (hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans
    (mul_le_mul hu_sum (sum_exp_div_le (Finset.range N) (mul_nonneg hq_pos.le hY))
      (Finset.sum_nonneg fun l _ ↦ hv_nn l) (by positivity))) hq_pos.le)).trans_eq (by ring)

private lemma two_fifths_lt_log_three_halves : (2 / 5 : ℝ) < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; by_contra! hle
  have h5 := (pow_le_pow_left₀ (by norm_num) hle 5).trans_eq <| by
    rw [← Real.exp_nat_mul, show (5 : ℕ) * (2 / 5 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private lemma pow_div_factorial_floor_exp_le {x : ℝ} (hx : 0 < x) :
    x ^ ⌊Real.exp 1 * x⌋₊ / ((⌊Real.exp 1 * x⌋₊).factorial : ℝ) ≤
      Real.exp 1 / (Real.sqrt (2 * Real.pi * Real.exp 1) * Real.sqrt x) := by
  set M : ℕ := ⌊Real.exp 1 * x⌋₊; have hM1_pos : 0 < (M : ℝ) + 1 := by positivity
  have hex : Real.exp 1 * x ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hpow : x ^ M ≤ ((M : ℝ) + 1) ^ M / Real.exp (M : ℝ) :=
    (pow_le_pow_left₀ hx.le ((le_div_iff₀' (Real.exp_pos 1)).mpr hex) M).trans_eq
      (by rw [div_pow, ← Real.exp_nat_mul, mul_one])
  have hst := Real.sqrt_two_pi_mul_rpow_le_Gamma hM1_pos
  rw [Real.Gamma_nat_eq_factorial M, show (M : ℝ) + 1 - 1 / 2 = (M : ℝ) + 1 / 2 by ring,
    Real.rpow_add hM1_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow ((M : ℝ) + 1),
    Real.exp_neg, Real.exp_add] at hst
  have hsq : Real.sqrt (Real.exp 1) * Real.sqrt x ≤ Real.sqrt ((M : ℝ) + 1) :=
    (Real.sqrt_mul (Real.exp_pos 1).le x).symm.trans_le (Real.sqrt_le_sqrt hex)
  calc x ^ M / (M.factorial : ℝ)
      ≤ (((M : ℝ) + 1) ^ M / Real.exp (M : ℝ)) / (Real.sqrt (2 * Real.pi) *
          (((M : ℝ) + 1) ^ M * Real.sqrt ((M : ℝ) + 1)) * (Real.exp (M : ℝ) * Real.exp 1)⁻¹) :=
        div_le_div₀ (by positivity) hpow (by positivity) hst
    _ = Real.exp 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt ((M : ℝ) + 1)) := by
        field_simp [pow_ne_zero M hM1_pos.ne', (Real.exp_pos (M : ℝ)).ne', (Real.exp_pos 1).ne']
    _ ≤ Real.exp 1 / (Real.sqrt (2 * Real.pi * Real.exp 1) * Real.sqrt x) := by
        rw [Real.sqrt_mul (mul_nonneg zero_le_two Real.pi_pos.le), mul_assoc]
        exact div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity)
          (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- Untwisted `polyQ` sum asymptotic
$\sum_{1 \le j \le \lfloor e q Y \rfloor} q^j Q_j(Y) \sim q e^{q Y} h(q)$ as $Y \to +\infty$
over any finite field $F$. -/
theorem sum_pow_mul_polyQ_asymptotic (F : Type*) [Field F] [Finite F] :
    Tendsto (fun Y : ℝ ↦
      (∑ j ∈ Finset.Icc 1 ⌊Real.exp 1 * (Nat.card F : ℝ) * Y⌋₊,
        (Nat.card F : ℝ) ^ j * polyQ F j Y) /
        ((Nat.card F : ℝ) * Real.exp ((Nat.card F : ℝ) * Y) *
          realRootFreeEulerH F (Nat.card F : ℝ)))
      atTop (nhds 1) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  set q : ℝ := (Nat.card F : ℝ); have hq_pos : 0 < q := by linarith
  have hh_pos : 0 < realRootFreeEulerH F q := realRootFreeEulerH_card_pos F
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pow_mul_abs_eulerCoeff_le F
  let u : ℕ → ℝ := fun m ↦ q ^ m * eulerCoeff F m
  have hu_hasSum : HasSum u (realRootFreeEulerH F q) :=
    (hasSum_re_taylorSeries_rootFreeEulerH (F := F) (r := q)
      (by rw [abs_of_pos hq_pos]; nlinarith)).congr_fun fun m ↦ by dsimp [u, eulerCoeff]; ring
  set K₁ : ℝ := (9 / 2 : ℝ) * C₀ / realRootFreeEulerH F q
  set K₂ : ℝ := Real.exp 1 / (Real.sqrt (2 * Real.pi * Real.exp 1) * Real.sqrt q)
  have hbound : ∀ᶠ Y : ℝ in atTop, |(∑ j ∈ Finset.Icc 1 ⌊Real.exp 1 * q * Y⌋₊,
        q ^ j * polyQ F j Y) / (q * Real.exp (q * Y) * realRootFreeEulerH F q) - 1| ≤
      K₁ * Real.exp (-(1 / 2 : ℝ) * q * Y) + K₂ * (Real.sqrt Y)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    have hY_pos : 0 < Y := zero_lt_one.trans_le hY1
    have hqY_pos : 0 < q * Y := mul_pos hq_pos hY_pos
    set M : ℕ := ⌊Real.exp 1 * q * Y⌋₊; let v : ℕ → ℝ := fun l ↦ (q * Y) ^ l / (l.factorial : ℝ)
    have hv_nn : ∀ l : ℕ, 0 ≤ v l := fun l ↦ by dsimp [v]; positivity
    have hv_hasSum : HasSum v (Real.exp (q * Y)) := hasSum_exp_div (q * Y)
    have hv_split := (Summable.sum_add_tsum_nat_add M hv_hasSum.summable).symm
    rw [hv_hasSum.tsum_eq] at hv_split
    set F_sum : ℝ := ∑ l ∈ Finset.range M, (∑ m ∈ Finset.range (M - l), u m) * v l
    set S₁ : ℝ := ∑ l ∈ Finset.range M, (∑' r : ℕ, u (r + (M - l))) * v l
    set S₂ : ℝ := realRootFreeEulerH F q * ∑' r : ℕ, v (r + M)
    have hfin_eq : (∑ j ∈ Finset.Icc 1 M, q ^ j * polyQ F j Y) = q * F_sum := by
      rw [show (∑ j ∈ Finset.Icc 1 M, q ^ j * polyQ F j Y) =
          q * ∑ j ∈ Finset.Icc 1 M, ∑ ml ∈ Finset.antidiagonal (j - 1), u ml.1 * v ml.2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
          pow_mul_polyQ_eq_sum_antidiagonal (Finset.mem_Icc.mp hj).1 Y,
        sum_Icc_antidiagonal_eq_sum_range_sub fun m l ↦ u m * v l]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have hprod_split : realRootFreeEulerH F q * Real.exp (q * Y) = F_sum + S₁ + S₂ := by
      conv_lhs => rw [hv_split, mul_add, Finset.mul_sum]
      rw [show (∑ l ∈ Finset.range M, realRootFreeEulerH F q * v l) = F_sum + S₁ by
        dsimp [F_sum, S₁]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hu_sp := (Summable.sum_add_tsum_nat_add (M - l) hu_hasSum.summable).symm
        rw [hu_hasSum.tsum_eq] at hu_sp; rw [hu_sp, add_mul]]
    have hratio_eq : (∑ j ∈ Finset.Icc 1 M, q ^ j * polyQ F j Y) /
        (q * Real.exp (q * Y) * realRootFreeEulerH F q) - 1 =
          -(S₁ + S₂) / (Real.exp (q * Y) * realRootFreeEulerH F q) := by
      rw [hfin_eq, div_sub_one (by positivity), show q * F_sum -
          q * Real.exp (q * Y) * realRootFreeEulerH F q = -q * (S₁ + S₂) by
        linear_combination -q * hprod_split]
      field_simp [hq_pos.ne', (Real.exp_pos (q * Y)).ne', hh_pos.ne']
    have hS₁_le : |S₁| ≤ (9 / 2 : ℝ) * C₀ * Real.exp ((1 / 2 : ℝ) * q * Y) := by
      have htail_u : ∀ k : ℕ, |∑' r : ℕ, u (r + k)| ≤ 3 * C₀ * (2 / 3 : ℝ) ^ k := fun k ↦ by
        have hs1 := (summable_nat_add_iff k).mpr hu_hasSum.summable
        have hle : ∀ r : ℕ, ‖u (r + k)‖ ≤ C₀ * (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ r := fun r ↦ by
          rw [Real.norm_eq_abs]; dsimp [u]; rw [abs_mul, abs_of_pos (pow_pos hq_pos _)]
          exact (hC₀ (r + k)).trans_eq (by rw [pow_add]; ring)
        exact ((Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs1.norm).trans
          (hs1.norm.tsum_le_tsum hle (summable_geom_two_thirds.mul_left _))).trans_eq
          (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring)
      have hterm : ∀ l ∈ Finset.range M, |(∑' r : ℕ, u (r + (M - l))) * v l| ≤
          3 * C₀ * (2 / 3 : ℝ) ^ M * (((3 / 2 : ℝ) * q * Y) ^ l / (l.factorial : ℝ)) :=
        fun l hl ↦ by
        have hpow_sub : (2 / 3 : ℝ) ^ (M - l) = (2 / 3 : ℝ) ^ M * (3 / 2 : ℝ) ^ l := by
          rw [show (2 / 3 : ℝ) ^ M = (2 / 3 : ℝ) ^ (M - l) * (2 / 3 : ℝ) ^ l by
            rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hl).le],
            mul_assoc, ← mul_pow, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_pow, mul_one]
        rw [abs_mul, abs_of_nonneg (hv_nn l)]
        exact (mul_le_mul_of_nonneg_right (htail_u (M - l)) (hv_nn l)).trans_eq
          (by dsimp [v]; rw [hpow_sub, mul_assoc (3 / 2 : ℝ) q Y, mul_pow]; ring)
      have hS₁_step1 : |S₁| ≤ 3 * C₀ * (2 / 3 : ℝ) ^ M * Real.exp ((3 / 2 : ℝ) * q * Y) :=
        (((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq
          (Finset.mul_sum _ _ _).symm)).trans (mul_le_mul_of_nonneg_left
            (sum_exp_div_le (Finset.range M) (by positivity)) (by positivity)))
      have hpow_M : (2 / 3 : ℝ) ^ M ≤ (3 / 2 : ℝ) * Real.exp (-q * Y) := by
        have hfl : Real.exp 1 * q * Y - 1 ≤ (M : ℝ) := (Nat.sub_one_lt_floor _).le
        have hexp_le : -Real.log (3 / 2) * (M : ℝ) ≤ Real.log (3 / 2) - q * Y := by
          nlinarith [two_fifths_lt_log_three_halves, Real.exp_one_gt_d9]
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
          show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
        exact (Real.exp_le_exp.mpr hexp_le).trans_eq (by rw [sub_eq_add_neg, Real.exp_add,
          Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), neg_mul])
      exact (hS₁_step1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_M (by positivity)) (Real.exp_pos _).le)).trans_eq
        (by rw [show 3 * C₀ * ((3 / 2 : ℝ) * Real.exp (-q * Y)) * Real.exp ((3 / 2 : ℝ) * q * Y) =
          (9 / 2 : ℝ) * C₀ * (Real.exp (-q * Y) * Real.exp ((3 / 2 : ℝ) * q * Y)) by ring,
          ← Real.exp_add]; congr 2; ring)
    have hS₂_le : |S₂| ≤ realRootFreeEulerH F q * Real.exp (q * Y) * (K₂ * (Real.sqrt Y)⁻¹) := by
      dsimp only [S₂]; rw [abs_of_nonneg (mul_nonneg hh_pos.le (tsum_nonneg fun r ↦ hv_nn (r + M)))]
      have hv_maj : ∀ r : ℕ, v (r + M) ≤ ((q * Y) ^ M / (M.factorial : ℝ)) * v r := fun r ↦ by
        dsimp only [v]
        have hfac : (r.factorial : ℝ) * (M.factorial : ℝ) ≤ ((r + M).factorial : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (r + M).factorial_pos
            (Nat.factorial_mul_factorial_dvd_factorial_add r M)
        rw [pow_add, div_mul_div_comm, mul_comm (M.factorial : ℝ), mul_comm ((q * Y) ^ r)]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      have htail_v : (∑' r : ℕ, v (r + M)) ≤ ((q * Y) ^ M / (M.factorial : ℝ)) * Real.exp (q * Y) :=
        (((summable_nat_add_iff M).mpr hv_hasSum.summable).tsum_le_tsum hv_maj
          (hv_hasSum.summable.mul_left _)).trans_eq (by rw [tsum_mul_left, hv_hasSum.tsum_eq])
      have hfl_st : (q * Y) ^ M / (M.factorial : ℝ) ≤ K₂ * (Real.sqrt Y)⁻¹ := by
        have h := pow_div_factorial_floor_exp_le hqY_pos
        rw [show ⌊Real.exp 1 * (q * Y)⌋₊ = M by dsimp [M]; rw [← mul_assoc],
          Real.sqrt_mul hq_pos.le] at h
        exact h.trans_eq (by dsimp only [K₂]; field_simp [(Real.sqrt_pos.mpr hq_pos).ne',
          (Real.sqrt_pos.mpr hY_pos).ne'])
      exact (mul_le_mul_of_nonneg_left (htail_v.trans
        (mul_le_mul_of_nonneg_right hfl_st (Real.exp_pos _).le)) hh_pos.le).trans_eq (by ring)
    rw [hratio_eq, abs_div, abs_neg, abs_of_pos (mul_pos (Real.exp_pos _) hh_pos)]
    refine (div_le_div_of_nonneg_right ((abs_add_le S₁ S₂).trans (add_le_add hS₁_le hS₂_le))
      (by positivity)).trans_eq ?_
    rw [add_div, show Real.exp ((1 / 2 : ℝ) * q * Y) =
        Real.exp (-(1 / 2 : ℝ) * q * Y) * Real.exp (q * Y) by rw [← Real.exp_add]; congr 1; ring]
    dsimp only [K₁]; field_simp [(Real.exp_pos (q * Y)).ne', hh_pos.ne']
  have hlin : Tendsto (fun Y : ℝ ↦ -(1 / 2 : ℝ) * q * Y) atTop atBot := by
    simpa [mul_assoc] using Filter.tendsto_id.const_mul_atTop_of_neg
      (by linarith : -(1 / 2 : ℝ) * q < 0)
  have htend_rhs : Tendsto (fun Y : ℝ ↦
      K₁ * Real.exp (-(1 / 2 : ℝ) * q * Y) + K₂ * (Real.sqrt Y)⁻¹) atTop (nhds 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul K₁).add
      ((tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul K₂)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by simpa [Real.norm_eq_abs] using hbound) htend_rhs

/-! ### 3. Twisted Binomial `polyQ` Sum Asymptotic -/

private lemma pow_le_add_descFactorial (b r : ℕ) : b ^ r ≤ (b + r).descFactorial r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', show b + (k + 1) = (b + k) + 1 by omega, Nat.succ_descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma binom_ratio_bounds {k j r : ℕ} (hk : 1 ≤ k) (hjk : j ≤ k) :
    (1 - (j : ℝ) / (k : ℝ)) ^ r ≤ ((k - j + r).choose r : ℝ) / ((k : ℝ) ^ r / (r.factorial : ℝ)) ∧
      ((k - j + r).choose r : ℝ) / ((k : ℝ) ^ r / (r.factorial : ℝ)) ≤
        (1 + (r : ℝ) / (k : ℝ)) ^ r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (k - j + r) r)
  rw [Nat.cast_mul] at h
  rw [show ((k - j + r).choose r : ℝ) / ((k : ℝ) ^ r / (r.factorial : ℝ)) =
    ((k - j + r).descFactorial r : ℝ) / (k : ℝ) ^ r by
    field_simp [hk_pos.ne', hrfac_ne]; linear_combination h.symm]
  have hlo : (k - j) ^ r ≤ (k - j + r).descFactorial r := pow_le_add_descFactorial (k - j) r
  have hhi : (k - j + r).descFactorial r ≤ (k + r) ^ r :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) r)
  refine ⟨?_, ?_⟩
  · rw [show (1 - (j : ℝ) / (k : ℝ)) ^ r = ((k - j : ℕ) : ℝ) ^ r / (k : ℝ) ^ r by
      rw [← div_pow, Nat.cast_sub hjk, sub_div, div_self hk_pos.ne']]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity)
  · rw [show (1 + (r : ℝ) / (k : ℝ)) ^ r = ((k + r : ℕ) : ℝ) ^ r / (k : ℝ) ^ r by
      rw [← div_pow, Nat.cast_add, add_div, div_self hk_pos.ne']]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by positivity)

private lemma one_lt_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]

private lemma regime_bounds {B q : ℝ} (hB : 2 ≤ B) (hq : 0 < q) {n k : ℕ} (hn : 4 ≤ n)
    {ξn : ℝ} (hξ : Real.exp 1 * q + 2 ≤ ξn)
    (hklo : ξn * Real.log (n : ℝ) ≤ (k : ℝ)) (hkhi : (k : ℝ) ≤ (n : ℝ) / B) :
    1 < Real.log (n : ℝ) ∧ (1 : ℝ) < (k : ℝ) ∧ 1 ≤ k ∧ k < n ∧
      (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) ∧
      ⌊Real.exp 1 * q * Real.log ((n - k : ℕ) : ℝ)⌋₊ ≤ k := by
  have hlogn : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by nlinarith [mul_pos (Real.exp_pos 1) hq]
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk2 : (k : ℝ) ≤ (n : ℝ) / 2 :=
    hkhi.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) zero_lt_two hB)
  have hkn : k < n := Nat.cast_lt.mp (by linarith : (k : ℝ) < (n : ℝ))
  have hm_half : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by linarith [Nat.cast_sub (R := ℝ) hkn.le]
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by linarith
  have hfl_le : ⌊Real.exp 1 * q * Real.log ((n - k : ℕ) : ℝ)⌋₊ ≤ k := Nat.cast_le.mp <|
    (Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))).trans <|
      ((mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos (by exact_mod_cast Nat.sub_le n k))
        (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (zero_lt_one.trans hlogn).le).trans hklo))
  exact ⟨hlogn, hk_gt1, by exact_mod_cast hk_gt1.le, hkn, hm_half, hfl_le⟩

/-- Uniform asymptotic for the binomial-weighted `polyQ` sum in the regime
$\xi(n) \log n \le k \le n / B$ ($B \ge 2$, $\xi(n) \to +\infty$) over any finite field $F$. -/
theorem twisted_polyQ_sum_asymptotic (F : Type*) [Field F] [Finite F]
    {B : ℝ} (hB : 2 ≤ B) {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop atTop) :
    ∀ η > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
      ξ n * Real.log (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) / B →
        |(∑ j ∈ Finset.Icc 1
              ⌊Real.exp 1 * (Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ)⌋₊,
            ((k - j + Nat.card F - 1).choose (Nat.card F - 1) : ℝ) *
              (Nat.card F : ℝ) ^ j * polyQ F j (Real.log ((n - k : ℕ) : ℝ))) /
          ((k : ℝ) ^ (Nat.card F - 1) * (Nat.card F : ℝ) *
            Real.exp ((Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ)) *
            realRootFreeEulerH F (Nat.card F : ℝ) /
            (((Nat.card F - 1).factorial : ℝ))) - 1| ≤ η := by
  intro η hη; set q : ℝ := (Nat.card F : ℝ); set r : ℕ := Nat.card F - 1
  have hq_pos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  have hh_pos : 0 < realRootFreeEulerH F q := realRootFreeEulerH_card_pos F
  obtain ⟨C_abs, hC_abs_pos, hC_abs⟩ := exists_sum_pow_mul_abs_polyQ_le F
  set ε₁ : ℝ := (η / 2) / (C_abs / (q * realRootFreeEulerH F q))
  have hε₁_pos : 0 < ε₁ := div_pos (half_pos hη) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    ((continuous_pow r).continuousAt (x := (1 : ℝ))) ε₁ hε₁_pos
  set δ : ℝ := δ₀ / 2; have hδ_pos : 0 < δ := half_pos hδ₀_pos
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (sum_pow_mul_polyQ_asymptotic F)) (η / 2) (half_pos hη))
  filter_upwards [eventually_ge_atTop (⌈2 * Real.exp (max Y₀ 1)⌉₊ + 4),
    hξ.eventually_ge_atTop (max (Real.exp 1 * q / δ) (Real.exp 1 * q + 2))]
    with n hn hξn k hklo hkhi
  obtain ⟨hlogn_gt1, hk_gt1, hk1, _, hm_half, hM_le_k⟩ :=
    regime_bounds hB hq_pos ((Nat.le_add_left 4 _).trans hn) ((le_max_right _ _).trans hξn)
      hklo hkhi
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlogn_gt1
  have hξ_ge2 : Real.exp 1 * q / δ ≤ ξ n := (le_max_left _ _).trans hξn
  have hξ_pos : 0 < ξ n := (div_pos (by positivity) hδ_pos).trans_le hξ_ge2
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans hk_gt1
  set m : ℕ := n - k; set Y : ℝ := Real.log (m : ℝ); set M : ℕ := ⌊Real.exp 1 * q * Y⌋₊
  have hm_ge_exp : Real.exp (max Y₀ 1) ≤ (m : ℝ) := by
    have hceil : 2 * Real.exp (max Y₀ 1) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 4).trans hn)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := (Real.exp_pos _).trans_le hm_ge_exp
  have hY_ge_max : max Y₀ 1 ≤ Y :=
    (Real.log_exp (max Y₀ 1)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hm_ge_exp)
  have hY_nn : 0 ≤ Y := (zero_le_one.trans (le_max_right Y₀ 1)).trans hY_ge_max
  have hY_le_logn : Y ≤ Real.log (n : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast Nat.sub_le n k)
  let w : ℕ → ℝ := fun j ↦ ((k - j + r).choose r : ℝ) / ((k : ℝ) ^ r / (r.factorial : ℝ))
  have hratio_δ : Real.exp 1 * q / ξ n ≤ δ :=
    (div_le_iff₀ hξ_pos).mpr ((div_le_iff₀ hδ_pos).mp hξ_ge2 |>.trans_eq (mul_comm _ _))
  have hw_err : ∀ j ∈ Finset.Icc 1 M, |w j - 1| ≤ ε₁ := fun j hj ↦ by
    obtain ⟨hlo, hhi⟩ := binom_ratio_bounds (r := r) hk1 ((Finset.mem_Icc.mp hj).2.trans hM_le_k)
    have hsmall : ∀ a : ℝ, a ≤ Real.exp 1 * q * Real.log (n : ℝ) → a / (k : ℝ) < δ₀ := fun a ha ↦
      ((div_le_div₀ (by positivity) ha (mul_pos hξ_pos hlogn_pos) hklo).trans
        ((mul_div_mul_right _ _ hlogn_pos.ne').trans_le hratio_δ)).trans_lt (half_lt_self hδ₀_pos)
    have hr_le : (r : ℝ) ≤ Real.exp 1 * q * Real.log (n : ℝ) := by
      have hrq : (r : ℝ) ≤ 1 * q * 1 := by
        have : (r : ℝ) ≤ q := by dsimp [r, q]; exact_mod_cast Nat.sub_le (Nat.card F) 1
        linarith
      exact hrq.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9])
        hq_pos.le) hlogn_gt1.le zero_le_one (by positivity))
    have hj_le : (j : ℝ) ≤ Real.exp 1 * q * Real.log (n : ℝ) :=
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans
        (Nat.floor_le (mul_nonneg (by positivity) hY_nn))).trans
        (mul_le_mul_of_nonneg_left hY_le_logn (by positivity))
    have hup := @hδ₀ (1 + (r : ℝ) / (k : ℝ)) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]; exact hsmall r hr_le)
    have hdn := @hδ₀ (1 - (j : ℝ) / (k : ℝ)) (by
      rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      exact hsmall j hj_le)
    rw [Real.dist_eq, one_pow] at hup hdn; dsimp only [w]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hdn.le).1], by linarith [(abs_le.mp hup.le).2]⟩
  set U : ℝ := q * Real.exp (q * Y) * realRootFreeEulerH F q
  set S₀ : ℝ := ∑ j ∈ Finset.Icc 1 M, q ^ j * polyQ F j Y
  set S_err : ℝ := ∑ j ∈ Finset.Icc 1 M, (w j - 1) * (q ^ j * polyQ F j Y)
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hrfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hsplit : (∑ j ∈ Finset.Icc 1 M, ((k - j + Nat.card F - 1).choose r : ℝ) * q ^ j *
        polyQ F j Y) / ((k : ℝ) ^ r * q * Real.exp (q * Y) * realRootFreeEulerH F q /
          (r.factorial : ℝ)) - 1 = (S₀ / U - 1) + S_err / U := by
    have hchoose_eq : ∀ j : ℕ, ((k - j + Nat.card F - 1).choose r : ℝ) * q ^ j * polyQ F j Y =
        ((k : ℝ) ^ r / (r.factorial : ℝ)) *
          ((q ^ j * polyQ F j Y) + (w j - 1) * (q ^ j * polyQ F j Y)) := fun j ↦ by
      have hq1 : 1 ≤ Nat.card F := Nat.card_pos
      rw [show k - j + Nat.card F - 1 = k - j + r by dsimp [r]; omega]; dsimp only [w]
      have hkr_ne : (k : ℝ) ^ r / (r.factorial : ℝ) ≠ 0 :=
        div_ne_zero (pow_ne_zero r hk_pos.ne') hrfac_ne
      field_simp [hkr_ne, hrfac_ne]; ring
    simp_rw [hchoose_eq, ← Finset.mul_sum, Finset.sum_add_distrib]; dsimp only [U, S₀, S_err]
    field_simp [hk_pos.ne', hq_pos.ne', (Real.exp_pos (q * Y)).ne', hh_pos.ne', hrfac_ne]; ring
  have herr1 : |S₀ / U - 1| ≤ η / 2 := by
    simpa only [Real.dist_eq] using (hY₀ Y ((le_max_left Y₀ 1).trans hY_ge_max)).le
  have herr2 : |S_err / U| ≤ η / 2 := by
    rw [abs_div, abs_of_pos hU_pos]
    have hpt : ∀ j ∈ Finset.Icc 1 M,
        |(w j - 1) * (q ^ j * polyQ F j Y)| ≤ ε₁ * (q ^ j * |polyQ F j Y|) := fun j hj ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hq_pos j)]
      exact mul_le_mul_of_nonneg_right (hw_err j hj) (by positivity)
    have hsum_le : |S_err| ≤ ε₁ * (C_abs * Real.exp (q * Y)) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans_eq
        (Finset.mul_sum _ _ _).symm)).trans (mul_le_mul_of_nonneg_left (hC_abs Y hY_nn M)
          hε₁_pos.le)
    refine (div_le_div_of_nonneg_right hsum_le hU_pos.le).trans_eq ?_
    dsimp only [ε₁, U]; field_simp [hC_abs_pos.ne', hq_pos.ne', (Real.exp_pos (q * Y)).ne',
      hh_pos.ne']
  change |(∑ j ∈ Finset.Icc 1 M, ((k - j + Nat.card F - 1).choose r : ℝ) * q ^ j * polyQ F j Y) /
    ((k : ℝ) ^ r * q * Real.exp (q * Y) * realRootFreeEulerH F q / (r.factorial : ℝ)) - 1| ≤ η
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)

/-! ### 4. Main Large-Factor Asymptotic and `ZMod 3` Witness -/

private lemma log_div_le_two_div_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hsq_pos, Real.log_sqrt hx.le]
  exact (div_le_div_of_nonneg_right hlog_le hx.le).trans_eq
    ((div_eq_div_iff hx.ne' hsq_pos.ne').mpr (by rw [mul_assoc, Real.mul_self_sqrt hx.le]))

/-- Uniform large-factor asymptotic
$N(n, k) \sim C(q) q^n k^{q - 1} (n - k)^{q - 1} / q^k$ for $q > 2$, $B \ge 2$, $\xi(n) \to
+\infty$, and $\xi(n) \log n \le k \le n / B$. -/
theorem monicOmegaCount_asymptotic_large (F : Type*) [Field F] [Finite F] (hq : 2 < Nat.card F)
    {B : ℝ} (hB : 2 ≤ B) {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop atTop) :
    ∀ η > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
      ξ n * Real.log (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) / B →
        |(monicOmegaCount F n k : ℝ) /
            (largeFactorConst F *
              ((Nat.card F : ℝ) ^ n * (k : ℝ) ^ (Nat.card F - 1) *
                ((n : ℝ) - (k : ℝ)) ^ (Nat.card F - 1) / (Nat.card F : ℝ) ^ k)) - 1| ≤ η := by
  intro η hη; set q : ℝ := (Nat.card F : ℝ); set r : ℕ := Nat.card F - 1
  have hq_pos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  have hC_pos : 0 < largeFactorConst F := largeFactorConst_pos F
  obtain ⟨C_tail, hC_tail_pos, hC_tail⟩ := exists_tailRootFreeSum_le F hq hB
  obtain ⟨C_sh, hC_sh_pos, hC_sh⟩ := exists_rootFreeMonicOmegaCount_shift_sub_le F hq
  set K_sh : ℝ := C_sh * (2 : ℝ) ^ r / largeFactorConst F
  set K_tl : ℝ := C_tail / largeFactorConst F
  have hK_sh_pos : 0 < K_sh := by dsimp [K_sh]; positivity
  set M_th : ℝ := max (2 * (2 * K_sh / (η / 3)) ^ 2 + 4) (2 * (K_tl / (η / 3)) + 4)
  filter_upwards [eventually_ge_atTop (⌈M_th⌉₊ + 4), hξ.eventually_ge_atTop (Real.exp 1 * q + 2),
    twisted_polyQ_sum_asymptotic F hB hξ (η / 3) (by positivity)] with n hn hξn htwist k hklo hkhi
  obtain ⟨_, hk_gt1, hk1, hkn_lt, hm_ge_half, hM_le_k⟩ :=
    regime_bounds hB hq_pos ((Nat.le_add_left 4 _).trans hn) hξn hklo hkhi
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_add_left 4 _).trans hn
  have hn_ge_Mth : M_th ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 4).trans hn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans hk_gt1
  have hk2 : (k : ℝ) ≤ (n : ℝ) / 2 :=
    hkhi.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) zero_lt_two hB)
  set m : ℕ := n - k; set Y : ℝ := Real.log (m : ℝ); set M : ℕ := ⌊Real.exp 1 * q * Y⌋₊
  have hm_eq : (m : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn_lt.le
  have hm2 : 2 ≤ m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let b : ℕ → ℝ := fun j ↦ ((k - j + Nat.card F - 1).choose (Nat.card F - 1) : ℝ)
  have hhead_eq : (headRootFreeSum F n k : ℝ) =
      ∑ j ∈ Finset.Icc 1 M, b j * (rootFreeMonicOmegaCount F (n + j - k) j : ℝ) := by
    rw [headRootFreeSum_def, Nat.cast_sum]
    have hfilt : (Finset.Icc 1 k).filter (fun j : ℕ ↦ (j : ℝ) ≤ Real.exp 1 * q * Y) =
        Finset.Icc 1 M := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hj1, _⟩, hjY⟩ ↦ ⟨hj1, Nat.le_floor hjY⟩, fun ⟨hj1, hjM⟩ ↦
        ⟨⟨hj1, hjM.trans hM_le_k⟩, (Nat.cast_le.mpr hjM).trans (Nat.floor_le (by positivity))⟩⟩
    rw [hfilt]; exact Finset.sum_congr rfl fun _ _ ↦ Nat.cast_mul _ _
  set MainTerm : ℝ := largeFactorConst F * (q ^ n * (k : ℝ) ^ r * ((n : ℝ) - (k : ℝ)) ^ r / q ^ k)
  have hMain_pos : 0 < MainTerm := by dsimp [MainTerm]; rw [← hm_eq]; positivity
  have hexp_qY : Real.exp (q * Y) = (m : ℝ) ^ Nat.card F := by
    dsimp only [q, Y]; rw [Real.exp_nat_mul, Real.exp_log hm_pos]
  have hqm_eq : q ^ m = q ^ n / q ^ k := by
    rw [show q ^ n = q ^ m * q ^ k by rw [← pow_add, show m + k = n by dsimp [m]; omega],
      mul_div_cancel_right₀ _ (pow_ne_zero k hq_pos.ne')]
  have hMain_alt : MainTerm = largeFactorConst F * q ^ m * (k : ℝ) ^ r * (m : ℝ) ^ r := by
    dsimp only [MainTerm]; rw [← hm_eq, hqm_eq]; ring
  have hMain_twist : MainTerm = (q ^ m / (m : ℝ)) *
      ((k : ℝ) ^ r * q * Real.exp (q * Y) * realRootFreeEulerH F q / (r.factorial : ℝ)) := by
    have hm_pow_q : (m : ℝ) ^ Nat.card F = (m : ℝ) ^ r * (m : ℝ) := by
      conv_lhs => rw [show Nat.card F = r + 1 by dsimp [r]; omega, pow_succ]
    rw [hMain_alt, largeFactorConst_eq_mul_realRootFreeEulerH, hexp_qY, hm_pow_q]
    have hrfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    dsimp only [q, r]; field_simp [hm_pos.ne', hrfac_ne]
  set S_polyQ : ℝ := (q ^ m / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 M, b j * q ^ j * polyQ F j Y
  have herr_main : |S_polyQ / MainTerm - 1| ≤ η / 3 := by
    have hqm_ne : q ^ m / (m : ℝ) ≠ 0 := div_ne_zero (pow_ne_zero m hq_pos.ne') hm_pos.ne'
    rw [show S_polyQ / MainTerm = (∑ j ∈ Finset.Icc 1 M, b j * q ^ j * polyQ F j Y) /
        ((k : ℝ) ^ r * q * Real.exp (q * Y) * realRootFreeEulerH F q / (r.factorial : ℝ)) by
      dsimp only [S_polyQ]; rw [hMain_twist, mul_div_mul_left _ _ hqm_ne]]
    exact htwist k hklo hkhi
  have herr_shift : |(headRootFreeSum F n k : ℝ) - S_polyQ| / MainTerm ≤ η / 3 := by
    have hrew_S : S_polyQ = ∑ j ∈ Finset.Icc 1 M,
        b j * (q ^ (n + j - k) / (m : ℝ) * polyQ F j Y) := by
      dsimp only [S_polyQ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show n + j - k = m + j by dsimp [m]; omega, pow_add]; ring
    have hdiff_le : |(headRootFreeSum F n k : ℝ) - S_polyQ| ≤
        C_sh * (2 : ℝ) ^ r * q ^ m * (k : ℝ) ^ r * (m : ℝ) ^ r * (Y / (m : ℝ)) := by
      rw [hhead_eq, hrew_S, ← Finset.sum_sub_distrib]
      have hpt : ∀ j ∈ Finset.Icc 1 M,
          |b j * (rootFreeMonicOmegaCount F (n + j - k) j : ℝ) -
              b j * (q ^ (n + j - k) / (m : ℝ) * polyQ F j Y)| ≤
            (C_sh * (2 : ℝ) ^ r * q ^ m * (k : ℝ) ^ r * (Y / (m : ℝ) ^ 2)) *
              ((q * Y) ^ j / (j.factorial : ℝ)) := fun j hj ↦ by
        have hjY : (j : ℝ) ≤ Real.exp 1 * q * Y :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity))
        have hbn : (k - j + Nat.card F - 1).choose r ≤ (2 * k) ^ r := by
          rw [show k - j + Nat.card F - 1 = (k - j) + r by dsimp [r]; omega]
          exact (Nat.choose_add_le_add_one_pow (k - j) r).trans (Nat.pow_le_pow_left (by omega) r)
        have hbinom : b j ≤ (2 : ℝ) ^ r * (k : ℝ) ^ r :=
          (Nat.cast_le.mpr hbn).trans_eq (by push_cast; rw [mul_pow])
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine (mul_le_mul hbinom (hC_sh n k hkn_lt j hjY) (abs_nonneg _)
          (by positivity)).trans_eq ?_
        change (2 : ℝ) ^ r * (k : ℝ) ^ r *
          (C_sh * (q ^ (n + j - k) / (m : ℝ)) * (Y ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ)))) = _
        rw [show n + j - k = m + j by dsimp [m]; omega, pow_add, pow_succ Y j, mul_pow]
        field_simp [hm_pos.ne', (Nat.cast_ne_zero.mpr j.factorial_ne_zero : (j.factorial : ℝ) ≠ 0)]
      have hexp_le := (sum_exp_div_le (Finset.Icc 1 M) (by positivity)).trans_eq hexp_qY
      refine (((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans_eq
        (Finset.mul_sum _ _ _).symm)).trans (mul_le_mul_of_nonneg_left hexp_le
          (by positivity))).trans_eq ?_
      rw [show (m : ℝ) ^ Nat.card F = (m : ℝ) ^ (Nat.card F - 2) * (m : ℝ) ^ 2 by
          rw [← pow_add, show Nat.card F - 2 + 2 = Nat.card F by omega],
        show (m : ℝ) ^ r = (m : ℝ) ^ (Nat.card F - 2) * (m : ℝ) by
          dsimp [r]; rw [← pow_succ, show Nat.card F - 2 + 1 = Nat.card F - 1 by omega]]
      field_simp [hm_pos.ne']
    have hdiv_le : |(headRootFreeSum F n k : ℝ) - S_polyQ| / MainTerm ≤ K_sh * (Y / (m : ℝ)) :=
      (div_le_div_of_nonneg_right hdiff_le hMain_pos.le).trans_eq <| by
        rw [hMain_alt]; dsimp only [K_sh]; field_simp [hC_pos.ne', hq_pos.ne', hk_pos.ne',
          hm_pos.ne']
    have hsqrt_m_ge : 2 * K_sh / (η / 3) ≤ Real.sqrt (m : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [(le_max_left _ _).trans hn_ge_Mth]))
    refine (hdiv_le.trans
      (mul_le_mul_of_nonneg_left (log_div_le_two_div_sqrt hm_pos) hK_sh_pos.le)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
    linarith [(div_le_iff₀ (by positivity : 0 < η / 3)).mp hsqrt_m_ge]
  have herr_tail : (tailRootFreeSum F n k : ℝ) / MainTerm ≤ η / 3 := by
    have htl : (tailRootFreeSum F n k : ℝ) ≤ C_tail * q ^ m * (m : ℝ) ^ (Nat.card F - 2) :=
      hC_tail n k hkhi
    have hm_r1 : (m : ℝ) ^ r = (m : ℝ) ^ (Nat.card F - 2) * (m : ℝ) := by
      dsimp [r]; rw [← pow_succ, show Nat.card F - 2 + 1 = Nat.card F - 1 by omega]
    have hden_le : largeFactorConst F * q ^ m * 1 * ((m : ℝ) ^ (Nat.card F - 2) * (m : ℝ)) ≤
        MainTerm := by
      rw [hMain_alt, hm_r1]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_le_pow₀ hk_gt1.le) (by positivity)) (by positivity)
    have htl_div : (tailRootFreeSum F n k : ℝ) / MainTerm ≤ K_tl / (m : ℝ) :=
      ((div_le_div_of_nonneg_right htl hMain_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)).trans_eq
        (by dsimp only [K_tl]; field_simp [hC_pos.ne', hq_pos.ne', hm_pos.ne'])
    refine htl_div.trans ((div_le_iff₀ hm_pos).mpr ?_)
    have hm_th2 : K_tl / (η / 3) ≤ (m : ℝ) := by linarith [(le_max_right _ _).trans hn_ge_Mth]
    linarith [(div_le_iff₀ (by positivity : 0 < η / 3)).mp hm_th2]
  have hsplit_N : (monicOmegaCount F n k : ℝ) / MainTerm - 1 =
      (S_polyQ / MainTerm - 1) + ((headRootFreeSum F n k : ℝ) - S_polyQ) / MainTerm +
        (tailRootFreeSum F n k : ℝ) / MainTerm := by
    rw [monicOmegaCount_eq_headRootFreeSum_add_tailRootFreeSum F hk1 hk2, Nat.cast_add]
    field_simp [hMain_pos.ne']; ring
  have htl_nn : 0 ≤ (tailRootFreeSum F n k : ℝ) / MainTerm :=
    div_nonneg (Nat.cast_nonneg _) hMain_pos.le
  rw [hsplit_N]; exact (((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_eq
    (by rw [abs_div, abs_of_pos hMain_pos, abs_of_nonneg htl_nn])).trans (by linarith)

/-- Concrete joint non-vacuity witness over `F = ZMod 3` with `B = 3` and `ξ n = √(log n)`. -/
theorem monicOmegaCount_asymptotic_large_zmod_three :
    2 < Nat.card (ZMod 3) ∧ (2 : ℝ) ≤ 3 ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop ∧
      (∀ᶠ n : ℕ in Filter.atTop, ∃ k : ℕ,
        Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) / 3 ∧
        0 < largeFactorConst (ZMod 3) * ((Nat.card (ZMod 3) : ℝ) ^ n *
          (k : ℝ) ^ (Nat.card (ZMod 3) - 1) * ((n : ℝ) - (k : ℝ)) ^ (Nat.card (ZMod 3) - 1) /
            (Nat.card (ZMod 3) : ℝ) ^ k) ∧
        0 < monicOmegaCount (ZMod 3) n k) ∧
      (∀ η > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
        Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) / 3 →
          |(monicOmegaCount (ZMod 3) n k : ℝ) / (largeFactorConst (ZMod 3) *
            ((Nat.card (ZMod 3) : ℝ) ^ n * (k : ℝ) ^ (Nat.card (ZMod 3) - 1) *
              ((n : ℝ) - (k : ℝ)) ^ (Nat.card (ZMod 3) - 1) /
                (Nat.card (ZMod 3) : ℝ) ^ k)) - 1| ≤ η) := by
  have hq : 2 < Nat.card (ZMod 3) := by rw [Nat.card_zmod]; decide
  have hB : (2 : ℝ) ≤ 3 := by norm_num
  have hξ : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hasymp := monicOmegaCount_asymptotic_large (ZMod 3) hq hB hξ
  refine ⟨hq, hB, hξ, ?_, hasymp⟩
  filter_upwards [eventually_ge_atTop 10000, hasymp (1 / 2) (by norm_num)] with n hn hhalf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  set k : ℕ := ⌈Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)⌉₊
  have hk_lo : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    (mul_pos (Real.sqrt_pos.mpr hlog_pos) hlog_pos).trans_le hk_lo
  have hlog_qtr : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) :=
    (pow_le_pow_left₀ hlog_pos.le hlog_qtr 2).trans_eq <| by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; norm_num
  have hk_hi : (k : ℝ) ≤ (n : ℝ) / 3 := by
    have hceil_lt : (k : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.one_le_sqrt.mpr hlog_gt1.le
    have hsq_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      nlinarith [Real.sq_sqrt hlog_pos.le]
    have h100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by norm_num) hn_pos.le).mpr (by linarith)
    nlinarith [Real.sq_sqrt hn_pos.le]
  have hnk_pos : 0 < (n : ℝ) - (k : ℝ) := by linarith
  set MainVal : ℝ := largeFactorConst (ZMod 3) * ((Nat.card (ZMod 3) : ℝ) ^ n *
    (k : ℝ) ^ (Nat.card (ZMod 3) - 1) * ((n : ℝ) - (k : ℝ)) ^ (Nat.card (ZMod 3) - 1) /
      (Nat.card (ZMod 3) : ℝ) ^ k)
  have hMain_pos : 0 < MainVal := by
    have hC3 : 0 < largeFactorConst (ZMod 3) := largeFactorConst_pos (ZMod 3)
    dsimp only [MainVal]; rw [Nat.card_zmod]; push_cast; positivity
  have hrat_pos : 0 < (monicOmegaCount (ZMod 3) n k : ℝ) / MainVal := by
    linarith [hhalf k hk_lo hk_hi, neg_abs_le ((monicOmegaCount (ZMod 3) n k : ℝ) / MainVal - 1)]
  exact ⟨k, hk_lo, hk_hi, hMain_pos,
    Nat.cast_pos (α := ℝ).mp ((div_pos_iff_of_pos_right hMain_pos).mp hrat_pos)⟩

end Papers.arxiv_2206_12743
