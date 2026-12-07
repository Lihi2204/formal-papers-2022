module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.OmegaNotation
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Power-Logarithm Integral Asymptotics (`arXiv:2209.12845`)

This module introduces the weighted prime and prime-power summatory functions studied in
Lawrence C. Washington, *"Sums of Powers of Primes II"* (`arXiv:2209.12845`), together with the
two-sided oscillation predicate $\Omega_{\pm}$, the supremum $\theta_0$ of the real parts of
nontrivial zeros of the Riemann zeta function, and the calculus asymptotic for
$\int_2^x t^{\ell} (\log t)^r \, dt$.

## Main declarations

- `Papers.arxiv_2209_12845.piPow`: weighted prime sum $\pi_k(x) = \sum_{p \le x} p^k$.
- `Papers.arxiv_2209_12845.psiPow`: weighted Chebyshev sum
  $\psi_k(x) = \sum_{n \le x} \Lambda(n) n^k$.
- `Papers.arxiv_2209_12845.primePowerCountingPow`: weighted Riemann prime-power sum
  $\Pi_k(x) = \sum_{2 \le n \le x} \frac{\Lambda(n) n^k}{\log n}$.
- `Papers.arxiv_2209_12845.IsOmegaPlusMinus`: two-sided oscillation $f(x) = \Omega_{\pm}(g(x))$
  as $x \to \infty$ (abbreviating `Asymptotics.IsOmegaPlusMinus atTop`).
- `Papers.arxiv_2209_12845.zetaZeroSupRe`: supremum $\theta_0$ of $\mathrm{Re}(\rho)$ over
  nontrivial zeros $\rho$ of $\zeta(s)$.
- `Papers.arxiv_2209_12845.isBigO_integral_rpow_mul_log_rpow_sub`: asymptotic
  $\int_2^x t^{\ell} (\log t)^r \, dt = \frac{1}{\ell + 1} x^{\ell + 1} (\log x)^r +
  O(x^{\ell + 1} (\log x)^{r - 1})$ for $\ell > -1$.

## Source correspondence

- `main.tex` (lines 34–39, 131–134, 359): `piPow`, `psiPow`,
  `primePowerCountingPow`, `IsOmegaPlusMinus`, `zetaZeroSupRe`.
- `main.tex` (lines 100–124, Lemma 1):
  `isBigO_integral_rpow_mul_log_rpow_sub`.

## Formalization notes

None in this module; see `Papers/arxiv_2209_12845/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2209_12845/Errata.lean` for the $k < 0$ vs $-1 < k < 0$ bound in Theorem 1.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2209_12845

public section

/-! ### 1. Weighted Prime and Prime-Power Counting Functions -/

/-- Weighted prime summatory function $\pi_k(x) = \sum_{p \le x} p^k$. -/
@[expose] noncomputable def piPow (k x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) ^ k

/-- Definitional unfolding of `piPow`. -/
lemma piPow_def (k x : ℝ) :
    piPow k x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) ^ k :=
  rfl

/-- For `x < 2`, no prime satisfies `p ≤ x`, so `piPow k x = 0`. -/
@[simp]
theorem piPow_of_lt_two {k x : ℝ} (hx : x < 2) : piPow k x = 0 := by
  have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr hx
  have hemp : Nat.primesLE ⌊x⌋₊ = ∅ := by
    ext p
    simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false, not_and]
    intro hle hp
    have := hp.two_le
    omega
  simp [piPow_def, hemp]

/-- `piPow k x` is always nonnegative. -/
theorem piPow_nonneg (k x : ℝ) : 0 ≤ piPow k x :=
  Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) k

/-- For fixed `k : ℝ`, `x ↦ piPow k x` is monotone increasing. -/
theorem piPow_mono_right (k : ℝ) : Monotone (piPow k) := by
  intro x y hxy
  unfold piPow
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg p) k
  exact Nat.primesLE_mono (Nat.floor_mono hxy)

/-- At `k = 0` and `x ≥ 0`, `piPow 0 x` equals `Nat.primeCounting ⌊x⌋₊`. -/
@[simp]
theorem piPow_zero_eq_primeCounting {x : ℝ} (_hx : 0 ≤ x) :
    piPow 0 x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hcard : (Nat.primesLE ⌊x⌋₊).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rfl
  simp [piPow_def, hcard]

/-- Sum over `Finset.Icc 2 ⌊x⌋₊` representation of `piPow k x`. -/
theorem piPow_eq_sum_Icc (k x : ℝ) :
    piPow k x = ∑ p ∈ Finset.Icc 2 ⌊x⌋₊, if p.Prime then (p : ℝ) ^ k else 0 := by
  rw [piPow_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.two_le, hle⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hle, hp⟩

/-- Weighted Chebyshev function $\psi_k(x) = \sum_{n \le x} \Lambda(n) n^k$. -/
@[expose] noncomputable def psiPow (k x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k

/-- Definitional unfolding of `psiPow`. -/
lemma psiPow_def (k x : ℝ) :
    psiPow k x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k :=
  rfl

/-- For `x < 2`, `psiPow k x = 0` since $\Lambda(1) = 0$. -/
@[simp]
theorem psiPow_of_lt_two {k x : ℝ} (hx : x < 2) : psiPow k x = 0 := by
  have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr hx
  rw [psiPow_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hn1 : n = 1 := by omega
  subst hn1
  simp

/-- `psiPow k x` is always nonnegative. -/
theorem psiPow_nonneg (k x : ℝ) : 0 ≤ psiPow k x :=
  Finset.sum_nonneg fun n _ ↦
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) k)

/-- For fixed `k : ℝ`, `x ↦ psiPow k x` is monotone increasing. -/
theorem psiPow_mono_right (k : ℝ) : Monotone (psiPow k) := by
  intro x y hxy
  rw [psiPow_def, psiPow_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun n _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) k)

/-- At `k = 0`, `psiPow 0 x` agrees with `Chebyshev.psi x`. -/
@[simp]
theorem psiPow_zero_eq_chebyshevPsi (x : ℝ) : psiPow 0 x = Chebyshev.psi x := by
  rw [psiPow_def, Chebyshev.psi_eq_sum_Icc]
  have h1 : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]
    omega
  rw [h1, Finset.sum_insert (by simp)]
  simp

/-- Weighted Riemann prime-power counting function
$\Pi_k(x) = \sum_{2 \le n \le x} \frac{\Lambda(n) n^k}{\log n}$. -/
@[expose] noncomputable def primePowerCountingPow (k x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k / Real.log (n : ℝ)

/-- Definitional unfolding of `primePowerCountingPow`. -/
lemma primePowerCountingPow_def (k x : ℝ) :
    primePowerCountingPow k x =
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k / Real.log (n : ℝ) :=
  rfl

/-- For `x < 2`, `primePowerCountingPow k x = 0`. -/
@[simp]
theorem primePowerCountingPow_of_lt_two {k x : ℝ} (hx : x < 2) :
    primePowerCountingPow k x = 0 := by
  have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr hx
  have hemp : Finset.Icc 2 ⌊x⌋₊ = ∅ := Finset.Icc_eq_empty (by omega)
  simp [primePowerCountingPow_def, hemp]

/-- `primePowerCountingPow k x` is always nonnegative. -/
theorem primePowerCountingPow_nonneg (k x : ℝ) : 0 ≤ primePowerCountingPow k x := by
  rw [primePowerCountingPow_def]
  refine Finset.sum_nonneg fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  exact div_nonneg
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) k))
    hlog

/-- For fixed `k : ℝ`, `x ↦ primePowerCountingPow k x` is monotone increasing. -/
theorem primePowerCountingPow_mono_right (k : ℝ) : Monotone (primePowerCountingPow k) := by
  intro x y hxy
  rw [primePowerCountingPow_def, primePowerCountingPow_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun n hn _ ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  exact div_nonneg
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) k))
    hlog

/-! ### 2. Two-Sided Oscillation $\Omega_{\pm}$ and Critical-Strip Zero Supremum $\theta_0$ -/

/-- Two-sided Hardy–Littlewood oscillation $f(x) = \Omega_{\pm}(g(x))$ as $x \to \infty$,
abbreviating the canonical carrier `Asymptotics.IsOmegaPlusMinus atTop`. -/
abbrev IsOmegaPlusMinus (f g : ℝ → ℝ) : Prop :=
  Asymptotics.IsOmegaPlusMinus atTop f g

/-- Definitional unfolding of `IsOmegaPlusMinus`. -/
lemma isOmegaPlusMinus_def (f g : ℝ → ℝ) :
    IsOmegaPlusMinus f g =
      (Asymptotics.IsOmegaPlus atTop f g ∧ Asymptotics.IsOmegaMinus atTop f g) :=
  Asymptotics.isOmegaPlusMinus_def atTop f g

/-- Unfolding characterization of `IsOmegaPlusMinus` via `Asymptotics.IsOmegaPlus` and
`Asymptotics.IsOmegaMinus`. -/
theorem isOmegaPlusMinus_iff (f g : ℝ → ℝ) :
    IsOmegaPlusMinus f g ↔
      Asymptotics.IsOmegaPlus atTop f g ∧ Asymptotics.IsOmegaMinus atTop f g :=
  Asymptotics.isOmegaPlusMinus_iff

/-- For an eventually nonnegative comparison function $g$, `IsOmegaPlusMinus f g` holds iff there
exists a single constant $c > 0$ such that $f(x) > c\,g(x)$ frequently and $f(x) < -c\,g(x)$
frequently as $x \to \infty$. -/
theorem isOmegaPlusMinus_iff_of_nonneg {f g : ℝ → ℝ} (hg : ∀ᶠ x in atTop, 0 ≤ g x) :
    IsOmegaPlusMinus f g ↔
      ∃ c > 0, (∃ᶠ x in atTop, c * g x < f x) ∧ (∃ᶠ x in atTop, f x < -c * g x) := by
  rw [isOmegaPlusMinus_iff, Asymptotics.isOmegaPlus_iff, Asymptotics.isOmegaMinus_iff]
  constructor
  · rintro ⟨⟨c₁, hc₁, hpos⟩, ⟨c₂, hc₂, hneg⟩⟩
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_, ?_⟩
    · refine (hpos.and_eventually hg).mono fun x ⟨hx, hgx⟩ ↦ ?_
      rw [Real.norm_of_nonneg hgx] at hx
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hgx) hx
    · refine (hneg.and_eventually hg).mono fun x ⟨hx, hgx⟩ ↦ ?_
      rw [Real.norm_of_nonneg hgx] at hx
      have hle : min c₁ c₂ * g x ≤ c₂ * g x :=
        mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hgx
      linarith
  · rintro ⟨c, hc, hpos, hneg⟩
    refine ⟨⟨c, hc, ?_⟩, ⟨c, hc, ?_⟩⟩
    · exact (hpos.and_eventually hg).mono fun x ⟨hx, hgx⟩ ↦ by
        rwa [Real.norm_of_nonneg hgx]
    · exact (hneg.and_eventually hg).mono fun x ⟨hx, hgx⟩ ↦ by
        rw [Real.norm_of_nonneg hgx]
        linarith

/-- Negation invariance of `IsOmegaPlusMinus`. -/
theorem IsOmegaPlusMinus.neg {f g : ℝ → ℝ} (h : IsOmegaPlusMinus f g) :
    IsOmegaPlusMinus (fun x ↦ -f x) g :=
  Asymptotics.isOmegaPlusMinus_neg_iff.mpr h

/-- Perturbation invariance: if $f_2 = \Omega_{\pm}(g)$, $g > 0$ eventually, and
$f_1 - f_2 = o(g)$ as $x \to \infty$, then $f_1 = \Omega_{\pm}(g)$. -/
theorem IsOmegaPlusMinus.congr_of_isLittleO {f₁ f₂ g : ℝ → ℝ}
    (h : IsOmegaPlusMinus f₂ g) (hg : ∀ᶠ x in atTop, 0 < g x)
    (ho : (fun x ↦ f₁ x - f₂ x) =o[atTop] g) :
    IsOmegaPlusMinus f₁ g := by
  have hnn : ∀ᶠ x in atTop, 0 ≤ g x := hg.mono fun _ hgx ↦ hgx.le
  rcases (isOmegaPlusMinus_iff_of_nonneg hnn).mp h with ⟨c, hc, hpos, hneg⟩
  have hev : ∀ᶠ x in atTop, |f₁ x - f₂ x| ≤ c / 2 * g x := by
    filter_upwards [hg, ho.bound (half_pos hc)] with x hgx hbx
    simpa [Real.norm_eq_abs, abs_of_pos hgx] using hbx
  rw [isOmegaPlusMinus_iff_of_nonneg hnn]
  refine ⟨c / 2, half_pos hc, ?_, ?_⟩
  · exact (hpos.and_eventually hev).mono fun x ⟨hx_gt, hx_bd⟩ ↦ by
      linarith [(abs_le.mp hx_bd).1]
  · exact (hneg.and_eventually hev).mono fun x ⟨hx_lt, hx_bd⟩ ↦ by
      linarith [(abs_le.mp hx_bd).2]

/-- Supremum $\theta_0 = \sup\{\mathrm{Re}(\rho) : 0 < \mathrm{Re}(\rho) < 1,\ \zeta(\rho) = 0\}$
of real parts of nontrivial zeros of the Riemann zeta function. -/
@[expose] noncomputable def zetaZeroSupRe : ℝ :=
  sSup {x : ℝ | ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ x = ρ.re}

/-- Definitional unfolding of `zetaZeroSupRe`. -/
lemma zetaZeroSupRe_def :
    zetaZeroSupRe =
      sSup {x : ℝ | ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ x = ρ.re} :=
  rfl

private lemma nonempty_zetaZeroReSet :
    {x : ℝ | ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ x = ρ.re}.Nonempty := by
  refine ⟨1 / 2, riemannZetaCriticalLineZero 0, ?_⟩
  have hre : (riemannZetaCriticalLineZero 0).re = 1 / 2 := riemannZetaCriticalLineZero_re 0
  exact ⟨by linarith, by linarith, riemannZeta_criticalLineZero_eq_zero 0, hre.symm⟩

private lemma bddAbove_zetaZeroReSet :
    BddAbove {x : ℝ | ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ x = ρ.re} := by
  refine ⟨1, ?_⟩
  rintro x ⟨ρ, _, hlt, _, rfl⟩
  exact hlt.le

/-- Unconditionally, $1 / 2 \le \theta_0$. -/
theorem half_le_zetaZeroSupRe : 1 / 2 ≤ zetaZeroSupRe := by
  refine le_csSup bddAbove_zetaZeroReSet ?_
  refine ⟨riemannZetaCriticalLineZero 0, ?_⟩
  have hre : (riemannZetaCriticalLineZero 0).re = 1 / 2 := riemannZetaCriticalLineZero_re 0
  exact ⟨by linarith, by linarith, riemannZeta_criticalLineZero_eq_zero 0, hre.symm⟩

/-- Unconditionally, $\theta_0 \le 1$. -/
theorem zetaZeroSupRe_le_one : zetaZeroSupRe ≤ 1 :=
  csSup_le nonempty_zetaZeroReSet fun _ ⟨_, _, hlt, _, hEq⟩ ↦ hEq ▸ hlt.le

/-- Every nontrivial zero $\rho$ of $\zeta(s)$ satisfies $\mathrm{Re}(\rho) \le \theta_0$, i.e.,
`QuasiRiemannHypothesis zetaZeroSupRe` holds. -/
theorem quasiRiemannHypothesis_zetaZeroSupRe : QuasiRiemannHypothesis zetaZeroSupRe := by
  intro ρ hre0 hre1 hζ
  exact le_csSup bddAbove_zetaZeroReSet ⟨ρ, hre0, hre1, hζ, rfl⟩

/-- $\theta_0 = 1 / 2$ if and only if the Riemann Hypothesis holds. -/
theorem zetaZeroSupRe_eq_half_iff : zetaZeroSupRe = 1 / 2 ↔ RiemannHypothesis := by
  rw [← quasiRiemannHypothesis_half_iff]
  refine ⟨fun h ↦ h ▸ quasiRiemannHypothesis_zetaZeroSupRe, fun h ↦ ?_⟩
  exact le_antisymm
    (csSup_le nonempty_zetaZeroReSet fun _ ⟨ρ, hre0, hre1, hζ, hEq⟩ ↦
      hEq ▸ h.re_le hre0 hre1 hζ)
    half_le_zetaZeroSupRe

/-- The Riemann Hypothesis fails if and only if $1 / 2 < \theta_0$. -/
theorem not_riemannHypothesis_iff_half_lt_zetaZeroSupRe :
    ¬ RiemannHypothesis ↔ 1 / 2 < zetaZeroSupRe := by
  rw [← zetaZeroSupRe_eq_half_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne half_le_zetaZeroSupRe (Ne.symm hne),
    fun hlt heq ↦ ne_of_gt hlt heq⟩

/-- For any $\beta < \theta_0$, there exists a nontrivial zero $\rho$ of $\zeta(s)$ with
$\beta < \mathrm{Re}(\rho)$. -/
theorem exists_zero_lt_re_of_lt_zetaZeroSupRe {β : ℝ} (hβ : β < zetaZeroSupRe) :
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ β < ρ.re := by
  obtain ⟨x, ⟨ρ, hre0, hre1, hζ, rfl⟩, hx⟩ := exists_lt_of_lt_csSup nonempty_zetaZeroReSet hβ
  exact ⟨ρ, hre0, hre1, hζ, hx⟩

/-! ### 3. Power-Logarithm Integral Asymptotic (Lemma 1, `main.tex:100–124`) -/

/-- Continuity and interval integrability of $t \mapsto t^{\ell} (\log t)^r$ on $[a, b]$
for $1 < a \le b$. -/
theorem intervalIntegrable_rpow_mul_log_rpow (ℓ r : ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ ℓ * Real.log t ^ r) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  exact ((Real.continuousAt_rpow_const t ℓ (Or.inl ht_pos.ne')).continuousWithinAt).mul
    (((Real.continuousAt_rpow_const (Real.log t) r (Or.inl hlog_pos.ne')).comp
      (Real.continuousAt_log ht_pos.ne')).continuousWithinAt)

/-- Exact integration-by-parts identity for $\int_2^x t^{\ell} (\log t)^r \, dt$ when
$\ell \ne -1$ and $2 \le x$. -/
theorem integral_rpow_mul_log_rpow_eq {ℓ : ℝ} (hℓ : ℓ ≠ -1) (r : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, t ^ ℓ * Real.log t ^ r) =
      (x ^ (ℓ + 1) * Real.log x ^ r - (2 : ℝ) ^ (ℓ + 1) * Real.log 2 ^ r) / (ℓ + 1) -
        (r / (ℓ + 1)) * ∫ t in (2 : ℝ)..x, t ^ ℓ * Real.log t ^ (r - 1) := by
  have hℓ1 : ℓ + 1 ≠ 0 := by intro h; exact hℓ (by linarith)
  let F : ℝ → ℝ := fun t ↦ t ^ (ℓ + 1) * Real.log t ^ r / (ℓ + 1)
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt F (t ^ ℓ * Real.log t ^ r + (r / (ℓ + 1)) * (t ^ ℓ * Real.log t ^ (r - 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ (ℓ + 1)) ((ℓ + 1) * t ^ ((ℓ + 1) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log u ^ r)
        (r * Real.log t ^ (r - 1) * t⁻¹) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')).comp t (Real.hasDerivAt_log ht_pos.ne')
    have hprod := (hd1.mul hd2).div_const (ℓ + 1)
    convert hprod using 1
    have hsub1 : (ℓ + 1) - 1 = ℓ := by ring
    have hpow_split : t ^ (ℓ + 1) = t ^ ℓ * t := by
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    rw [hsub1, hpow_split]
    field_simp [hℓ1, ht_pos.ne']
  have hint_sum : IntervalIntegrable
      (fun t : ℝ ↦ t ^ ℓ * Real.log t ^ r + (r / (ℓ + 1)) * (t ^ ℓ * Real.log t ^ (r - 1)))
      volume 2 x :=
    (intervalIntegrable_rpow_mul_log_rpow ℓ r (by norm_num) hx).add
      ((intervalIntegrable_rpow_mul_log_rpow ℓ (r - 1) (by norm_num) hx).const_mul _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sum
  rw [intervalIntegral.integral_add
      (intervalIntegrable_rpow_mul_log_rpow ℓ r (by norm_num) hx)
      ((intervalIntegrable_rpow_mul_log_rpow ℓ (r - 1) (by norm_num) hx).const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  dsimp only [F] at hftc
  linarith [show (x ^ (ℓ + 1) * Real.log x ^ r - (2 : ℝ) ^ (ℓ + 1) * Real.log 2 ^ r) / (ℓ + 1) =
    x ^ (ℓ + 1) * Real.log x ^ r / (ℓ + 1) -
      (2 : ℝ) ^ (ℓ + 1) * Real.log 2 ^ r / (ℓ + 1) by ring]

private lemma isBigO_integral_rpow_mul_log_rpow {ℓ : ℝ} (hℓ1 : -1 < ℓ) (s : ℝ) :
    (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ ℓ * Real.log t ^ s) =O[atTop]
      fun x : ℝ ↦ x ^ (ℓ + 1) * Real.log x ^ s := by
  let g : ℝ → ℝ := fun t ↦ t ^ ℓ * Real.log t ^ s
  have hℓ1_pos : 0 < ℓ + 1 := by linarith
  let ε : ℝ := (ℓ + 1) / 2
  have hε_pos : 0 < ε := by positivity
  have hlog_o : (fun t : ℝ ↦ Real.log t ^ s) =o[atTop] fun t : ℝ ↦ t ^ ε :=
    isLittleO_log_rpow_rpow_atTop s hε_pos
  obtain ⟨C₁, hC₁_pos, hC₁⟩ : ∃ C₁ > 0, ∀ t : ℝ, 2 ≤ t → Real.log t ^ s ≤ C₁ * t ^ ε := by
    obtain ⟨B, hB⟩ := hlog_o.isBigO.bound
    rw [eventually_atTop] at hB
    obtain ⟨T₁, hT₁⟩ := hB
    let T₂ : ℝ := max 2 T₁
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.log t ^ s * t ^ (-ε)) (Set.Icc 2 T₂) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact (((Real.continuousAt_rpow_const (Real.log t) s (Or.inl hlog_pos.ne')).comp
        (Real.continuousAt_log ht_pos.ne')).continuousWithinAt).mul
        ((Real.continuousAt_rpow_const t (-ε) (Or.inl ht_pos.ne')).continuousWithinAt)
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max 1 (max M₁ B), by positivity, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    by_cases htT : t ≤ T₂
    · have hmem := hM₁ ⟨t, ⟨ht, htT⟩, rfl⟩
      have hle_max : Real.log t ^ s * t ^ (-ε) ≤ max 1 (max M₁ B) :=
        hmem.trans ((le_max_left M₁ B).trans (le_max_right 1 _))
      calc Real.log t ^ s = (Real.log t ^ s * t ^ (-ε)) * t ^ ε := by
            rw [mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ max 1 (max M₁ B) * t ^ ε :=
            mul_le_mul_of_nonneg_right hle_max (Real.rpow_nonneg ht_pos.le _)
    · push Not at htT
      have hT₁_le : T₁ ≤ t := (le_max_right 2 T₁).trans htT.le
      have hb := hT₁ t hT₁_le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right
        ((le_max_right M₁ B).trans (le_max_right 1 _)) (Real.rpow_nonneg ht_pos.le _))
  let C₂ : ℝ := max 1 ((1 / 2 : ℝ) ^ s)
  have hC₂_pos : 0 < C₂ := by positivity
  have hmid_bd : ∀ {x t : ℝ}, 4 ≤ x → x ^ (1 / 2 : ℝ) ≤ t → t ≤ x →
      Real.log t ^ s ≤ C₂ * Real.log x ^ s := by
    intro x t hx hxt htx
    have hx_pos : 0 < x := by linarith
    have ht_pos : 0 < t := by
      have : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by
      have : 2 ≤ x ^ (1 / 2 : ℝ) := by
        have h4 : (2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact h4.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
      linarith)
    have hlog_le_hi : Real.log t ≤ Real.log x := Real.log_le_log ht_pos htx
    have hlog_le_lo : (1 / 2 : ℝ) * Real.log x ≤ Real.log t := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hxt
      rwa [Real.log_rpow hx_pos] at h1
    by_cases hs : 0 ≤ s
    · calc Real.log t ^ s ≤ Real.log x ^ s := Real.rpow_le_rpow hlogt_pos.le hlog_le_hi hs
        _ = 1 * Real.log x ^ s := (one_mul _).symm
        _ ≤ C₂ * Real.log x ^ s :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlogx_pos.le _)
    · push Not at hs
      calc Real.log t ^ s ≤ ((1 / 2 : ℝ) * Real.log x) ^ s :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlog_le_lo hs.le
        _ = (1 / 2 : ℝ) ^ s * Real.log x ^ s :=
            Real.mul_rpow (by norm_num) hlogx_pos.le
        _ ≤ C₂ * Real.log x ^ s :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlogx_pos.le _)
  have hsmall_o : (fun x : ℝ ↦ x ^ ((3 / 4 : ℝ) * (ℓ + 1))) =o[atTop]
      fun x : ℝ ↦ x ^ (ℓ + 1) * Real.log x ^ s := by
    have hlog_o' : (fun x : ℝ ↦ Real.log x ^ (-s)) =o[atTop]
        fun x : ℝ ↦ x ^ ((1 / 4 : ℝ) * (ℓ + 1)) :=
      isLittleO_log_rpow_rpow_atTop (-s) (by linarith)
    rw [isLittleO_iff] at hlog_o' ⊢
    intro c hc
    filter_upwards [hlog_o' hc, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hlog_pos.le] at hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hsplit_pow : x ^ (ℓ + 1) = x ^ ((3 / 4 : ℝ) * (ℓ + 1)) * x ^ ((1 / 4 : ℝ) * (ℓ + 1)) := by
      rw [← Real.rpow_add hx_pos]
      congr 1; ring
    rw [hsplit_pow]
    calc x ^ ((3 / 4 : ℝ) * (ℓ + 1))
        = x ^ ((3 / 4 : ℝ) * (ℓ + 1)) * ((Real.log x ^ s)⁻¹ * Real.log x ^ s) := by
          rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hlog_pos s).ne', mul_one]
      _ ≤ x ^ ((3 / 4 : ℝ) * (ℓ + 1)) * ((c * x ^ ((1 / 4 : ℝ) * (ℓ + 1))) * Real.log x ^ s) := by
          gcongr
      _ = c * (x ^ ((3 / 4 : ℝ) * (ℓ + 1)) * x ^ ((1 / 4 : ℝ) * (ℓ + 1)) * Real.log x ^ s) := by
          ring
  rw [isBigO_iff]
  obtain ⟨M₂, hM₂⟩ := (hsmall_o.isBigO.const_mul_left (C₁ / (ℓ + 1 + ε))).bound
  refine ⟨M₂ + C₂ / (ℓ + 1), ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), hM₂] with x hx hMx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_ge2 : 2 ≤ x ^ (1 / 2 : ℝ) := by
    have h4 : (2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h4.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
  have hsqrt_le : x ^ (1 / 2 : ℝ) ≤ x :=
    Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hsplit : (∫ t in (2 : ℝ)..x, g t) =
      (∫ t in (2 : ℝ)..(x ^ (1 / 2 : ℝ)), g t) + ∫ t in (x ^ (1 / 2 : ℝ))..x, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rpow_mul_log_rpow ℓ s (by norm_num) hsqrt_ge2)
      (intervalIntegrable_rpow_mul_log_rpow ℓ s (by linarith) hsqrt_le)).symm
  have hpart1 : ∫ t in (2 : ℝ)..(x ^ (1 / 2 : ℝ)), g t ≤
      (C₁ / (ℓ + 1 + ε)) * x ^ ((3 / 4 : ℝ) * (ℓ + 1)) := by
    have hint_rhs :
        IntervalIntegrable (fun t : ℝ ↦ C₁ * t ^ (ℓ + ε)) volume 2 (x ^ (1 / 2 : ℝ)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hsqrt_ge2]
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      exact continuousWithinAt_const.mul
        ((Real.continuousAt_rpow_const t (ℓ + ε) (Or.inl ht_pos.ne')).continuousWithinAt)
    have hmono1 := intervalIntegral.integral_mono_on hsqrt_ge2
      (intervalIntegrable_rpow_mul_log_rpow ℓ s (by norm_num) hsqrt_ge2) hint_rhs fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        calc t ^ ℓ * Real.log t ^ s ≤ t ^ ℓ * (C₁ * t ^ ε) :=
              mul_le_mul_of_nonneg_left (hC₁ t ht.1) (Real.rpow_nonneg ht_pos.le _)
          _ = C₁ * t ^ (ℓ + ε) := by
              rw [Real.rpow_add ht_pos]; ring
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < ℓ + ε))] at hmono1
    have hpow_simp : (x ^ (1 / 2 : ℝ)) ^ (ℓ + ε + 1) = x ^ ((3 / 4 : ℝ) * (ℓ + 1)) := by
      rw [← Real.rpow_mul hx_pos.le]
      congr 1; dsimp only [ε]; ring
    have hden : ℓ + ε + 1 = ℓ + 1 + ε := by ring
    rw [hpow_simp, hden] at hmono1
    have hnonneg2 : 0 ≤ (2 : ℝ) ^ (ℓ + 1 + ε) := by positivity
    calc ∫ t in (2 : ℝ)..(x ^ (1 / 2 : ℝ)), g t
        ≤ C₁ * ((x ^ ((3 / 4 : ℝ) * (ℓ + 1)) - (2 : ℝ) ^ (ℓ + 1 + ε)) / (ℓ + 1 + ε)) := hmono1
      _ ≤ C₁ * (x ^ ((3 / 4 : ℝ) * (ℓ + 1)) / (ℓ + 1 + ε)) := by
          gcongr; linarith
      _ = (C₁ / (ℓ + 1 + ε)) * x ^ ((3 / 4 : ℝ) * (ℓ + 1)) := by ring
  have hpart2 : ∫ t in (x ^ (1 / 2 : ℝ))..x, g t ≤
      (C₂ / (ℓ + 1)) * (x ^ (ℓ + 1) * Real.log x ^ s) := by
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (C₂ * Real.log x ^ s) * t ^ ℓ)
        volume (x ^ (1 / 2 : ℝ)) x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hsqrt_le]
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1, hsqrt_ge2]
      exact continuousWithinAt_const.mul
        ((Real.continuousAt_rpow_const t ℓ (Or.inl ht_pos.ne')).continuousWithinAt)
    have hmono2 := intervalIntegral.integral_mono_on hsqrt_le
      (intervalIntegrable_rpow_mul_log_rpow ℓ s (by linarith) hsqrt_le) hint_rhs fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1, hsqrt_ge2]
        calc t ^ ℓ * Real.log t ^ s ≤ t ^ ℓ * (C₂ * Real.log x ^ s) :=
              mul_le_mul_of_nonneg_left (hmid_bd hx ht.1 ht.2) (Real.rpow_nonneg ht_pos.le _)
          _ = (C₂ * Real.log x ^ s) * t ^ ℓ := by ring
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hℓ1)] at hmono2
    have hnonneg_lo : 0 ≤ (x ^ (1 / 2 : ℝ)) ^ (ℓ + 1) := by positivity
    calc ∫ t in (x ^ (1 / 2 : ℝ))..x, g t
        ≤ (C₂ * Real.log x ^ s) * ((x ^ (ℓ + 1) - (x ^ (1 / 2 : ℝ)) ^ (ℓ + 1)) / (ℓ + 1)) :=
          hmono2
      _ ≤ (C₂ * Real.log x ^ s) * (x ^ (ℓ + 1) / (ℓ + 1)) := by
          gcongr; linarith
      _ = (C₂ / (ℓ + 1)) * (x ^ (ℓ + 1) * Real.log x ^ s) := by ring
  have hnonneg_all : 0 ≤ ∫ t in (2 : ℝ)..x, g t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
  have hM₂_bd : (C₁ / (ℓ + 1 + ε)) * x ^ ((3 / 4 : ℝ) * (ℓ + 1)) ≤
      M₂ * (x ^ (ℓ + 1) * Real.log x ^ s) := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hMx
    exact hMx
  rw [Real.norm_of_nonneg hnonneg_all, Real.norm_of_nonneg (by positivity), hsplit]
  linarith

/-- **Power-logarithm integral asymptotic** (Lemma 1, `main.tex:100–124`):
for any $r \in \mathbb{R}$ and $\ell > -1$,
$$\int_2^x t^{\ell} (\log t)^r \, dt = \frac{1}{\ell + 1} x^{\ell + 1} (\log x)^r +
O\left(x^{\ell + 1} (\log x)^{r - 1}\right)$$
as $x \to \infty$. -/
theorem isBigO_integral_rpow_mul_log_rpow_sub (r : ℝ) {ℓ : ℝ} (hℓ : -1 < ℓ) :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, t ^ ℓ * Real.log t ^ r) -
      x ^ (ℓ + 1) * Real.log x ^ r / (ℓ + 1)) =O[atTop]
      fun x : ℝ ↦ x ^ (ℓ + 1) * Real.log x ^ (r - 1) := by
  have hℓ_ne : ℓ ≠ -1 := by linarith
  have hℓ1_pos : 0 < ℓ + 1 := by linarith
  have hint_bigO : (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ ℓ * Real.log t ^ (r - 1)) =O[atTop]
      fun x : ℝ ↦ x ^ (ℓ + 1) * Real.log x ^ (r - 1) :=
    isBigO_integral_rpow_mul_log_rpow hℓ (r - 1)
  let C_const : ℝ := (2 : ℝ) ^ (ℓ + 1) * Real.log 2 ^ r / (ℓ + 1)
  have hconst_nn : 0 ≤ C_const := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    dsimp only [C_const]; positivity
  have hconst_o : (fun _ : ℝ ↦ C_const) =o[atTop]
      fun x : ℝ ↦ x ^ (ℓ + 1) * Real.log x ^ (r - 1) := by
    have hlog_o : (fun x : ℝ ↦ Real.log x ^ (-(r - 1))) =o[atTop] fun x : ℝ ↦ x ^ (ℓ + 1) :=
      isLittleO_log_rpow_rpow_atTop (-(r - 1)) hℓ1_pos
    rw [isLittleO_iff] at hlog_o ⊢
    intro c hc
    have hc' : 0 < c / (C_const + 1) := by positivity
    filter_upwards [hlog_o hc', eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hlog_pos.le] at hx
    rw [Real.norm_of_nonneg hconst_nn, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) ≤ (c / (C_const + 1)) * (x ^ (ℓ + 1) * Real.log x ^ (r - 1)) := by
      calc (1 : ℝ) = (Real.log x ^ (r - 1))⁻¹ * Real.log x ^ (r - 1) :=
            (inv_mul_cancel₀ (Real.rpow_pos_of_pos hlog_pos (r - 1)).ne').symm
        _ ≤ ((c / (C_const + 1)) * x ^ (ℓ + 1)) * Real.log x ^ (r - 1) := by gcongr
        _ = (c / (C_const + 1)) * (x ^ (ℓ + 1) * Real.log x ^ (r - 1)) := by ring
    calc C_const ≤ (C_const + 1) * 1 := by linarith
      _ ≤ (C_const + 1) * ((c / (C_const + 1)) * (x ^ (ℓ + 1) * Real.log x ^ (r - 1))) := by gcongr
      _ = c * (x ^ (ℓ + 1) * Real.log x ^ (r - 1)) := by
          field_simp [(by linarith : C_const + 1 ≠ 0)]
  have hmain := (hconst_o.isBigO.neg_left).add (hint_bigO.const_mul_left (-(r / (ℓ + 1))))
  refine hmain.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [integral_rpow_mul_log_rpow_eq hℓ_ne r hx]
  dsimp only [C_const]
  ring

end

end Papers.arxiv_2209_12845
