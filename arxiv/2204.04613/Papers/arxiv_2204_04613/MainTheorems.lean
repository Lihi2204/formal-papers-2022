module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On an exponential sum related
   to the M\"{o}bius function", arXiv:2204.04613 (v2), https://arxiv.org/abs/2204.04613.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import Papers.arxiv_2204_04613.Basic

import PaperLib.NumberTheory.LFunctions.InghamZeroDensity
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Papers.arxiv_2204_04613.BakerHarman
import Papers.arxiv_2204_04613.MaierSankaranarayanan

/-!
# Main Theorems for the Möbius Exponential Sum (`arXiv:2204.04613v2`)

This module assembles the Section 2 proof and establishes all main results of Wei Zhang's paper
*On an exponential sum related to the Möbius function* (`arXiv:2204.04613v2`,
`main.tex`) completely under standard Lean axioms (zero `sorry`,
zero megatheorems):

- **Dirichlet approximation** (`exists_dirichlet_approx_rpow`, `main.tex` lines 181–185): for every
  real $\alpha$, $x \ge 1$, and $a \ge 0$, there exists a reduced rational $r / q$ with
  $1 \le q \le x^a$ and $|\alpha - r / q| < 1 / (q x^a)$.
- **Ingham zero-density equation `(1.1)`** (`exists_zeroDensitySum_ingham_eq_1_1`, `main.tex`
  lines 85–95): under `GeneralizedQuasiRiemannHypothesis a` with $a \le 1$, Ingham's bound holds
  on $[1/2, a]$ for both `zeroDensitySum` and `zeroDensitySumFrom · · 10 ·`, while zeros vanish
  for $\sigma > a$.
- **Section 2 minor-denominator and Ingham bounds** (`exists_norm_moebiusExpSum_le_of_small_den`,
  `exists_norm_moebiusExpSum_le_of_ingham_zeroDensity`,
  `exists_norm_moebiusExpSum_le_of_ingham_large_den`, `main.tex` lines 186–211): combining
  Lemma 2.2 (`BakerHarman`), Lemma 2.1 (`MaierSankaranarayanan`), and Ingham's zero-density
  estimate (`InghamZeroDensity`) across the dichotomy $q \le x^{1 - a}$ versus
  $x^{1 - a} \le q \le x^a$.
- **Theorem 1.1** (`theorem_1_1`, `theorem_1_1_improvement_range`, `main.tex` lines 97–107):
  assuming `GeneralizedQuasiRiemannHypothesis a` with the sharp upper threshold
  $a \le a_* = (7 - \sqrt{33}) / 2$ (`zhangMaxThreshold`, covering the entire improvement range
  $1/2 < a < 4/7$),
  $$\max_{\alpha \in [0, 1]} |S(x, \alpha)| \le C\,x^{\frac{8a - 7a^2}{4 - 2a} + \varepsilon}.$$
- **Remark 1** (`remark_1`, `main.tex` lines 108–123): $g(1/2) = 3/4$, and for
  $1/2 \le a \le 4/7$ both $g(a) \le 1/4 + a$ and $g(a) \le 4/5$.
- **Theorem 1.2** (`theorem_1_2_of_zeroDensitySum_le`, `theorem_1_2`, `main.tex` lines 126–145):
  assuming `GeneralizedQuasiRiemannHypothesis a` and `DirichletCharacter.DensityHypothesis` (or
  the $[1/2, a]$ density bound),
  $$\max_{\alpha \in [0, 1]} |S(x, \alpha)| \le C\,x^{\frac{1 + a}{2} + \varepsilon}.$$
- **Joint hypothesis consistency** (`theorem_1_1_hypotheses_of_grh`,
  `theorem_1_2_hypotheses_of_grh`): showing that `GeneralizedRiemannHypothesis` simultaneously
  inhabits all standing hypotheses of Theorems 1.1 and 1.2 across the full admissible parameter
  ranges.

## Main declarations

- `Papers.«arxiv-2204.04613».exists_dirichlet_approx_rpow`
- `Papers.«arxiv-2204.04613».exists_zeroDensitySum_ingham_eq_1_1`
- `Papers.«arxiv-2204.04613».exists_norm_moebiusExpSum_le_of_small_den`
- `Papers.«arxiv-2204.04613».exists_norm_moebiusExpSum_le_of_ingham_zeroDensity`
- `Papers.«arxiv-2204.04613».exists_norm_moebiusExpSum_le_of_ingham_large_den`
- `Papers.«arxiv-2204.04613».theorem_1_1`
- `Papers.«arxiv-2204.04613».theorem_1_1_improvement_range`
- `Papers.«arxiv-2204.04613».remark_1`
- `Papers.«arxiv-2204.04613».theorem_1_2_of_zeroDensitySum_le`
- `Papers.«arxiv-2204.04613».theorem_1_2`
- `Papers.«arxiv-2204.04613».theorem_1_1_hypotheses_of_grh`
- `Papers.«arxiv-2204.04613».theorem_1_2_hypotheses_of_grh`

## Source correspondence

- `main.tex` (`arXiv:2204.04613v2`):
  - Section 1, Eq. `(1.1)`: `exists_zeroDensitySum_ingham_eq_1_1`.
  - Section 1, Theorem 1.1: `theorem_1_1`, `theorem_1_1_improvement_range`.
  - Section 1, Remark 1: `remark_1`.
  - Section 1, Theorem 1.2: `theorem_1_2_of_zeroDensitySum_le`, `theorem_1_2`.
  - Section 2, Proof of the main results:
    `exists_dirichlet_approx_rpow`, `exists_norm_moebiusExpSum_le_of_small_den`,
    `exists_norm_moebiusExpSum_le_of_ingham_zeroDensity`,
    `exists_norm_moebiusExpSum_le_of_ingham_large_den`.
  See `README.md#formalization-notes` and `Papers/arxiv-2204.04613/Errata.lean` for notes on the
  sharp Section 2 upper threshold `a ≤ zhangMaxThreshold = (7 - √33) / 2` (vs. Section 2's stated
  range `a ∈ [1/2, 3/4]`) and the low-height zero cutoff `10 ≤ |γ| ≤ T`.
-/

public section

open Real Set Finset

namespace Papers.arxiv_2204_04613

/-! ### Section 1: Dirichlet's approximation theorem and Eq. `(1.1)` -/

/-- **Dirichlet's approximation theorem at scale $x^a$** (`main.tex` lines 181–185): for every real
$\alpha$, $x \ge 1$, and $a \ge 0$, there exists a reduced rational $r / q$ with $1 \le q \le x^a$,
$\gcd(|r|, q) = 1$, and $|\alpha - r / q| < 1 / (q x^a)$. -/
theorem exists_dirichlet_approx_rpow (α : ℝ) {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) :
    ∃ (r : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ x ^ a ∧ Nat.Coprime r.natAbs q ∧
      |α - (r : ℝ) / q| < 1 / ((q : ℝ) * x ^ a) := by
  have hxa : 1 ≤ x ^ a := Real.one_le_rpow hx ha
  set N : ℕ := ⌊x ^ a⌋₊
  have hN_pos : 0 < N := Nat.floor_pos.mpr hxa
  have hN_le : (N : ℝ) ≤ x ^ a := Nat.floor_le (by positivity)
  have hxa_lt : x ^ a < (N : ℝ) + 1 := Nat.lt_floor_add_one (x ^ a)
  obtain ⟨j, k, hk_pos, hk_le, habs⟩ := Real.exists_int_int_abs_mul_sub_le α hN_pos
  set k_nat : ℕ := k.toNat
  have hk_eq : (k_nat : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
  have hk_nat_pos : 0 < k_nat := by omega
  have hk_nat_le : k_nat ≤ N := by omega
  set g : ℕ := Nat.gcd j.natAbs k_nat
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hk_nat_pos
  have hg_dvd_j : (g : ℤ) ∣ j := Int.natCast_dvd.mpr (Nat.gcd_dvd_left j.natAbs k_nat)
  have hg_dvd_k : g ∣ k_nat := Nat.gcd_dvd_right j.natAbs k_nat
  set q : ℕ := k_nat / g
  set r : ℤ := j / (g : ℤ)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hk_nat_pos hg_dvd_k) hg_pos
  have hq_le_k : q ≤ k_nat := Nat.div_le_self k_nat g
  have hq_le : (q : ℝ) ≤ x ^ a :=
    (Nat.cast_le.mpr (hq_le_k.trans hk_nat_le)).trans hN_le
  have hcop : Nat.Coprime r.natAbs q := by
    have hr_abs : r.natAbs = j.natAbs / g := by
      dsimp only [r]
      rw [Int.natAbs_ediv_of_dvd hg_dvd_j, Int.natAbs_natCast]
    rw [hr_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hrat_eq : (r : ℝ) / (q : ℝ) = (j : ℝ) / (k_nat : ℝ) := by
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_nat_pos.ne'
    have hmul_k : (q : ℝ) * (g : ℝ) = (k_nat : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hg_dvd_k
    have hmul_j : (r : ℝ) * (g : ℝ) = (j : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel hg_dvd_j
    rw [div_eq_div_iff hq_ne hk_ne]
    calc (r : ℝ) * (k_nat : ℝ) = (r : ℝ) * ((q : ℝ) * (g : ℝ)) := by rw [hmul_k]
      _ = ((r : ℝ) * (g : ℝ)) * (q : ℝ) := by ring
      _ = (j : ℝ) * (q : ℝ) := by rw [hmul_j]
  have hk_r_pos : (0 : ℝ) < (k_nat : ℝ) := Nat.cast_pos.mpr hk_nat_pos
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_r_le_k : (q : ℝ) ≤ (k_nat : ℝ) := Nat.cast_le.mpr hq_le_k
  have hdist : |α - (r : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * x ^ a) := by
    rw [hrat_eq]
    have hrewrite : α - (j : ℝ) / (k_nat : ℝ) = ((k : ℝ) * α - (j : ℝ)) / (k_nat : ℝ) := by
      have hk_r : (k : ℝ) = (k_nat : ℝ) := by exact_mod_cast hk_eq.symm
      rw [hk_r]
      field_simp [hk_r_pos.ne']
    rw [hrewrite, abs_div, abs_of_pos hk_r_pos]
    have hstep1 : |(k : ℝ) * α - (j : ℝ)| / (k_nat : ℝ) ≤
        (1 / ((N : ℝ) + 1)) / (k_nat : ℝ) :=
      div_le_div_of_nonneg_right habs hk_r_pos.le
    have hstep2 : (1 / ((N : ℝ) + 1)) / (k_nat : ℝ) = 1 / ((k_nat : ℝ) * ((N : ℝ) + 1)) := by
      rw [div_div, mul_comm]
    have hdenom_lt : (q : ℝ) * x ^ a < (k_nat : ℝ) * ((N : ℝ) + 1) := by
      calc (q : ℝ) * x ^ a ≤ (k_nat : ℝ) * x ^ a :=
            mul_le_mul_of_nonneg_right hq_r_le_k (by positivity)
        _ < (k_nat : ℝ) * ((N : ℝ) + 1) := mul_lt_mul_of_pos_left hxa_lt hk_r_pos
    exact (hstep1.trans_eq hstep2).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) hdenom_lt)
  exact ⟨r, q, hq_pos, hq_le, hcop, hdist⟩

/-- **Equation `(1.1)` (`\label{In}`)** (`main.tex` lines 85–95): assuming
`GeneralizedQuasiRiemannHypothesis a` with `a ≤ 1`, for every `ε > 0` there exists `C > 0` such
that both `DirichletCharacter.zeroDensitySum` and the band-restricted count
`DirichletCharacter.zeroDensitySumFrom · · 10 ·` satisfy Ingham's bound on `[1 / 2, a]` and vanish
for `σ > a`. -/
theorem exists_zeroDensitySum_ingham_eq_1_1 {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) (ha : a ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ a → 1 ≤ T →
        DirichletCharacter.zeroDensitySum l σ T ≤
          C * ((l : ℝ) * T) ^ ((3 - 3 * σ) / (2 - σ) + ε) ∧
        DirichletCharacter.zeroDensitySumFrom l σ 10 T ≤
          C * ((l : ℝ) * T) ^ ((3 - 3 * σ) / (2 - σ) + ε)) ∧
      (∀ (l : ℕ) [NeZero l] (σ T : ℝ), a < σ →
        DirichletCharacter.zeroDensitySum l σ T = 0 ∧
        DirichletCharacter.zeroDensitySumFrom l σ 10 T = 0) := by
  obtain ⟨C, hC, hbd, hvan⟩ :=
    DirichletCharacter.exists_zeroDensitySum_ingham_of_gqrh hGQRH ha hε
  refine ⟨C, hC, ?_, ?_⟩
  · intro l _ σ T hσ1 hσa hT
    have h1 := hbd l σ T hσ1 hσa hT
    exact ⟨h1, (DirichletCharacter.zeroDensitySumFrom_le_zeroDensitySum l σ 10 T).trans h1⟩
  · intro l _ σ T hσa
    have h0 := hvan l σ T hσa
    refine ⟨h0, le_antisymm ?_ (DirichletCharacter.zeroDensitySumFrom_nonneg l σ 10 T)⟩
    calc DirichletCharacter.zeroDensitySumFrom l σ 10 T
        ≤ DirichletCharacter.zeroDensitySum l σ T :=
          DirichletCharacter.zeroDensitySumFrom_le_zeroDensitySum l σ 10 T
      _ = 0 := h0

/-! ### Section 2: Small-denominator Baker–Harman bound and Ingham zero-density majorant -/

/-- **Section 2 minor-denominator case** (`main.tex` lines 186–190): assuming
`GeneralizedQuasiRiemannHypothesis a`, whenever a reduced rational `r / q` satisfies
`q ≤ x ^ (1 - a)` and `|α - r / q| < 1 / (q * x ^ a)`, Lemma 2.2 (`BakerHarman`) yields
`‖moebiusExpSum x α‖ ≤ C * x ^ ((1 + a) / 2 + ε)`. -/
theorem exists_norm_moebiusExpSum_le_of_small_den {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (α : ℝ) {q : ℕ} [NeZero q] (r : ℤ),
      1 ≤ x → Nat.Coprime r.natAbs q → (q : ℝ) ≤ x ^ (1 - a) →
      |α - (r : ℝ) / q| < 1 / ((q : ℝ) * x ^ a) →
        ‖moebiusExpSum x α‖ ≤ C * x ^ ((1 + a) / 2 + ε) := by
  obtain ⟨C₀, hC₀, hBH⟩ := exists_norm_moebiusExpSum_le_bakerHarman hGQRH hε
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun {x} α {q} _ r hx hcop hq_le hdist ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h1 : ‖moebiusExpSum x α‖ ≤
      C₀ * x ^ (a + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |α - (r : ℝ) / q|) ^ (1 / 2 : ℝ) :=
    hBH α r hx hcop
  have hprod : (q : ℝ) * (1 + x * |α - (r : ℝ) / q|) ≤ 2 * x ^ (1 - a) := by
    have hmul_dist : (q : ℝ) * (x * |α - (r : ℝ) / q|) ≤ x ^ (1 - a) := by
      have hlt : (q : ℝ) * |α - (r : ℝ) / q| ≤ (x ^ a)⁻¹ := by
        have h := mul_le_mul_of_nonneg_left hdist.le hq_pos.le
        rwa [show (q : ℝ) * (1 / ((q : ℝ) * x ^ a)) = (x ^ a)⁻¹ by
          field_simp [hq_pos.ne']] at h
      calc (q : ℝ) * (x * |α - (r : ℝ) / q|)
          = x * ((q : ℝ) * |α - (r : ℝ) / q|) := by ring
        _ ≤ x * (x ^ a)⁻¹ := mul_le_mul_of_nonneg_left hlt hx_pos.le
        _ = x ^ (1 - a) := by
            rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_mul_inv]
    linarith
  have hrpow_prod : (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |α - (r : ℝ) / q|) ^ (1 / 2 : ℝ) ≤
      Real.sqrt 2 * x ^ ((1 - a) / 2) := by
    rw [← Real.mul_rpow hq_pos.le (by positivity)]
    calc ((q : ℝ) * (1 + x * |α - (r : ℝ) / q|)) ^ (1 / 2 : ℝ)
        ≤ (2 * x ^ (1 - a)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hprod (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (x ^ (1 - a)) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = Real.sqrt 2 * x ^ ((1 - a) / 2) := by
          rw [← Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
          ring_nf
  have hexp : x ^ (a + ε) * x ^ ((1 - a) / 2) = x ^ ((1 + a) / 2 + ε) := by
    rw [← Real.rpow_add hx_pos]
    congr 1
    ring
  calc ‖moebiusExpSum x α‖
      ≤ C₀ * x ^ (a + ε) *
          ((q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |α - (r : ℝ) / q|) ^ (1 / 2 : ℝ)) := by
        simpa [mul_assoc] using h1
    _ ≤ C₀ * x ^ (a + ε) * (Real.sqrt 2 * x ^ ((1 - a) / 2)) :=
        mul_le_mul_of_nonneg_left hrpow_prod (by positivity)
    _ = C₀ * Real.sqrt 2 * (x ^ (a + ε) * x ^ ((1 - a) / 2)) := by ring
    _ = C₀ * Real.sqrt 2 * x ^ ((1 + a) / 2 + ε) := by rw [hexp]

/-- Auxiliary monotonicity of `σ ↦ x ^ σ * q ^ (3 * (1 - σ) / (2 - σ))` on `[1 / 2, a]` whenever
`1 ≤ x`, `1 ≤ q ≤ x ^ a`, and `a ≤ zhangMaxThreshold`. -/
private lemma rpow_mul_ingham_le_at_endpoint {a x : ℝ} {q : ℕ} [NeZero q]
    (ha_hi : a ≤ zhangMaxThreshold) (hx : 1 ≤ x) (hq_le : (q : ℝ) ≤ x ^ a)
    {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσa : σ ≤ a) :
    x ^ σ * (q : ℝ) ^ (3 * (1 - σ) / (2 - σ)) ≤
      x ^ a * (q : ℝ) ^ (3 * (1 - a) / (2 - a)) := by
  have hx_pos : 0 < x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have ha_lt2 : a < 2 := by
    have hlt := zhangMaxThreshold_lt_two_thirds
    linarith
  have h2a : 0 < 2 - a := by linarith
  have h2σ : 0 < 2 - σ := by linarith
  have h3a_le : 3 * a ≤ (2 - a) ^ 2 := by
    have h7a : Real.sqrt 33 ≤ 7 - 2 * a := by
      rw [zhangMaxThreshold_def] at ha_hi
      linarith
    have hsq : (Real.sqrt 33) ^ 2 ≤ (7 - 2 * a) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h7a 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    nlinarith
  have hdiff_eq : 3 * (1 - σ) / (2 - σ) - 3 * (1 - a) / (2 - a) =
      3 * (a - σ) / ((2 - σ) * (2 - a)) := by
    field_simp [h2σ.ne', h2a.ne']
    ring
  have hdiff_nn : 0 ≤ 3 * (1 - σ) / (2 - σ) - 3 * (1 - a) / (2 - a) := by
    rw [hdiff_eq]
    exact div_nonneg (by linarith) (mul_pos h2σ h2a).le
  have hratio_le : a * (3 * (a - σ) / ((2 - σ) * (2 - a))) ≤ a - σ := by
    have hdenom : (2 - a) ^ 2 ≤ (2 - σ) * (2 - a) := by nlinarith
    have hnum : 3 * a ≤ (2 - σ) * (2 - a) := h3a_le.trans hdenom
    have hmul : a * (3 * (a - σ)) ≤ (a - σ) * ((2 - σ) * (2 - a)) := by
      have haσ : 0 ≤ a - σ := by linarith
      calc a * (3 * (a - σ)) = (3 * a) * (a - σ) := by ring
        _ ≤ ((2 - σ) * (2 - a)) * (a - σ) := mul_le_mul_of_nonneg_right hnum haσ
        _ = (a - σ) * ((2 - σ) * (2 - a)) := by ring
    rw [show a * (3 * (a - σ) / ((2 - σ) * (2 - a))) =
        (a * (3 * (a - σ))) / ((2 - σ) * (2 - a)) by ring]
    exact (div_le_iff₀ (mul_pos h2σ h2a)).mpr hmul
  have hq_diff : (q : ℝ) ^ (3 * (1 - σ) / (2 - σ) - 3 * (1 - a) / (2 - a)) ≤ x ^ (a - σ) := by
    calc (q : ℝ) ^ (3 * (1 - σ) / (2 - σ) - 3 * (1 - a) / (2 - a))
        ≤ (x ^ a) ^ (3 * (1 - σ) / (2 - σ) - 3 * (1 - a) / (2 - a)) :=
          Real.rpow_le_rpow hq_pos.le hq_le hdiff_nn
      _ = x ^ (a * (3 * (1 - σ) / (2 - σ) - 3 * (1 - a) / (2 - a))) := by
          rw [← Real.rpow_mul hx_pos.le]
      _ = x ^ (a * (3 * (a - σ) / ((2 - σ) * (2 - a)))) := by rw [hdiff_eq]
      _ ≤ x ^ (a - σ) := Real.rpow_le_rpow_of_exponent_le hx hratio_le
  have hsplit_q : (q : ℝ) ^ (3 * (1 - σ) / (2 - σ)) =
      (q : ℝ) ^ (3 * (1 - a) / (2 - a)) *
        (q : ℝ) ^ (3 * (1 - σ) / (2 - σ) - 3 * (1 - a) / (2 - a)) := by
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have hsplit_x : x ^ σ * x ^ (a - σ) = x ^ a := by
    rw [← Real.rpow_add hx_pos]
    congr 1
    ring
  calc x ^ σ * (q : ℝ) ^ (3 * (1 - σ) / (2 - σ))
      = (x ^ σ * (q : ℝ) ^ (3 * (1 - σ) / (2 - σ) - 3 * (1 - a) / (2 - a))) *
          (q : ℝ) ^ (3 * (1 - a) / (2 - a)) := by rw [hsplit_q]; ring
    _ ≤ (x ^ σ * x ^ (a - σ)) * (q : ℝ) ^ (3 * (1 - a) / (2 - a)) := by
        gcongr
    _ = x ^ a * (q : ℝ) ^ (3 * (1 - a) / (2 - a)) := by rw [hsplit_x]

/-- **Section 2 Ingham zero-density rational bound** (`main.tex` lines 191–197): assuming
`GeneralizedQuasiRiemannHypothesis a` with `a ≤ zhangMaxThreshold`, combining Lemma 2.1
(`\label{MS}`) with Ingham's zero-density estimate (`\label{In}`) gives, for all `x ≥ 1`,
reduced `r / q` with `q ≤ x ^ a`,
$$|S(x, \alpha)| \le C\Bigl(q^{-1/2} x^{1 + \varepsilon} + x^{1/2 + \varepsilon} q^{1/2}
(1 + x|\alpha - r/q|) + q^{-1/2} x^{a + \varepsilon} q^{\frac{3(1-a)}{2-a}}
(1 + x|\alpha - r/q|)\Bigr).$$ -/
theorem exists_norm_moebiusExpSum_le_of_ingham_zeroDensity {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) (ha : a ≤ zhangMaxThreshold) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (α : ℝ) {q : ℕ} [NeZero q] (r : ℤ),
      1 ≤ x → Nat.Coprime r.natAbs q → (q : ℝ) ≤ x ^ a →
      ‖moebiusExpSum x α‖ ≤
        C * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |α - (r : ℝ) / q|) +
          (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) *
            (q : ℝ) ^ (3 * (1 - a) / (2 - a)) * (1 + x * |α - (r : ℝ) / q|)) := by
  have ha_lo : 1 / 2 ≤ a := half_le_of_generalizedQuasiRiemannHypothesis hGQRH
  have ha_hi1 : a ≤ 1 := ha.trans (zhangMaxThreshold_lt_two_thirds.le.trans (by norm_num))
  let B : ℝ → ℝ := fun σ ↦ 3 * (1 - σ) / (2 - σ)
  have hB_cont : ContinuousOn B (Set.Icc (1 / 2) a) := by
    refine ContinuousOn.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (continuousOn_const.sub continuousOn_id) fun σ hσ ↦ ?_
    have : σ ≤ 1 := hσ.2.trans ha_hi1
    linarith
  have hB_bounds : ∀ σ ∈ Set.Icc (1 / 2) a, 0 ≤ B σ ∧ B σ ≤ 1 := by
    intro σ ⟨hσ1, hσa⟩
    have hσ2 : σ ≤ 1 := hσa.trans ha_hi1
    have h2σ : 0 < 2 - σ := by linarith
    refine ⟨div_nonneg (by linarith) h2σ.le, (div_le_one h2σ).mpr (by linarith)⟩
  have hB_zd : ∀ ε' : ℝ, 0 < ε' → ∃ C' : ℝ, 0 < C' ∧
      ∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ a → 1 ≤ T →
        DirichletCharacter.zeroDensitySum l σ T ≤ C' * ((l : ℝ) * T) ^ (B σ + ε') := by
    intro ε' hε'
    obtain ⟨C', hC', hbd⟩ := DirichletCharacter.exists_zeroDensitySum_ingham_le hε'
    refine ⟨C', hC', fun l _ σ T hσ1 hσa hT ↦ ?_⟩
    have hrew : B σ = (3 - 3 * σ) / (2 - σ) := by dsimp only [B]; ring
    rw [hrew]
    exact hbd l σ T hσ1 (hσa.trans ha_hi1) hT
  obtain ⟨C₀, hC₀, hgen⟩ := exists_norm_moebiusExpSum_le_of_zeroDensity_exponent
    ha_lo ha_hi1 hGQRH hB_cont hB_bounds hB_zd hε
  refine ⟨C₀, hC₀, fun {x} α {q} _ r hx hcop hq_le ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hsup_le : sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a) ≤
      x ^ a * (q : ℝ) ^ (3 * (1 - a) / (2 - a)) := by
    refine csSup_le (nonempty_rpow_mul_rpow_image ha_lo x q B) ?_
    rintro _ ⟨σ, ⟨hσ1, hσa⟩, rfl⟩
    exact rpow_mul_ingham_le_at_endpoint ha hx hq_le hσ1 hσa
  have hmul_x : x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
      (x ^ a * (q : ℝ) ^ (3 * (1 - a) / (2 - a))) =
      (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) * (q : ℝ) ^ (3 * (1 - a) / (2 - a)) := by
    rw [show x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
        (x ^ a * (q : ℝ) ^ (3 * (1 - a) / (2 - a))) =
        (q : ℝ) ^ (-(1 / 2 : ℝ)) * (x ^ a * x ^ ε) *
          (q : ℝ) ^ (3 * (1 - a) / (2 - a)) by ring, ← Real.rpow_add hx_pos]
  calc ‖moebiusExpSum x α‖
      ≤ C₀ * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
            x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
              (x ^ a * (q : ℝ) ^ (3 * (1 - a) / (2 - a)))) *
            (1 + x * |α - (r : ℝ) / q|)) :=
        (hgen α r hx hcop).trans (by gcongr)
    _ = C₀ * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |α - (r : ℝ) / q|) +
          (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) *
            (q : ℝ) ^ (3 * (1 - a) / (2 - a)) * (1 + x * |α - (r : ℝ) / q|)) := by
        rw [hmul_x]; ring

/-- **Section 2 large-denominator case** (`main.tex` lines 198–211): assuming
`GeneralizedQuasiRiemannHypothesis a` with `a ≤ zhangMaxThreshold`, whenever `r / q` satisfies
`x ^ (1 - a) ≤ q ≤ x ^ a` and `|α - r / q| < 1 / (q * x ^ a)`, we obtain
`‖moebiusExpSum x α‖ ≤ C * x ^ (zhangExponent a + ε)`. -/
theorem exists_norm_moebiusExpSum_le_of_ingham_large_den {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) (ha : a ≤ zhangMaxThreshold) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (α : ℝ) {q : ℕ} [NeZero q] (r : ℤ),
      1 ≤ x → Nat.Coprime r.natAbs q →
      x ^ (1 - a) ≤ (q : ℝ) → (q : ℝ) ≤ x ^ a →
      |α - (r : ℝ) / q| < 1 / ((q : ℝ) * x ^ a) →
        ‖moebiusExpSum x α‖ ≤ C * x ^ (zhangExponent a + ε) := by
  have ha_lo : 1 / 2 ≤ a := half_le_of_generalizedQuasiRiemannHypothesis hGQRH
  have ha_two_thirds : a ≤ 2 / 3 := ha.trans zhangMaxThreshold_lt_two_thirds.le
  obtain ⟨C₀, hC₀, hIng⟩ := exists_norm_moebiusExpSum_le_of_ingham_zeroDensity hGQRH ha hε
  refine ⟨5 * C₀, by positivity, fun {x} α {q} _ r hx hcop hq_lo hq_hi hdist ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hx_dist : x * |α - (r : ℝ) / q| ≤ 1 := by
    calc x * |α - (r : ℝ) / q|
        ≤ x * (1 / ((q : ℝ) * x ^ a)) := mul_le_mul_of_nonneg_left hdist.le hx_pos.le
      _ = x ^ (1 - a) / (q : ℝ) := by
          rw [Real.rpow_sub hx_pos, Real.rpow_one]
          field_simp [hq_pos.ne']
      _ ≤ 1 := (div_le_one hq_pos).mpr hq_lo
  have hΔ : 1 + x * |α - (r : ℝ) / q| ≤ 2 := by linarith
  have hhalf_le_g : (1 + a) / 2 ≤ zhangExponent a :=
    half_add_le_zhangExponent ha_lo ha_two_thirds
  have ht1 : (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) ≤ x ^ (zhangExponent a + ε) := by
    have hq_neg : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (x ^ (1 - a)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq_lo (by norm_num)
    calc (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε)
        ≤ (x ^ (1 - a)) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right hq_neg (by positivity)
      _ = x ^ ((1 + a) / 2 + ε) := by
          rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
          congr 1; ring
      _ ≤ x ^ (zhangExponent a + ε) :=
          Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have ht2 : x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (zhangExponent a + ε) := by
    have hq_pos_p : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (x ^ a) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hq_pos.le hq_hi (by norm_num)
    calc x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ)
        ≤ x ^ (1 / 2 + ε) * (x ^ a) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hq_pos_p (by positivity)
      _ = x ^ ((1 + a) / 2 + ε) := by
          rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
          congr 1; ring
      _ ≤ x ^ (zhangExponent a + ε) :=
          Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have ht3 : (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) * (q : ℝ) ^ (3 * (1 - a) / (2 - a)) ≤
      x ^ (zhangExponent a + ε) := by
    have h2a : 0 < 2 - a := by linarith
    have hexp_q : 3 * (1 - a) / (2 - a) - 1 / 2 = (4 - 5 * a) / (4 - 2 * a) := by
      rw [show (4 - 2 * a : ℝ) = 2 * (2 - a) by ring]
      field_simp [h2a.ne']; ring
    have hexp_nn : 0 ≤ 3 * (1 - a) / (2 - a) - 1 / 2 := by
      rw [hexp_q]
      exact div_nonneg (by linarith) (by linarith)
    have hq_comb : (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (3 * (1 - a) / (2 - a)) =
        (q : ℝ) ^ (3 * (1 - a) / (2 - a) - 1 / 2) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    have hq_le_xa : (q : ℝ) ^ (3 * (1 - a) / (2 - a) - 1 / 2) ≤
        x ^ (a * (3 * (1 - a) / (2 - a) - 1 / 2)) := by
      calc (q : ℝ) ^ (3 * (1 - a) / (2 - a) - 1 / 2)
          ≤ (x ^ a) ^ (3 * (1 - a) / (2 - a) - 1 / 2) :=
            Real.rpow_le_rpow hq_pos.le hq_hi hexp_nn
        _ = x ^ (a * (3 * (1 - a) / (2 - a) - 1 / 2)) := by
            rw [← Real.rpow_mul hx_pos.le]
    have hfinal_exp : a + ε + a * (3 * (1 - a) / (2 - a) - 1 / 2) = zhangExponent a + ε := by
      rw [zhangExponent_def, show (4 - 2 * a : ℝ) = 2 * (2 - a) by ring]
      field_simp [h2a.ne']; ring
    calc (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) * (q : ℝ) ^ (3 * (1 - a) / (2 - a))
        = x ^ (a + ε) * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (3 * (1 - a) / (2 - a))) := by
          ring
      _ = x ^ (a + ε) * (q : ℝ) ^ (3 * (1 - a) / (2 - a) - 1 / 2) := by rw [hq_comb]
      _ ≤ x ^ (a + ε) * x ^ (a * (3 * (1 - a) / (2 - a) - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hq_le_xa (by positivity)
      _ = x ^ (zhangExponent a + ε) := by
          rw [← Real.rpow_add hx_pos, hfinal_exp]
  have hmain := hIng α r hx hcop hq_hi
  calc ‖moebiusExpSum x α‖
      ≤ C₀ * (x ^ (zhangExponent a + ε) +
          x ^ (zhangExponent a + ε) * 2 + x ^ (zhangExponent a + ε) * 2) := by
        refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
        have h12 : x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |α - (r : ℝ) / q|) ≤
            x ^ (zhangExponent a + ε) * 2 :=
          mul_le_mul ht2 hΔ (by positivity) (by positivity)
        have h13 : (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) *
            (q : ℝ) ^ (3 * (1 - a) / (2 - a)) * (1 + x * |α - (r : ℝ) / q|) ≤
            x ^ (zhangExponent a + ε) * 2 :=
          mul_le_mul ht3 hΔ (by positivity) (by positivity)
        linarith
    _ = 5 * C₀ * x ^ (zhangExponent a + ε) := by ring

/-! ### Section 3: Theorem 1.1, Remark 1, Theorem 1.2, and Joint Consistency -/

/-- **Theorem 1.1** (`main.tex` lines 98–107, with the sharp upper threshold
`a ≤ zhangMaxThreshold`): suppose that for every Dirichlet character $\chi \pmod l$, $L(s, \chi)$
has no zeros in the half-plane $\mathrm{Re}(s) > a$, where $a \le a_* = (7 - \sqrt{33}) / 2$. Then
for every $\varepsilon > 0$ there exists $C > 0$ such that for all $x \ge 1$,
$$\max_{\alpha \in [0, 1]} |S(x, \alpha)| \le C\,x^{\frac{8a - 7a^2}{4 - 2a} + \varepsilon}.$$ -/
theorem theorem_1_1 {a ε : ℝ} (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (ha : a ≤ zhangMaxThreshold) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      maxMoebiusExpSum x ≤ C * x ^ (zhangExponent a + ε) := by
  have ha_lo : 1 / 2 ≤ a := half_le_of_generalizedQuasiRiemannHypothesis hGQRH
  have ha_two_thirds : a ≤ 2 / 3 := ha.trans zhangMaxThreshold_lt_two_thirds.le
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_norm_moebiusExpSum_le_of_small_den hGQRH hε
  obtain ⟨C₂, hC₂, hlarge⟩ := exists_norm_moebiusExpSum_le_of_ingham_large_den hGQRH ha hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun x hx ↦ ?_⟩
  refine maxMoebiusExpSum_le_of_forall fun α _ ↦ ?_
  obtain ⟨r, q, hq1, hq_hi, hcop, hdist⟩ :=
    exists_dirichlet_approx_rpow α hx (by linarith : 0 ≤ a)
  let _ : NeZero q := ⟨by omega⟩
  by_cases hq_split : (q : ℝ) ≤ x ^ (1 - a)
  · have h1 := hsmall α r hx hcop hq_split hdist
    have hexp : x ^ ((1 + a) / 2 + ε) ≤ x ^ (zhangExponent a + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx
        (by linarith [half_add_le_zhangExponent ha_lo ha_two_thirds])
    exact (h1.trans (mul_le_mul_of_nonneg_left hexp hC₁.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  · push Not at hq_split
    have h2 := hlarge α r hx hcop hq_split.le hq_hi hdist
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))

/-- **Improvement over Baker–Harman on $1/2 < a < 4/7$** (`main.tex` line 97 and Theorem 1.1):
throughout the open interval $1/2 < a < 4/7$, Zhang's exponent strictly improves upon the
Baker–Harman exponent and Theorem 1.1 holds. -/
theorem theorem_1_1_improvement_range {a ε : ℝ} (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (ha1 : 1 / 2 < a) (ha2 : a < 4 / 7) (hε : 0 < ε) :
    zhangExponent a < bakerHarmanExponent a ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
        maxMoebiusExpSum x ≤ C * x ^ (zhangExponent a + ε) :=
  ⟨zhangExponent_lt_bakerHarmanExponent ha1 ha2,
    theorem_1_1 hGQRH (ha2.le.trans four_sevenths_lt_zhangMaxThreshold.le) hε⟩

/-- **Remark 1** (`main.tex` lines 108–123): for $1/2 \le a \le 4/7$,
$g(a) = \frac{8a - 7a^2}{4 - 2a}$ satisfies $g(a) \le 1/4 + a$ and $g(a) \le 4/5$, and at the
endpoint $a = 1/2$ it matches the classical Baker–Harman value $g(1/2) = 3/4$. -/
theorem remark_1 :
    zhangExponent (1 / 2) = 3 / 4 ∧
      ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 4 / 7 →
        zhangExponent a ≤ 1 / 4 + a ∧ zhangExponent a ≤ 4 / 5 :=
  ⟨zhangExponent_half, fun _ ha1 ha2 ↦
    ⟨zhangExponent_le_quarter_add ha1 ha2, zhangExponent_le_four_fifths ha1 ha2⟩⟩

/-- **Theorem 1.2 (local $[1/2, a]$ zero-density form)** (`main.tex` lines 126–145): assuming
`GeneralizedQuasiRiemannHypothesis a` and the density-hypothesis bound on `[1 / 2, a]`, for every
$\varepsilon > 0$ there exists $C > 0$ such that for all $x \ge 1$,
$$\max_{\alpha \in [0, 1]} |S(x, \alpha)| \le C\,x^{\frac{1 + a}{2} + \varepsilon}.$$ -/
theorem theorem_1_2_of_zeroDensitySum_le {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (hDH_a : ∀ ε' : ℝ, 0 < ε' → ∃ C' : ℝ, 0 < C' ∧
      ∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ a → 1 ≤ T →
        DirichletCharacter.zeroDensitySum l σ T ≤
          C' * ((l : ℝ) * T) ^ (2 - 2 * σ + ε'))
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      maxMoebiusExpSum x ≤ C * x ^ ((1 + a) / 2 + ε) := by
  have ha_lo : 1 / 2 ≤ a := half_le_of_generalizedQuasiRiemannHypothesis hGQRH
  by_cases ha_hi : a ≤ 1
  · let B : ℝ → ℝ := fun σ ↦ 2 - 2 * σ
    have hB_cont : ContinuousOn B (Set.Icc (1 / 2) a) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    have hB_bounds : ∀ σ ∈ Set.Icc (1 / 2) a, 0 ≤ B σ ∧ B σ ≤ 1 := by
      intro σ ⟨hσ1, hσa⟩
      have hσ2 : σ ≤ 1 := hσa.trans ha_hi
      exact ⟨by dsimp only [B]; linarith, by dsimp only [B]; linarith⟩
    obtain ⟨C₁, hC₁, hsmall⟩ := exists_norm_moebiusExpSum_le_of_small_den hGQRH hε
    obtain ⟨C₂, hC₂, hgen⟩ := exists_norm_moebiusExpSum_le_of_zeroDensity_exponent
      ha_lo ha_hi hGQRH hB_cont hB_bounds hDH_a hε
    refine ⟨max C₁ (5 * C₂), lt_of_lt_of_le hC₁ (le_max_left _ _), fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    refine maxMoebiusExpSum_le_of_forall fun α _ ↦ ?_
    obtain ⟨r, q, hq1, hq_hi, hcop, hdist⟩ :=
      exists_dirichlet_approx_rpow α hx (by linarith : 0 ≤ a)
    let _ : NeZero q := ⟨by omega⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    by_cases hq_split : (q : ℝ) ≤ x ^ (1 - a)
    · exact (hsmall α r hx hcop hq_split hdist).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hq_split
      have hq_lo : x ^ (1 - a) ≤ (q : ℝ) := hq_split.le
      have hx_dist : x * |α - (r : ℝ) / q| ≤ 1 := by
        calc x * |α - (r : ℝ) / q|
            ≤ x * (1 / ((q : ℝ) * x ^ a)) := mul_le_mul_of_nonneg_left hdist.le hx_pos.le
          _ = x ^ (1 - a) / (q : ℝ) := by
              rw [Real.rpow_sub hx_pos, Real.rpow_one]
              field_simp [hq_pos.ne']
          _ ≤ 1 := (div_le_one hq_pos).mpr hq_lo
      have hΔ : 1 + x * |α - (r : ℝ) / q| ≤ 2 := by linarith
      have ht1 : (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) ≤ x ^ ((1 + a) / 2 + ε) := by
        have hq_neg : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (x ^ (1 - a)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hq_lo (by norm_num)
        calc (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε)
            ≤ (x ^ (1 - a)) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) :=
              mul_le_mul_of_nonneg_right hq_neg (by positivity)
          _ = x ^ ((1 + a) / 2 + ε) := by
              rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
              congr 1; ring
      have ht2 : x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ ((1 + a) / 2 + ε) := by
        have hq_p : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (x ^ a) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hq_pos.le hq_hi (by norm_num)
        calc x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ)
            ≤ x ^ (1 / 2 + ε) * (x ^ a) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hq_p (by positivity)
          _ = x ^ ((1 + a) / 2 + ε) := by
              rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
              congr 1; ring
      have ht3 : x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
          sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a) ≤
          x ^ ((1 + a) / 2 + ε) := by
        have hsup_le : (q : ℝ) ^ (-(1 / 2 : ℝ)) *
            sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a) ≤
            x ^ ((1 + a) / 2) := by
          have hq_inv_pos : 0 < (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
          rw [show (q : ℝ) ^ (-(1 / 2 : ℝ)) *
              sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a) =
              sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a) /
                (q : ℝ) ^ (1 / 2 : ℝ) by
            rw [Real.rpow_neg hq_pos.le, mul_comm, ← div_eq_mul_inv]]
          rw [div_le_iff₀ (by positivity)]
          refine csSup_le (nonempty_rpow_mul_rpow_image ha_lo x q B) ?_
          rintro _ ⟨σ, ⟨hσ1, hσa⟩, rfl⟩
          by_cases hx1 : x = 1
          · subst hx1
            have hq_eq1 : (q : ℝ) = 1 := le_antisymm (by simpa using hq_hi) (by simpa using hq_lo)
            simp [hq_eq1]
          · have hx_gt1 : 1 < x := lt_of_le_of_ne hx (Ne.symm hx1)
            have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
            set c : ℝ := Real.log (q : ℝ) / Real.log x
            have hq_eq_xc : (q : ℝ) = x ^ c := by
              rw [Real.rpow_def_of_pos hx_pos, mul_div_cancel₀ _ hlogx_pos.ne',
                Real.exp_log hq_pos]
            have hc1 : 1 - a ≤ c := by
              have h := Real.log_le_log (by positivity) hq_lo
              rw [Real.log_rpow hx_pos] at h
              exact (le_div_iff₀ hlogx_pos).mpr h
            have hc2 : c ≤ a := by
              have h := Real.log_le_log hq_pos hq_hi
              rw [Real.log_rpow hx_pos] at h
              exact (div_le_iff₀ hlogx_pos).mpr h
            have hden_exp : σ + c * (3 / 2 - 2 * σ) ≤ (1 + a) / 2 :=
              density_exponent_le_half_add ha_lo ha_hi hc1 hc2 hσ1 hσa
            have hrew : x ^ σ * (q : ℝ) ^ (B σ) =
                x ^ (σ + c * (3 / 2 - 2 * σ)) * (q : ℝ) ^ (1 / 2 : ℝ) := by
              rw [hq_eq_xc]
              simp only [B, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
              congr 1; ring
            dsimp only
            rw [hrew]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hx hden_exp) (by positivity)
        calc x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
              sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a)
            = x ^ ε * ((q : ℝ) ^ (-(1 / 2 : ℝ)) *
                sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a)) := by ring
          _ ≤ x ^ ε * x ^ ((1 + a) / 2) := mul_le_mul_of_nonneg_left hsup_le (by positivity)
          _ = x ^ ((1 + a) / 2 + ε) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hmain := hgen α r hx hcop
      have hstep : ‖moebiusExpSum x α‖ ≤ 5 * C₂ * x ^ ((1 + a) / 2 + ε) := by
        calc ‖moebiusExpSum x α‖
            ≤ C₂ * (x ^ ((1 + a) / 2 + ε) +
                (x ^ ((1 + a) / 2 + ε) + x ^ ((1 + a) / 2 + ε)) * 2) := by
              refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hC₂.le)
              have hprod2 : (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
                  x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
                    sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a)) *
                  (1 + x * |α - (r : ℝ) / q|) ≤
                  (x ^ ((1 + a) / 2 + ε) + x ^ ((1 + a) / 2 + ε)) * 2 := by
                have hsup_nn : 0 ≤
                    sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a) := by
                  refine Real.sSup_nonneg ?_
                  rintro _ ⟨σ, _, rfl⟩
                  positivity
                exact mul_le_mul (add_le_add ht2 ht3) hΔ (by positivity) (by positivity)
              linarith
          _ = 5 * C₂ * x ^ ((1 + a) / 2 + ε) := by ring
      exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · push Not at ha_hi
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    refine maxMoebiusExpSum_le_of_forall fun α _ ↦ ?_
    calc ‖moebiusExpSum x α‖ ≤ x := norm_moebiusExpSum_le (by linarith) α
      _ = 1 * x ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
      _ ≤ 1 * x ^ ((1 + a) / 2 + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) zero_le_one

/-- **Theorem 1.2** (`main.tex` lines 126–145): assuming `GeneralizedQuasiRiemannHypothesis a` and
the canonical `DirichletCharacter.DensityHypothesis`, for every $\varepsilon > 0$ there exists
$C > 0$ such that for all $x \ge 1$,
$$\max_{\alpha \in [0, 1]} |S(x, \alpha)| \le C\,x^{\frac{1 + a}{2} + \varepsilon}.$$ -/
theorem theorem_1_2 {a ε : ℝ} (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (hDH : DirichletCharacter.DensityHypothesis) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      maxMoebiusExpSum x ≤ C * x ^ ((1 + a) / 2 + ε) := by
  by_cases ha_hi : a ≤ 1
  · refine theorem_1_2_of_zeroDensitySum_le hGQRH (fun ε' hε' ↦ ?_) hε
    obtain ⟨C', hC', hbd⟩ := DirichletCharacter.densityHypothesis_iff.mp hDH ε' hε'
    exact ⟨C', hC', fun l _ σ T hσ1 hσa hT ↦ hbd l σ T hσ1 (hσa.trans ha_hi) hT⟩
  · push Not at ha_hi
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    refine maxMoebiusExpSum_le_of_forall fun α _ ↦ ?_
    calc ‖moebiusExpSum x α‖ ≤ x := norm_moebiusExpSum_le (by linarith) α
      _ = 1 * x ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
      _ ≤ 1 * x ^ ((1 + a) / 2 + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) zero_le_one

/-- **Joint consistency of Theorem 1.1 hypotheses**: `GeneralizedRiemannHypothesis` simultaneously
implies `GeneralizedQuasiRiemannHypothesis a` and `a ≤ zhangMaxThreshold` for every
$a \in [1 / 2, a_*]$ (including $a = 1 / 2$ and the entire improvement interval $(1 / 2, 4 / 7)$).
-/
theorem theorem_1_1_hypotheses_of_grh (hGRH : GeneralizedRiemannHypothesis) {a : ℝ}
    (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ zhangMaxThreshold) :
    GeneralizedQuasiRiemannHypothesis a ∧ a ≤ zhangMaxThreshold :=
  ⟨hGRH.generalizedQuasiRiemannHypothesis ha1, ha2⟩

/-- **Joint consistency of Theorem 1.2 hypotheses**: `GeneralizedRiemannHypothesis` simultaneously
implies `GeneralizedQuasiRiemannHypothesis a` and `DirichletCharacter.DensityHypothesis` for every
$a \ge 1 / 2$. -/
theorem theorem_1_2_hypotheses_of_grh (hGRH : GeneralizedRiemannHypothesis) {a : ℝ}
    (ha1 : 1 / 2 ≤ a) :
    GeneralizedQuasiRiemannHypothesis a ∧ DirichletCharacter.DensityHypothesis :=
  ⟨hGRH.generalizedQuasiRiemannHypothesis ha1,
    DirichletCharacter.densityHypothesis_of_generalizedRiemannHypothesis hGRH⟩

end Papers.arxiv_2204_04613
